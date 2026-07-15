use std::{
    cmp,
    ffi::{CStr, CString},
    hash::Hash,
    hint, mem,
    path::PathBuf,
    time::Instant,
};

use anyhow::Context;
use art::Art;
use blart::{NoPrefixesBytes, TreeMap};
use brie_tree::{nonmax::NonMaxU64, BTree};
use fastrand::Rng;
use perf_event::{events::Hardware, Counter, Group};
use rustix::thread::{sched_getcpu, sched_setaffinity, CpuSet};

use crate::{
    benchmark::{BenchmarkRunResult, MapImpl, PerfRecord, Timing},
    datasets::{load_cstring_dataset, load_sosd_u64_dataset, DatasetKind, ReservoirSample},
};

/// Configuration for a single benchmark execution.
pub struct RunConfig {
    pub size: usize,
    pub batches: usize,
    pub input_kind: DatasetKind,
    pub map_impl: MapImpl,
    pub input: PathBuf,
    pub verbose: bool,
    pub seed: Option<u64>,
}

pub fn get_os_random_u64() -> anyhow::Result<u64> {
    let mut buf = [0u8; { mem::size_of::<u64>() }];
    getrandom::fill(&mut buf).context("Reading random bytes from os")?;
    Ok(u64::from_be_bytes(buf))
}

pub fn calc_batch_size(batches: usize, sample_len: usize, verbose: bool) -> anyhow::Result<usize> {
    let num_batches = match sample_len % batches {
        0 => batches,
        _r => {
            // Search upward from `batches+1` to `sample_len` for a num_batches that
            // evenly divides sample_len. The original range `1..r` fails when r==1
            // (empty range) or when sample_len is prime (no divisor in that range).
            // The extended range always contains a solution because
            // batches + (sample_len - batches) == sample_len, which divides itself.
            (1..=(sample_len.saturating_sub(batches)))
                .find(|x| sample_len.is_multiple_of(batches + x))
                .map_or(sample_len, |x| x + batches)
        },
    };
    if verbose {
        eprintln!("    Final number of batches: {num_batches}");
    }
    let batch_size = cmp::max(sample_len / num_batches, 1);

    anyhow::ensure!(
        sample_len.is_multiple_of(batch_size),
        "sample size must be a multiple of {batch_size}"
    );

    Ok(batch_size)
}

pub struct Perf {
    pub group: Group,
    pub inst_counter: Counter,
    pub cycle_counter: Counter,
}

impl Perf {
    pub fn new() -> anyhow::Result<Self> {
        let current_cpu = sched_getcpu();
        let mut cpuset = CpuSet::new();
        cpuset.set(current_cpu);
        sched_setaffinity(None, &cpuset).context("modifying current process CPU affinity")?;

        let mut group = Group::new().context("constructing perf event group")?;
        let inst_counter = perf_event::Builder::new()
            .group(&mut group)
            .kind(Hardware::INSTRUCTIONS)
            .build()
            .context("creating instruction counter")?;
        let cycle_counter = perf_event::Builder::new()
            .group(&mut group)
            .kind(Hardware::CPU_CYCLES)
            .build()
            .context("creating cycle counter")?;

        Ok(Perf {
            group,
            inst_counter,
            cycle_counter,
        })
    }

    pub fn start(&mut self) -> anyhow::Result<()> {
        self.group.enable()?;
        Ok(())
    }

    pub fn stop_read_reset(&mut self) -> anyhow::Result<PerfRecord> {
        self.group.disable()?;
        let counts = self.group.read()?;
        self.group.reset()?;

        let inst_count = *counts
            .get(&self.inst_counter)
            .expect("instruction count should be present in perf group read");
        let cycle_count = *counts
            .get(&self.cycle_counter)
            .expect("cycle count should be present in perf group read");

        if counts.time_enabled() != counts.time_running() {
            // See https://docs.rs/perf-event/0.4.9/perf_event/struct.Group.html#limits-on-group-size
            eprintln!(
                "Time enabled [{}] does not match time running [{}], this may indicate that there \
                 are insufficient hardware counters for the number of requested counts.",
                counts.time_enabled(),
                counts.time_running()
            );
        }

        Ok(PerfRecord {
            inst_count,
            cycle_count,
        })
    }
}

macro_rules! generate_load_sample_fns {
    ($fn_name:ident, $key_ty:ty, $load_fn:ident) => {
        fn $fn_name(
            config: &RunConfig,
            rng: &mut Rng,
            timing: &mut Timing,
        ) -> anyhow::Result<Vec<$key_ty>> {
            let mut sampler = ReservoirSample::new(rng, config.size);

            let start = Instant::now();
            $load_fn(&config.input, &mut sampler).context("loading dataset")?;
            timing.load_and_sample = start.elapsed();

            let sample = sampler.into_sample();

            anyhow::ensure!(
                sample.len() == config.size,
                "max sample size is the number of keys in the dataset"
            );

            Ok(sample)
        }
    };
}

generate_load_sample_fns!(load_sample_u64, u64, load_sosd_u64_dataset);

fn load_sample_cstring(
    config: &RunConfig,
    rng: &mut Rng,
    timing: &mut Timing,
) -> anyhow::Result<Vec<CString>> {
    let mut sampler = ReservoirSample::new(rng, config.size);

    let start = Instant::now();
    load_cstring_dataset(&config.input, &mut sampler).context("loading dataset")?;
    timing.load_and_sample = start.elapsed();

    let sample = sampler.into_sample();

    anyhow::ensure!(
        sample.len() == config.size,
        "max sample size is the number of keys in the dataset"
    );

    Ok(sample)
}

pub fn load_and_run_benchmark(
    config: &RunConfig,
    mut rng: Rng,
    perf: &mut Perf,
    timing: &mut Timing,
) -> anyhow::Result<(BenchmarkRunResult, usize)> {
    macro_rules! load_and_run_body {
        (sosd_u64; $map_ty:ty) => {{
            let sample =
                load_sample_u64(config, &mut rng, timing).context("loading dataset sample")?;
            let batch_size = calc_batch_size(config.batches, sample.len(), config.verbose)
                .context("calculating batch size")?;
            let result =
                run_benchmark_specific::<u64, $map_ty>(rng, perf, timing, sample, batch_size)
                    .context("running benchmark")?;
            (result, batch_size)
        }};
        (cstring; $map_ty:ty) => {{
            let sample =
                load_sample_cstring(config, &mut rng, timing).context("loading dataset sample")?;
            let sample_borrow = sample.iter().map(CString::as_c_str).collect();
            let batch_size = calc_batch_size(config.batches, sample.len(), config.verbose)
                .context("calculating batch size")?;
            let result =
                run_benchmark_specific::<_, $map_ty>(rng, perf, timing, sample_borrow, batch_size)
                    .context("running benchmark")?;
            (result, batch_size)
        }};
    }

    Ok(match (config.input_kind, config.map_impl) {
        (DatasetKind::SosdU64, MapImpl::BlartTreeMap) => {
            load_and_run_body!(sosd_u64; TreeMap<_, ()>)
        },
        (DatasetKind::SosdU64, MapImpl::StdBtreeMap) => {
            load_and_run_body!(sosd_u64; std::collections::BTreeMap<_, ()>)
        },
        (DatasetKind::SosdU64, MapImpl::StdHashMap) => {
            load_and_run_body!(sosd_u64; std::collections::HashMap<_, ()>)
        },
        (DatasetKind::SosdU64, MapImpl::ArtArt) => {
            load_and_run_body!(sosd_u64; ArtU64)
        },
        (DatasetKind::SosdU64, MapImpl::BrieTreeBTree) => {
            load_and_run_body!(sosd_u64; BrieTreeU64)
        },
        (DatasetKind::SosdU64, MapImpl::PstdBTreeMap) => {
            load_and_run_body!(sosd_u64; pstd::collections::BTreeMap<_, ()>)
        },
        (DatasetKind::CString, MapImpl::BlartTreeMap) => {
            load_and_run_body!(cstring; TreeMap<&CStr, ()>)
        },
        (DatasetKind::CString, MapImpl::StdBtreeMap) => {
            load_and_run_body!(cstring; std::collections::BTreeMap<&CStr, ()>)
        },
        (DatasetKind::CString, MapImpl::StdHashMap) => {
            load_and_run_body!(cstring; std::collections::HashMap<&CStr, ()>)
        },
        (DatasetKind::CString, MapImpl::PstdBTreeMap) => {
            load_and_run_body!(cstring; pstd::collections::BTreeMap<_, ()>)
        },
        (DatasetKind::CString, MapImpl::ArtArt | MapImpl::BrieTreeBTree) => {
            panic!("Variable length key is not supported for `art-art` or `brietree-btree` maps.")
        },
    })
}

fn run_benchmark_specific<E, M: BenchmarkMap<E>>(
    mut rng: Rng,
    perf: &mut Perf,
    timing: &mut Timing,
    sample: Vec<E>,
    batch_size: usize,
) -> anyhow::Result<BenchmarkRunResult>
where
    E: NoPrefixesBytes + Copy,
{
    assert_eq!(sample.len() % batch_size, 0);
    let num_batches = sample.len() / batch_size;

    let mut map = M::new();

    let _ = perf.stop_read_reset()?;
    let mut batch_ranges: Vec<_> = (0..num_batches)
        .map(|batch_idx| (batch_idx * batch_size)..((batch_idx + 1) * batch_size))
        .collect();

    let mut insert_perf_records = Vec::with_capacity(num_batches);
    let start = Instant::now();
    for batch_range in &batch_ranges {
        let sample = &sample[batch_range.clone()];
        let size = map.len().try_into()?;

        perf.start()?;
        for key in sample {
            map.insert(*key);
        }
        let record = perf.stop_read_reset()?;
        insert_perf_records.push((size, record));
    }
    timing.insert = start.elapsed();

    rng.shuffle(&mut batch_ranges);

    let mut lookup_perf_records = Vec::with_capacity(num_batches);
    let mut delete_perf_records = Vec::with_capacity(num_batches);
    let start = Instant::now();
    for delete_batch_idx in (0..batch_ranges.len()).rev() {
        let delete_batch_range = &batch_ranges[delete_batch_idx];
        let delete_items = sample[delete_batch_range.clone()].iter().rev();
        let size = map.len().try_into()?;

        let lookup_batch_idx = rng.usize(0..=delete_batch_idx);
        let lookup_batch_range = &batch_ranges[lookup_batch_idx];
        let lookup_items = sample[lookup_batch_range.clone()].iter();

        perf.start()?;
        for key in lookup_items {
            let _ = hint::black_box(map.lookup(*key));
        }
        let record = perf.stop_read_reset()?;
        lookup_perf_records.push((size, record));

        perf.start()?;
        for key in delete_items {
            map.remove(*key);
        }
        let record = perf.stop_read_reset()?;
        delete_perf_records.push((size, record));
    }
    timing.lookup_and_delete = start.elapsed();

    assert!(map.is_empty());

    Ok(BenchmarkRunResult {
        insert_perf_records,
        lookup_perf_records,
        delete_perf_records,
    })
}

pub trait BenchmarkMap<E> {
    fn new() -> Self;
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn insert(&mut self, key: E);
    fn lookup(&self, key: E) -> Option<()>;
    fn remove(&mut self, key: E);
}

impl<E> BenchmarkMap<E> for TreeMap<E, ()>
where
    E: NoPrefixesBytes + Copy,
{
    fn new() -> Self {
        Self::new()
    }

    fn len(&self) -> usize {
        TreeMap::len(self)
    }

    fn insert(&mut self, key: E) {
        self.insert(key, ());
    }

    fn lookup(&self, key: E) -> Option<()> {
        self.get(&key).copied()
    }

    fn remove(&mut self, key: E) {
        self.remove(&key);
    }
}

impl<E> BenchmarkMap<E> for std::collections::BTreeMap<E, ()>
where
    E: Ord + Copy,
{
    fn new() -> Self {
        Self::new()
    }

    fn len(&self) -> usize {
        Self::len(self)
    }

    fn insert(&mut self, key: E) {
        self.insert(key, ());
    }

    fn lookup(&self, key: E) -> Option<()> {
        self.get(&key).copied()
    }

    fn remove(&mut self, key: E) {
        self.remove(&key);
    }
}

impl<E> BenchmarkMap<E> for std::collections::HashMap<E, ()>
where
    E: Hash + Eq,
{
    fn new() -> Self {
        Self::new()
    }

    fn len(&self) -> usize {
        Self::len(self)
    }

    fn insert(&mut self, key: E) {
        Self::insert(self, key, ());
    }

    fn lookup(&self, key: E) -> Option<()> {
        Self::get(self, &key).copied()
    }

    fn remove(&mut self, key: E) {
        Self::remove(self, &key);
    }
}

macro_rules! art_map_bench_impls {
    ($key:ty, $map:ident) => {
        pub struct $map(Art<(), { std::mem::size_of::<$key>() }>);

        impl BenchmarkMap<$key> for $map {
            fn new() -> Self {
                Self(Art::new())
            }

            fn len(&self) -> usize {
                Art::len(&self.0)
            }

            fn insert(&mut self, key: $key) {
                self.0.insert(key.to_le_bytes(), ());
            }

            fn lookup(&self, key: $key) -> Option<()> {
                self.0.get(&key.to_le_bytes()).copied()
            }

            fn remove(&mut self, key: $key) {
                self.0.remove(&key.to_le_bytes());
            }
        }
    };
}

art_map_bench_impls!(u64, ArtU64);

macro_rules! brietree_map_bench_impls {
    ($key:ty, $nonmax_key:ty, $map:ident) => {
        pub struct $map {
            tree: BTree<$nonmax_key, ()>,
            len: usize,
        }

        impl BenchmarkMap<u64> for $map {
            fn new() -> Self {
                Self {
                    tree: BTree::new(),
                    len: 0,
                }
            }

            fn len(&self) -> usize {
                self.len
            }

            fn insert(&mut self, key: $key) {
                if self
                    .tree
                    .insert(<$nonmax_key>::new(key).unwrap_or_default(), ())
                    .is_none()
                {
                    self.len += 1;
                }
            }

            fn lookup(&self, key: $key) -> Option<()> {
                self.tree
                    .get(<$nonmax_key>::new(key).unwrap_or_default())
                    .copied()
            }

            fn remove(&mut self, key: $key) {
                if self
                    .tree
                    .remove(<$nonmax_key>::new(key).unwrap_or_default())
                    .is_some()
                {
                    self.len -= 1;
                }
            }
        }
    };
}

brietree_map_bench_impls!(u64, NonMaxU64, BrieTreeU64);

impl<E> BenchmarkMap<E> for pstd::collections::BTreeMap<E, ()>
where
    E: Ord + Copy,
{
    fn new() -> Self {
        Self::new()
    }

    fn len(&self) -> usize {
        Self::len(self)
    }

    fn insert(&mut self, key: E) {
        self.insert(key, ());
    }

    fn lookup(&self, key: E) -> Option<()> {
        self.get(&key).copied()
    }

    fn remove(&mut self, key: E) {
        self.remove(&key);
    }
}
