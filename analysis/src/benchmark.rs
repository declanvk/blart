use core::fmt;
use std::{
    collections::HashMap,
    fmt::Display,
    fs::File,
    hash::{BuildHasher, Hash, RandomState},
    marker::PhantomData,
    path::{Path, PathBuf},
    str::FromStr,
    sync::Arc,
    time::Duration,
};

use anyhow::Context;
use parquet::{
    file::{properties::WriterProperties, writer::SerializedFileWriter},
    record::RecordWriter,
};
use parquet_derive::ParquetRecordWriter;

/// TODO
#[derive(Debug, Hash)]
pub struct BenchmarkRun {
    /// TODO
    pub id: BenchmarkRunId,
    /// TODO
    pub result: BenchmarkRunResult,
}

impl BenchmarkRun {
    /// Write the result of this benchmark run as a parquet file to the given
    /// [`Write`] destination.
    pub fn write_parquet(self, output: File) -> anyhow::Result<()> {
        let dataset = self.id.dataset.display().to_string();
        let batch_size = self.id.batch_size.0;
        let sample_size = self.id.sample_size.0;
        let map_impl = self.id.map_impl.to_str();
        let map_impl_version = self.id.map_impl.version();

        let mut samples = Vec::with_capacity(
            self.result.insert_perf_records.len()
                + self.result.lookup_perf_records.len()
                + self.result.delete_perf_records.len(),
        );
        for (operation, records) in [
            ("insert", self.result.insert_perf_records),
            ("lookup", self.result.lookup_perf_records),
            ("delete", self.result.delete_perf_records),
        ] {
            samples.extend(records.into_iter().map(|s| BenchmarkParquetRecord {
                dataset: dataset.clone(),
                batch_size,
                sample_size,
                map_impl,
                map_impl_version,
                operation,
                map_size: s.0 .0,
                instruction_count_sum: s.1.inst_count,
                cycle_count_sum: s.1.cycle_count,
            }));
        }

        let schema = samples
            .as_slice()
            .schema()
            .context("reading schema from records")?;
        let props = Arc::new(WriterProperties::builder().build());
        let mut writer =
            SerializedFileWriter::new(output, schema, props).context("constructing file writer")?;

        let mut first_row_group = writer.next_row_group().context("getting first row group")?;
        samples
            .as_slice()
            .write_to_row_group(&mut first_row_group)
            .context("writing samples to row group")?;

        first_row_group.close().context("closing first row group")?;
        writer.close().context("closing file writer")?;

        Ok(())
    }
}

#[derive(Debug, ParquetRecordWriter)]
struct BenchmarkParquetRecord {
    dataset: String,
    batch_size: u64,
    sample_size: u64,
    operation: &'static str,
    map_impl: &'static str,
    map_impl_version: &'static str,
    map_size: u64,
    /// Total instruction count for the whole batch (raw perf reading, not
    /// divided by batch size). Divide by `batch_size` downstream to get a
    /// per-operation average that's comparable across runs with different
    /// batch sizes.
    instruction_count_sum: u64,
    /// Total cycle count for the whole batch, see `instruction_count_sum`.
    cycle_count_sum: u64,
}

/// This enum differentiates benchmark runs that used different map
/// implementations
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MapImpl {
    BlartTreeMap,
    StdBtreeMap,
    StdHashMap,
    ArtArt,
    BrieTreeBTree,
    PstdBTreeMap,
}

impl MapImpl {
    /// A list of all variants of [`MapImpl`].
    pub const ALL: [Self; 6] = [
        Self::BlartTreeMap,
        Self::StdBtreeMap,
        Self::StdHashMap,
        Self::ArtArt,
        Self::BrieTreeBTree,
        Self::PstdBTreeMap,
    ];

    fn to_str(self) -> &'static str {
        match self {
            Self::BlartTreeMap => "blart-treemap",
            Self::StdBtreeMap => "std-btreemap",
            Self::StdHashMap => "std-hashmap",
            Self::ArtArt => "art-art",
            Self::BrieTreeBTree => "brietree-btree",
            Self::PstdBTreeMap => "pstd-btreemap",
        }
    }

    /// Return the version string for this map implementation, as resolved at
    /// build time.
    pub fn version(self) -> &'static str {
        match self {
            Self::BlartTreeMap => crate::versions::BLART_VERSION,
            Self::StdBtreeMap | Self::StdHashMap => crate::versions::RUSTC_VERSION,
            Self::ArtArt => crate::versions::ART_VERSION,
            Self::BrieTreeBTree => crate::versions::BRIE_TREE_VERSION,
            Self::PstdBTreeMap => crate::versions::PSTD_VERSION,
        }
    }
}

impl FromStr for MapImpl {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "blart-treemap" => Self::BlartTreeMap,
            "std-btreemap" => Self::StdBtreeMap,
            "std-hashmap" => Self::StdHashMap,
            "art-art" => Self::ArtArt,
            "brietree-btree" => Self::BrieTreeBTree,
            "pstd-btreemap" => Self::PstdBTreeMap,
            x => anyhow::bail!("Did not recognize [{x}] as MapImpl variant"),
        })
    }
}

impl fmt::Display for MapImpl {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        <str as fmt::Display>::fmt(self.to_str(), f)
    }
}

/// TODO
#[derive(Debug, Hash, PartialEq, Eq, Clone)]
pub struct BenchmarkRunId {
    sample_size: Size,
    dataset: PathBuf,
    batch_size: Size,
    map_impl: MapImpl,
}

impl BenchmarkRunId {
    /// TODO
    pub fn new(
        sample_size: usize,
        dataset: &Path,
        batch_size: usize,
        map_impl: MapImpl,
    ) -> anyhow::Result<Self> {
        Ok(Self {
            sample_size: sample_size.try_into()?,
            dataset: dataset.canonicalize()?,
            batch_size: batch_size.try_into()?,
            map_impl,
        })
    }

    /// TODO
    pub fn sample_size(&self) -> Size {
        self.sample_size
    }

    /// TODO
    pub fn dataset(&self) -> &Path {
        &self.dataset
    }
}

/// TODO
///
/// # Field with `Size`
///
/// The `Size` value in the tuple represents the size of the map when the
/// batch of insert operations started. Since insert operations change the
/// internals of the map, an insert operation when the map is empty versus
/// when the map is full will have different characteristics.
#[derive(Debug, Hash)]
pub struct BenchmarkRunResult {
    /// This vector contains a timeline of insert perf results.
    pub insert_perf_records: Vec<(Size, PerfRecord)>,
    /// This vector contains a set of lookup perf results.
    pub lookup_perf_records: Vec<(Size, PerfRecord)>,
    /// This vector contains a timeline of delete perf results.
    pub delete_perf_records: Vec<(Size, PerfRecord)>,
}

/// This struct records coarse timing measurements for different parts of the
/// benchmark run.
#[derive(Debug, Default, Hash)]
pub struct Timing {
    /// This is the amount of time it took to load the SOSD and randomly sample
    /// it.
    pub load_and_sample: Duration,
    /// This is the amount of time spent on insert operations.
    pub insert: Duration,
    /// This is the amount of time spent on delete operations.
    pub lookup_and_delete: Duration,
}

impl Timing {
    fn total(&self) -> Duration {
        self.load_and_sample + self.insert + self.lookup_and_delete
    }
}

/// This struct is used to estimate the time to completion for units of work
/// that are varied.
#[derive(Debug)]
pub struct EstimateCompletionVaried<K, const S: usize> {
    hash_builder: RandomState,
    estimates: HashMap<u64, Estimate<S>>,
    _marker: PhantomData<HashMap<K, ()>>,
}

#[derive(Debug)]
enum Estimate<const S: usize> {
    Uninit { initial_work: u32 },
    Init(EstimateCompletionUniform<S>),
}

impl<const S: usize> Estimate<S> {
    fn initial_work(&self) -> u32 {
        match self {
            Estimate::Uninit { initial_work } => *initial_work,
            Estimate::Init(uniform) => uniform.initial_work,
        }
    }

    fn remaining_work(&self) -> u32 {
        match self {
            Estimate::Uninit { initial_work } => *initial_work,
            Estimate::Init(uniform) => uniform.remaining_work,
        }
    }
}

impl<K, const S: usize> EstimateCompletionVaried<K, S> {
    pub fn new(it: impl IntoIterator<Item = (K, usize)>) -> Self
    where
        K: Hash,
    {
        let hash_builder = RandomState::new();
        let estimates = it
            .into_iter()
            .map(|(key, initial_work)| {
                let key_hash = hash_builder.hash_one(key);
                let initial_work = u32::try_from(initial_work).unwrap();
                (key_hash, Estimate::Uninit { initial_work })
            })
            .collect();

        Self {
            hash_builder,
            estimates,
            _marker: PhantomData,
        }
    }

    pub fn record(&mut self, key: K, timing: &Timing)
    where
        K: Hash,
    {
        let key_hash = self.hash_builder.hash_one(key);
        let estimate = self.estimates.get_mut(&key_hash).unwrap();
        let uniform_estimate = match estimate {
            Estimate::Uninit { initial_work } => {
                *estimate = Estimate::Init(EstimateCompletionUniform::new(*initial_work));
                // tragic
                match estimate {
                    Estimate::Uninit { .. } => panic!("just initialized"),
                    Estimate::Init(uniform) => uniform,
                }
            },
            Estimate::Init(uniform) => uniform,
        };

        uniform_estimate.record(timing);
    }

    pub fn display_estimate(&self) -> impl fmt::Display {
        struct Output {
            initial: u32,
            remaining: u32,
            total: Duration,
        }

        impl fmt::Display for Output {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let Self {
                    initial,
                    remaining,
                    total,
                } = self;
                write!(f, "{remaining}/{initial} items left, ETA {total:?}")
            }
        }

        Output {
            initial: self.estimates.values().map(Estimate::initial_work).sum(),
            remaining: self.estimates.values().map(Estimate::remaining_work).sum(),
            total: self.estimate_completion(),
        }
    }

    fn estimate_completion(&self) -> Duration {
        let mut average_init_estimate_per_item: Option<(Duration, u32)> = None;

        let mut total_estimate = Duration::ZERO;
        let mut uninit_estimates = vec![];
        for estimate in self.estimates.values() {
            match estimate {
                Estimate::Uninit { initial_work } => {
                    uninit_estimates.push(*initial_work);
                },
                Estimate::Init(estimate) => {
                    total_estimate += estimate.estimate_completion();

                    match average_init_estimate_per_item.as_mut() {
                        Some(sum_count) => {
                            sum_count.0 += estimate.estimate_per_work_item();
                            sum_count.1 += 1;
                        },
                        None => {
                            average_init_estimate_per_item =
                                Some((estimate.estimate_per_work_item(), 1));
                        },
                    }
                },
            }
        }

        // This adjusts the uninit estimates so they reflect an average value, until the
        // point at which we have more information about them.
        let average_init_estimate_per_item = average_init_estimate_per_item
            .map(|(sum, count)| sum / count)
            .unwrap_or_default();
        for initial_work in uninit_estimates {
            total_estimate += average_init_estimate_per_item * initial_work;
        }

        total_estimate
    }
}

/// This struct is used to estimate the time to completion for units of work
/// that are all roughly the same size.
#[derive(Debug)]
pub struct EstimateCompletionUniform<const S: usize> {
    initial_work: u32,
    remaining_work: u32,
    work_duration_estimate: [Option<Duration>; S],
    next_estimate_idx: usize,
}

impl<const S: usize> EstimateCompletionUniform<S> {
    /// TODO
    pub fn new(initial_work: u32) -> Self {
        assert_ne!(initial_work, 0);

        Self {
            initial_work,
            remaining_work: initial_work,
            work_duration_estimate: [None; _],
            next_estimate_idx: 0,
        }
    }

    /// TODO
    pub fn record(&mut self, timing: &Timing) {
        self.remaining_work = self.remaining_work.saturating_sub(1);
        self.work_duration_estimate[self.next_estimate_idx] = Some(timing.total());
        self.next_estimate_idx = (self.next_estimate_idx + 1) % self.work_duration_estimate.len();
    }

    /// TODO
    pub fn display_estimate(&self) -> impl fmt::Display {
        struct Output {
            initial: u32,
            remaining: u32,
            average_per_item: Duration,
            total: Duration,
        }

        impl fmt::Display for Output {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let Self {
                    initial,
                    remaining,
                    average_per_item,
                    total,
                } = self;
                write!(
                    f,
                    "{remaining}/{initial} items left, {average_per_item:?} per item, {total:?} \
                     ETA"
                )
            }
        }

        Output {
            initial: self.initial_work,
            remaining: self.remaining_work,
            average_per_item: self.estimate_per_work_item(),
            total: self.estimate_completion(),
        }
    }

    fn estimate_completion(&self) -> Duration {
        self.estimate_per_work_item() * self.remaining_work
    }

    fn estimate_per_work_item(&self) -> Duration {
        let num_estimates: u32 = self
            .work_duration_estimate
            .iter()
            .filter(|e| e.is_some())
            .count()
            .try_into()
            .unwrap();

        self.work_duration_estimate
            .iter()
            .copied()
            .flatten()
            .sum::<Duration>()
            / num_estimates
    }
}

/// TODO
#[derive(Debug, Hash)]
pub struct PerfRecord {
    /// TODO
    pub inst_count: u64,
    /// TODO
    pub cycle_count: u64,
}

/// TODO
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Size(u64);

impl Display for Size {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        <u64 as Display>::fmt(&self.0, f)
    }
}

impl FromStr for Size {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(Self(<u64 as FromStr>::from_str(s)?))
    }
}

impl TryFrom<usize> for Size {
    type Error = anyhow::Error;

    fn try_from(value: usize) -> Result<Self, Self::Error> {
        Ok(Self(value.try_into()?))
    }
}

impl From<Size> for usize {
    fn from(value: Size) -> Self {
        value.0.try_into().expect("should fit u64 into usize")
    }
}
