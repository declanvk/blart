use std::{
    collections::{hash_map::Entry, HashMap},
    fs::{self, OpenOptions},
    hash::{BuildHasher, RandomState},
    path::{Path, PathBuf},
};

use anyhow::Context;
use blart_analysis::{
    benchmark::{BenchmarkRun, BenchmarkRunId, EstimateCompletionVaried, MapImpl, Timing},
    datasets::{cstring_dataset_count, sosd_u64_dataset_size, DatasetKind},
    runner::{get_os_random_u64, load_and_run_benchmark, Perf, RunConfig},
};
use data_encoding::HEXLOWER;
use fastrand::Rng;

const SOSD_DATASETS: &[&str] = &[
    "/home/declan/repos/github/learnedsystems/SOSD/data/books_200M_uint64",
    "/home/declan/repos/github/learnedsystems/SOSD/data/wiki_ts_200M_uint64",
    "/home/declan/repos/github/learnedsystems/SOSD/data/fb_200M_uint64",
    "/home/declan/repos/github/learnedsystems/SOSD/data/osm_cellids_200M_uint64",
];

const CSTRING_DATASETS: &[&str] = &["/home/declan/data/urls-cstring.bin"];

const SOSD_MAP_IMPLS: &[MapImpl] = &[
    MapImpl::BlartTreeMap,
    MapImpl::StdBtreeMap,
    MapImpl::StdHashMap,
    MapImpl::ArtArt,
    MapImpl::BrieTreeBTree,
    MapImpl::PstdBTreeMap,
];

const CSTRING_MAP_IMPLS: &[MapImpl] = &[
    MapImpl::BlartTreeMap,
    MapImpl::StdBtreeMap,
    MapImpl::StdHashMap,
    MapImpl::PstdBTreeMap,
];

/// Run benchmarks for all standard datasets and map implementations.
#[derive(Debug, argh::FromArgs)]
struct Args {
    /// percentage of each dataset to sample (0 < pct <= 100)
    #[argh(option)]
    pct: f64,

    /// number of batches to split operations into
    #[argh(option, default = "400")]
    batches: usize,

    /// number of times to repeat each benchmark
    #[argh(option, default = "100")]
    repeat: usize,

    /// output parquet path (hash suffix is appended per run to avoid
    /// collisions)
    #[argh(option, default = "PathBuf::from(\"bench-data/run.parquet\")")]
    output: PathBuf,

    /// fix the RNG seed for sampling and shuffling
    #[argh(option)]
    seed: Option<u64>,

    /// print verbose progress to stderr
    #[argh(switch, short = 'v')]
    verbose: bool,
}

fn main() -> anyhow::Result<()> {
    let args: Args = argh::from_env();

    anyhow::ensure!(
        args.pct > 0.0 && args.pct <= 100.0,
        "--pct must be in the range (0, 100], got {}",
        args.pct
    );

    // Build the list of valid (kind, path, map_impl) triples, skipping missing
    // files.
    let mut pairs: Vec<(DatasetKind, PathBuf, MapImpl)> = Vec::new();

    for &path_str in SOSD_DATASETS {
        let path = Path::new(path_str);
        if !path.exists() {
            eprintln!("Skipping missing SOSD dataset: {path_str}");
            continue;
        }
        for &map_impl in SOSD_MAP_IMPLS {
            pairs.push((DatasetKind::SosdU64, path.to_path_buf(), map_impl));
        }
    }

    for &path_str in CSTRING_DATASETS {
        let path = Path::new(path_str);
        if !path.exists() {
            eprintln!("Skipping missing CString dataset: {path_str}");
            continue;
        }
        for &map_impl in CSTRING_MAP_IMPLS {
            pairs.push((DatasetKind::CString, path.to_path_buf(), map_impl));
        }
    }

    if pairs.is_empty() {
        anyhow::bail!("No dataset files found — nothing to run");
    }

    let mut perf = Perf::new().context("setting up perf counters")?;
    let mut estimate =
        EstimateCompletionVaried::<_, 10>::new(pairs.iter().map(|k| (k.clone(), args.repeat)));

    if args.verbose {
        eprintln!(
            "Running {} repeat(s) × {} pair(s)",
            args.repeat,
            pairs.len(),
        );
    }

    let mut cached_dataset_size = HashMap::new();

    for rep in 0..args.repeat {
        if args.verbose {
            eprintln!("Repetition [{rep}]");
        }

        for (kind, path, map_impl) in &pairs {
            let (total_size, sample_size) = match cached_dataset_size.entry((kind, path)) {
                Entry::Occupied(occupied) => *occupied.get(),
                Entry::Vacant(vacant) => {
                    let total_size = dataset_size(kind, path)?;
                    let sample_size = ((total_size as f64 * args.pct / 100.0).round() as usize)
                        .clamp(1, total_size);
                    *vacant.insert((total_size, sample_size))
                },
            };

            if args.verbose {
                eprintln!(
                    "  Dataset: {} ({} entries) | map: {} | sample: {} ({:.4}%)",
                    path.display(),
                    total_size,
                    map_impl,
                    sample_size,
                    args.pct,
                );
            }

            let rng = if let Some(seed) = args.seed {
                Rng::with_seed(seed)
            } else {
                let seed = get_os_random_u64().context("reading os random u64")?;
                Rng::with_seed(seed)
            };

            let config = RunConfig {
                size: sample_size,
                batches: args.batches,
                input_kind: *kind,
                map_impl: *map_impl,
                input: path.clone(),
                verbose: args.verbose,
                seed: args.seed,
            };

            let mut timing = Timing::default();
            let (result, batch_size) = load_and_run_benchmark(&config, rng, &mut perf, &mut timing)
                .with_context(|| {
                    format!("running benchmark for {} with {}", path.display(), map_impl)
                })?;

            if args.verbose {
                estimate.record((*kind, path.clone(), *map_impl), &timing);
                let Timing {
                    load_and_sample,
                    insert,
                    lookup_and_delete,
                } = timing;
                eprintln!(
                    "    Load+Sample={load_and_sample:?} Insert={insert:?} \
                     Lookup+Delete={lookup_and_delete:?}"
                );
                eprintln!("    {}", estimate.display_estimate());
            }

            let id = BenchmarkRunId::new(sample_size, path, batch_size, *map_impl)
                .context("creating benchmark run id")?;

            write_result(BenchmarkRun { id, result }, &args.output)?;
        }
    }

    Ok(())
}

fn dataset_size(kind: &DatasetKind, path: &Path) -> anyhow::Result<usize> {
    match kind {
        DatasetKind::SosdU64 => sosd_u64_dataset_size(path)
            .with_context(|| format!("reading SOSD dataset size from {}", path.display())),
        DatasetKind::CString => cstring_dataset_count(path)
            .with_context(|| format!("counting CString dataset entries in {}", path.display())),
    }
}

fn write_result(run: BenchmarkRun, base_output: &Path) -> anyhow::Result<()> {
    if let Some(parent) = base_output.parent() {
        fs::create_dir_all(parent).context("creating output directory")?;
    }

    let hash: String = HEXLOWER.encode(&RandomState::new().hash_one(&run.result).to_le_bytes());
    let mut output_path = base_output.to_path_buf();
    let new_file_stem = if let Some(stem) = output_path.file_stem() {
        let mut stem = stem.to_owned();
        stem.push("-");
        stem.push(hash);
        stem
    } else {
        hash.into()
    };
    let extension = output_path.extension().unwrap_or_default().to_owned();
    output_path.set_file_name(new_file_stem);
    output_path.set_extension(extension);

    let output_file = OpenOptions::new()
        .create_new(true)
        .truncate(true)
        .write(true)
        .open(&output_path)
        .context("creating output file")?;

    run.write_parquet(output_file)
        .context("writing benchmark run to parquet")
}
