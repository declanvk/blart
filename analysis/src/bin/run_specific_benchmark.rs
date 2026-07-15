use std::{
    cmp,
    fs::{self, OpenOptions},
    hash::{BuildHasher, RandomState},
    path::PathBuf,
};

use anyhow::Context;
use blart_analysis::{
    benchmark::{BenchmarkRun, BenchmarkRunId, EstimateCompletionUniform, MapImpl, Timing},
    datasets::DatasetKind,
    runner::{get_os_random_u64, load_and_run_benchmark, Perf, RunConfig},
};
use data_encoding::HEXLOWER;
use fastrand::Rng;

/// Benchmark the [`blart::TreeMap`] using an SOSD or cstring dataset, then
/// writing the results to parquet files in the given output path.
#[derive(Debug, argh::FromArgs)]
struct Args {
    /// print verbose logging to stderr
    #[argh(switch, short = 'v')]
    verbose: bool,

    /// fix the RNG seed for sampling and shuffling
    #[argh(option)]
    seed: Option<u64>,

    /// the number of times to repeat the benchmark
    #[argh(option, default = "1")]
    repeat: usize,

    /// number of batches to split the insert/lookup/delete operations into
    ///
    /// More batches means that the pool of measurements is smaller for
    /// insert/delete aggregation later, but makes the resulting graph more
    /// fine-grained.
    #[argh(option, default = "100")]
    batches: usize,

    /// the kind of input dataset
    #[argh(positional)]
    input_kind: DatasetKind,

    /// the map implementation to use
    #[argh(positional)]
    map_impl: MapImpl,

    /// number of entries to insert and lookup, maximum is the size of the
    /// dataset
    #[argh(positional)]
    size: usize,

    /// file path location of the dataset
    #[argh(positional)]
    input: PathBuf,

    /// path of output parquet file
    #[argh(positional)]
    output: PathBuf,
}

fn main() -> anyhow::Result<()> {
    let args: Args = argh::from_env();
    let verbose = args.verbose;

    if verbose {
        eprintln!("{args:?}");
    }

    let mut perf = Perf::new().context("setting up perf counters")?;
    let repetitions = cmp::max(args.repeat, 1);
    const SAMPLES: usize = MapImpl::ALL.len() * 2;
    let mut estimate = EstimateCompletionUniform::<SAMPLES>::new(repetitions * MapImpl::ALL.len());

    for rep in 0..repetitions {
        if verbose {
            eprintln!("Running benchmark repetition [{rep}].");
        }

        let rng = if let Some(seed) = args.seed {
            Rng::with_seed(seed)
        } else {
            let seed = get_os_random_u64().context("reading os random u64")?;
            Rng::with_seed(seed)
        };
        let mut timing = Timing::default();

        let config = RunConfig {
            size: args.size,
            batches: args.batches,
            input_kind: args.input_kind,
            map_impl: args.map_impl,
            input: args.input.clone(),
            verbose: args.verbose,
            seed: args.seed,
        };

        let (result, batch_size) = load_and_run_benchmark(&config, rng, &mut perf, &mut timing)?;

        if verbose {
            estimate.record(&timing);
            let Timing {
                load_and_sample,
                insert,
                lookup_and_delete,
            } = timing;
            eprintln!(
                "Load+Sample={load_and_sample:?} Insert={insert:?} \
                 Lookup+Delete={lookup_and_delete:?}"
            );
            eprintln!(
                "Estimated time to completion {:?}",
                estimate.estimate_completion()
            );
        }

        let id = BenchmarkRunId::new(args.size, &args.input, batch_size, args.map_impl)
            .context("creating identifier for benchmark run")?;

        if let Some(parent) = args.output.as_path().parent() {
            fs::create_dir_all(parent).context("creating parent directories if not existing")?;
        }

        let mut output_path = args.output.clone();

        let hash: String = HEXLOWER.encode(&RandomState::new().hash_one(&result).to_le_bytes());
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

        BenchmarkRun { id, result }
            .write_parquet(output_file)
            .context("writing benchmark run to stdout")?;
    }

    Ok(())
}
