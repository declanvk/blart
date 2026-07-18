use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use anyhow::Context;

/// Run the standard benchmark suite: generate, ingest, preprocess, and plot
/// data.
#[derive(Debug, argh::FromArgs)]
struct Args {
    /// root directory for benchmark output; a subdirectory named after the
    /// config file is created inside it
    #[argh(option)]
    data_dir: PathBuf,

    /// path to TOML config file (seed, sample_size, batch_size, repeat)
    #[argh(option)]
    config: PathBuf,
}

#[derive(Debug, serde::Deserialize)]
struct Config {
    seed: Option<u64>,
    sample_size: usize,
    batch_size: usize,
    repeat: usize,
}

fn main() -> anyhow::Result<()> {
    let args: Args = argh::from_env();

    let config_text = fs::read_to_string(&args.config)
        .with_context(|| format!("reading config file {}", args.config.display()))?;
    let config: Config = toml::from_str(&config_text)
        .with_context(|| format!("parsing config file {}", args.config.display()))?;

    let run_dir_name = args
        .config
        .file_stem()
        .context("config path has no file name")?;
    let run_dir = args.data_dir.join(run_dir_name);
    let input_data_dir = run_dir.join("input-data");
    let data_processed_dir = run_dir.join("data-processed");
    let plots_dir = run_dir.join("plots");
    for dir in [&input_data_dir, &data_processed_dir, &plots_dir] {
        fs::create_dir_all(dir)
            .with_context(|| format!("creating output directory {}", dir.display()))?;
    }

    let self_exe = env::current_exe().context("resolving current executable path")?;
    let bin_dir = self_exe
        .parent()
        .context("executable has no parent directory")?;

    let combined = run_dir.join("data-combined.parquet");
    let run_output = input_data_dir.join("run.parquet");

    let mut run_standard_benchmarks = Command::new(sibling_bin(bin_dir, "run_standard_benchmarks"));
    run_standard_benchmarks
        .arg("--output")
        .arg(&run_output)
        .arg("--sample-size")
        .arg(config.sample_size.to_string())
        .arg("--batch-size")
        .arg(config.batch_size.to_string())
        .arg("--repeat")
        .arg(config.repeat.to_string())
        .arg("--verbose");
    if let Some(seed) = config.seed {
        run_standard_benchmarks.arg("--seed").arg(seed.to_string());
    }
    run_step("run_standard_benchmarks", &mut run_standard_benchmarks)?;

    let mut ingest = Command::new(sibling_bin(bin_dir, "ingest"));
    ingest.arg("--output").arg(&combined).arg(&input_data_dir);
    run_step("ingest", &mut ingest)?;

    let mut preprocess = Command::new(sibling_bin(bin_dir, "preprocess"));
    preprocess
        .arg("--input")
        .arg(&combined)
        .arg("--output-dir")
        .arg(&data_processed_dir);
    run_step("preprocess", &mut preprocess)?;

    let plot_script = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/plot.py"));
    let mut plot = Command::new(plot_script);
    plot.arg("--input-dir")
        .arg(&data_processed_dir)
        .arg("--output-dir")
        .arg(&plots_dir);
    run_step("plot.py", &mut plot)?;

    Ok(())
}

fn sibling_bin(bin_dir: &Path, name: &str) -> PathBuf {
    let mut path = bin_dir.join(name);
    if cfg!(windows) {
        path.set_extension("exe");
    }
    path
}

fn run_step(name: &str, cmd: &mut Command) -> anyhow::Result<()> {
    eprintln!("=== Running {name}: {cmd:?} ===");
    let status = cmd.status().with_context(|| format!("spawning {name}"))?;
    anyhow::ensure!(status.success(), "{name} exited with {status}");
    Ok(())
}
