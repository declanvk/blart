use std::path::PathBuf;

use anyhow::{Context, Result};
use argh::FromArgs;
use polars::prelude::*;

fn to_pl_path(p: &std::path::Path) -> anyhow::Result<PlRefPath> {
    PlRefPath::try_from_path(p).map_err(|e| anyhow::anyhow!("{e}"))
}

/// Combine raw benchmark parquet files into a single parquet file.
#[derive(FromArgs)]
struct Args {
    /// path for the combined output parquet file
    #[argh(option, short = 'o')]
    output: PathBuf,

    /// input parquet files, or a single directory whose *.parquet files are
    /// scanned
    #[argh(positional)]
    inputs: Vec<PathBuf>,
}

fn main() -> Result<()> {
    let args: Args = argh::from_env();
    anyhow::ensure!(
        !args.inputs.is_empty(),
        "at least one input path is required"
    );

    let paths: Vec<PathBuf> = if args.inputs.len() == 1 && args.inputs[0].is_dir() {
        let dir = &args.inputs[0];
        let mut files: Vec<PathBuf> = std::fs::read_dir(dir)
            .with_context(|| format!("failed to read directory {}", dir.display()))?
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|ext| ext == "parquet"))
            .collect();
        files.sort();
        eprintln!("Found {} parquet files in {}", files.len(), dir.display());
        files
    } else {
        args.inputs
    };

    eprintln!("Scanning {} parquet files...", paths.len());

    let frames: Vec<LazyFrame> = paths
        .iter()
        .map(|p| -> anyhow::Result<LazyFrame> {
            LazyFrame::scan_parquet(to_pl_path(p)?, ScanArgsParquet::default())
                .map_err(|e| anyhow::anyhow!("{e}"))
        })
        .collect::<anyhow::Result<_>>()
        .context("failed to open input parquet files")?;

    let ldf = concat(frames, UnionArgs::default()).context("failed to union frames")?;

    let mut df = ldf.collect().context("failed to collect combined data")?;
    eprintln!("Combined {} rows total", df.height());

    let mut file = std::fs::File::create(&args.output)
        .with_context(|| format!("failed to create output file {}", args.output.display()))?;
    ParquetWriter::new(&mut file)
        .finish(&mut df)
        .context("failed to write combined parquet")?;

    eprintln!("Wrote combined parquet to {}", args.output.display());
    Ok(())
}
