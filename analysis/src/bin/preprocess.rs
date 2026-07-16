use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use argh::FromArgs;
use polars::prelude::*;
use sha2::{Digest, Sha256};

fn to_pl_path(p: &Path) -> anyhow::Result<PlRefPath> {
    PlRefPath::try_from_path(p).map_err(|e| anyhow::anyhow!("{e}"))
}

/// Aggregate combined benchmark parquet into per-plot-type parquet files.
///
/// Reads the combined parquet produced by `ingest` and writes one pair of files
/// per unique (dataset, batch_size, sample_size, map_impl, map_impl_version)
/// combination:
///
///   line-iqr-<hash>.parquet  — median/q25/q75 of instruction_count_avg grouped
///                              by (operation, map_size)
///   heatmap-<hash>.parquet   — raw (operation, map_size, instruction_count_avg)
///
/// `instruction_count_avg` is computed here from the combined parquet's raw
/// `instruction_count_sum` (total for the whole batch) divided by
/// `batch_size`, giving a per-operation average that's comparable across runs
/// with different batch sizes.
///
/// Both file types include the metadata columns (dataset, batch_size,
/// sample_size, map_impl, map_impl_version) so the `plot` binary can
/// reconstruct titles and group files.
#[derive(FromArgs)]
struct Args {
    /// combined parquet file produced by `ingest`
    #[argh(option, short = 'i')]
    input: PathBuf,

    /// directory to write preprocessed parquet files into
    #[argh(option, short = 'o')]
    output_dir: PathBuf,
}

fn main() -> Result<()> {
    let args: Args = argh::from_env();

    std::fs::create_dir_all(&args.output_dir)
        .with_context(|| format!("failed to create output dir {}", args.output_dir.display()))?;

    let ldf = LazyFrame::scan_parquet(to_pl_path(&args.input)?, ScanArgsParquet::default())
        .with_context(|| format!("failed to open {}", args.input.display()))?;

    // Collect unique metadata combinations.
    let metadata_df = ldf
        .clone()
        .select([
            col("dataset"),
            col("batch_size"),
            col("sample_size"),
            col("map_impl"),
            col("map_impl_version"),
        ])
        .unique(None, UniqueKeepStrategy::First)
        .collect()
        .context("failed to collect metadata combinations")?;

    let datasets = metadata_df.column("dataset")?.str()?;
    let batch_sizes = metadata_df.column("batch_size")?.u64()?;
    let sample_sizes = metadata_df.column("sample_size")?.u64()?;
    let map_impls = metadata_df.column("map_impl")?.str()?;
    let map_impl_versions = metadata_df.column("map_impl_version")?.str()?;

    let combinations: Vec<(String, u64, u64, String, String)> = datasets
        .into_iter()
        .zip(batch_sizes)
        .zip(sample_sizes)
        .zip(map_impls)
        .zip(map_impl_versions)
        .filter_map(|((((d, b), s), m), v)| {
            Some((d?.to_string(), b?, s?, m?.to_string(), v?.to_string()))
        })
        .collect();

    eprintln!("Found {} metadata combinations", combinations.len());

    for (dataset, batch_size, sample_size, map_impl, map_impl_version) in &combinations {
        let hash = metadata_hash(
            map_impl,
            map_impl_version,
            dataset,
            *batch_size,
            *sample_size,
        );
        eprintln!(
            "Processing {map_impl} {map_impl_version} / {} / batch={batch_size} / \
             sample={sample_size}",
            Path::new(dataset)
                .file_name()
                .unwrap_or_default()
                .to_string_lossy(),
        );

        let filtered = ldf.clone().filter(
            col("dataset")
                .eq(lit(dataset.clone()))
                .and(col("batch_size").eq(lit(*batch_size)))
                .and(col("sample_size").eq(lit(*sample_size)))
                .and(col("map_impl").eq(lit(map_impl.clone())))
                .and(col("map_impl_version").eq(lit(map_impl_version.clone()))),
        );

        write_line_iqr(
            &args.output_dir,
            &hash,
            filtered.clone(),
            dataset,
            *batch_size,
            *sample_size,
            map_impl,
            map_impl_version,
        )?;

        write_heatmap(
            &args.output_dir,
            &hash,
            filtered,
            dataset,
            *batch_size,
            *sample_size,
            map_impl,
            map_impl_version,
        )?;
    }

    eprintln!("Done. Wrote {} × 2 files.", combinations.len());
    Ok(())
}

fn write_line_iqr(
    output_dir: &Path,
    hash: &str,
    filtered: LazyFrame,
    dataset: &str,
    batch_size: u64,
    sample_size: u64,
    map_impl: &str,
    map_impl_version: &str,
) -> Result<()> {
    let mut df = filtered
        .with_column(
            (col("instruction_count_sum").cast(DataType::Float64) / lit(batch_size as f64))
                .alias("instruction_count_avg"),
        )
        .group_by([col("operation"), col("map_size")])
        .agg([
            col("instruction_count_avg")
                .median()
                .alias("instruction_count_avg_median"),
            col("instruction_count_avg")
                .quantile(lit(0.25), QuantileMethod::Linear)
                .alias("instruction_count_avg_q25"),
            col("instruction_count_avg")
                .quantile(lit(0.75), QuantileMethod::Linear)
                .alias("instruction_count_avg_q75"),
        ])
        .with_column(lit(dataset).alias("dataset"))
        .with_column(lit(batch_size).cast(DataType::UInt64).alias("batch_size"))
        .with_column(lit(sample_size).cast(DataType::UInt64).alias("sample_size"))
        .with_column(lit(map_impl).alias("map_impl"))
        .with_column(lit(map_impl_version).alias("map_impl_version"))
        .collect()
        .context("failed to compute line-iqr aggregation")?;

    let path = output_dir.join(format!("line-iqr-{hash}.parquet"));
    let mut file = std::fs::File::create(&path)
        .with_context(|| format!("failed to create {}", path.display()))?;
    ParquetWriter::new(&mut file)
        .finish(&mut df)
        .with_context(|| format!("failed to write {}", path.display()))?;
    Ok(())
}

fn write_heatmap(
    output_dir: &Path,
    hash: &str,
    filtered: LazyFrame,
    dataset: &str,
    batch_size: u64,
    sample_size: u64,
    map_impl: &str,
    map_impl_version: &str,
) -> Result<()> {
    let mut df = filtered
        .select([
            col("operation"),
            col("map_size"),
            (col("instruction_count_sum").cast(DataType::Float64) / lit(batch_size as f64))
                .alias("instruction_count_avg"),
            lit(dataset).alias("dataset"),
            lit(batch_size).cast(DataType::UInt64).alias("batch_size"),
            lit(sample_size).cast(DataType::UInt64).alias("sample_size"),
            lit(map_impl).alias("map_impl"),
            lit(map_impl_version).alias("map_impl_version"),
        ])
        .collect()
        .context("failed to collect heatmap data")?;

    let path = output_dir.join(format!("heatmap-{hash}.parquet"));
    let mut file = std::fs::File::create(&path)
        .with_context(|| format!("failed to create {}", path.display()))?;
    ParquetWriter::new(&mut file)
        .finish(&mut df)
        .with_context(|| format!("failed to write {}", path.display()))?;
    Ok(())
}

fn metadata_hash(
    map_impl: &str,
    map_impl_version: &str,
    dataset: &str,
    batch_size: u64,
    sample_size: u64,
) -> String {
    let mut hasher = Sha256::new();
    hasher.update(map_impl.as_bytes());
    hasher.update(map_impl_version.as_bytes());
    hasher.update(dataset.as_bytes());
    hasher.update(batch_size.to_be_bytes());
    hasher.update(sample_size.to_be_bytes());
    let result = hasher.finalize();
    result
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>()[..16]
        .to_string()
}
