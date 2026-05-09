use std::{
    collections::HashMap,
    path::{Path, PathBuf},
};

use anyhow::{Context, Result};
use argh::FromArgs;
use plotters::{element::Polygon, prelude::*};
use polars::prelude::*;

fn to_pl_path(p: &Path) -> anyhow::Result<PlRefPath> {
    PlRefPath::try_from_path(p).map_err(|e| anyhow::anyhow!("{e}"))
}

const WIDTH: u32 = 2560;
const HEIGHT: u32 = 1440;
const TITLE_STYLE: (&str, f64) = ("sans-serif", 20.0);
const SUBTITLE_STYLE: (&str, f64) = ("sans-serif", 15.0);
const LEGEND_STYLE: (&str, f64) = ("sans-serif", 14.0);

/// Render benchmark plots from preprocessed parquet files.
///
/// Reads `line-iqr-*.parquet` and `heatmap-*.parquet` files produced by
/// `preprocess` and writes:
///   - one line+IQR PNG per (map_impl, dataset, operation)
///   - one comparison PNG per (dataset, operation) with all map_impls overlaid
///   - one heatmap PNG per (map_impl, dataset, operation)
#[derive(FromArgs)]
struct Args {
    /// directory containing preprocessed parquet files from `preprocess`
    #[argh(option, short = 'i')]
    input_dir: PathBuf,

    /// directory to write PNG plots into
    #[argh(option, short = 'o')]
    output_dir: PathBuf,
}

fn main() -> Result<()> {
    let args: Args = argh::from_env();

    std::fs::create_dir_all(&args.output_dir)
        .with_context(|| format!("failed to create output dir {}", args.output_dir.display()))?;

    let entries: Vec<PathBuf> = std::fs::read_dir(&args.input_dir)
        .with_context(|| format!("failed to read input dir {}", args.input_dir.display()))?
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map_or(false, |ext| ext == "parquet"))
        .collect();

    let line_iqr_paths: Vec<&PathBuf> = entries
        .iter()
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .map_or(false, |n| n.starts_with("line-iqr-"))
        })
        .collect();

    let heatmap_paths: Vec<&PathBuf> = entries
        .iter()
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .map_or(false, |n| n.starts_with("heatmap-"))
        })
        .collect();

    eprintln!(
        "Found {} line-iqr and {} heatmap files",
        line_iqr_paths.len(),
        heatmap_paths.len()
    );

    // --- Line-IQR individual and comparison plots ---

    // Load all line-iqr data into one DataFrame for grouping.
    let line_frames: Vec<LazyFrame> = line_iqr_paths
        .iter()
        .map(|p| -> anyhow::Result<LazyFrame> {
            Ok(
                LazyFrame::scan_parquet(to_pl_path(p)?, ScanArgsParquet::default())
                    .map_err(|e| anyhow::anyhow!("{e}"))?,
            )
        })
        .collect::<anyhow::Result<_>>()
        .context("failed to scan line-iqr files")?;

    if !line_frames.is_empty() {
        let all_line_df = concat(line_frames, UnionArgs::default())
            .context("failed to union line-iqr frames")?
            .collect()
            .context("failed to collect line-iqr data")?;

        render_line_iqr_plots(&all_line_df, &args.output_dir)?;
    }

    // --- Heatmap individual plots ---
    for path in &heatmap_paths {
        let df = LazyFrame::scan_parquet(to_pl_path(path)?, ScanArgsParquet::default())
            .map_err(|e| anyhow::anyhow!("{e}"))
            .context("failed to scan heatmap file")?
            .collect()
            .context("failed to collect heatmap data")?;

        render_heatmap_plots(&df, &args.output_dir)?;
    }

    eprintln!("Done.");
    Ok(())
}

// --- Line-IQR rendering ---

fn render_line_iqr_plots(df: &DataFrame, output_dir: &Path) -> Result<()> {
    // Group by (dataset, batch_size, sample_size, map_impl, operation).
    // For individual plots we want one file per that full key.
    // For comparison plots we group by everything except map_impl.

    // Collect unique grouping keys.
    let datasets = string_col(df, "dataset")?;
    let batch_sizes = u64_col(df, "batch_size")?;
    let sample_sizes = u64_col(df, "sample_size")?;
    let map_impls = string_col(df, "map_impl")?;
    let operations = string_col(df, "operation")?;
    let map_sizes = u64_col(df, "map_size")?;
    let medians = f64_col(df, "instruction_count_median")?;
    let q25s = f64_col(df, "instruction_count_q25")?;
    let q75s = f64_col(df, "instruction_count_q75")?;

    // Build a map: (dataset, batch_size, sample_size, map_impl, operation)
    //   → Vec<(map_size, median, q25, q75)>
    type IndividualKey = (String, u64, u64, String, String);
    let mut individual: HashMap<IndividualKey, Vec<(u64, f64, f64, f64)>> = HashMap::new();

    for i in 0..df.height() {
        let key = (
            datasets[i].clone(),
            batch_sizes[i],
            sample_sizes[i],
            map_impls[i].clone(),
            operations[i].clone(),
        );
        individual
            .entry(key)
            .or_default()
            .push((map_sizes[i], medians[i], q25s[i], q75s[i]));
    }

    // Sort each series by map_size.
    for series in individual.values_mut() {
        series.sort_by_key(|&(x, ..)| x);
    }

    // Individual plots.
    for (key, series) in &individual {
        let (dataset, batch_size, sample_size, map_impl, operation) = key;
        let dataset_name = Path::new(dataset)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let title = format!(
            "'{map_impl}' {op} Instruction Count vs Map Size",
            op = capitalize(operation)
        );
        let subtitle =
            format!("Dataset: {dataset_name} | batch={batch_size} | sample={sample_size}");
        let dir = op_dir(output_dir, dataset, *batch_size, *sample_size, operation)?;
        let path = dir.join(format!("{map_impl}-line-iqr.png"));

        draw_line_iqr_chart(
            &path,
            &title,
            &subtitle,
            &[(
                &**map_impl,
                color_colorous_to_plotters(colorous::CATEGORY10[0]),
                series,
            )],
        )?;
    }

    // Comparison plots: group by (dataset, batch_size, sample_size, operation).
    type ComparisonKey = (String, u64, u64, String);
    let mut comparison: HashMap<ComparisonKey, HashMap<String, Vec<(u64, f64, f64, f64)>>> =
        HashMap::new();

    for (key, series) in &individual {
        let (dataset, batch_size, sample_size, map_impl, operation) = key;
        comparison
            .entry((
                dataset.clone(),
                *batch_size,
                *sample_size,
                operation.clone(),
            ))
            .or_default()
            .insert(map_impl.clone(), series.clone());
    }

    for ((dataset, batch_size, sample_size, operation), by_impl) in &comparison {
        if by_impl.len() < 2 {
            continue; // skip if only one impl — already covered by individual
                      // plot
        }
        let dataset_name = Path::new(dataset)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let title = format!(
            "{op} Instruction Count vs Map Size (comparison)",
            op = capitalize(operation)
        );
        let subtitle =
            format!("Dataset: {dataset_name} | batch={batch_size} | sample={sample_size}");
        let dir = op_dir(output_dir, dataset, *batch_size, *sample_size, operation)?;
        let path = dir.join("comparison-line-iqr.png");

        let mut impls: Vec<(&str, RGBColor, &Vec<(u64, f64, f64, f64)>)> = by_impl
            .iter()
            .enumerate()
            .map(|(i, (name, series))| {
                let color = colorous::CATEGORY10[i % colorous::CATEGORY10.len()];
                (name.as_str(), color_colorous_to_plotters(color), series)
            })
            .collect();
        // Stable ordering for reproducibility.
        impls.sort_by_key(|(name, ..)| *name);

        draw_line_iqr_chart(&path, &title, &subtitle, &impls)?;
    }

    Ok(())
}

fn draw_line_iqr_chart(
    path: &Path,
    title: &str,
    subtitle: &str,
    series: &[(&str, RGBColor, &Vec<(u64, f64, f64, f64)>)],
) -> Result<()> {
    if series.iter().all(|(_, _, s)| s.is_empty()) {
        return Ok(());
    }

    let x_min_raw = series
        .iter()
        .flat_map(|(_, _, s)| s.iter().map(|(x, ..)| *x))
        .min()
        .unwrap_or(0);
    let x_max_raw = series
        .iter()
        .flat_map(|(_, _, s)| s.iter().map(|(x, ..)| *x))
        .max()
        .unwrap_or(1);
    let y_min_raw = series
        .iter()
        .flat_map(|(_, _, s)| s.iter().map(|(_, _, q25, _)| *q25))
        .fold(f64::INFINITY, f64::min);
    let y_max_raw = series
        .iter()
        .flat_map(|(_, _, s)| s.iter().map(|(_, _, _, q75)| *q75))
        .fold(f64::NEG_INFINITY, f64::max);

    let use_log_x = x_min_raw > 0 && x_max_raw > 10 * x_min_raw;
    let use_log_y = y_min_raw > 0.0 && y_max_raw > 10.0 * y_min_raw;
    let tx = |v: u64| -> f64 {
        if use_log_x { (v as f64).log10() } else { v as f64 }
    };
    let ty = |v: f64| -> f64 {
        if use_log_y { v.log10() } else { v }
    };

    let x_min = tx(x_min_raw);
    let x_max = tx(x_max_raw);
    let y_min = ty(y_min_raw);
    let y_max = ty(y_max_raw);
    let y_pad = (y_max - y_min) * 0.05;

    let root = BitMapBackend::new(path, (WIDTH, HEIGHT)).into_drawing_area();
    root.fill(&WHITE).context("fill background")?;
    root.titled(title, TITLE_STYLE).context("render title")?;

    let mut chart = ChartBuilder::on(&root)
        .caption(&subtitle, SUBTITLE_STYLE)
        .x_label_area_size(50)
        .y_label_area_size(90)
        .margin(30)
        .build_cartesian_2d(x_min..x_max, (y_min - y_pad)..(y_max + y_pad))
        .context("build chart")?;

    chart
        .configure_mesh()
        .x_desc("Map Size")
        .y_desc("Instruction Count (median)")
        .x_label_formatter(&|v: &f64| {
            if use_log_x { si_format(10f64.powf(*v)) } else { si_format(*v) }
        })
        .y_label_formatter(&|v: &f64| {
            if use_log_y { si_format(10f64.powf(*v)) } else { si_format(*v) }
        })
        .draw()
        .context("draw mesh")?;

    let mut has_labels = false;
    for (name, color, pts) in series {
        if pts.is_empty() {
            continue;
        }

        // Filled IQR band as a closed polygon.
        let top: Vec<(f64, f64)> = pts.iter().map(|(x, _, _, q75)| (tx(*x), ty(*q75))).collect();
        let bot: Vec<(f64, f64)> = pts.iter().map(|(x, _, q25, _)| (tx(*x), ty(*q25))).collect();
        let polygon: Vec<(f64, f64)> = top.iter().chain(bot.iter().rev()).copied().collect();
        chart
            .draw_series(std::iter::once(Polygon::new(
                polygon,
                color.mix(0.25).filled(),
            )))
            .context("draw IQR band")?;

        // Median line.
        let line_series = chart
            .draw_series(LineSeries::new(
                pts.iter().map(|(x, med, ..)| (tx(*x), ty(*med))),
                color.stroke_width(2),
            ))
            .context("draw median line")?;

        if series.len() > 1 {
            line_series.label(*name).legend({
                let color = (*color).clone();
                move |(x, y)| PathElement::new(vec![(x, y), (x + 20, y)], color.stroke_width(2))
            });
            has_labels = true;
        }
    }

    if has_labels {
        chart
            .configure_series_labels()
            .position(SeriesLabelPosition::UpperRight)
            .background_style(WHITE.mix(0.8))
            .border_style(BLACK)
            .draw()
            .context("draw legend")?;
    }

    root.present().context("save PNG")?;
    Ok(())
}

// --- Heatmap rendering ---

fn render_heatmap_plots(df: &DataFrame, output_dir: &Path) -> Result<()> {
    let datasets = string_col(df, "dataset")?;
    let batch_sizes = u64_col(df, "batch_size")?;
    let sample_sizes = u64_col(df, "sample_size")?;
    let map_impls = string_col(df, "map_impl")?;
    let operations = string_col(df, "operation")?;
    let map_sizes = u64_col(df, "map_size")?;
    let inst_counts = u64_col_raw(df, "instruction_count")?;

    type HeatmapKey = (String, u64, u64, String, String);
    let mut groups: HashMap<HeatmapKey, Vec<(u64, u64)>> = HashMap::new();

    for i in 0..df.height() {
        let key = (
            datasets[i].clone(),
            batch_sizes[i],
            sample_sizes[i],
            map_impls[i].clone(),
            operations[i].clone(),
        );
        groups
            .entry(key)
            .or_default()
            .push((map_sizes[i], inst_counts[i]));
    }

    for ((dataset, batch_size, sample_size, map_impl, operation), points) in &groups {
        let dataset_name = Path::new(dataset)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        let title = format!(
            "'{map_impl}' {op} Instruction Count vs Map Size (heatmap)",
            op = capitalize(operation),
        );
        let subtitle =
            format!("Dataset: {dataset_name} | batch={batch_size} | sample={sample_size}");
        let dir = op_dir(output_dir, dataset, *batch_size, *sample_size, operation)?;
        let path = dir.join(format!("{map_impl}-heatmap.png"));

        // n_x_bins = sample_size / batch_size (matches Python logic).
        let n_x_bins = (*sample_size / *batch_size) as usize;
        let n_y_bins = n_x_bins / 2;

        draw_heatmap_chart(&path, &title, &subtitle, points, n_x_bins, n_y_bins)?;
    }

    Ok(())
}

fn draw_heatmap_chart(
    path: &Path,
    title: &str,
    subtitle: &str,
    points: &[(u64, u64)],
    n_x_bins: usize,
    n_y_bins: usize,
) -> Result<()> {
    if points.is_empty() || n_x_bins == 0 || n_y_bins == 0 {
        return Ok(());
    }

    let x_min_raw = points.iter().map(|(x, _)| *x).min().unwrap();
    let x_max_raw = points.iter().map(|(x, _)| *x).max().unwrap();
    let y_min_raw = points.iter().map(|(_, y)| *y).min().unwrap();
    let y_max_raw = points.iter().map(|(_, y)| *y).max().unwrap();

    if x_min_raw == x_max_raw || y_min_raw == y_max_raw {
        return Ok(());
    }

    let use_log_x = x_min_raw > 0 && x_max_raw > 10 * x_min_raw;
    let use_log_y = y_min_raw > 0 && y_max_raw > 10 * y_min_raw;
    let tx = |v: u64| -> f64 {
        if use_log_x { (v as f64).log10() } else { v as f64 }
    };
    let ty = |v: u64| -> f64 {
        if use_log_y { (v as f64).log10() } else { v as f64 }
    };

    let x_min_t = tx(x_min_raw);
    let x_max_t = tx(x_max_raw);
    let y_min_t = ty(y_min_raw);
    let y_max_t = ty(y_max_raw);

    let x_bin_w = (x_max_t - x_min_t) / n_x_bins as f64;
    let y_bin_h = (y_max_t - y_min_t) / n_y_bins as f64;

    let mut grid = vec![vec![0u64; n_y_bins]; n_x_bins];
    for (x, y) in points {
        let xi = (((tx(*x) - x_min_t) / x_bin_w).floor() as usize).min(n_x_bins - 1);
        let yi = (((ty(*y) - y_min_t) / y_bin_h).floor() as usize).min(n_y_bins - 1);
        grid[xi][yi] += 1;
    }
    let max_count = grid
        .iter()
        .flat_map(|r| r.iter())
        .max()
        .copied()
        .unwrap_or(1);
    let min_count = grid
        .iter()
        .flat_map(|r| r.iter())
        .filter(|v| **v != 0)
        .min()
        .copied()
        .unwrap_or(1);

    let root = BitMapBackend::new(path, (WIDTH, HEIGHT)).into_drawing_area();
    root.fill(&WHITE).context("fill background")?;
    root.titled(title, TITLE_STYLE).context("render title")?;

    let mut chart = ChartBuilder::on(&root)
        .caption(&subtitle, SUBTITLE_STYLE)
        .x_label_area_size(50)
        .y_label_area_size(90)
        .margin(30)
        .build_cartesian_2d(x_min_t..x_max_t, y_min_t..y_max_t)
        .context("build chart")?;

    chart
        .configure_mesh()
        .x_desc("Map Size")
        .y_desc("Instruction Count (binned)")
        .x_label_formatter(&|v: &f64| {
            if use_log_x { si_format(10f64.powf(*v)) } else { si_format(*v) }
        })
        .y_label_formatter(&|v: &f64| {
            if use_log_y { si_format(10f64.powf(*v)) } else { si_format(*v) }
        })
        .disable_mesh()
        .draw()
        .context("draw mesh")?;

    chart
        .draw_series(grid.iter().enumerate().flat_map(|(xi, row)| {
            row.iter().enumerate().filter_map(move |(yi, &count)| {
                if count == 0 {
                    return None;
                }
                let x0 = x_min_t + xi as f64 * x_bin_w;
                let y0 = y_min_t + yi as f64 * y_bin_h;
                let x1 = (x0 + x_bin_w).min(x_max_t);
                let y1 = (y0 + y_bin_h).min(y_max_t);
                Some(Rectangle::new(
                    [(x0, y0), (x1, y1)],
                    gradient(count, max_count).filled(),
                ))
            })
        }))
        .context("draw heatmap cells")?;

    draw_colorbar(&root, max_count, min_count)?;

    root.present().context("save PNG")?;
    Ok(())
}

// Draw a colorbar directly on `root` using absolute pixel coordinates.
// This bypasses the plotters series-label machinery, which hard-codes legend
// entry height and clips tall gradient entries.
//
// Layout:
//   [Count]
//   +--+ max_count
//   |  |
//   |  | mid_count
//   |  |
//   +--+ min_count
fn draw_colorbar<DB>(
    root: &DrawingArea<DB, plotters::coord::Shift>,
    max_count: u64,
    min_count: u64,
) -> Result<()>
where
    DB: DrawingBackend,
    DB::ErrorType: std::fmt::Debug,
{
    let bar_left: i32 = WIDTH as i32 - 175;
    let bar_top: i32 = 90;
    let bar_w: i32 = 22;
    let bar_h: i32 = 150;
    let bar_bottom = bar_top + bar_h;
    let label_x = bar_left + bar_w + 8;

    macro_rules! draw {
        ($elem:expr) => {
            root.draw(&$elem)
                .map_err(|e| anyhow::anyhow!("colorbar draw: {e:?}"))?;
        };
    }

    // "Count" title above the gradient bar.
    draw!(Text::new("Count", (bar_left, bar_top - 20), LEGEND_STYLE));

    // Gradient bar: one 1-px-tall rectangle per row.
    // Top = max_count (darkest), bottom = min_count (lightest).
    for i in 0..bar_h {
        let t = i as f64 / (bar_h - 1).max(1) as f64;
        let count = (max_count as f64 * (1.0 - t) + min_count as f64 * t) as u64;
        let color = gradient(count, max_count);
        draw!(Rectangle::new(
            [(bar_left, bar_top + i), (bar_left + bar_w, bar_top + i + 1)],
            color.filled(),
        ));
    }

    // 1-px border around the gradient bar.
    draw!(Rectangle::new(
        [(bar_left, bar_top), (bar_left + bar_w, bar_bottom)],
        BLACK.stroke_width(1),
    ));

    // Max / mid / min count labels to the right of the bar.
    let mid_count = (max_count + min_count) / 2;
    draw!(Text::new(
        si_format(max_count as f64),
        (label_x, bar_top + 3),
        LEGEND_STYLE
    ));
    draw!(Text::new(
        si_format(mid_count as f64),
        (label_x, bar_top + bar_h / 2 - 7),
        LEGEND_STYLE
    ));
    draw!(Text::new(
        si_format(min_count as f64),
        (label_x, bar_bottom - 17),
        LEGEND_STYLE
    ));

    // Outer bounding box containing title, gradient bar, and labels.
    let pad = 6i32;
    let label_budget = 50i32;
    draw!(Rectangle::new(
        [
            (bar_left - pad, bar_top - 26),
            (label_x + label_budget, bar_bottom + pad)
        ],
        BLACK.stroke_width(1),
    ));

    Ok(())
}

fn gradient(count: u64, max_count: u64) -> RGBColor {
    color_colorous_to_plotters(
        // invert the gradient so that low counts output light colors
        colorous::VIRIDIS.eval_rational(max_count as usize - count as usize, max_count as usize),
    )
}

// --- Helpers ---

fn string_col(df: &DataFrame, name: &str) -> Result<Vec<String>> {
    Ok(df
        .column(name)
        .with_context(|| format!("missing column {name}"))?
        .str()
        .with_context(|| format!("column {name} is not string"))?
        .into_iter()
        .map(|v| v.unwrap_or_default().to_string())
        .collect())
}

fn u64_col(df: &DataFrame, name: &str) -> Result<Vec<u64>> {
    let s = df
        .column(name)
        .with_context(|| format!("missing column {name}"))?;
    let cast = s
        .cast(&DataType::UInt64)
        .with_context(|| format!("failed to cast column {name} to u64"))?;
    Ok(cast
        .u64()
        .with_context(|| format!("column {name} cast failed"))?
        .into_iter()
        .map(|v| v.unwrap_or_default())
        .collect())
}

fn u64_col_raw(df: &DataFrame, name: &str) -> Result<Vec<u64>> {
    u64_col(df, name)
}

fn f64_col(df: &DataFrame, name: &str) -> Result<Vec<f64>> {
    Ok(df
        .column(name)
        .with_context(|| format!("missing column {name}"))?
        .f64()
        .with_context(|| format!("column {name} is not f64"))?
        .into_iter()
        .map(|v| v.unwrap_or_default())
        .collect())
}

/// Returns `{output_dir}/{dataset_name}-b{batch_size}-s{sample_size}/
/// {operation}/`, creating it on-disk if necessary.
fn op_dir(
    output_dir: &Path,
    dataset: &str,
    batch_size: u64,
    sample_size: u64,
    operation: &str,
) -> Result<PathBuf> {
    let dataset_name = Path::new(dataset)
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned();
    let dir = output_dir
        .join(format!("{dataset_name}-b{batch_size}-s{sample_size}"))
        .join(operation);
    std::fs::create_dir_all(&dir)
        .with_context(|| format!("failed to create directory {}", dir.display()))?;
    Ok(dir)
}

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(c) => c.to_uppercase().collect::<String>() + chars.as_str(),
    }
}

fn color_colorous_to_plotters(c: colorous::Color) -> plotters::style::RGBColor {
    plotters::style::RGBColor(c.r, c.g, c.b)
}

fn si_format(v: f64) -> String {
    const PREFIXES: &[(f64, &str)] = &[(1e12, "T"), (1e9, "G"), (1e6, "M"), (1e3, "K")];
    for &(threshold, prefix) in PREFIXES {
        if v.abs() >= threshold {
            let s = v / threshold;
            return if s.fract() < 1e-6 {
                format!("{s:.0}{prefix}")
            } else {
                format!("{s:.1}{prefix}")
            };
        }
    }
    if v.fract() < 1e-6 {
        format!("{v:.0}")
    } else {
        format!("{v:.1}")
    }
}
