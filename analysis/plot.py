#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = [
#   "polars",
#   "matplotlib",
#   "numpy",
# ]
# ///
"""Render benchmark plots from preprocessed parquet files.

Reads `line-iqr-*.parquet` and `heatmap-*.parquet` files produced by
`preprocess` and writes:
  - one line+IQR PNG per (map_impl, dataset, operation)
  - one comparison PNG per (dataset, operation) with all map_impls overlaid
  - one heatmap PNG per (map_impl, dataset, operation)
"""

from __future__ import annotations

import argparse
import math
import sys
from collections import defaultdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import matplotlib.ticker as ticker
import numpy as np
import polars as pl
from matplotlib.colors import LogNorm

WIDTH, HEIGHT = 2560, 1440
DPI = 100
FIGSIZE = (WIDTH / DPI, HEIGHT / DPI)


# --- Helpers ---


def si_format(v: float) -> str:
    for threshold, prefix in [(1e12, "T"), (1e9, "G"), (1e6, "M"), (1e3, "K")]:
        if abs(v) >= threshold:
            s = v / threshold
            return (
                f"{s:.0f}{prefix}" if abs(s - round(s)) < 1e-6 else f"{s:.1f}{prefix}"
            )
    return f"{v:.0f}" if abs(v - round(v)) < 1e-6 else f"{v:.1f}"


def capitalize(s: str) -> str:
    return s[:1].upper() + s[1:]


def log_scale_needed(mn: float, mx: float) -> bool:
    return mn > 0 and mx > 10 * mn


def op_dir(
    output_dir: Path,
    dataset: str,
    batch_size: int,
    sample_size: int,
    operation: str,
) -> Path:
    dataset_name = Path(dataset).name
    d = output_dir / f"{dataset_name}-b{batch_size}-s{sample_size}" / operation
    d.mkdir(parents=True, exist_ok=True)
    return d


def tab10_color(i: int) -> tuple:
    return matplotlib.colormaps["tab10"](i % 10)


def build_map_impl_colors(
    map_impls: list[str], map_impl_versions: list[str]
) -> dict[tuple[str, str], tuple]:
    keys = sorted(set(zip(map_impls, map_impl_versions)))
    return {key: tab10_color(i) for i, key in enumerate(keys)}


# --- Line-IQR ---


def render_line_iqr_plots(df: pl.DataFrame, output_dir: Path) -> None:
    datasets = df["dataset"].to_list()
    batch_sizes = df["batch_size"].cast(pl.UInt64).to_list()
    sample_sizes = df["sample_size"].cast(pl.UInt64).to_list()
    map_impls = df["map_impl"].to_list()
    map_impl_versions = df["map_impl_version"].to_list()
    operations = df["operation"].to_list()
    map_sizes = df["map_size"].cast(pl.UInt64).to_list()
    medians = df["instruction_count_avg_median"].to_list()
    q25s = df["instruction_count_avg_q25"].to_list()
    q75s = df["instruction_count_avg_q75"].to_list()

    map_impl_colors = build_map_impl_colors(map_impls, map_impl_versions)

    individual: dict[tuple, list[tuple]] = defaultdict(list)
    for i in range(len(datasets)):
        key = (
            datasets[i],
            batch_sizes[i],
            sample_sizes[i],
            map_impls[i],
            map_impl_versions[i],
            operations[i],
        )
        individual[key].append((map_sizes[i], medians[i], q25s[i], q75s[i]))

    for series in individual.values():
        series.sort(key=lambda t: t[0])

    for key, series in individual.items():
        dataset, batch_size, sample_size, map_impl, map_impl_version, operation = key
        title = f"'{map_impl} {map_impl_version}' {capitalize(operation)} Instructions per Operation vs Map Size"
        subtitle = (
            f"Dataset: {Path(dataset).name} | batch={batch_size} | sample={sample_size}"
        )
        d = op_dir(output_dir, dataset, batch_size, sample_size, operation)
        draw_line_iqr_chart(
            d / f"{map_impl}-{map_impl_version}-line-iqr.png",
            title,
            subtitle,
            [(map_impl, map_impl_colors[(map_impl, map_impl_version)], series)],
        )

    comparison: dict[tuple, dict[tuple[str, str], list[tuple]]] = defaultdict(dict)
    for (
        dataset,
        batch_size,
        sample_size,
        map_impl,
        map_impl_version,
        operation,
    ), series in individual.items():
        comparison[(dataset, batch_size, sample_size, operation)][(map_impl, map_impl_version)] = series

    for (dataset, batch_size, sample_size, operation), by_impl in comparison.items():
        if len(by_impl) < 2:
            continue
        title = f"{capitalize(operation)} Instructions per Operation vs Map Size (comparison)"
        subtitle = (
            f"Dataset: {Path(dataset).name} | batch={batch_size} | sample={sample_size}"
        )
        d = op_dir(output_dir, dataset, batch_size, sample_size, operation)
        impls = sorted(by_impl.items())
        draw_line_iqr_chart(
            d / "comparison-line-iqr.png",
            title,
            subtitle,
            [
                (
                    f"{map_impl} {map_impl_version}",
                    map_impl_colors[(map_impl, map_impl_version)],
                    pts,
                )
                for (map_impl, map_impl_version), pts in impls
            ],
        )


def draw_line_iqr_chart(
    path: Path,
    title: str,
    subtitle: str,
    series: list[tuple[str, tuple, list[tuple]]],
) -> None:
    if all(len(pts) == 0 for _, _, pts in series):
        return

    all_q25 = [q25 for _, _, pts in series for _, _, q25, _ in pts]
    all_q75 = [q75 for _, _, pts in series for _, _, _, q75 in pts]

    use_log_y = log_scale_needed(min(all_q25), max(all_q75))

    fig, ax = plt.subplots(figsize=FIGSIZE, dpi=DPI)
    fig.suptitle(title, fontsize=14, y=0.98)
    ax.set_title(subtitle, fontsize=10)

    if use_log_y:
        ax.set_yscale("log")

    ax.xaxis.set_major_formatter(ticker.FuncFormatter(lambda v, _: si_format(v)))
    ax.yaxis.set_major_formatter(ticker.FuncFormatter(lambda v, _: si_format(v)))
    ax.set_xlabel("Map Size")
    ax.set_ylabel("Instructions per Operation (median)")

    for name, color, pts in series:
        if not pts:
            continue
        xs = [p[0] for p in pts]
        meds = [p[1] for p in pts]
        q25s_v = [p[2] for p in pts]
        q75s_v = [p[3] for p in pts]
        ax.fill_between(xs, q25s_v, q75s_v, color=color, alpha=0.25)
        ax.plot(xs, meds, color=color, linewidth=2, label=name)

    if len(series) > 1:
        ax.legend(loc="upper left", framealpha=0.8, fontsize=12)

    ax.margins(x=0.02, y=0.05)
    fig.tight_layout()
    fig.savefig(path, dpi=DPI)
    plt.close(fig)
    print(f"  wrote {path}", file=sys.stderr)


# --- Heatmap ---


def render_heatmap_plots(df: pl.DataFrame, output_dir: Path) -> None:
    datasets = df["dataset"].to_list()
    batch_sizes = df["batch_size"].cast(pl.UInt64).to_list()
    sample_sizes = df["sample_size"].cast(pl.UInt64).to_list()
    map_impls = df["map_impl"].to_list()
    map_impl_versions = df["map_impl_version"].to_list()
    operations = df["operation"].to_list()
    map_sizes = df["map_size"].cast(pl.UInt64).to_list()
    inst_counts = df["instruction_count_avg"].cast(pl.Float64).to_list()

    groups: dict[tuple, list[tuple]] = defaultdict(list)
    for i in range(len(datasets)):
        key = (
            datasets[i],
            batch_sizes[i],
            sample_sizes[i],
            map_impls[i],
            map_impl_versions[i],
            operations[i],
        )
        groups[key].append((map_sizes[i], inst_counts[i]))

    for (
        dataset,
        batch_size,
        sample_size,
        map_impl,
        map_impl_version,
        operation,
    ), points in groups.items():
        title = f"'{map_impl} {map_impl_version}' {capitalize(operation)} Instructions per Operation vs Map Size (heatmap)"
        subtitle = (
            f"Dataset: {Path(dataset).name} | batch={batch_size} | sample={sample_size}"
        )
        d = op_dir(output_dir, dataset, batch_size, sample_size, operation)
        n_x_bins = sample_size // batch_size
        n_y_bins = n_x_bins // 2
        draw_heatmap_chart(
            d / f"{map_impl}-{map_impl_version}-heatmap.png",
            title,
            subtitle,
            points,
            n_x_bins,
            n_y_bins,
        )


def draw_heatmap_chart(
    path: Path,
    title: str,
    subtitle: str,
    points: list[tuple[int, int]],
    n_x_bins: int,
    n_y_bins: int,
) -> None:
    if not points or n_x_bins == 0 or n_y_bins == 0:
        return

    x_vals = [p[0] for p in points]
    y_vals = [p[1] for p in points]
    x_min_raw, x_max_raw = min(x_vals), max(x_vals)
    y_min_raw, y_max_raw = min(y_vals), max(y_vals)

    if x_min_raw == x_max_raw or y_min_raw == y_max_raw:
        return

    use_log_y = log_scale_needed(y_min_raw, y_max_raw)

    tx = float
    ty = (lambda v: math.log10(v)) if use_log_y else float

    x_min_t, x_max_t = tx(x_min_raw), tx(x_max_raw)
    y_min_t, y_max_t = ty(y_min_raw), ty(y_max_raw)
    x_bin_w = (x_max_t - x_min_t) / n_x_bins
    y_bin_h = (y_max_t - y_min_t) / n_y_bins

    # Fill grid using the same bin-index logic as the Rust version.
    grid = np.zeros((n_x_bins, n_y_bins), dtype=np.float64)
    for x_raw, y_raw in points:
        xi = min(int((tx(x_raw) - x_min_t) / x_bin_w), n_x_bins - 1)
        yi = min(int((ty(y_raw) - y_min_t) / y_bin_h), n_y_bins - 1)
        grid[xi, yi] += 1

    nonzero = grid[grid > 0]
    if nonzero.size == 0:
        return
    max_count = nonzero.max()
    min_count = nonzero.min()

    x_edges = np.linspace(x_min_raw, x_max_raw, n_x_bins + 1)
    y_edges = (
        np.geomspace(y_min_raw, y_max_raw, n_y_bins + 1)
        if use_log_y
        else np.linspace(y_min_raw, y_max_raw, n_y_bins + 1)
    )

    masked = np.ma.masked_where(grid == 0, grid)

    fig, ax = plt.subplots(figsize=FIGSIZE, dpi=DPI)
    fig.suptitle(title, fontsize=14, y=0.98)
    ax.set_title(subtitle, fontsize=10)

    if use_log_y:
        ax.set_yscale("log")

    ax.xaxis.set_major_formatter(ticker.FuncFormatter(lambda v, _: si_format(v)))
    ax.yaxis.set_major_formatter(ticker.FuncFormatter(lambda v, _: si_format(v)))
    ax.set_xlabel("Map Size")
    ax.set_ylabel("Instructions per Operation (binned)")

    # viridis_r: low count → bright yellow, high count → dark purple — matches Rust's
    # inverted VIRIDIS (eval_rational(max_count - count, max_count)).
    norm = (
        LogNorm(vmin=max(1.0, min_count), vmax=max_count)
        if max_count > min_count
        else None
    )
    mesh = ax.pcolormesh(x_edges, y_edges, masked.T, cmap="viridis_r", norm=norm)
    cbar = fig.colorbar(mesh, ax=ax, label="Count", shrink=0.4, aspect=15, pad=0.01)
    cbar.ax.yaxis.set_major_formatter(ticker.FuncFormatter(lambda v, _: si_format(v)))

    fig.tight_layout()
    fig.savefig(path, dpi=DPI)
    plt.close(fig)
    print(f"  wrote {path}", file=sys.stderr)


# --- Main ---


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-i", "--input-dir", required=True, type=Path, metavar="DIR")
    parser.add_argument("-o", "--output-dir", required=True, type=Path, metavar="DIR")
    args = parser.parse_args()

    args.output_dir.mkdir(parents=True, exist_ok=True)

    entries = list(args.input_dir.glob("*.parquet"))
    line_iqr_paths = [p for p in entries if p.name.startswith("line-iqr-")]
    heatmap_paths = [p for p in entries if p.name.startswith("heatmap-")]

    print(
        f"Found {len(line_iqr_paths)} line-iqr and {len(heatmap_paths)} heatmap files",
        file=sys.stderr,
    )

    if line_iqr_paths:
        all_line_df = pl.concat([pl.read_parquet(p) for p in line_iqr_paths])
        render_line_iqr_plots(all_line_df, args.output_dir)

    for path in heatmap_paths:
        render_heatmap_plots(pl.read_parquet(path), args.output_dir)

    print("Done.", file=sys.stderr)


if __name__ == "__main__":
    main()
