#!/usr/bin/env bash

set -o errexit # make script exit when a command fails
set -o nounset # make script exit when using undeclared variables
set -o pipefail # make script exit when command fails in a pipe
set -x

if [ "$#" -lt 1 ]; then
    echo "Error: Missing arguments." >&2
    echo "Usage: $0 <description of benchmark run>" >&2
    exit 1
fi

readonly SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" &> /dev/null && pwd)
pushd "${SCRIPT_DIR}"
trap popd EXIT

readonly BENCH_DATA_ROOT_DIR="/home/${USER}/data/blart-bench-results"
readonly BENCH_DESCRIPTION="$(echo "$@" | iconv -t ascii//TRANSLIT | tr -dc '[:alnum:]\n\r ' | tr '[:upper:]' '[:lower:]' | tr -s ' ' '-')"
readonly TODAY="$(date +%F)"
readonly BENCH_DATA_SPECIFIC_DIR="${BENCH_DATA_ROOT_DIR}/${TODAY}-${BENCH_DESCRIPTION}"

# .
# ├── data-combined.parquet
# ├── data-processed/
# ├── input-data/
# └── plots/
mkdir -p "${BENCH_DATA_SPECIFIC_DIR}/input-data/" "${BENCH_DATA_SPECIFIC_DIR}/data-processed/" "${BENCH_DATA_SPECIFIC_DIR}/plots/"

# readonly SAMPLE_PCT="0.5"
readonly SAMPLE_PCT="0.001"
# readonly NUM_BATCHES="200"
readonly NUM_BATCHES="100"
# readonly REPEAT="100"
readonly REPEAT="1000"

hash_to_number() {
    local input="${1}"
    local hash=$(echo -n "$input" | md5sum | awk '{print $1}')
    local seed=$((0x${hash:0:8}))
    echo "${seed}"
}
readonly SEED="$(hash_to_number "${BENCH_DESCRIPTION}")"

# Generate data
cargo run --release --bin run_standard_benchmarks -- \
    --output "${BENCH_DATA_SPECIFIC_DIR}/input-data/run.parquet" \
    --pct "${SAMPLE_PCT}" --batches "${NUM_BATCHES}" --repeat "${REPEAT}"  --seed "${SEED}" --verbose

# Comine output parquet files
cargo run --release --bin ingest -- \
    --output "${BENCH_DATA_SPECIFIC_DIR}/data-combined.parquet" "${BENCH_DATA_SPECIFIC_DIR}/input-data"

# Take combined parquet and preprocess it for the heatmap and IQR plots
cargo run --release --bin preprocess -- \
    --input "${BENCH_DATA_SPECIFIC_DIR}/data-combined.parquet" --output-dir "${BENCH_DATA_SPECIFIC_DIR}/data-processed/"

# Plot the preprocessed data
./plot.py --input-dir "${BENCH_DATA_SPECIFIC_DIR}/data-processed/" --output-dir "${BENCH_DATA_SPECIFIC_DIR}/plots/"
