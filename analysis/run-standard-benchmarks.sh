#!/usr/bin/env bash

set -o errexit # make script exit when a command fails
set -o nounset # make script exit when using undeclared variables
set -o pipefail # make script exit when command fails in a pipe

REPEATS=100
# REPEATS=97
SAMPLE_SIZE=20000000
# SAMPLE_SIZE=1000000
BATCHES=400

# Declare an indexed array
dataset_names=(
    "/home/declan/repos/github/learnedsystems/SOSD/data/books_200M_uint64"
    "/home/declan/repos/github/learnedsystems/SOSD/data/wiki_ts_200M_uint64"
    "/home/declan/repos/github/learnedsystems/SOSD/data/fb_200M_uint64"
    "/home/declan/repos/github/learnedsystems/SOSD/data/osm_cellids_200M_uint64"
    "/home/declan/data/urls-cstring.bin"
)
map_impls=(
    "blart-treemap"
    "std-btreemap"
    "std-hashmap"
    "art-art"
    "brietree-btree"
    "pstd-btreemap"
)

echo "Running benchmarks with ${REPEATS} repeats, ${SAMPLE_SIZE} sample size, ${BATCHES} batches"

BENCHER_EXEC_PATH="$(cargo build -p blart-analysis --bin benchmark_run \
    --features benchmark_libs --release --message-format json \
    | jq -r 'select(.reason == "compiler-artifact" and .executable != null) | .executable')"

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "cstring" "blart-treemap" "${SAMPLE_SIZE}" "/home/declan/data/urls-cstring.bin" bench-data/run.parquet

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "cstring" "std-btreemap" "${SAMPLE_SIZE}" "/home/declan/data/urls-cstring.bin" bench-data/run.parquet

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "cstring" "std-hashmap" "${SAMPLE_SIZE}" "/home/declan/data/urls-cstring.bin" bench-data/run.parquet

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "sosd-u64" "brietree-btree" "${SAMPLE_SIZE}" "/home/declan/repos/github/learnedsystems/SOSD/data/books_200M_uint64" bench-data/run.parquet

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "sosd-u64" "brietree-btree" "${SAMPLE_SIZE}" "/home/declan/repos/github/learnedsystems/SOSD/data/wiki_ts_200M_uint64" bench-data/run.parquet

# "${BENCHER_EXEC_PATH}" \
#     -v --batches "${BATCHES}" --repeat "${REPEATS}" \
#     "sosd-u64" "brietree-btree" "${SAMPLE_SIZE}" "/home/declan/repos/github/learnedsystems/SOSD/data/fb_200M_uint64" bench-data/run.parquet
