# `blart-analysis`

This package contains code for:
 - benchmark and visualizing multiple map implementations
 - analyzing SOSD datasets to find the optimal node sizings
 - various utilities related to the benchmarking, like sampling, data loading, etc


## Description of `run_standard_benchmarks`

The `run_standard_benchmarks.rs` binary works like this:
 1. Load CLI arguments to determine sample sizes, overall RNG seed, number of repetitions of operation per dataset + map impl + sample, etc (other args)
 2. Do some validation around the args and the datasets.
 3. Create a list of dataset (SOSD, urls, etc) + map implementation (std, blart, brietree, etc). Some map impls are only applicable to some datasets, due to missing support for variable length keys.
 4. Set up the perf context and the time tracker. The perf context is used to count instructions and prevent the benchmark runner from migrating threads
 5. For each pair of (dataset, map implementation):
    1. Sample size is taken directly from the `--sample-size` CLI arg — the same absolute value is used for every dataset/map-impl pair, with no scaling by dataset size. The overall dataset size is only looked up (and only when `--verbose` is set) for informational logging.
    2. For each repetitions, where number of repetitions determined by CLI arg
        1. Create an rng with the predetermined seed, or a seed from OS rand source
        2. The seed + all other cli args + dataset name + map impl make up the run configuration, which is important for all the following steps
        3. Use the run config to load a random sample (of predetermined size)
        4. Batch size is taken directly from the `--batch-size` CLI arg; validate that it evenly divides the sample size, erroring out immediately if not. Also calculate the batch ranges, which are indexing ranges which will be used to select subsets of the sample
        5. For each batch of keys:
            1. Record map size
            2. Start recording performance metrics
            3. For each key, insert it into the map
            4. Stop recording performance metrics, clear the counters, and record the perf records in an array with map size
        6. Shuffle the batch ranges so that we get a different order for the next phase versus the insertion phase
        7. For each batch of keys (starting from last batch, order has been shuffled):
            1. Select another random batch that is earlier in the list, this will be the lookup batch
            2. Record map size
            3. Start recording perf metrics
            4. For each key in the lookup batch, find the key in the map
            5. Stop recording performance metrics, clear counters, record perf records in an array with map size
            6. Start recording perf metrics again
            7. For each key in the original batch (the subject of this loop), delete the key from the map
            8. Stop recording performance metrics, clear counters, record perf records in an array with map size
        8. At this point we've completed one repetition and we've gpt insert, lookup, and delete perf records
        9. Use the run config to derive a unique benchmark run ID that identifies the run based on sample size, dataset, batch size, and map impl
        10. Write the perf records to disk in parquet format, using the benchmark run ID to fill in some of the parquet columns for later analysis. Output file name is disambiguated using a somewhat-random hash based on the benchmark results
        11. Go to the top of the loop and run next repetition
    12. Once all repetitions are complete, start on the next dataset + map impl
6. Everything is complete! Success

Some explanations for my thinking:
 - Batches are used for aggregate results on the operations. I wanted the batches to be larger than 1 so that we wouldn't have fluctuations (from where?) in the perf measurements. Also, larger batches amortizes the cost of start and stopping + recording the perf counters, which I think require syscalls.
 - Each batches' perf records are recorded with the size of the map prior to the start of the operations. This gives general state of the map so you can roughly say how many instructions it takes to insert/lookup/delete N keys when the map has M elements. This also gives a rough sort of timeline to the plotting later on.
 - The lookup and delete is interleaved because I wanted to also see lookup performance as it varied with map size.
 - We're using performance counters versus wall-clock because it reduces measurement error. Though it is not really the important metric, it correlates well with wall-clock time.
 - Instruction and cycle counts written to parquet by the benchmark binaries are raw per-batch totals (`instruction_count_sum`/`cycle_count_sum`). The `preprocess` tool divides these by `batch_size` to compute a per-operation average (`instruction_count_avg`), so runs with different batch sizes remain comparable via plotting.

## Future Improvements

### Resumable Benchmark Runs

I've doing a lot of benchmark runs that get interrupted in the middle for some reason or another. Common issues are latent bugs which cause a panic, or I need the machine for something other than benchmarking and I don't want to taint the results by running Firefox at the same time. 

See above description of `run_standard_benchmarks` for explanation of current benchmarking process.

I'd like to be able to checkpoint the benchmarking processing so that it would be possible to restart if a run fails partway through.
