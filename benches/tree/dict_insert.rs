use std::ffi::CString;

use blart::{Tree, TreeMap};
use criterion::{Criterion, criterion_group};
use rand::{
    SeedableRng,
    rngs::StdRng,
    seq::{IndexedRandom, SliceRandom},
};

fn insert_map(words: Vec<CString>) -> TreeMap<CString, usize> {
    let mut art = TreeMap::new();
    for (idx, word) in words.into_iter().enumerate() {
        art.insert(word, idx);
    }
    art
}

fn insert_tree(words: Vec<CString>) -> Tree<CString, usize> {
    let mut art = Tree::new();
    for (idx, word) in words.into_iter().enumerate() {
        art.insert(word, idx);
    }
    art
}

/// Benchmark inserting `words` in ascending, descending, and random order, into
/// both a `TreeMap` and a `Tree`.
fn bench_orders<M: criterion::measurement::Measurement>(
    group: &mut criterion::BenchmarkGroup<'_, M>,
    orders: [(&str, &Vec<CString>); 3],
) {
    for (order, words) in orders {
        group.bench_function(format!("map/insert/{order}"), |b| {
            b.iter_batched(
                || words.clone(),
                insert_map,
                criterion::BatchSize::SmallInput,
            )
        });
    }
    for (order, words) in orders {
        group.bench_function(format!("tree/insert/{order}"), |b| {
            b.iter_batched(
                || words.clone(),
                insert_tree,
                criterion::BatchSize::SmallInput,
            )
        });
    }
}

fn bench(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(69420);
    let words = include_str!("../data/medium-dict.txt");
    let mut bytes = 0;
    let mut words: Vec<_> = words
        .lines()
        .map(|s| {
            let s = CString::new(s).unwrap();
            bytes += s.as_bytes_with_nul().len();
            s
        })
        .collect();
    words.dedup();
    words.sort();

    let mut rev_words = words.clone();
    rev_words.reverse();

    let mut rand_words = words.clone();
    rand_words.shuffle(&mut rng);

    let mut part_words: Vec<_> = words.choose_multiple(&mut rng, 50_000).cloned().collect();
    part_words.sort();

    let mut rev_part_words = part_words.clone();
    rev_part_words.reverse();

    let mut rand_part_words = part_words.clone();
    rand_part_words.shuffle(&mut rng);

    let part_bytes: usize = part_words.iter().map(|w| w.as_bytes_with_nul().len()).sum();

    {
        let mut group = c.benchmark_group("dict/words/full");
        group.throughput(criterion::Throughput::Bytes(bytes as u64));
        bench_orders(
            &mut group,
            [("asc", &words), ("desc", &rev_words), ("rand", &rand_words)],
        );
    }
    {
        let mut group = c.benchmark_group("dict/words/part");
        group.throughput(criterion::Throughput::Bytes(part_bytes as u64));
        bench_orders(
            &mut group,
            [
                ("asc", &part_words),
                ("desc", &rev_part_words),
                ("rand", &rand_part_words),
            ],
        );
    }
}

criterion_group!(bench_dict_insert_group, bench);
