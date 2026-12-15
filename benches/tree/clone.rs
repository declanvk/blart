use criterion::{Criterion, criterion_group};

use crate::common::{dictionary_tree, skewed_tree, tree_from_map, with_prefixes_tree};

fn criterion_benchmark(c: &mut Criterion) {
    let mut group = c.benchmark_group("clone");

    let skewed_tree = skewed_tree();
    let with_prefixes_tree = with_prefixes_tree();
    let dictionary_tree = dictionary_tree();

    group.bench_function("map/skewed", |b| b.iter(|| skewed_tree.clone()));
    group.bench_function("map/with_prefixes", |b| {
        b.iter(|| with_prefixes_tree.clone())
    });
    group.bench_function("map/dictionary", |b| b.iter(|| dictionary_tree.clone()));

    let skewed_tree = tree_from_map(skewed_tree);
    let with_prefixes_tree = tree_from_map(with_prefixes_tree);
    let dictionary_tree = tree_from_map(dictionary_tree);

    group.bench_function("tree/skewed", |b| b.iter(|| skewed_tree.clone()));
    group.bench_function("tree/with_prefixes", |b| {
        b.iter(|| with_prefixes_tree.clone())
    });
    group.bench_function("tree/dictionary", |b| b.iter(|| dictionary_tree.clone()));
}

criterion_group!(bench_clone_group, criterion_benchmark);
