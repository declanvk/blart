use std::{ffi::CString, sync::OnceLock};

use blart::{
    AsBytes, Tree, TreeMap,
    testing::{
        PrefixExpansion, generate_key_fixed_length, generate_key_with_prefix, generate_keys_skewed,
        swap,
    },
};
use rand::{
    Rng, SeedableRng,
    rngs::{SmallRng, StdRng},
    seq::{IndexedRandom, SliceRandom},
};

static DICTIONARY: &str = include_str!("data/medium-dict.txt");

fn tree_from_keys<K: AsBytes>(keys: impl IntoIterator<Item = K>) -> TreeMap<K, usize> {
    let mut tree = TreeMap::new();
    for (v, k) in keys.into_iter().enumerate() {
        tree.try_insert(k, v).unwrap();
    }

    tree
}

pub fn get_middle_key<K: AsBytes + Clone, V, const PREFIX_LEN: usize>(
    tree: &TreeMap<K, V, PREFIX_LEN>,
    forward_step_size: usize,
    backward_step_size: usize,
) -> &K {
    let mut last_key = None;
    let mut iter = tree.keys();
    assert!(!tree.is_empty());

    'outer: loop {
        for _ in 0..forward_step_size {
            let current = iter.next();
            if current.is_none() {
                break 'outer;
            }
            last_key = current;
        }

        for _ in 0..backward_step_size {
            let current = iter.next_back();
            if current.is_none() {
                break 'outer;
            }
            last_key = current;
        }
    }

    last_key.expect("tree is non-empty")
}

/// Build a [`Tree`] with the same entries as `map`, so that benchmarks of the
/// two types run on the same data.
#[allow(dead_code)]
pub fn tree_from_map<K: AsBytes + Clone, V: Clone>(map: &TreeMap<K, V>) -> Tree<K, V> {
    let mut tree = Tree::new();
    for (key, value) in map {
        tree.try_insert(key.clone(), value.clone()).unwrap();
    }
    tree
}

/// Seed for every random choice the benchmarks make, so that runs are
/// comparable.
#[allow(dead_code)]
pub const SAMPLE_SEED: u64 = 0x5EED_B1A7;

/// Choose `num_elements` randomly-selected distinct keys from `tree`.
#[allow(dead_code)]
pub fn sample_keys<K: AsBytes, V, const PREFIX_LEN: usize>(
    tree: &TreeMap<K, V, PREFIX_LEN>,
    num_elements: usize,
) -> Vec<&K> {
    let keys = tree.keys().collect::<Vec<_>>();
    assert!(num_elements <= keys.len());
    let mut rng = StdRng::seed_from_u64(SAMPLE_SEED);
    let mut sample: Vec<_> = keys
        .choose_multiple(&mut rng, num_elements)
        .copied()
        .collect();
    sample.shuffle(&mut rng);
    sample
}

/// Choose `num_ranges` ranges of `range_len` consecutive keys from `tree`,
/// returned as `(start, end)` pairs for a half-open `start..end` range.
#[allow(dead_code)]
pub fn sample_ranges<K: AsBytes, V, const PREFIX_LEN: usize>(
    tree: &TreeMap<K, V, PREFIX_LEN>,
    num_ranges: usize,
    range_len: usize,
) -> Vec<(&K, &K)> {
    let keys = tree.keys().collect::<Vec<_>>();
    assert!(range_len < keys.len());
    let mut rng = StdRng::seed_from_u64(SAMPLE_SEED);
    (0..num_ranges)
        .map(|_| {
            let start = rng.random_range(0..keys.len() - range_len);
            (keys[start], keys[start + range_len])
        })
        .collect()
}

pub fn skewed_tree() -> &'static TreeMap<Box<[u8]>, usize> {
    static TREE: OnceLock<TreeMap<Box<[u8]>, usize>> = OnceLock::new();

    TREE.get_or_init(|| tree_from_keys(generate_keys_skewed(256 * 32)))
}

#[allow(dead_code)]
pub fn dense_fixed_length_key_tree() -> &'static TreeMap<[u8; 2], usize> {
    static TREE: OnceLock<TreeMap<[u8; 2], usize>> = OnceLock::new();

    TREE.get_or_init(|| tree_from_keys(generate_key_fixed_length([u8::MAX, 127])))
}

// pub fn medium_sparse_fixed_length_key_tree() -> TreeMap<[u8; 3], usize> {
//     tree_from_keys(generate_key_fixed_length([63; 3]))
// }

#[allow(dead_code)]
pub fn sparse_fixed_length_key_tree() -> &'static TreeMap<[u8; 16], usize> {
    static TREE: OnceLock<TreeMap<[u8; 16], usize>> = OnceLock::new();

    TREE.get_or_init(|| tree_from_keys(generate_key_fixed_length([1; 16])))
}

pub fn with_prefixes_tree() -> &'static TreeMap<Box<[u8]>, usize> {
    static TREE: OnceLock<TreeMap<Box<[u8]>, usize>> = OnceLock::new();

    TREE.get_or_init(|| {
        tree_from_keys(generate_key_with_prefix(
            [7; 5],
            [
                PrefixExpansion {
                    base_index: 1,
                    expanded_length: 12,
                },
                PrefixExpansion {
                    base_index: 4,
                    expanded_length: 8,
                },
            ],
        ))
    })
}

pub fn dictionary_tree() -> &'static TreeMap<CString, usize> {
    static TREE: OnceLock<TreeMap<CString, usize>> = OnceLock::new();

    TREE.get_or_init(|| {
        DICTIONARY
            .split('\n')
            .filter(|s| !s.is_empty())
            .map(|s| CString::new(s).unwrap())
            .enumerate()
            .map(swap)
            .collect()
    })
}

/// Generate URL-like keys which share long common segments, so that many inner
/// nodes have prefixes longer than the default `PREFIX_LEN`.
///
/// The keys are returned in a random (but deterministic) order.
pub fn url_keys(num_keys: usize) -> Vec<CString> {
    const BUCKETS: &[&str] = &[
        "production-user-uploads-us-east-1",
        "production-user-uploads-us-west-2",
        "production-user-uploads-eu-central-1",
        "staging-user-uploads-us-east-1",
        "staging-user-uploads-eu-central-1",
        "analytics-exports-us-east-1",
    ];

    let mut rng = SmallRng::seed_from_u64(0xB1A27);
    (0..num_keys)
        .map(|idx| {
            let bucket = BUCKETS[rng.random_range(0..BUCKETS.len())];
            let year = rng.random_range(2020..2025);
            let month = rng.random_range(1..=12);
            let day = rng.random_range(1..=28);
            let id: u32 = rng.random();
            CString::new(format!(
                "https://storage.example-cloud-provider.com/buckets/{bucket}/objects/{year}/\
                 {month:02}/{day:02}/{id:08x}-{idx}-thumbnail.jpeg"
            ))
            .unwrap()
        })
        .collect()
}

#[allow(dead_code)]
pub fn url_tree() -> &'static TreeMap<CString, usize> {
    static TREE: OnceLock<TreeMap<CString, usize>> = OnceLock::new();

    TREE.get_or_init(|| tree_from_keys(url_keys(20_000)))
}

#[allow(dead_code)]
pub fn dictionary_words() -> Vec<CString> {
    DICTIONARY
        .split('\n')
        .filter(|s| !s.is_empty())
        .map(|s| CString::new(s).unwrap())
        .collect()
}

/// Select `num_queries` search keys for range queries from `keys`. Half of them
/// are existing keys, the other half have one byte changed so that they likely
/// diverge from the tree somewhere in the middle of the key.
#[allow(dead_code)]
pub fn range_queries(keys: &[CString], num_queries: usize) -> Vec<CString> {
    let mut rng = rand::rngs::StdRng::seed_from_u64(0x5EA7C4);
    (0..num_queries)
        .map(|idx| {
            let key = &keys[rng.random_range(0..keys.len())];
            if idx % 2 == 0 {
                return key.clone();
            }
            let mut bytes = key.as_bytes().to_vec();
            let pos = rng.random_range(bytes.len() / 4..bytes.len());
            bytes[pos] = if bytes[pos] == b'~' {
                b'!'
            } else {
                bytes[pos] + 1
            };
            CString::new(bytes).unwrap()
        })
        .collect()
}

/// Select `num_queries` prefixes for prefix queries from `keys`. Each is a
/// truncated existing key, and half of them have one byte changed.
#[allow(dead_code)]
pub fn prefix_queries(keys: &[CString], num_queries: usize) -> Vec<Vec<u8>> {
    let mut rng = rand::rngs::StdRng::seed_from_u64(0x9EF1C5);
    (0..num_queries)
        .map(|idx| {
            let key = keys[rng.random_range(0..keys.len())].as_bytes();
            let mut bytes = key[..rng.random_range(1..=key.len())].to_vec();
            if idx % 2 == 1 {
                let pos = rng.random_range(0..bytes.len());
                bytes[pos] = bytes[pos].wrapping_add(1);
            }
            bytes
        })
        .collect()
}
