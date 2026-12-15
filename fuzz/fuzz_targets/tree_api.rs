//! Fuzz the `Tree` API with randomly generated keys, comparing against a `BTreeMap`.

#![no_main]

use std::{collections::BTreeMap, mem};

use blart::{Tree, visitor::WellFormedTreeChecker};
use libfuzzer_sys::arbitrary::{self, Arbitrary};

/// The operations that `Tree` supports.
#[derive(Arbitrary, Debug)]
enum Action {
    Clear,
    ContainsKey(Box<[u8]>),
    GetMinimum,
    PopMinimum,
    GetMaximum,
    PopMaximum,
    GetKey(Box<[u8]>),
    GetPrefixKey(Box<[u8]>),
    Remove(Box<[u8]>),
    TryInsert(Box<[u8]>),
    TryInsertMany(Box<[u8]>, u8),
    PrefixInsert(Box<[u8]>),
    Clone,
    /// Split the tree, replacing the second tree with the split off part
    SplitOff(Box<[u8]>),
    /// Swap the tree with the second tree
    SwapTrees,
}

/// Check that `tree` is well-formed and contains exactly the entries of `oracle`.
///
/// `Tree` can't be iterated, so this looks up every entry of the oracle, and uses the leaf count
/// from the well-formed checker to make sure that the tree has no extra entries.
#[track_caller]
fn check_matches(tree: &Tree<Box<[u8]>, u32>, oracle: &BTreeMap<Box<[u8]>, u32>) {
    let stats = WellFormedTreeChecker::check(tree).expect("tree should be well-formed");
    assert_eq!(stats.num_leaf, oracle.len());
    assert_eq!(tree.is_empty(), oracle.is_empty());

    for (key, value) in oracle {
        assert_eq!(tree.get_key_value(key.as_ref()), Some((key, value)));
    }
}

libfuzzer_sys::fuzz_target!(|actions: Vec<Action>| {
    let mut tree = Tree::<Box<[u8]>, u32>::new();
    let mut oracle = BTreeMap::<Box<[u8]>, u32>::new();
    // The second tree holds the result of `SplitOff`, and can be swapped with the first
    let mut other_tree = Tree::<Box<[u8]>, u32>::new();
    let mut other_oracle = BTreeMap::<Box<[u8]>, u32>::new();
    let mut next_value = 0;

    for action in actions {
        match action {
            Action::Clear => {
                tree.clear();
                oracle.clear();
            },
            Action::ContainsKey(key) => {
                assert_eq!(
                    tree.contains_key(key.as_ref()),
                    oracle.contains_key(key.as_ref())
                );
            },
            Action::GetMinimum => {
                assert_eq!(tree.first_key_value(), oracle.first_key_value());
            },
            Action::PopMinimum => {
                assert_eq!(tree.pop_first(), oracle.pop_first());
            },
            Action::GetMaximum => {
                assert_eq!(tree.last_key_value(), oracle.last_key_value());
            },
            Action::PopMaximum => {
                assert_eq!(tree.pop_last(), oracle.pop_last());
            },
            Action::GetKey(key) => {
                let value = tree.get_mut(key.as_ref());
                let oracle_value = oracle.get_mut(key.as_ref());
                assert_eq!(value, oracle_value);
                if let (Some(value), Some(oracle_value)) = (value, oracle_value) {
                    *value = value.saturating_sub(1);
                    *oracle_value = oracle_value.saturating_sub(1);
                }
            },
            Action::GetPrefixKey(key) => {
                let entry = tree.prefix_get_key_value_mut(key.as_ref());
                // There is at most one, since the keys can't be prefixes of each other
                let oracle_entry = oracle.iter_mut().find(|(k, _)| key.starts_with(k));
                assert_eq!(entry, oracle_entry);
                if let (Some((_, value)), Some((_, oracle_value))) = (entry, oracle_entry) {
                    *value = value.saturating_sub(1);
                    *oracle_value = oracle_value.saturating_sub(1);
                }
            },
            Action::Remove(key) => {
                assert_eq!(
                    tree.remove_entry(key.as_ref()),
                    oracle.remove_entry(key.as_ref())
                );
            },
            Action::TryInsert(key) => {
                let value = next_value;
                next_value += 1;

                if let Ok(prev) = tree.try_insert(key.clone(), value) {
                    assert_eq!(prev, oracle.insert(key, value));
                }
            },
            Action::TryInsertMany(prefix, count) => {
                let mut key = Vec::from(prefix);
                key.push(0);
                for suffix in 0..=count {
                    let value = next_value;
                    next_value += 1;
                    *key.last_mut().unwrap() = suffix;
                    let key = Box::<[u8]>::from(key.clone());

                    if let Ok(prev) = tree.try_insert(key.clone(), value) {
                        assert_eq!(prev, oracle.insert(key, value));
                    }
                }
            },
            Action::PrefixInsert(key) => {
                let value = next_value;
                next_value += 1;

                tree.prefix_insert(key.clone(), value);
                oracle.retain(|k, _| !k.starts_with(&key) && !key.starts_with(k));
                oracle.insert(key, value);
            },
            Action::Clone => {
                let tree_copy = tree.clone();
                check_matches(&tree_copy, &oracle);
                tree = tree_copy;
            },
            Action::SplitOff(split_key) => {
                other_tree = tree.split_off(split_key.as_ref());
                other_oracle = oracle.split_off(&split_key);
                check_matches(&other_tree, &other_oracle);
            },
            Action::SwapTrees => {
                mem::swap(&mut tree, &mut other_tree);
                mem::swap(&mut oracle, &mut other_oracle);
            },
        }

        check_matches(&tree, &oracle);
    }
});
