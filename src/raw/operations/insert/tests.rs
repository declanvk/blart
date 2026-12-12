use alloc::{
    alloc::Global,
    boxed::Box,
    collections::BTreeMap,
    string::{String, ToString},
    vec::Vec,
};
use core::iter::repeat_with;

use rand::{RngCore, SeedableRng};

use crate::{
    TreeMap,
    raw::{
        InnerNode4, InnerNodeCommon, InsertPrefixError, LeafNode, LinkedLeafNode, LinkedLeafValue,
        LinkedOpaqueNodePtr, NodePtr, NodeType, deallocate_tree, search_unchecked,
    },
    testing::{generate_keys_skewed, insert_unchecked, setup_tree_from_entries},
    visitor::WellFormedMapChecker,
};

#[test]
fn insert_to_small_trees() {
    let first_leaf: NodePtr<16, LinkedLeafNode<Box<_>, String, 16>> = NodePtr::allocate_node_ptr(
        LeafNode::with_no_siblings(Box::from([1, 2, 3, 4]), "1234".to_string()),
        &Global,
    );

    let mut tree = first_leaf.to_opaque();
    tree = unsafe {
        insert_unchecked(tree, Box::from([1, 2, 5, 6]), "1256".to_string())
            .unwrap()
            .new_root
    };

    assert_eq!(tree.node_type(), NodeType::Node4);

    let new_root = tree
        .cast::<InnerNode4<Box<[u8]>, LinkedLeafValue<Box<[u8]>, String, 16>, 16>>()
        .unwrap();

    {
        let root = new_root.read();

        assert_eq!(root.header().read_prefix(), &[1, 2]);
        assert!(root.lookup_child(5).is_some());
        assert_eq!(root.lookup_child(3), Some(first_leaf.to_opaque()));
        assert_eq!(root.lookup_child(1), None);
    }

    let leaf_ptr =
        unsafe { search_unchecked(new_root.to_opaque(), [1, 2, 5, 6].as_ref()).unwrap() };
    assert_eq!(leaf_ptr.read().value_ref().value_ref(), &"1256");

    let leaf_ptr =
        unsafe { search_unchecked(new_root.to_opaque(), [1, 2, 3, 4].as_ref()).unwrap() };
    assert_eq!(&leaf_ptr.read().value_ref().value_ref(), &"1234");

    assert!(unsafe { search_unchecked(new_root.to_opaque(), [1, 2, 5, 7].as_ref()).is_none() });
    assert!(unsafe { search_unchecked(new_root.to_opaque(), [1, 2, 3, 5].as_ref()).is_none() });

    unsafe { deallocate_tree(new_root.to_opaque(), &Global) };
}

#[test]
fn insert_into_left_skewed_tree_deallocate() {
    const KEY_LENGTH_LIMIT: usize = cfg_select! {
        miri => 16,
        _ => u8::MAX as usize,
    };

    let mut keys = generate_keys_skewed(KEY_LENGTH_LIMIT);
    let mut current_root: LinkedOpaqueNodePtr<Box<[u8]>, usize, 16> =
        NodePtr::allocate_node_ptr(LeafNode::with_no_siblings(keys.next().unwrap(), 0), &Global)
            .to_opaque();

    for (idx, key) in keys.enumerate() {
        current_root = unsafe {
            insert_unchecked(current_root, key, idx + 1)
                .unwrap()
                .new_root
        };
    }

    for (value, key) in generate_keys_skewed(KEY_LENGTH_LIMIT).enumerate() {
        let search_result = unsafe { search_unchecked(current_root, &key) };

        assert_eq!(
            *search_result.unwrap().read().value_ref().value_ref(),
            value
        );
    }

    unsafe { deallocate_tree(current_root, &Global) };
}

#[test]
fn insert_prefix_key_errors() {
    let first_leaf: NodePtr<16, LinkedLeafNode<Box<[u8]>, String, 16>> = NodePtr::allocate_node_ptr(
        LeafNode::<Box<[u8]>, _, 16>::with_no_siblings(Box::from([1, 2, 3, 4]), "1234".to_string()),
        &Global,
    );

    let tree = first_leaf.to_opaque();
    let result = unsafe { insert_unchecked(tree, Box::from([1, 2]), "12".to_string()) };

    assert_eq!(
        result.unwrap_err(),
        InsertPrefixError {
            byte_repr: Box::from([1, 2])
        }
    );

    unsafe {
        deallocate_tree(tree, &Global);
    }
}

#[test]
fn insert_prefix_key_with_existing_prefix_errors() {
    let first_leaf: NodePtr<16, LinkedLeafNode<Box<[u8]>, String, 16>> = NodePtr::allocate_node_ptr(
        LeafNode::<Box<[u8]>, _, 16>::with_no_siblings(Box::from([1, 2]), "12".to_string()),
        &Global,
    );

    let tree = first_leaf.to_opaque();
    let result = unsafe { insert_unchecked(tree, Box::from([1, 2, 3, 4]), "1234".to_string()) };

    assert_eq!(
        result.unwrap_err(),
        InsertPrefixError {
            byte_repr: Box::from([1, 2, 3, 4])
        }
    );

    unsafe {
        deallocate_tree(tree, &Global);
    }
}

#[test]
fn insert_key_with_long_prefix_then_split() {
    let first_leaf: NodePtr<16, LinkedLeafNode<Box<[u8]>, i32, 16>> = NodePtr::allocate_node_ptr(
        LeafNode::<Box<[u8]>, _, 16>::with_no_siblings(
            Box::from([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 255]),
            0,
        ),
        &Global,
    );

    let mut tree = first_leaf.to_opaque();
    tree = unsafe {
        insert_unchecked(tree, Box::from([1, 1, 1, 1, 1, 1, 1, 1, 1, 255]), 1)
            .unwrap()
            .new_root
    };

    tree = unsafe {
        insert_unchecked(tree, Box::from([1, 1, 255]), 2)
            .unwrap()
            .new_root
    };

    let leaf_ptr =
        unsafe { search_unchecked(tree, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 255].as_ref()).unwrap() };
    assert_eq!(leaf_ptr.read().value_ref().value_ref(), &0);

    let leaf_ptr =
        unsafe { search_unchecked(tree, [1, 1, 1, 1, 1, 1, 1, 1, 1, 255].as_ref()).unwrap() };
    assert_eq!(leaf_ptr.read().value_ref().value_ref(), &1);

    let leaf_ptr = unsafe { search_unchecked(tree, [1, 1, 255].as_ref()).unwrap() };
    assert_eq!(leaf_ptr.read().value_ref().value_ref(), &2);

    unsafe {
        deallocate_tree(tree, &Global);
    }
}

#[test]
fn insert_split_prefix_at_implicit_byte() {
    const KEYS: [[u8; 12]; 3] = [
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 51],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0],
    ];

    let mut keys = KEYS.iter().map(|k| Box::<[u8]>::from(&k[..]));

    let mut current_root: LinkedOpaqueNodePtr<Box<[u8]>, usize, 16> =
        NodePtr::allocate_node_ptr(LeafNode::with_no_siblings(keys.next().unwrap(), 0), &Global)
            .to_opaque();

    for (idx, key) in keys.enumerate() {
        current_root = unsafe {
            insert_unchecked(current_root, key, idx + 1)
                .unwrap()
                .new_root
        };
    }

    for (value, key) in KEYS.iter().map(|k| &k[..]).enumerate() {
        let search_result = unsafe { search_unchecked(current_root, key) };

        assert_eq!(
            search_result.unwrap().read().value_ref().value_ref(),
            &value
        );
    }

    unsafe { deallocate_tree(current_root, &Global) };
}

#[test]
fn insert_fails_new_key_prefix_of_existing_entry() {
    let mut current_root: LinkedOpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::allocate_node_ptr(
        LeafNode::with_no_siblings(Box::<[u8]>::from(&[1, 2, 3, 4][..]), 0),
        &Global,
    )
    .to_opaque();
    current_root = unsafe {
        insert_unchecked(current_root, Box::<[u8]>::from(&[5, 6, 7, 8, 9, 10][..]), 1)
            .unwrap()
            .new_root
    };

    let insert_result =
        unsafe { insert_unchecked(current_root, Box::<[u8]>::from(&[5, 6, 7, 8][..]), 2) };

    let insert_err =
        insert_result.expect_err("expected insert call to fail because key was prefix");
    assert_eq!(
        insert_err,
        InsertPrefixError {
            byte_repr: Box::<[u8]>::from(&[5, 6, 7, 8][..])
        }
    );

    unsafe { deallocate_tree(current_root, &Global) };
}

#[test]
fn insert_fails_existing_key_prefixed() {
    let mut current_root: LinkedOpaqueNodePtr<Box<[u8]>, i32, 16> = NodePtr::allocate_node_ptr(
        LeafNode::with_no_siblings(Box::<[u8]>::from(&[1, 2, 3, 4][..]), 0),
        &Global,
    )
    .to_opaque();
    current_root = unsafe {
        insert_unchecked(current_root, Box::<[u8]>::from(&[5, 6, 7, 8][..]), 1)
            .unwrap()
            .new_root
    };

    let insert_result =
        unsafe { insert_unchecked(current_root, Box::<[u8]>::from(&[5, 6, 7, 8, 9, 10][..]), 2) };

    let insert_err =
        insert_result.expect_err("expected insert call to fail because existing key was prefix");
    assert_eq!(
        insert_err,
        InsertPrefixError {
            byte_repr: Box::<[u8]>::from(&[5, 6, 7, 8, 9, 10][..])
        }
    );

    unsafe { deallocate_tree(current_root, &Global) };
}

#[test]
fn insert_existing_key_overwrite() {
    const ENTRIES: &[(&[u8], char)] = &[
        (&[1, 2, 3, 4, 5, 6], 'A'),
        (&[2, 4, 6, 8, 10, 12], 'B'),
        (&[1, 2, 3, 4, 7, 8], 'C'),
        (&[1, 2, 3, 4, 5, 9], 'D'),
    ];

    let entries_it = ENTRIES
        .iter()
        .copied()
        .map(|(key, value)| (Box::<[u8]>::from(key), value));

    let current_root: LinkedOpaqueNodePtr<Box<[u8]>, char, 16> =
        setup_tree_from_entries(entries_it);

    unsafe fn get_value<K, V: Copy, const PREFIX_LEN: usize>(
        n: NodePtr<PREFIX_LEN, LinkedLeafNode<K, V, PREFIX_LEN>>,
    ) -> V {
        unsafe { *n.as_ref().value_ref().value_ref() }
    }

    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 5, 6].as_ref()).unwrap()) },
        'A'
    );
    assert_eq!(
        unsafe {
            get_value(search_unchecked(current_root, [2, 4, 6, 8, 10, 12].as_ref()).unwrap())
        },
        'B'
    );
    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 7, 8].as_ref()).unwrap()) },
        'C'
    );
    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 5, 9].as_ref()).unwrap()) },
        'D'
    );

    let insert_result = unsafe {
        insert_unchecked(
            current_root,
            Box::<[u8]>::from(&[1, 2, 3, 4, 5, 9][..]),
            'W',
        )
        .unwrap()
    };
    assert_eq!(insert_result.new_root, current_root);
    assert_eq!(
        insert_result
            .leaf_placement
            .into_replaced_leaf()
            .unwrap()
            .value_ref()
            .value_ref(),
        &'D'
    );

    let insert_result = unsafe {
        insert_unchecked(
            current_root,
            Box::<[u8]>::from(&[1, 2, 3, 4, 7, 8][..]),
            'X',
        )
        .unwrap()
    };
    assert_eq!(insert_result.new_root, current_root);
    assert_eq!(
        insert_result
            .leaf_placement
            .into_replaced_leaf()
            .unwrap()
            .value_ref()
            .value_ref(),
        &'C'
    );

    let insert_result = unsafe {
        insert_unchecked(
            current_root,
            Box::<[u8]>::from(&[2, 4, 6, 8, 10, 12][..]),
            'Y',
        )
        .unwrap()
    };
    assert_eq!(insert_result.new_root, current_root);
    assert_eq!(
        insert_result
            .leaf_placement
            .into_replaced_leaf()
            .unwrap()
            .value_ref()
            .value_ref(),
        &'B'
    );

    let insert_result = unsafe {
        insert_unchecked(
            current_root,
            Box::<[u8]>::from(&[1, 2, 3, 4, 5, 6][..]),
            'Z',
        )
        .unwrap()
    };
    assert_eq!(insert_result.new_root, current_root);
    assert_eq!(
        insert_result
            .leaf_placement
            .into_replaced_leaf()
            .unwrap()
            .value_ref()
            .value_ref(),
        &'A'
    );

    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 5, 6].as_ref()).unwrap()) },
        'Z'
    );
    assert_eq!(
        unsafe {
            get_value(search_unchecked(current_root, [2, 4, 6, 8, 10, 12].as_ref()).unwrap())
        },
        'Y'
    );
    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 7, 8].as_ref()).unwrap()) },
        'X'
    );
    assert_eq!(
        unsafe { get_value(search_unchecked(current_root, [1, 2, 3, 4, 5, 9].as_ref()).unwrap()) },
        'W'
    );

    unsafe {
        deallocate_tree(current_root, &Global);
    }
}

#[test]
#[cfg(not(miri))]
fn insert_keys_with_long_shared_runs_small_prefix_len() {
    for seed in 1..=8 {
        insert_keys_with_long_shared_runs::<0>(seed);
        insert_keys_with_long_shared_runs::<1>(seed);
        insert_keys_with_long_shared_runs::<2>(seed);
        insert_keys_with_long_shared_runs::<4>(seed);
        insert_keys_with_long_shared_runs::<8>(seed);
        insert_keys_with_long_shared_runs::<16>(seed);
    }
}

/// Insert keys which share long runs of bytes into a tree with a small
/// `PREFIX_LEN`, so that most inner nodes have implicit prefix bytes that the
/// insert search skips. Uses both `try_insert` and `prefix_insert`, and checks
/// the result against a [`BTreeMap`] model.
#[cfg(not(miri))]
fn insert_keys_with_long_shared_runs<const PREFIX_LEN: usize>(seed: u64) {
    use rand::rngs::SmallRng;

    let mut rng = SmallRng::seed_from_u64(seed);
    let mut next = || rng.next_u64();

    let base: Vec<u8> = repeat_with(|| (next() % 3) as u8).take(48).collect();
    let mut tree = TreeMap::<Box<[u8]>, usize, PREFIX_LEN>::with_prefix_len();
    let mut model = BTreeMap::<Box<[u8]>, usize>::new();
    let mut keys: Vec<Box<[u8]>> = Vec::new();

    for value in 0..100 {
        // Derive the new key from the base or a previous key, so that keys share
        // long runs and differ at random depths
        let mut key: Vec<u8> = if keys.is_empty() || next() % 4 == 0 {
            base.clone()
        } else {
            keys[next() as usize % keys.len()].to_vec()
        };
        let num_edits = 1 + next() % 2;
        for _ in 0..num_edits {
            let idx = next() as usize % key.len();
            key[idx] = (next() % 3) as u8;
        }
        match next() % 16 {
            // Occasionally truncate or extend the key, to exercise the prefix errors
            0 => key.truncate(1 + (next() as usize % key.len())),
            1 => key.push((next() % 3) as u8),
            _ => {},
        }
        let key: Box<[u8]> = key.into_boxed_slice();

        if next() % 4 == 0 {
            // `prefix_insert` removes all keys which are a prefix of the new key or the
            // other way around, then inserts the new key
            tree.prefix_insert(key.clone(), value);
            model.retain(|existing, _| !(existing.starts_with(&key) || key.starts_with(existing)));
            model.insert(key.clone(), value);
            keys.push(key.clone());
            assert_eq!(
                tree.len(),
                model.len(),
                "length mismatch after prefix insert of {key:?}, PREFIX_LEN {PREFIX_LEN}, seed \
                 {seed}"
            );
        } else {
            let expect_prefix_error = model.keys().any(|existing| {
                existing != &key && (existing.starts_with(&key) || key.starts_with(existing))
            });

            match tree.try_insert(key.clone(), value) {
                Ok(old_value) => {
                    assert!(
                        !expect_prefix_error,
                        "expected prefix error for key {key:?}, PREFIX_LEN {PREFIX_LEN}, seed \
                         {seed}"
                    );
                    assert_eq!(old_value, model.insert(key.clone(), value));
                    keys.push(key.clone());
                },
                Err(_) => {
                    assert!(
                        expect_prefix_error,
                        "unexpected prefix error for key {key:?}, PREFIX_LEN {PREFIX_LEN}, seed \
                         {seed}"
                    );
                },
            }
        }

        WellFormedMapChecker::check(&tree).unwrap_or_else(|err| {
            panic!(
                "tree malformed after inserting {key:?}, PREFIX_LEN {PREFIX_LEN}, seed {seed}: \
                 {err}"
            )
        });
    }

    assert!(tree.iter().eq(model.iter()));
    for (key, value) in &model {
        assert_eq!(tree.get(key), Some(value));
    }
}
