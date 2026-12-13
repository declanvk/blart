//! A checker for the well-formedness of a [`TreeMap`], including the linked
//! list of leaves.

use alloc::vec::Vec;
use core::{alloc::Allocator, cmp::Ordering, marker::PhantomData};

use crate::{
    AsBytes, TreeMap,
    collections::map::linked_leaf::{LinkedLeafValue, LinkedOpaqueNodePtr},
    raw::{
        LeafNode, NodePtr,
        visitor::{MalformedTreeError, WellFormedTreeChecker, WellFormedTreeStats},
    },
};

/// A checker for a [`TreeMap`], which checks that the tree is well-formed.
///
/// In this context, well-formed means that in the tree:
///  1. there are no loops between nodes
///  2. every inner node has a number of children that is in range for the inner node type. For
///     example, `InnerNode16` has between 5 and 16 children.
///  3. the elements of the key (as part of inner node prefixes and child pointers) combine to match
///     the leaf node key prefix
///  4. the `previous` and `next` pointers that form a doubly-linked list of leaf nodes has no
///     loops, and the ordering of the leaves in the list is equal to the ordering of the leaves
///     when sorted by key. The linked list should also be properly terminated with `previous =
///     None` at the start and `next = None` at the end.
///
/// #1 to #3 are checked by [`WellFormedTreeChecker`], then #4 is checked using the
/// leaves it found, in key order.
///
/// This checker will only return a single issue at a time. A tree is only
/// "well-formed" (by the definition given above) if the checker returns
/// `Ok(())`.
#[derive(Debug)]
pub struct WellFormedMapChecker<K, V, const PREFIX_LEN: usize> {
    _marker: PhantomData<fn() -> (K, V)>,
}

/// The error type of [`WellFormedMapChecker`], where the leaf values are linked
/// together.
type LinkedMalformedTreeError<K, V, const PREFIX_LEN: usize> =
    MalformedTreeError<K, LinkedLeafValue<K, V, PREFIX_LEN>, PREFIX_LEN>;

impl<K, V, const PREFIX_LEN: usize> WellFormedMapChecker<K, V, PREFIX_LEN>
where
    K: AsBytes,
{
    /// Traverse the given tree and check that it is well-formed. Returns the
    /// number of nodes in the tree.
    ///
    /// # Errors
    ///  - Returns an error if the given tree is not well-formed.
    pub fn check<A: Allocator>(
        tree: &TreeMap<K, V, PREFIX_LEN, A>,
    ) -> Result<WellFormedTreeStats, LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        Self::check_inner(tree, true)
    }

    /// Traverse the given tree and check that it is well-formed, without calling
    /// [`AsBytes::as_bytes`]. Returns the number of nodes in the tree.
    ///
    /// This checks #1, #2, and the linked list part of #4 from the
    /// [`WellFormedMapChecker`] docs, but it skips #3 and the parts of #4 that require calling
    /// `as_bytes`.
    ///
    /// The purpose of this version is to check trees whose key may have an implementation of
    /// `AsBytes` which is adversarial (not deterministic, see the [`AsBytes`] docs).
    ///
    /// # Errors
    ///  - Returns an error if the given tree is not structurally well-formed.
    pub fn check_without_ordering<A: Allocator>(
        tree: &TreeMap<K, V, PREFIX_LEN, A>,
    ) -> Result<WellFormedTreeStats, LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        Self::check_inner(tree, false)
    }

    fn check_inner<A: Allocator>(
        tree: &TreeMap<K, V, PREFIX_LEN, A>,
        check_keys: bool,
    ) -> Result<WellFormedTreeStats, LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        tree.state
            .as_ref()
            .map(|state| {
                // SAFETY: Since we get a reference to the TreeMap, we know no
                // mutation can happen to any of the nodes
                unsafe { Self::check_tree_inner(state.root, check_keys) }
            })
            .unwrap_or_else(|| {
                if tree.is_empty() {
                    Ok(WellFormedTreeStats::default())
                } else {
                    Err(MalformedTreeError::EmptyTreeWithLen)
                }
            })
    }

    /// Traverse the given tree and check that it is well-formed. Returns the
    /// number of nodes in the tree. `check_keys` controls whether to run the
    /// checks that call [`AsBytes::as_bytes`].
    ///
    /// # Safety
    ///  - For the duration of this function, the given node and all its children nodes must not be
    ///    mutated.
    unsafe fn check_tree_inner(
        tree: LinkedOpaqueNodePtr<K, V, PREFIX_LEN>,
        check_keys: bool,
    ) -> Result<WellFormedTreeStats, LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        // SAFETY: Covered by function safety doc
        let (stats, leaves) = unsafe { WellFormedTreeChecker::check_tree_inner(tree, check_keys) }?;

        if check_keys {
            Self::verify_leaf_sibling_order(&leaves)?;
        }
        Self::verify_leaves_linked_list(&leaves, check_keys)?;

        Ok(stats)
    }

    /// Check that the `previous` sibling of each leaf has a smaller key and the
    /// `next` sibling has a larger key.
    fn verify_leaf_sibling_order(
        leaves: &[NodePtr<
            PREFIX_LEN,
            LeafNode<K, LinkedLeafValue<K, V, PREFIX_LEN>, PREFIX_LEN>,
        >],
    ) -> Result<(), LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        for leaf_ptr in leaves {
            let leaf = leaf_ptr.read();

            for (sibling_ptr, expected_order) in [
                (leaf.value_ref().previous, Ordering::Less),
                (leaf.value_ref().next, Ordering::Greater),
            ] {
                let Some(sibling_ptr) = sibling_ptr else {
                    continue;
                };
                let sibling = sibling_ptr.read();
                let sibling_order = sibling.key_ref().as_bytes().cmp(leaf.key_ref().as_bytes());
                if sibling_order != expected_order {
                    return Err(MalformedTreeError::LeafSiblingWrongOrder {
                        sibling_key: sibling.key_ref().as_bytes().to_vec(),
                        leaf_key: leaf.key_ref().as_bytes().to_vec(),
                        expected_order,
                        actual_order: sibling_order,
                    });
                }
            }
        }

        Ok(())
    }

    /// Check that the `previous` and `next` links of each leaf point to the
    /// leaves just before and after it, in key order.
    fn verify_leaves_linked_list(
        leaves: &[NodePtr<
            PREFIX_LEN,
            LeafNode<K, LinkedLeafValue<K, V, PREFIX_LEN>, PREFIX_LEN>,
        >],
        check_keys: bool,
    ) -> Result<(), LinkedMalformedTreeError<K, V, PREFIX_LEN>> {
        for (idx, leaf_ptr) in leaves.iter().enumerate() {
            let leaf = leaf_ptr.read();

            let expected_previous = idx.checked_sub(1).map(|idx| leaves[idx]);
            let expected_next = leaves.get(idx + 1).copied();

            if leaf.value_ref().previous != expected_previous
                || leaf.value_ref().next != expected_next
            {
                return Err(MalformedTreeError::WrongSiblingLinks {
                    leaf_key: if check_keys {
                        leaf.key_ref().as_bytes().to_vec()
                    } else {
                        Vec::new()
                    },
                    expected_previous,
                    expected_next,
                    actual_previous: leaf.value_ref().previous,
                    actual_next: leaf.value_ref().next,
                });
            }
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use alloc::ffi::CString;

    use super::*;

    #[test]
    fn check_well_formed_tree_long_prefix() {
        let mut tree: TreeMap<CString, i32> = TreeMap::new();
        tree.insert(CString::new("1").unwrap(), 1);
        tree.insert(CString::new("2XX1XXXXXXXXXXXXXXXXXXXXXX1").unwrap(), 2);
        tree.insert(CString::new("2XX1XXXXXXXXXXXXXXXXXXXXXX2").unwrap(), 3);
        tree.insert(CString::new("2XX2").unwrap(), 4);

        assert_eq!(WellFormedMapChecker::check(&tree).unwrap().total_nodes(), 7);
    }

    #[test]
    fn check_structure_ignores_inconsistent_keys() {
        use core::cell::Cell;

        use crate::AsBytes;

        /// Returns `alt` once `flipped` is set
        struct FlipKey {
            normal: [u8; 2],
            alt: [u8; 2],
            flipped: Cell<bool>,
        }

        impl AsBytes for FlipKey {
            fn as_bytes(&self) -> &[u8] {
                if self.flipped.get() {
                    &self.alt
                } else {
                    &self.normal
                }
            }
        }

        let mut tree: TreeMap<FlipKey, u32> = TreeMap::new();
        for (i, (normal, alt)) in [([1, 1], [1, 1]), ([1, 2], [9, 9]), ([2, 0], [2, 0])]
            .into_iter()
            .enumerate()
        {
            tree.try_insert(
                FlipKey {
                    normal,
                    alt,
                    flipped: Cell::new(false),
                },
                i as u32,
            )
            .unwrap();
        }
        assert!(WellFormedMapChecker::check(&tree).is_ok());

        for key in tree.keys() {
            key.flipped.set(true);
        }

        assert!(matches!(
            WellFormedMapChecker::check(&tree),
            Err(MalformedTreeError::PrefixMismatch { .. })
        ));
        let stats = WellFormedMapChecker::check_without_ordering(&tree).unwrap();
        assert_eq!(stats.num_leaf, 3);
        assert_eq!(stats.num_inner, 2);
    }

    #[test]
    fn check_tree_with_wrong_sibling_links() {
        let mut tree: TreeMap<[u8; 1], i32> = TreeMap::new();
        for key in 0..3u8 {
            tree.insert([key], key as i32);
        }
        assert!(WellFormedMapChecker::check(&tree).is_ok());

        // SAFETY: There is no concurrent modification of the tree
        let min_leaf = unsafe { crate::raw::minimum_unchecked(tree.state.as_ref().unwrap().root) };
        // SAFETY: No other reference to the leaf exists during this access
        let original_next = unsafe { min_leaf.as_mut() }.value_mut().next.take();

        let check_result = WellFormedMapChecker::check(&tree).expect_err("the link was broken");
        match check_result {
            MalformedTreeError::WrongSiblingLinks {
                leaf_key,
                expected_previous,
                expected_next,
                actual_previous,
                actual_next,
            } => {
                assert_eq!(leaf_key, [0]);
                assert_eq!(expected_previous, None);
                assert_eq!(actual_previous, None);
                assert_eq!(expected_next, original_next);
                assert_eq!(actual_next, None);
            },
            _ => panic!("expected a WrongSiblingLinks error, got {check_result:?}"),
        }
        assert!(matches!(
            WellFormedMapChecker::check_without_ordering(&tree),
            Err(MalformedTreeError::WrongSiblingLinks { .. })
        ));

        // Restore the link, so the tree can be dropped
        // SAFETY: No other reference to the leaf exists during this access
        unsafe { min_leaf.as_mut() }.value_mut().next = original_next;
        assert!(WellFormedMapChecker::check(&tree).is_ok());
    }

    #[test]
    fn regression_f6bb5074fb3b5e5095419eb2b6f980140547a146() {
        // [
        //     TryInsertMany(
        //         [],
        //         255,
        //     ),
        // ]

        let mut tree = TreeMap::new();
        for suffix in 0..=255u8 {
            tree.insert([suffix], suffix as i32);
        }

        let _ = WellFormedMapChecker::check(&tree).unwrap();
    }
}
