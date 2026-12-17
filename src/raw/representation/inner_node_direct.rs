#[cfg(feature = "nightly")]
use core::simd::{cmp::SimdPartialEq, usizex64};
use core::{fmt, iter::FusedIterator};

use crate::raw::{
    ChildEdge, ConcreteInnerNodePtr, Header, InnerNode, InnerNode48, InnerNodeCommon,
    InnerNodeIndirect, InnerNodeSorted, Node, NodeType, OpaqueNodePtr, Sibling,
    match_concrete_node_ptr, representation::assert_valid_range_bounds,
};

/// Inner node that stores up to 256 children, where lookup is performed by
/// indexing with key byte.
#[repr(C, align(8))]
pub struct InnerNodeDirect<K, V, const PREFIX_LEN: usize> {
    /// The common node fields.
    header: Header<PREFIX_LEN>,
    /// An array that directly maps a key byte (as index) to a child node.
    child_pointers: [Option<OpaqueNodePtr<K, V, PREFIX_LEN>>; 256],
}

impl<K, V, const PREFIX_LEN: usize, const OTHER_SIZE: usize>
    From<&InnerNodeSorted<K, V, PREFIX_LEN, OTHER_SIZE>> for InnerNodeDirect<K, V, PREFIX_LEN>
{
    fn from(value: &InnerNodeSorted<K, V, PREFIX_LEN, OTHER_SIZE>) -> Self {
        let header = value.header().clone();
        let mut child_pointers = [None; 256];
        for (key_fragment, child_pointer) in value.inner_iter() {
            child_pointers[usize::from(key_fragment)] = Some(child_pointer);
        }

        InnerNodeDirect {
            header,
            child_pointers,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, const OTHER_SIZE: usize>
    From<&InnerNodeIndirect<K, V, PREFIX_LEN, OTHER_SIZE>> for InnerNodeDirect<K, V, PREFIX_LEN>
{
    fn from(value: &InnerNodeIndirect<K, V, PREFIX_LEN, OTHER_SIZE>) -> Self {
        let header = value.header().clone();
        let mut child_pointers = [None; 256];
        for (key_fragment, child_pointer) in value.iter() {
            child_pointers[usize::from(key_fragment)] = Some(child_pointer);
        }

        InnerNodeDirect {
            header,
            child_pointers,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize> fmt::Debug for InnerNodeDirect<K, V, PREFIX_LEN> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InnerNodeDirect")
            .field("header", &self.header)
            .field("child_pointers", &self.child_pointers)
            .finish()
    }
}

impl<K, V, const PREFIX_LEN: usize> Clone for InnerNodeDirect<K, V, PREFIX_LEN> {
    fn clone(&self) -> Self {
        Self {
            header: self.header.clone(),
            child_pointers: self.child_pointers,
        }
    }
}

// SAFETY: `InnerNodeDirect` is `repr(C)` and has a `Header` as the first field
unsafe impl<K, V, const PREFIX_LEN: usize> InnerNodeCommon<K, V, PREFIX_LEN>
    for InnerNodeDirect<K, V, PREFIX_LEN>
{
    unsafe fn from_header(mut header: Header<PREFIX_LEN>) -> Self {
        header.reset_num_children();
        Self {
            header,
            child_pointers: [None; 256],
        }
    }

    fn header(&self) -> &Header<PREFIX_LEN> {
        &self.header
    }

    fn lookup_child(&self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>> {
        self.child_pointers[usize::from(key_fragment)]
    }

    fn write_child(&mut self, key_fragment: u8, child_pointer: OpaqueNodePtr<K, V, PREFIX_LEN>) {
        let key_fragment_idx = usize::from(key_fragment);
        let existing_pointer = self.child_pointers[key_fragment_idx];
        self.child_pointers[key_fragment_idx] = Some(child_pointer);
        if existing_pointer.is_none() {
            self.header.inc_num_children();
        }
    }

    unsafe fn dealloc_prepare(&mut self) {
        // Instead of compacting the present child pointers to the front of the array, we're just
        // tracking the the range of children left to process as `0..dealloc_cursor`. Then in
        // `pop_child` or `pop_inner_child` we can scan downward starting from `dealloc_cursor` and
        // updating it when we find a hit.
        //
        // SAFETY: The caller requirements of `set_dealloc_cursor` are covered by the caller
        // requirements of `dealloc_prepare`.
        unsafe {
            self.header.set_dealloc_cursor(self.child_pointers.len());
        }
    }

    unsafe fn write_backup_slot(&mut self, node_ptr: OpaqueNodePtr<K, V, PREFIX_LEN>) {
        // PANIC SAFETY: we know this array has size 256, so there is a `last` element.
        //
        // Also, the last slot is free: by caller requirement `pop_child` or `pop_inner_child` has
        // returned a child, so the dealloc cursor is at most 255. Those functions only read slots
        // below the cursor, so they never read the last slot again. That slot was either empty, or
        // held a child which has already been returned or discarded.
        *self.child_pointers.last_mut().unwrap() = Some(node_ptr);
    }

    unsafe fn read_backup_slot(&self) -> OpaqueNodePtr<K, V, PREFIX_LEN> {
        // PANIC SAFETY:
        //  1. we know this array has size 256, so there is a `last` element
        //  2. caller requirements mean that `write_backup_slot`, `dealloc_prepare`, and `pop_child`
        //     (or `pop_inner_child`) have all been called before this function. That means that
        //     there is an occupied slot at the end, and that it was written by `write_backup_slot`.
        self.child_pointers.last().unwrap().unwrap()
    }

    unsafe fn pop_child(&mut self) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>> {
        self.header.num_children().checked_sub(1)?;
        self.header.dec_num_children();

        // SAFETY: `set_dealloc_cursor` was already called in `dealloc_prepare`
        let mut cursor = unsafe { self.header.dealloc_cursor() };
        loop {
            // PANIC SAFETY: `num_children` was greater than zero, and all children that have not
            // been popped are in the slots `[0, cursor)` (see `dealloc_prepare`). So there is an
            // occupied slot below `cursor` and this loop finds it before `cursor` reaches 0.
            cursor -= 1;
            if let Some(child) = self.child_pointers[cursor] {
                // SAFETY: The caller requirements of `set_dealloc_cursor` are covered by the caller
                // requirements of `dealloc_prepare`, which must have already been called.
                unsafe { self.header.set_dealloc_cursor(cursor) };
                return Some(child);
            }
        }
    }

    #[inline]
    unsafe fn pop_inner_child(&mut self) -> Option<ConcreteInnerNodePtr<K, V, PREFIX_LEN>> {
        // The default implementation of this function is a `loop` wrapped around `pop_child` which
        // filters out leaf node children. This override combines the logic so that we skip the leaf
        // node children as we iterate through the child list.

        // SAFETY: `set_dealloc_cursor` was already called in `dealloc_prepare`
        let mut cursor = unsafe { self.header.dealloc_cursor() };
        while cursor > 0 {
            cursor -= 1;
            if let Some(child) = self.child_pointers[cursor] {
                match_concrete_node_ptr!(match (child.to_node_ptr()) {
                    InnerNode(inner_node_ptr) => {
                        // SAFETY: The caller requirements of `set_dealloc_cursor` are covered by
                        // the caller requirements of `dealloc_prepare`, which must have already
                        // been called.
                        unsafe {
                            self.header.set_dealloc_cursor(cursor);
                        }
                        return Some(inner_node_ptr.into());
                    },
                    LeafNode(_leaf_node_ptr) => {},
                });
            }
        }
        // SAFETY: The caller requirements of `set_dealloc_cursor` are covered by the caller
        // requirements of `dealloc_prepare`, which must have already been called.
        unsafe {
            self.header.set_dealloc_cursor(0);
        }
        None
    }

    fn remove_child(&mut self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>> {
        let removed_child = self.child_pointers[usize::from(key_fragment)].take();

        if removed_child.is_some() {
            self.header.dec_num_children();
        }

        removed_child
    }

    fn iter(&self) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator {
        self.child_pointers
            .iter()
            .enumerate()
            .filter_map(|(key, node)| node.map(|node| (key as u8, node)))
    }

    fn range(
        &self,
        bound: impl core::ops::RangeBounds<u8>,
    ) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator {
        assert_valid_range_bounds(&bound);

        let start = bound.start_bound().map(|val| usize::from(*val));
        let key_offset = match bound.start_bound() {
            core::ops::Bound::Included(val) => *val,
            core::ops::Bound::Excluded(val) => val.saturating_add(1),
            core::ops::Bound::Unbounded => 0,
        };
        let end = bound.end_bound().map(|val| usize::from(*val));

        self.child_pointers[(start, end)]
            .iter()
            .enumerate()
            .filter_map(move |(key, child)| {
                child.map(|child| ((key as u8).saturating_add(key_offset), child))
            })
    }

    #[cfg_attr(all(test, feature = "nightly"), mutants::skip)]
    fn min(&self) -> ChildEdge<K, V, PREFIX_LEN> {
        cfg_select! {
            feature = "nightly" => {
                let child_pointers =
                    OpaqueNodePtr::transmute_child_pointers_to_usize(&self.child_pointers);
                let empty = usizex64::splat(0);
                let r0 = usizex64::from_array(child_pointers[0..64].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r1 = usizex64::from_array(child_pointers[64..128].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r2 = usizex64::from_array(child_pointers[128..192].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r3 = usizex64::from_array(child_pointers[192..256].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();

                let key = if r0 != u64::MAX {
                    r0.trailing_ones()
                } else if r1 != u64::MAX {
                    r1.trailing_ones() + 64
                } else if r2 != u64::MAX {
                    r2.trailing_ones() + 128
                } else {
                    r3.trailing_ones() + 192
                } as usize;

                unsafe {
                    // SAFETY: key can be at up to 256, but we know that we have
                    // at least one inner child, it's guarantee to be in bounds
                    core::hint::assert_unchecked(key < self.child_pointers.len());
                }

                // SAFETY: Covered by the containing function
                (key as u8, unsafe {
                    self.child_pointers[key].unwrap_unchecked()
                })
            },
            _ => {
                for (key, child_pointer) in self.child_pointers.iter().enumerate() {
                    match child_pointer {
                        Some(child_pointer) => return (key as u8, *child_pointer),
                        None => continue,
                    }
                }
                unreachable!("inner node must have non-zero number of children");
            },
        }
    }

    #[cfg_attr(all(test, feature = "nightly"), mutants::skip)]
    fn max(&self) -> ChildEdge<K, V, PREFIX_LEN> {
        cfg_select! {
            feature = "nightly" => {
                let child_pointers =
                    OpaqueNodePtr::transmute_child_pointers_to_usize(&self.child_pointers);
                let empty = usizex64::splat(0);
                let r0 = usizex64::from_array(child_pointers[0..64].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r1 = usizex64::from_array(child_pointers[64..128].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r2 = usizex64::from_array(child_pointers[128..192].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();
                let r3 = usizex64::from_array(child_pointers[192..256].try_into().unwrap())
                    .simd_eq(empty)
                    .to_bitmask();

                let key = if r3 != u64::MAX {
                    255 - r3.leading_ones()
                } else if r2 != u64::MAX {
                    191 - r2.leading_ones()
                } else if r1 != u64::MAX {
                    127 - r1.leading_ones()
                } else {
                    // SAFETY: This subtraction can't fail, because we know that
                    // we have at least one child, so the number of leading ones
                    // in this last case is <= 63
                    63 - r0.leading_ones()
                } as usize;

                unsafe {
                    // SAFETY: idx can be at up to 255, so it's in bounds
                    core::hint::assert_unchecked(key < self.child_pointers.len());
                }

                // SAFETY: covered by the containing function
                (key as u8, unsafe {
                    self.child_pointers[key].unwrap_unchecked()
                })
            },
            _ => {
                for (key, child_pointer) in self.child_pointers.iter().enumerate().rev() {
                    match child_pointer {
                        Some(child_pointer) => return (key as u8, *child_pointer),
                        None => continue,
                    }
                }
                unreachable!("inner node must have non-zero number of children");
            },
        }
    }

    fn nearest_sibling(&self, new_leaf_key_byte: u8) -> Sibling<K, V, PREFIX_LEN> {
        let Some(sib) = (1..=u8::MAX).find_map(|distance| {
            new_leaf_key_byte
                .checked_add(distance)
                .and_then(|key_byte| self.lookup_child(key_byte))
                .map(Sibling::Next)
                .or_else(|| {
                    new_leaf_key_byte
                        .checked_sub(distance)
                        .and_then(|key_byte| self.lookup_child(key_byte))
                        .map(Sibling::Previous)
                })
        }) else {
            panic!("Inner node has no child other than key byte [{new_leaf_key_byte}]")
        };

        sib
    }
}

impl<K, V, const PREFIX_LEN: usize> Node<PREFIX_LEN> for InnerNodeDirect<K, V, PREFIX_LEN> {
    type Key = K;
    type Value = V;

    const TYPE: NodeType = NodeType::Node256;
}

impl<K, V, const PREFIX_LEN: usize> InnerNode<PREFIX_LEN> for InnerNodeDirect<K, V, PREFIX_LEN> {
    type GrownNode = Self;
    type ShrunkNode = InnerNode48<K, V, PREFIX_LEN>;

    fn grow(&self) -> Self::GrownNode {
        panic!("unable to grow a Node256, something went wrong!")
    }

    fn shrink(&self) -> Self::ShrunkNode {
        self.into()
    }
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec::Vec};
    use core::ops::{Bound, RangeBounds};

    use super::*;
    use crate::raw::{
        LeafNode, NodePtr,
        representation::tests::{
            FixtureReturn, SiblingKey, inner_node_backup_slot_test, inner_node_min_max_test,
            inner_node_nearest_sibling_test, inner_node_pop_child_test,
            inner_node_pop_inner_child_test, inner_node_remove_child_test, inner_node_shrink_test,
            inner_node_write_child_test, nearest_sibling_keys,
        },
    };

    #[test]
    fn lookup() {
        let mut l1 = LeafNode::new(Box::from([]), ());
        let mut l2 = LeafNode::new(Box::from([]), ());
        let mut l3 = LeafNode::new(Box::from([]), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n = InnerNodeDirect::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (1, l1_ptr),
            (123, l2_ptr),
        );
        n.write_child(3, l3_ptr);

        assert_eq!(n.lookup_child(123), Some(l2_ptr));
    }

    #[test]
    fn write_child() {
        inner_node_write_child_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(256)
    }

    #[test]
    fn remove_child() {
        inner_node_remove_child_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(256)
    }

    #[test]
    fn pop_child() {
        inner_node_pop_child_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>();
    }

    #[test]
    fn backup_slot() {
        inner_node_backup_slot_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>();
    }

    #[test]
    fn pop_inner_child() {
        inner_node_pop_inner_child_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>();
    }

    #[test]
    #[should_panic = "unable to grow a Node256, something went wrong!"]
    fn grow() {
        let mut leaf = LeafNode::<Box<[u8]>, (), 16>::new(vec![].into(), ());
        let leaf_ptr = NodePtr::from(&mut leaf).to_opaque();
        let n = InnerNodeDirect::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );

        n.grow();
    }

    #[test]
    fn shrink() {
        inner_node_shrink_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(48);
    }

    #[test]
    #[should_panic = "Cannot shrink a InnerNodeDirect when it has more than 48 children. Currently \
                      has [49] children."]
    fn shrink_too_many_children_panic() {
        inner_node_shrink_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(49);
    }

    #[test]
    fn min_max() {
        inner_node_min_max_test::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(256);
    }

    #[test]
    fn nearest_sibling() {
        type Node = InnerNodeDirect<Box<[u8]>, (), 16>;

        inner_node_nearest_sibling_test::<16, Node>(&[10, 200]);
        inner_node_nearest_sibling_test::<16, Node>(&[3, 255, 0, 85]);
        inner_node_nearest_sibling_test::<16, Node>(&(0..=u8::MAX).step_by(2).collect::<Vec<_>>());
        inner_node_nearest_sibling_test::<16, Node>(&(0..=u8::MAX).collect::<Vec<_>>());
    }

    #[test]
    fn nearest_sibling_prefers_closest() {
        use SiblingKey::{Next, Previous};

        let queries = [0, 9, 10, 11, 104, 105, 106, 199, 200, 201, 255];
        let results =
            nearest_sibling_keys::<16, InnerNodeDirect<Box<[u8]>, (), 16>>(&[10, 200], queries);

        // When the next and previous children are equally distant, the next
        // child is preferred.
        assert_eq!(
            results,
            [
                Next(10),
                Next(10),
                Next(200),
                Previous(10),
                Previous(10),
                Next(200),
                Next(200),
                Next(200),
                Previous(10),
                Previous(200),
                Previous(200),
            ]
        );
    }

    fn fixture() -> FixtureReturn<InnerNodeDirect<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::new(vec![].into(), ());
        let mut l2 = LeafNode::new(vec![].into(), ());
        let mut l3 = LeafNode::new(vec![].into(), ());
        let mut l4 = LeafNode::new(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n256 = InnerNodeDirect::from_two_children(&[], 0, (3, l1_ptr), (255, l2_ptr));
        n256.write_child(0u8, l3_ptr);
        n256.write_child(85, l4_ptr);

        (n256, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = fixture();

        let mut iter = node.iter();

        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn iterate_rev() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = fixture();

        let mut iter = node.iter().rev();

        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn range_iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = fixture();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeDirect<K, V, PREFIX_LEN>,
            bound: impl RangeBounds<u8>,
            expected_pairs: [ChildEdge<K, V, PREFIX_LEN>; N],
        ) {
            let pairs = node.range(bound).collect::<Vec<_>>();
            assert_eq!(pairs, expected_pairs);
        }

        check(
            &node,
            (Bound::Included(0), Bound::Included(3)),
            [(0u8, l3_ptr), (3, l1_ptr)],
        );
        check(&node, (Bound::Excluded(0), Bound::Excluded(3)), []);
        check(
            &node,
            (Bound::Included(0), Bound::Included(0)),
            [(0u8, l3_ptr)],
        );
        check(
            &node,
            (Bound::Included(0), Bound::Included(255)),
            [(0u8, l3_ptr), (3, l1_ptr), (85, l4_ptr), (255, l2_ptr)],
        );
        check(
            &node,
            (Bound::Included(255), Bound::Included(255)),
            [(255, l2_ptr)],
        );
        check(&node, (Bound::Included(255), Bound::Excluded(255)), []);
        check(&node, (Bound::Excluded(255), Bound::Included(255)), []);
        check(
            &node,
            (Bound::Excluded(0), Bound::Excluded(255)),
            [(3, l1_ptr), (85, l4_ptr)],
        );
        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Unbounded),
            [(0u8, l3_ptr), (3, l1_ptr), (85, l4_ptr), (255, l2_ptr)],
        );
        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Included(86)),
            [(0u8, l3_ptr), (3, l1_ptr), (85, l4_ptr)],
        );
    }

    fn fixture_empty_edges() -> FixtureReturn<InnerNodeDirect<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::new(vec![].into(), ());
        let mut l2 = LeafNode::new(vec![].into(), ());
        let mut l3 = LeafNode::new(vec![].into(), ());
        let mut l4 = LeafNode::new(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n4 = InnerNodeDirect::from_two_children(&[], 0, (3, l1_ptr), (254, l2_ptr));
        n4.write_child(2u8, l3_ptr);
        n4.write_child(85, l4_ptr);

        (n4, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn range_iterate_boundary_conditions() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = fixture_empty_edges();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeDirect<K, V, PREFIX_LEN>,
            bound: impl RangeBounds<u8>,
            expected_pairs: [ChildEdge<K, V, PREFIX_LEN>; N],
        ) {
            let pairs = node.range(bound).collect::<Vec<_>>();
            assert_eq!(pairs, expected_pairs);
        }

        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Included(86)),
            [(2u8, l3_ptr), (3, l1_ptr), (85, l4_ptr)],
        );
        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Included(4)),
            [(2u8, l3_ptr), (3, l1_ptr)],
        );
        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Excluded(3)),
            [(2u8, l3_ptr)],
        );
        check(
            &node,
            (Bound::<u8>::Unbounded, Bound::Included(2)),
            [(2u8, l3_ptr)],
        );
        check(&node, (Bound::<u8>::Unbounded, Bound::Included(1)), []);
        check(&node, (Bound::<u8>::Unbounded, Bound::Included(0)), []);

        check(
            &node,
            (Bound::Included(1), Bound::<u8>::Unbounded),
            [(2u8, l3_ptr), (3, l1_ptr), (85, l4_ptr), (254, l2_ptr)],
        );
        check(
            &node,
            (Bound::Included(3), Bound::<u8>::Unbounded),
            [(3, l1_ptr), (85, l4_ptr), (254, l2_ptr)],
        );
        check(
            &node,
            (Bound::Excluded(84), Bound::<u8>::Unbounded),
            [(85, l4_ptr), (254, l2_ptr)],
        );
        check(
            &node,
            (Bound::Included(253), Bound::<u8>::Unbounded),
            [(254, l2_ptr)],
        );
        check(&node, (Bound::Included(255), Bound::<u8>::Unbounded), []);
    }

    #[test]
    #[should_panic = "range start and end are equal and excluded: (80)"]
    fn range_iterate_out_of_bounds_panic_both_excluded() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = fixture();

        let pairs = node
            .range((Bound::Excluded(80), Bound::Excluded(80)))
            .collect::<Vec<_>>();
        assert_eq!(pairs, &[]);
    }

    #[test]
    #[should_panic = "range start (80) is greater than range end (0)"]
    fn range_iterate_start_greater_than_end() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = fixture();

        let _pairs = node
            .range((Bound::Excluded(80), Bound::Included(0)))
            .collect::<Vec<_>>();
    }
}
