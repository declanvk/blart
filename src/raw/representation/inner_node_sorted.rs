#[cfg(feature = "nightly")]
use core::simd::{
    cmp::{SimdPartialEq, SimdPartialOrd},
    u8x16, u8x32,
};
use core::{
    fmt,
    iter::{Copied, FusedIterator, Zip},
    mem::{self, MaybeUninit},
    ops::{Bound, RangeBounds},
    slice::Iter,
};

use crate::raw::{
    ChildEdge, Header, InnerNode, InnerNode48, InnerNodeCommon, InnerNodeDirect, InnerNodeIndirect,
    LeafNode, Node, NodeType, OpaqueNodePtr, representation::assert_valid_range_bounds,
};

/// Where a write should happen inside the node
#[derive(Debug)]
enum WritePoint {
    /// In an already existing key fragment
    Existing(usize),
    /// As the last key fragment
    Last(usize),
    /// Shift the key fragments to the right
    Shift(usize),
}

/// Node type that has a compact representation for key bytes and children
/// pointers.
///
/// The "sorted" aspect describes how the key bytes are stored. Key byte lookup
/// is done via a linear search over an array, then using the index of a match
/// to grab the corresponding child pointer from a separate array.
#[repr(C, align(8))]
pub struct InnerNodeSorted<K, V, const PREFIX_LEN: usize, const SIZE: usize> {
    /// The common node fields.
    header: Header<PREFIX_LEN>,
    /// An array that contains single key bytes in the same index as the
    /// `child_pointers` array contains the matching child tree.
    ///
    /// This array will only be initialized for the first `header.num_children`
    /// values.
    keys: [u8; SIZE],
    /// An array that contains the child data.
    ///
    /// This array will only be initialized for the first `header.num_children`
    /// values.
    child_pointers: [MaybeUninit<OpaqueNodePtr<K, V, PREFIX_LEN>>; SIZE],
}

impl<K, V, const PREFIX_LEN: usize, const SIZE: usize> From<&InnerNodeDirect<K, V, PREFIX_LEN>>
    for InnerNodeSorted<K, V, PREFIX_LEN, SIZE>
{
    fn from(value: &InnerNodeDirect<K, V, PREFIX_LEN>) -> Self {
        assert!(
            value.header().num_children() <= SIZE,
            "Cannot shrink a InnerNodeDirect when it has more than {SIZE} children. Currently has \
             [{}] children.",
            value.header().num_children()
        );

        let header = value.header().clone();
        let mut keys = [u8::MAX; SIZE];
        let mut child_pointers = [MaybeUninit::uninit(); SIZE];

        for (idx, (key_byte, child_ptr)) in value.iter().enumerate() {
            keys[idx] = key_byte;
            child_pointers[idx].write(child_ptr);
        }

        Self {
            header,
            child_pointers,
            keys,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, const SIZE: usize, const OTHER_SIZE: usize>
    From<&InnerNodeIndirect<K, V, PREFIX_LEN, OTHER_SIZE>>
    for InnerNodeSorted<K, V, PREFIX_LEN, SIZE>
{
    fn from(value: &InnerNodeIndirect<K, V, PREFIX_LEN, OTHER_SIZE>) -> Self {
        assert!(
            value.header().num_children() <= SIZE,
            "Cannot shrink a InnerNodeIndirect when it has more than {SIZE} children. Currently \
             has [{}] children.",
            value.header().num_children()
        );

        let header = value.header().clone();
        let mut keys = [0; SIZE];
        let mut child_pointers = [MaybeUninit::uninit(); SIZE];

        for (idx, (key_byte, child_ptr)) in value.iter().enumerate() {
            keys[idx] = key_byte;
            child_pointers[idx].write(child_ptr);
        }

        Self {
            header,
            child_pointers,
            keys,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, const SIZE: usize> Clone
    for InnerNodeSorted<K, V, PREFIX_LEN, SIZE>
{
    fn clone(&self) -> Self {
        Self {
            header: self.header.clone(),
            keys: self.keys,
            child_pointers: self.child_pointers,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, const SIZE: usize> fmt::Debug
    for InnerNodeSorted<K, V, PREFIX_LEN, SIZE>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (keys, child_pointers) = self.initialized_portion();
        f.debug_struct("InnerNodeBlock")
            .field("SIZE", &SIZE)
            .field("header", &self.header)
            .field("keys", &keys)
            .field("child_pointers", &child_pointers)
            .finish()
    }
}

/// Iterator type for an [`InnerNodeSorted`]
pub type InnerNodeSortedIter<'a, K, V, const PREFIX_LEN: usize> =
    Zip<Copied<Iter<'a, u8>>, Copied<Iter<'a, OpaqueNodePtr<K, V, PREFIX_LEN>>>>;

impl<K, V, const PREFIX_LEN: usize, const SIZE: usize> InnerNodeSorted<K, V, PREFIX_LEN, SIZE> {
    /// Return the initialized portions of the keys and child pointer arrays.
    pub fn initialized_portion(&self) -> (&[u8], &[OpaqueNodePtr<K, V, PREFIX_LEN>]) {
        // SAFETY: The array prefix with length `header.num_children` is guaranteed to
        // be initialized
        unsafe {
            let num_children = self.header.num_children();
            core::hint::assert_unchecked(num_children <= self.keys.len());

            (
                self.keys.get_unchecked(0..num_children),
                self.child_pointers
                    .get_unchecked(0..num_children)
                    .assume_init_ref(),
            )
        }
    }

    /// Create a new node with the prefix from `header` and exactly two
    /// children, without checking their order.
    ///
    /// # Safety
    ///
    /// The key byte of `first` must be strictly less than the key byte of
    /// `second`.
    pub unsafe fn from_two_sorted_children_unchecked(
        header: Header<PREFIX_LEN>,
        first: ChildEdge<K, V, PREFIX_LEN>,
        second: ChildEdge<K, V, PREFIX_LEN>,
    ) -> Self {
        const {
            assert!(
                SIZE >= 2,
                "InnerNodeSorted must be able to hold at least two children"
            )
        };
        debug_assert!(
            first.0 < second.0,
            "children must be sorted by key byte and distinct"
        );

        // SAFETY: Only `write_child_unchecked` is called before the node is
        // returned, and the caller guarantees the two keys are sorted and
        // distinct, so the node is left with two children.
        let mut node = unsafe { Self::from_header(header) };
        // SAFETY: The node starts empty and `SIZE >= 2` (checked above), so both
        // writes are in bounds. The caller guarantees the keys are in order.
        unsafe {
            node.write_child_unchecked(first.0, first.1);
            node.write_child_unchecked(second.0, second.1);
        }
        node
    }

    /// Writes a child to the node without bounds check or order
    ///
    /// # Safety
    /// - This functions assumes that the write is gonna be inbound (i.e the check for a full node
    ///   is done previously to the call of this function)
    pub unsafe fn write_child_unchecked(
        &mut self,
        key_fragment: u8,
        child_pointer: OpaqueNodePtr<K, V, PREFIX_LEN>,
    ) {
        let idx = self.header.num_children();
        unsafe { self.write_child_at(idx, key_fragment, child_pointer) };
        self.header.inc_num_children();
    }

    /// Writes a child to the node without bounds check or order
    ///
    /// # Safety
    /// `idx` must be less than `SIZE` so that array accesses are in-bounds
    unsafe fn write_child_at(
        &mut self,
        idx: usize,
        key_fragment: u8,
        child_pointer: OpaqueNodePtr<K, V, PREFIX_LEN>,
    ) {
        unsafe {
            // SAFETY: The `assert_unchecked` and `get_unchecked*` are both covered by the
            // safety requirements of the caller.
            core::hint::assert_unchecked(idx < self.keys.len());
            *self.keys.get_unchecked_mut(idx) = key_fragment;
            self.child_pointers
                .get_unchecked_mut(idx)
                .write(child_pointer);
        }
    }

    /// Grows or shrinks the node
    fn change_block_size<const NEW_SIZE: usize>(
        &self,
    ) -> InnerNodeSorted<K, V, PREFIX_LEN, NEW_SIZE> {
        assert!(
            self.header.num_children() <= NEW_SIZE,
            "Cannot change InnerNodeSorted<{}> to size {} when it has more than {} children. \
             Currently has [{}] children.",
            SIZE,
            NEW_SIZE,
            NEW_SIZE,
            self.header.num_children()
        );

        let header = self.header.clone();
        let mut keys = [0; NEW_SIZE];
        let mut child_pointers = [MaybeUninit::uninit(); NEW_SIZE];
        let num_children = header.num_children();

        unsafe {
            // SAFETY: By construction the number of children in the header
            // is kept in sync with the number of children written in the node
            // and if this number exceeds the maximum len the node should have
            // already grown. So we know for a fact that that num_children <= node len
            core::hint::assert_unchecked(num_children <= self.keys.len());
            core::hint::assert_unchecked(num_children <= self.child_pointers.len());

            // SAFETY: When calling this function the NEW_SIZE, should fit the nodes.
            // We only need to be careful when shrinking the node, since when growing
            // NEW_SIZE >= SIZE.
            // This function is only called in a shrink case when a node is removed from
            // a node and the new current size fits in the NEW_SIZE
            core::hint::assert_unchecked(num_children <= keys.len());
            core::hint::assert_unchecked(num_children <= child_pointers.len());
        }

        keys[..num_children].copy_from_slice(&self.keys[..num_children]);
        child_pointers[..num_children].copy_from_slice(&self.child_pointers[..num_children]);

        InnerNodeSorted {
            header,
            keys,
            child_pointers,
        }
    }

    /// Get an iterator over the keys and values of the node
    pub(super) fn inner_iter(&self) -> InnerNodeSortedIter<'_, K, V, PREFIX_LEN> {
        let (keys, nodes) = self.initialized_portion();
        keys.iter().copied().zip(nodes.iter().copied())
    }

    #[inline]
    fn lookup_child_index(&self, key_fragment: u8) -> Option<usize> {
        cfg_select! {
            feature = "nightly" => {
                if SIZE == 16 || SIZE == 32 {
                    self.simd_lookup_child_index(key_fragment)
                } else {
                    self.default_lookup_child_index(key_fragment)
                }
            },
            _ => {
                // TODO(opt): possible optimization when we can't use SIMD is to try a
                // SWAR sort of thing using a bitmask of matches and taking the trailing zeros.
                // I tried it initially and it was faster on most workloads, but slower when
                // the normal loop would sotp after a few keys (common in dense trees and `retain`).
                self.default_lookup_child_index(key_fragment)
            },
        }
    }

    #[inline]
    fn default_lookup_child_index(&self, key_fragment: u8) -> Option<usize> {
        let (keys, _) = self.initialized_portion();
        for (child_index, key) in keys.iter().enumerate() {
            if key_fragment == *key {
                return Some(child_index);
            }
        }

        None
    }

    /// Compare `key_fragment` against all the initialized key bytes at once,
    /// returning a bitmask with bit `i` set if the comparison holds for
    /// `keys[i]`.
    ///
    /// If `less_than` is true, the comparison is `key_fragment < keys[i]`,
    /// otherwise it is `key_fragment == keys[i]`.
    ///
    /// # Panics
    ///  - Panics if `SIZE` is not 16 or 32.
    #[cfg(feature = "nightly")]
    #[cfg_attr(test, mutants::skip)]
    fn simd_key_bitmask(&self, key_fragment: u8, less_than: bool) -> u64 {
        let cmp = match SIZE {
            16 => {
                let keys = u8x16::from_slice(&self.keys);
                let splat = u8x16::splat(key_fragment);
                if less_than {
                    splat.simd_lt(keys).to_bitmask()
                } else {
                    splat.simd_eq(keys).to_bitmask()
                }
            },
            32 => {
                let keys = u8x32::from_slice(&self.keys);
                let splat = u8x32::splat(key_fragment);
                if less_than {
                    splat.simd_lt(keys).to_bitmask()
                } else {
                    splat.simd_eq(keys).to_bitmask()
                }
            },
            _ => unreachable!("SIMD key search is only implemented for SIZE 16 or 32"),
        };
        // `num_children <= SIZE <= 32`, so this shift cannot overflow
        let mask = (1u64 << self.header.num_children()) - 1;
        cmp & mask
    }

    #[cfg(feature = "nightly")]
    #[cfg_attr(test, mutants::skip)]
    fn simd_lookup_child_index(&self, key_fragment: u8) -> Option<usize> {
        let bitfield = self.simd_key_bitmask(key_fragment, false);
        if bitfield != 0 {
            Some(bitfield.trailing_zeros() as usize)
        } else {
            None
        }
    }

    #[inline]
    fn find_write_point(&self, key_fragment: u8) -> WritePoint {
        cfg_select! {
            feature = "nightly" => {
                if SIZE == 16 || SIZE == 32 {
                    self.simd_find_write_point(key_fragment)
                } else {
                    self.default_find_write_point(key_fragment)
                }
            },
            _ => self.default_find_write_point(key_fragment),
        }
    }

    #[cfg(feature = "nightly")]
    #[cfg_attr(test, mutants::skip)]
    fn simd_find_write_point(&self, key_fragment: u8) -> WritePoint {
        match self.simd_lookup_child_index(key_fragment) {
            Some(child_index) => WritePoint::Existing(child_index),
            None => {
                let bitfield = self.simd_key_bitmask(key_fragment, true);
                if bitfield != 0 {
                    WritePoint::Shift(bitfield.trailing_zeros() as usize)
                } else {
                    WritePoint::Last(self.header.num_children())
                }
            },
        }
    }

    #[inline]
    fn default_find_write_point(&self, key_fragment: u8) -> WritePoint {
        let (keys, _) = self.initialized_portion();

        let mut child_index = 0;
        for key in keys {
            if key_fragment < *key {
                return WritePoint::Shift(child_index);
            } else if key_fragment == *key {
                return WritePoint::Existing(child_index);
            }
            child_index += 1;
        }
        WritePoint::Last(child_index)
    }
}

// SAFETY: `InnerNodeSorted` is `repr(C)` and has a `Header` as the first field
unsafe impl<K, V, const PREFIX_LEN: usize, const SIZE: usize> InnerNodeCommon<K, V, PREFIX_LEN>
    for InnerNodeSorted<K, V, PREFIX_LEN, SIZE>
{
    unsafe fn from_header(mut header: Header<PREFIX_LEN>) -> Self {
        header.reset_num_children();
        Self {
            header,
            child_pointers: [MaybeUninit::uninit(); SIZE],
            keys: [0; SIZE],
        }
    }

    fn header(&self) -> &Header<PREFIX_LEN> {
        &self.header
    }

    fn lookup_child(&self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>> {
        let idx = self.lookup_child_index(key_fragment)?;
        unsafe {
            // SAFETY: If `idx` is out of bounds the node should already have grown
            // so it's safe to assume that `idx` is in bounds
            core::hint::assert_unchecked(idx < self.child_pointers.len());

            // SAFETY: The value at `child_index` is guaranteed to be initialized because
            // the `lookup_child_index` function will only search in the initialized portion
            // of the `child_pointers` array.
            Some(MaybeUninit::assume_init(self.child_pointers[idx]))
        }
    }

    fn write_child(&mut self, key_fragment: u8, child_pointer: OpaqueNodePtr<K, V, PREFIX_LEN>) {
        let num_children = self.header.num_children();
        let write_point = self.find_write_point(key_fragment);
        if !matches!(write_point, WritePoint::Existing(_)) {
            assert!(
                num_children < SIZE,
                "The number of children [{num_children}] must be smaller that [{SIZE}] so that \
                 there is at least one slot to insert the new child"
            );
        }
        let idx = match write_point {
            WritePoint::Existing(child_index) => child_index,
            WritePoint::Last(child_index) => {
                self.header.inc_num_children();
                child_index
            },
            WritePoint::Shift(child_index) => {
                unsafe {
                    // SAFETY: This is by construction, since the number of children
                    // is always <= maximum number of keys (children) that we can hold
                    core::hint::assert_unchecked(num_children <= self.keys.len());

                    // SAFETY: When we are shifting children, because a new minimum one
                    // is being inserted this guarantees to us that the index of insertion
                    // is < current number of children (because if it was >= we wouldn't
                    // need to shift the data)
                    core::hint::assert_unchecked(child_index < num_children);
                }
                self.keys
                    .copy_within(child_index..num_children, child_index + 1);
                self.child_pointers
                    .copy_within(child_index..num_children, child_index + 1);
                self.header.inc_num_children();
                child_index
            },
        };

        unsafe {
            // SAFETY: The guarantee that this node is not full is not part of the caller
            // requirements, so we need the assert above to check

            self.write_child_at(idx, key_fragment, child_pointer);
        }
    }

    fn remove_child(&mut self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>> {
        let child_index = self.lookup_child_index(key_fragment)?;
        let child_ptr = mem::replace(&mut self.child_pointers[child_index], MaybeUninit::uninit());

        // Copy all the child_pointer and key values in higher indices down by one.
        self.child_pointers
            .copy_within((child_index + 1)..self.header.num_children(), child_index);
        self.keys
            .copy_within((child_index + 1)..self.header.num_children(), child_index);

        self.header.dec_num_children();
        // SAFETY: This child pointer value is initialized because we got it by
        // searching through the initialized keys and got the `Ok(index)` value.
        Some(unsafe { MaybeUninit::assume_init(child_ptr) })
    }

    fn iter(&self) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator {
        self.inner_iter()
    }

    fn range(
        &self,
        bound: impl RangeBounds<u8>,
    ) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator {
        assert_valid_range_bounds(&bound);

        fn fixup_bound_lookup(bound: Bound<WritePoint>, is_start: bool) -> Bound<usize> {
            // [0, 3, 85, 254]
            match bound {
                // key = Included(0), bound = Included(Existing(0)), output = Included(0)
                Bound::Included(WritePoint::Existing(idx)) => Bound::Included(idx),
                // Last(n) means "insert after all n children".
                //   - as start bound: key > all children → empty range; Included(idx) on an
                //     idx-element slice starts at idx (valid empty slice).
                //   - as end bound: include all n children → last valid index is idx-1. Previously
                //     Included(idx) was returned, which caused &slice[..=idx] on an idx-element
                //     slice to panic.
                Bound::Included(WritePoint::Last(idx)) => {
                    if is_start {
                        Bound::Included(idx)
                    } else {
                        idx.checked_sub(1)
                            .map_or(Bound::Excluded(0), Bound::Included)
                    }
                },
                // key = Included(2), bound = Included(Shift(1)), output = Included(1)
                Bound::Included(WritePoint::Shift(idx)) => {
                    if is_start {
                        Bound::Included(idx)
                    } else {
                        idx.checked_sub(1)
                            .map_or(Bound::Excluded(0), Bound::Included)
                    }
                },
                // key = Excluded(0), bound = Excluded(Existing(0)), output = Excluded(0)
                Bound::Excluded(WritePoint::Existing(idx)) => Bound::Excluded(idx),
                // key = Excluded(255), bound = Excluded(Last(4)):
                //   - as end bound  → Excluded(4), meaning &slice[..4] = all children
                //   - as start bound → key > all children, so result is empty; Excluded(idx-1)
                //     starts the slice at idx (empty) without OOB.
                Bound::Excluded(WritePoint::Last(idx)) => {
                    if is_start {
                        idx.checked_sub(1).map_or(Bound::Unbounded, Bound::Excluded)
                    } else {
                        Bound::Excluded(idx)
                    }
                },
                // key = Excluded(2), bound = Excluded(Shift(1)), output = Excluded(0)
                Bound::Excluded(WritePoint::Shift(idx)) => {
                    if is_start {
                        idx.checked_sub(1).map_or(Bound::Unbounded, Bound::Excluded)
                    } else {
                        Bound::Excluded(idx)
                    }
                },
                Bound::Unbounded => Bound::Unbounded,
            }
        }

        let start_idx = fixup_bound_lookup(
            bound.start_bound().map(|val| self.find_write_point(*val)),
            true,
        );
        let end_idx = fixup_bound_lookup(
            bound.end_bound().map(|val| self.find_write_point(*val)),
            false,
        );

        let slice_range = (start_idx, end_idx);

        let (mut keys, mut nodes) = self.initialized_portion();

        keys = &keys[slice_range];
        nodes = &nodes[slice_range];

        keys.iter().copied().zip(nodes.iter().copied())
    }

    fn min(&self) -> ChildEdge<K, V, PREFIX_LEN> {
        let (keys, children) = self.initialized_portion();
        // SAFETY: An inner node always has at least two children (see
        // `InnerNodeCommon::from_header`), so `keys` and `children` are non-empty.
        unsafe {
            (
                keys.first().copied().unwrap_unchecked(),
                children.first().copied().unwrap_unchecked(),
            )
        }
    }

    fn max(&self) -> ChildEdge<K, V, PREFIX_LEN> {
        let (keys, children) = self.initialized_portion();
        // SAFETY: An inner node always has at least two children (see
        // `InnerNodeCommon::from_header`), so `keys` and `children` are non-empty.
        unsafe {
            (
                keys.last().copied().unwrap_unchecked(),
                children.last().copied().unwrap_unchecked(),
            )
        }
    }

    fn any_child_prefer_leaf(&self) -> OpaqueNodePtr<K, V, PREFIX_LEN> {
        let (_, children) = self.initialized_portion();
        // SAFETY: An inner node always has at least two children (see
        // `InnerNodeCommon::from_header`), so index 0 is in bounds.
        let first = unsafe { *children.get_unchecked(0) };
        if first.is::<LeafNode<K, V, PREFIX_LEN>>() {
            return first;
        }

        // SAFETY: Same as above, index 1 is in bounds.
        unsafe { *children.get_unchecked(1) }
    }
}

/// Node that references between 2 and 4 children
pub type InnerNode4<K, V, const PREFIX_LEN: usize> = InnerNodeSorted<K, V, PREFIX_LEN, 4>;

impl<K, V, const PREFIX_LEN: usize> Node<PREFIX_LEN> for InnerNode4<K, V, PREFIX_LEN> {
    type Key = K;
    type Value = V;

    const TYPE: NodeType = NodeType::Node4;
}

impl<K, V, const PREFIX_LEN: usize> InnerNode<PREFIX_LEN> for InnerNode4<K, V, PREFIX_LEN> {
    type GrownNode = InnerNode16<K, V, PREFIX_LEN>;
    type ShrunkNode = Self;

    fn grow(&self) -> Self::GrownNode {
        self.change_block_size()
    }

    fn shrink(&self) -> Self::ShrunkNode {
        panic!("unable to shrink a Node4, something went wrong!")
    }
}

/// Node that references between 5 and 16 children
pub type InnerNode16<K, V, const PREFIX_LEN: usize> = InnerNodeSorted<K, V, PREFIX_LEN, 16>;

impl<K, V, const PREFIX_LEN: usize> Node<PREFIX_LEN> for InnerNode16<K, V, PREFIX_LEN> {
    type Key = K;
    type Value = V;

    const TYPE: NodeType = NodeType::Node16;
}

impl<K, V, const PREFIX_LEN: usize> InnerNode<PREFIX_LEN> for InnerNode16<K, V, PREFIX_LEN> {
    type GrownNode = InnerNode32<K, V, PREFIX_LEN>;
    type ShrunkNode = InnerNode4<K, V, PREFIX_LEN>;

    fn grow(&self) -> Self::GrownNode {
        self.change_block_size()
    }

    fn shrink(&self) -> Self::ShrunkNode {
        self.change_block_size()
    }
}

/// Node that references between 17 and 32 children
pub type InnerNode32<K, V, const PREFIX_LEN: usize> = InnerNodeSorted<K, V, PREFIX_LEN, 32>;

impl<K, V, const PREFIX_LEN: usize> Node<PREFIX_LEN> for InnerNode32<K, V, PREFIX_LEN> {
    type Key = K;
    type Value = V;

    const TYPE: NodeType = NodeType::Node32;
}

impl<K, V, const PREFIX_LEN: usize> InnerNode<PREFIX_LEN> for InnerNode32<K, V, PREFIX_LEN> {
    type GrownNode = InnerNode48<K, V, PREFIX_LEN>;
    type ShrunkNode = InnerNode16<K, V, PREFIX_LEN>;

    fn grow(&self) -> Self::GrownNode {
        self.into()
    }

    fn shrink(&self) -> Self::ShrunkNode {
        self.change_block_size()
    }
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec::Vec};

    use super::*;
    use crate::raw::{
        LeafNode, NodePtr,
        representation::tests::{
            FixtureReturn, SiblingKey, inner_node_min_max_test, inner_node_nearest_sibling_test,
            inner_node_remove_child_test, inner_node_shrink_test, inner_node_write_child_test,
            nearest_sibling_keys,
        },
    };

    #[test]
    fn node4_lookup() {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n =
            InnerNode4::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (3, l1_ptr), (123, l2_ptr));
        n.write_child(1, l3_ptr);

        assert_eq!(n.lookup_child(123), Some(l2_ptr));
    }

    #[test]
    fn node4_write_child() {
        inner_node_write_child_test::<16, InnerNode4<Box<[u8]>, (), 16>>(4)
    }

    #[test]
    fn node4_remove_child() {
        inner_node_remove_child_test::<16, InnerNode4<Box<[u8]>, (), 16>>(4)
    }

    #[test]
    #[should_panic]
    fn node4_write_child_full_panic() {
        inner_node_write_child_test::<16, InnerNode4<Box<[u8]>, (), 16>>(5);
    }

    #[test]
    fn node4_grow() {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n4 =
            InnerNode4::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (3, l1_ptr), (123, l2_ptr));
        n4.write_child(1, l3_ptr);

        let n16 = n4.grow();

        assert_eq!(n16.lookup_child(3), Some(l1_ptr));
        assert_eq!(n16.lookup_child(123), Some(l2_ptr));
        assert_eq!(n16.lookup_child(1), Some(l3_ptr));
        assert_eq!(n16.lookup_child(4), None);
    }

    #[test]
    #[should_panic = "unable to shrink a Node4, something went wrong!"]
    fn node4_shrink() {
        let mut leaf = LeafNode::<Box<[u8]>, (), 16>::with_no_siblings(vec![].into(), ());
        let leaf_ptr = NodePtr::from(&mut leaf).to_opaque();
        let n4 = InnerNode4::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );

        n4.shrink();
    }

    #[test]
    fn node4_min_max() {
        inner_node_min_max_test::<16, InnerNode4<Box<[u8]>, (), 16>>(4);
    }

    #[test]
    fn node16_lookup() {
        let mut l1 = LeafNode::with_no_siblings(Box::from([]), ());
        let mut l2 = LeafNode::with_no_siblings(Box::from([]), ());
        let mut l3 = LeafNode::with_no_siblings(Box::from([]), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n =
            InnerNode16::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (3, l1_ptr), (123, l2_ptr));
        n.write_child(1, l3_ptr);

        assert_eq!(n.lookup_child(123), Some(l2_ptr));
    }

    #[test]
    fn node16_write_child() {
        inner_node_write_child_test::<16, InnerNode16<Box<[u8]>, (), 16>>(16)
    }

    #[test]
    fn node16_remove_child() {
        inner_node_remove_child_test::<16, InnerNode16<Box<[u8]>, (), 16>>(16)
    }

    #[test]
    #[should_panic]
    fn node16_write_child_full_panic() {
        inner_node_write_child_test::<16, InnerNode16<Box<[u8]>, (), 16>>(17);
    }

    #[test]
    fn node16_grow() {
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), 16>> = (0..16)
            .map(|_| LeafNode::with_no_siblings(vec![].into(), ()))
            .collect();
        let v: Vec<_> = leaves
            .iter_mut()
            .map(|l| NodePtr::from(l).to_opaque())
            .collect();

        let mut n16 =
            InnerNode16::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (0, v[0]), (2, v[1]));
        for i in 2..16u8 {
            n16.write_child(i * 2, v[usize::from(i)]);
        }

        let n32 = n16.grow();

        for i in 0..16 {
            assert_eq!(n32.lookup_child(i * 2), Some(v[i as usize]));
        }
    }

    #[test]
    fn node16_shrink() {
        inner_node_shrink_test::<16, InnerNode16<Box<[u8]>, (), 16>>(4);
    }

    #[test]
    #[should_panic = "Cannot change InnerNodeSorted<16> to size 4 when it has more than 4 \
                      children. Currently has [5] children."]
    fn node16_shrink_too_many_children_panic() {
        inner_node_shrink_test::<16, InnerNode16<Box<[u8]>, (), 16>>(5);
    }

    #[test]
    fn node16_min_max() {
        inner_node_min_max_test::<16, InnerNode16<Box<[u8]>, (), 16>>(16);
    }

    #[test]
    fn node4_nearest_sibling() {
        type Node = InnerNode4<Box<[u8]>, (), 16>;

        inner_node_nearest_sibling_test::<16, Node>(&[10, 200]);
        inner_node_nearest_sibling_test::<16, Node>(&[3, 255, 0, 85]);
        inner_node_nearest_sibling_test::<16, Node>(&[1, 2, 3]);
    }

    #[test]
    fn node16_nearest_sibling() {
        type Node = InnerNode16<Box<[u8]>, (), 16>;

        inner_node_nearest_sibling_test::<16, Node>(&[10, 200]);
        inner_node_nearest_sibling_test::<16, Node>(&[3, 255, 0, 85]);
        inner_node_nearest_sibling_test::<16, Node>(&(0..=u8::MAX).step_by(17).collect::<Vec<_>>());
        inner_node_nearest_sibling_test::<16, Node>(&(240..=u8::MAX).rev().collect::<Vec<_>>());
    }

    fn nearest_sibling_prefers_next_test<N>()
    where
        N: InnerNode<16, Key = Box<[u8]>, Value = ()>,
    {
        use SiblingKey::{Next, Previous};

        let queries = [0, 9, 10, 11, 104, 105, 106, 199, 200, 201, 255];
        let results = nearest_sibling_keys::<16, N>(&[10, 200], queries);

        // The next child is always preferred, even when the previous child is
        // closer. The previous child is only returned if there are no greater
        // children.
        assert_eq!(
            results,
            [
                Next(10),
                Next(10),
                Next(200),
                Next(200),
                Next(200),
                Next(200),
                Next(200),
                Next(200),
                Previous(10),
                Previous(200),
                Previous(200),
            ]
        );
    }

    #[test]
    fn node4_nearest_sibling_prefers_next() {
        nearest_sibling_prefers_next_test::<InnerNode4<Box<[u8]>, (), 16>>();
    }

    #[test]
    fn node16_nearest_sibling_prefers_next() {
        nearest_sibling_prefers_next_test::<InnerNode16<Box<[u8]>, (), 16>>();
    }

    #[test]
    fn node32_nearest_sibling() {
        type Node = InnerNode32<Box<[u8]>, (), 16>;

        inner_node_nearest_sibling_test::<16, Node>(&[10, 200]);
        inner_node_nearest_sibling_test::<16, Node>(&[3, 255, 0, 85]);
        inner_node_nearest_sibling_test::<16, Node>(&(0..=u8::MAX).step_by(9).collect::<Vec<_>>());
        inner_node_nearest_sibling_test::<16, Node>(&(224..=u8::MAX).rev().collect::<Vec<_>>());
    }

    #[test]
    fn node32_nearest_sibling_prefers_next() {
        nearest_sibling_prefers_next_test::<InnerNode32<Box<[u8]>, (), 16>>();
    }

    #[test]
    fn node32_lookup() {
        let mut l1 = LeafNode::with_no_siblings(Box::from([]), ());
        let mut l2 = LeafNode::with_no_siblings(Box::from([]), ());
        let mut l3 = LeafNode::with_no_siblings(Box::from([]), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n =
            InnerNode32::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (3, l1_ptr), (123, l2_ptr));
        n.write_child(1, l3_ptr);

        assert_eq!(n.lookup_child(123), Some(l2_ptr));
        assert_eq!(n.lookup_child(4), None);
    }

    #[test]
    fn node32_write_child() {
        inner_node_write_child_test::<16, InnerNode32<Box<[u8]>, (), 16>>(32)
    }

    #[test]
    fn node32_remove_child() {
        inner_node_remove_child_test::<16, InnerNode32<Box<[u8]>, (), 16>>(32)
    }

    #[test]
    #[should_panic]
    fn node32_write_child_full_panic() {
        inner_node_write_child_test::<16, InnerNode32<Box<[u8]>, (), 16>>(33);
    }

    #[test]
    fn node32_write_child_reverse_order() {
        // Writing in descending order forces every write to shift the existing
        // children, which exercises the "less than" search over all key slots
        // (including the upper half of the 32 slots).
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), 16>> = (0..32)
            .map(|_| LeafNode::with_no_siblings(vec![].into(), ()))
            .collect();
        let v: Vec<_> = leaves
            .iter_mut()
            .map(|l| NodePtr::from(l).to_opaque())
            .collect();

        let mut n32 =
            InnerNode32::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (250, v[31]), (240, v[30]));
        for i in (0..30u8).rev() {
            n32.write_child(i * 8 + 1, v[usize::from(i)]);
        }

        assert_eq!(n32.header.num_children(), 32);
        let keys: Vec<u8> = n32.iter().map(|(key, _)| key).collect();
        let mut sorted_keys = keys.clone();
        sorted_keys.sort_unstable();
        assert_eq!(keys, sorted_keys);

        for i in 0..30u8 {
            assert_eq!(n32.lookup_child(i * 8 + 1), Some(v[usize::from(i)]));
            assert_eq!(n32.lookup_child(i * 8 + 2), None);
        }
        assert_eq!(n32.lookup_child(240), Some(v[30]));
        assert_eq!(n32.lookup_child(250), Some(v[31]));

        let upper: Vec<u8> = n32.range(200..=250).map(|(key, _)| key).collect();
        assert_eq!(upper, [201, 209, 217, 225, 233, 240, 250]);

        // Overwriting an existing key in the upper half must not add a child
        n32.write_child(250, v[0]);
        assert_eq!(n32.header.num_children(), 32);
        assert_eq!(n32.lookup_child(250), Some(v[0]));
    }

    #[test]
    #[should_panic = "Cannot grow an InnerNodeSorted that is not full"]
    fn node32_grow_panic() {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();

        let mut n32 =
            InnerNode32::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (3, l1_ptr), (123, l2_ptr));
        n32.write_child(1, l3_ptr);

        let _n48 = n32.grow();
    }

    #[test]
    fn node32_grow() {
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), 16>> = (0..32)
            .map(|_| LeafNode::with_no_siblings(vec![].into(), ()))
            .collect();
        let v: Vec<_> = leaves
            .iter_mut()
            .map(|l| NodePtr::from(l).to_opaque())
            .collect();

        let mut n32 =
            InnerNode32::<Box<[u8]>, (), 16>::from_two_children(&[], 0, (0, v[0]), (2, v[1]));
        for i in 2..32u8 {
            n32.write_child(i * 2, v[usize::from(i)]);
        }

        let n48 = n32.grow();

        for i in 0..32 {
            assert_eq!(n48.lookup_child(i * 2), Some(v[i as usize]));
        }
    }

    #[test]
    fn node32_shrink() {
        inner_node_shrink_test::<16, InnerNode32<Box<[u8]>, (), 16>>(16);
    }

    #[test]
    #[should_panic = "Cannot change InnerNodeSorted<32> to size 16 when it has more than 16 \
                      children. Currently has [17] children."]
    fn node32_shrink_too_many_children_panic() {
        inner_node_shrink_test::<16, InnerNode32<Box<[u8]>, (), 16>>(17);
    }

    #[test]
    fn node32_min_max() {
        inner_node_min_max_test::<16, InnerNode32<Box<[u8]>, (), 16>>(32);
    }

    fn node4_fixture() -> FixtureReturn<InnerNode4<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l4 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n4 = InnerNode4::from_two_children(&[], 0, (3, l1_ptr), (255, l2_ptr));
        n4.write_child(0u8, l3_ptr);
        n4.write_child(85, l4_ptr);

        (n4, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn node4_iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node4_fixture();

        let mut iter = node.iter();

        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn node4_iterate_rev() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node4_fixture();

        let mut iter = node.iter().rev();

        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn node4_range_iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node4_fixture();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeSorted<K, V, PREFIX_LEN, 4>,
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
    }

    fn node4_fixture_empty_edges() -> FixtureReturn<InnerNode4<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l4 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n4 = InnerNode4::from_two_children(&[], 0, (3, l1_ptr), (254, l2_ptr));
        n4.write_child(2u8, l3_ptr);
        n4.write_child(85, l4_ptr);

        (n4, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn node4_range_iterate_boundary_conditions() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node4_fixture_empty_edges();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeSorted<K, V, PREFIX_LEN, 4>,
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
    fn node4_range_inclusive_end_past_max() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node4_fixture_empty_edges();
        // keys = [2, 3, 85, 254]; end bound 255 > max key 254
        // Previously: Last(4) → Included(4) → &slice[..=4] on 4-elem slice → panic
        let pairs: Vec<_> = node
            .range((Bound::<u8>::Unbounded, Bound::Included(255)))
            .collect();
        assert_eq!(
            pairs,
            [(2u8, l3_ptr), (3, l1_ptr), (85, l4_ptr), (254, l2_ptr)]
        );
    }

    #[test]
    fn node4_range_excluded_start_past_max() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node4_fixture_empty_edges();
        // keys = [2, 3, 85, 254]; start bound Excluded(255) > max key 254
        // Previously: Last(4) → Excluded(4) → &slice[5..] on 4-elem slice → panic
        let pairs: Vec<_> = node
            .range((Bound::Excluded(255u8), Bound::<u8>::Unbounded))
            .collect();
        assert_eq!(pairs, []);
    }

    #[test]
    #[should_panic = "range start and end are equal and excluded: (80)"]
    fn node4_range_iterate_out_of_bounds_panic_both_excluded() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node4_fixture();

        let _pairs = node
            .range((Bound::Excluded(80), Bound::Excluded(80)))
            .collect::<Vec<_>>();
    }

    #[test]
    #[should_panic = "range start (80) is greater than range end (0)"]
    fn node4_range_iterate_start_greater_than_end() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node4_fixture();

        let _pairs = node
            .range((Bound::Excluded(80), Bound::Included(0)))
            .collect::<Vec<_>>();
    }

    fn node16_fixture() -> FixtureReturn<InnerNode16<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l4 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n16 = InnerNode16::from_two_children(&[], 0, (3, l1_ptr), (255, l2_ptr));
        n16.write_child(0u8, l3_ptr);
        n16.write_child(85, l4_ptr);

        (n16, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn node16_iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture();

        let mut iter = node.iter();

        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn node16_iterate_rev() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture();

        let mut iter = node.iter().rev();

        assert_eq!(iter.next().unwrap(), (255, l2_ptr));
        assert_eq!(iter.next().unwrap(), (85, l4_ptr));
        assert_eq!(iter.next().unwrap(), (3, l1_ptr));
        assert_eq!(iter.next().unwrap(), (0u8, l3_ptr));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn node16_range_iterate() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeSorted<K, V, PREFIX_LEN, 16>,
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

    fn node16_fixture_empty_edges() -> FixtureReturn<InnerNode16<Box<[u8]>, (), 16>, 4> {
        let mut l1 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l2 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l3 = LeafNode::with_no_siblings(vec![].into(), ());
        let mut l4 = LeafNode::with_no_siblings(vec![].into(), ());
        let l1_ptr = NodePtr::from(&mut l1).to_opaque();
        let l2_ptr = NodePtr::from(&mut l2).to_opaque();
        let l3_ptr = NodePtr::from(&mut l3).to_opaque();
        let l4_ptr = NodePtr::from(&mut l4).to_opaque();

        let mut n16 = InnerNode16::from_two_children(&[], 0, (3, l1_ptr), (254, l2_ptr));
        n16.write_child(2u8, l3_ptr);
        n16.write_child(85, l4_ptr);

        (n16, [l1, l2, l3, l4], [l1_ptr, l2_ptr, l3_ptr, l4_ptr])
    }

    #[test]
    fn node16_range_iterate_boundary_conditions() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture_empty_edges();

        #[track_caller]
        fn check<K, V, const PREFIX_LEN: usize, const N: usize>(
            node: &InnerNodeSorted<K, V, PREFIX_LEN, 16>,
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
    fn node16_range_edge_cases() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture();

        let pairs = node
            .range((Bound::<u8>::Excluded(84), Bound::Unbounded))
            .collect::<Vec<_>>();
        assert_eq!(pairs, &[(85, l4_ptr), (255, l2_ptr),]);

        let pairs = node
            .range((Bound::<u8>::Unbounded, Bound::Excluded(4)))
            .collect::<Vec<_>>();
        assert_eq!(pairs, &[(0u8, l3_ptr), (3, l1_ptr)]);
    }

    #[test]
    fn node16_range_inclusive_end_past_max() {
        let (node, _, [l1_ptr, l2_ptr, l3_ptr, l4_ptr]) = node16_fixture_empty_edges();
        // keys = [2, 3, 85, 254]; end bound 255 > max key 254
        // Previously: Last(4) → Included(4) → &slice[..=4] on 4-elem slice → panic
        let pairs: Vec<_> = node
            .range((Bound::<u8>::Unbounded, Bound::Included(255)))
            .collect();
        assert_eq!(
            pairs,
            [(2u8, l3_ptr), (3, l1_ptr), (85, l4_ptr), (254, l2_ptr)]
        );
    }

    #[test]
    fn node16_range_excluded_start_past_max() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node16_fixture_empty_edges();
        // keys = [2, 3, 85, 254]; start bound Excluded(255) > max key 254
        // Previously: Last(4) → Excluded(4) → &slice[5..] on 4-elem slice → panic
        let pairs: Vec<_> = node
            .range((Bound::Excluded(255u8), Bound::<u8>::Unbounded))
            .collect();
        assert_eq!(pairs, []);
    }

    #[test]
    #[should_panic = "range start and end are equal and excluded: (80)"]
    fn node16_range_iterate_out_of_bounds_panic_both_excluded() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node16_fixture();

        let pairs = node
            .range((Bound::Excluded(80), Bound::Excluded(80)))
            .collect::<Vec<_>>();
        assert_eq!(pairs, &[]);
    }

    #[test]
    #[should_panic = "range start (80) is greater than range end (0)"]
    fn node16_range_iterate_start_greater_than_end() {
        let (node, _, [_l1_ptr, _l2_ptr, _l3_ptr, _l4_ptr]) = node16_fixture();

        let _pairs = node
            .range((Bound::Excluded(80), Bound::Included(0)))
            .collect::<Vec<_>>();
    }
}
