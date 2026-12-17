//! Inner node header type

use core::fmt::Debug;

use crate::{
    AsBytes,
    raw::{LeafNode, NodePtr},
};

/// The common header for all inner nodes
#[derive(Clone, PartialEq, Eq)]
pub struct Header<const PREFIX_LEN: usize> {
    /// Number of children of this inner node. This field has no meaning for
    /// a leaf node.
    ///
    /// This needs to be a [`u16`], since a node 256 can hold up to 256 children
    /// if this was a [`u8`] (0-255) it would overflow when adding the last
    /// element
    num_children: u16,
    /// Number of bytes used by the prefix
    prefix_len: u32,
    /// The key prefix for this node.
    prefix: [u8; PREFIX_LEN],
}

impl<const PREFIX_LEN: usize> Header<PREFIX_LEN> {
    /// Create a new header with the given prefix and prefix length.
    ///
    /// The given prefix length must be greater than or equal to `prefix.len()`.
    /// If it is longer, it represents the case where there are implicit bytes
    /// in the prefix.
    ///
    /// There can also be implicit bytes in the prefix in the case that
    /// `prefix.len()` > `PREFIX_LEN`, since the header will only store
    /// `PREFIX_LEN` bytes directly.
    #[inline]
    pub fn new(prefix: &[u8], prefix_len: usize) -> Self {
        debug_assert!(
            prefix_len >= prefix.len(),
            "Explicit prefix length must be greater than or equal to the length of the actual \
             prefix passed."
        );

        let mut header = Self {
            num_children: 0,
            prefix_len: prefix_len as u32,
            prefix: [0; PREFIX_LEN],
        };
        let len = prefix.len().min(PREFIX_LEN);
        header.prefix[..len].copy_from_slice(&prefix[..len]);

        header
    }

    /// Read the initialized portion of the prefix present in the header.
    #[inline]
    pub fn read_prefix(&self) -> &[u8] {
        &self.prefix[0..self.capped_prefix_len()]
    }

    /// Get the number of bytes in the prefix.
    #[inline]
    pub fn prefix_len(&self) -> usize {
        self.prefix_len as usize
    }

    /// Minimum between [`Self::prefix_len`] and `PREFIX_LEN`.
    #[inline]
    pub fn capped_prefix_len(&self) -> usize {
        (self.prefix_len as usize).min(PREFIX_LEN)
    }

    /// Return the number of children of this node.
    #[inline]
    pub fn num_children(&self) -> usize {
        usize::from(self.num_children)
    }

    /// Left trim by `len`, copies the remaining data to the beginning of the
    /// prefix
    ///
    /// # Panics
    ///  - If `len` > length of the prefix
    #[inline]
    pub fn ltrim_by(&mut self, len: usize) {
        assert!(
            (len as u32) <= self.prefix_len,
            "given length [{len}] must be less than or equal to the prefix length [{}]",
            self.prefix_len
        );
        self.prefix_len -= len as u32;

        let begin = len;
        let end = begin + self.capped_prefix_len();

        assert!(
            end <= self.prefix.len(),
            "prefix copy range end [{end}] must not exceed prefix array length [{}]; ltrim_by \
             must only be called when prefix_len <= PREFIX_LEN",
            self.prefix.len()
        );
        self.prefix.copy_within(begin..end, 0);
    }

    /// Set the length of the prefix to 0 and returns a copy of the
    /// prefix, length and capped length
    #[inline]
    pub fn clear_prefix(&mut self) -> ([u8; PREFIX_LEN], usize, usize) {
        let len = self.prefix_len();
        let capped_len = self.capped_prefix_len();
        self.prefix_len = 0;

        (self.prefix, len, capped_len)
    }

    /// Append `new` to the prefix and sums `new_len` to the prefix length
    #[inline]
    pub fn push_prefix(&mut self, new: &[u8], new_len: usize) {
        let begin = self.capped_prefix_len();
        let end = (begin + new.len()).min(PREFIX_LEN);
        let len = end - begin;
        self.prefix[begin..end].copy_from_slice(&new[..len]);
        self.prefix_len += new_len as u32;
    }

    /// Increments the number of children
    #[inline]
    pub fn inc_num_children(&mut self) {
        self.num_children += 1;
    }

    /// Decrements the number of children
    #[inline]
    pub fn dec_num_children(&mut self) {
        self.num_children -= 1;
    }

    /// Reset the number of children to 0.
    #[inline]
    pub fn reset_num_children(&mut self) {
        self.num_children = 0;
    }

    /// Repurpose the prefix length field to hold the deallocation cursor value.
    ///
    /// The cursor is used during the deallocation process to track progress through the list of
    /// child pointers, to know which ones have been visited/deallocated and which ones have not.
    ///
    /// # Safety
    ///
    /// This function clobbers the actual `prefix_len`, so inner node associated with this header
    /// must not be used for normal operations after this call. See
    /// [`InnerNodeCommon::dealloc_prepare`][crate::raw::InnerNodeCommon::dealloc_prepare] for the
    /// list of functions which may be called.
    #[inline]
    pub(crate) unsafe fn set_dealloc_cursor(&mut self, cursor: usize) {
        debug_assert!(cursor <= 256);
        self.prefix_len = cursor as u32;
    }

    /// Read the deallocation cursor, see [`Self::set_dealloc_cursor`].
    ///
    /// # Safety
    ///
    /// [`Self::set_dealloc_cursor`] must have been called at least once.
    #[inline]
    pub(crate) unsafe fn dealloc_cursor(&self) -> usize {
        self.prefix_len as usize
    }

    /// Remove the `len` length starting portion of this header's prefix and
    /// refill the prefix value with contents from the given leaf.
    ///
    /// # Safety
    ///
    /// This function must not be called concurrently with any other read or
    /// modification of the given leaf or header.
    #[inline]
    pub unsafe fn ltrim_by_with_leaf<K: AsBytes, V>(
        &mut self,
        len: usize,
        depth: usize,
        leaf_ptr: NodePtr<PREFIX_LEN, LeafNode<K, V, PREFIX_LEN>>,
    ) {
        // PANIC SAFETY: Read the `as_bytes` before anything else so an adversarial impl won't
        // corrupt anything.
        // SAFETY: Since have a mutable reference to a piece of the trie is safe to create a shared
        // reference, since the mutable reference would necessary block any other concurrent mutable
        // ref. The lifetime is also bounded to just this function.
        let leaf_key = unsafe { leaf_ptr.as_key_ref().as_bytes() };

        let new_prefix_len = self.prefix_len - len as u32;
        let new_capped_prefix_len = (new_prefix_len as usize).min(PREFIX_LEN);
        let begin = depth + len;
        let end = begin + new_capped_prefix_len;
        let copy_len = end - begin;

        // PANIC SAFETY: An adversarial impl might(?) also be able to trigger this assert, so put
        // all writes after this point.
        assert!(
            end <= leaf_key.len(),
            "leaf key slice end [{end}] must not exceed leaf key length [{}]; leaf must be a \
             descendant of this node so its key covers depth+prefix_len bytes",
            leaf_key.len()
        );

        let leaf_key = &leaf_key[begin..end];
        self.prefix[..copy_len].copy_from_slice(leaf_key);
        self.prefix_len = new_prefix_len;
    }
}

impl<const PREFIX_LEN: usize> Debug for Header<PREFIX_LEN> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Header")
            .field("num_children", &self.num_children)
            .field("prefix_len", &self.prefix_len)
            .field(
                "prefix",
                &&self.prefix[..(self.prefix_len as usize).min(self.prefix.len())],
            )
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn header_delete_prefix() {
        let mut h = Header::<16>::new(&[1, 2, 3, 4, 5, 6, 7, 8], 8);
        assert_eq!(h.read_prefix(), &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(h.prefix_len(), 8);

        h.ltrim_by(0);
        assert_eq!(h.read_prefix(), &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(h.prefix_len(), 8);

        h.ltrim_by(3);
        assert_eq!(h.read_prefix(), &[4, 5, 6, 7, 8]);
        assert_eq!(h.prefix_len(), 5);

        h.ltrim_by(1);
        assert_eq!(h.read_prefix(), &[5, 6, 7, 8]);
        assert_eq!(h.prefix_len(), 4);

        h.ltrim_by(4);
        assert_eq!(h.read_prefix(), &[] as &[u8]);
        assert_eq!(h.prefix_len(), 0);
    }

    #[test]
    #[should_panic = "given length [10] must be less than or equal to the prefix length [8]"]
    fn header_ltrim_prefix_too_many_bytes_panic() {
        let mut h = Header::<16>::new(&[1, 2, 3, 4, 5, 6, 7, 8], 8);
        assert_eq!(h.read_prefix(), &[1, 2, 3, 4, 5, 6, 7, 8]);
        assert_eq!(h.prefix_len(), 8);

        h.ltrim_by(10);
    }

    #[cfg(feature = "std")]
    #[test]
    fn ltrim_by_with_leaf_panic_leaves_header_unchanged() {
        use alloc::alloc::Global;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        use crate::raw::{LeafNode, NodePtr};

        // A prefix with implicit bytes (prefix_len 20 > PREFIX_LEN 16), which is the
        // situation in which the `_with_leaf` variant is used.
        let original_prefix = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        let mut header = Header::<16>::new(&original_prefix, 20);
        assert_eq!(header.prefix_len(), 20);
        assert_eq!(header.read_prefix(), &original_prefix);

        // This key is far too short
        let leaf_ptr = NodePtr::allocate_node_ptr(LeafNode::new([0u8; 4], ()), &Global);

        let result = catch_unwind(AssertUnwindSafe(|| {
            // SAFETY: This test has exclusive access to both the header and the leaf, so
            // there is no concurrent read or modification of either.
            unsafe { header.ltrim_by_with_leaf(2, 3, leaf_ptr) };
        }));

        assert!(
            result.is_err(),
            "ltrim_by_with_leaf should have panicked on the too-short leaf key"
        );

        assert_eq!(header.prefix_len(), 20);
        assert_eq!(header.read_prefix(), &original_prefix);

        // SAFETY: `leaf_ptr` was allocated just above with `Global` and is deallocated
        // exactly once here.
        let _ = unsafe { NodePtr::deallocate_node_ptr(leaf_ptr, &Global) };
    }
}
