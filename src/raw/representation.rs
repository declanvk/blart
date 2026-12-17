//! Trie node representation

use core::{
    cmp::Ordering,
    fmt,
    iter::FusedIterator,
    ops::{Bound, RangeBounds, RangeInclusive},
};

use crate::{AsBytes, hint::likely};

mod header;
pub use header::*;

mod inner_node_direct;
pub use inner_node_direct::*;

mod inner_node_indirect;
pub use inner_node_indirect::*;

mod inner_node_sorted;
pub use inner_node_sorted::*;

mod leaf_node;
pub use leaf_node::*;

mod pointers;
pub use pointers::*;

/// The representation of inner nodes
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum NodeType {
    /// Node that references between 2 and 4 children
    Node4 = 0b000,
    /// Node that references between 5 and 16 children
    Node16 = 0b001, // 0b001
    /// Node that references between 17 and 48 children
    Node48 = 0b010, // 0b010
    /// Node that references between 49 and 256 children
    Node256 = 0b011, // 0b011
    /// Node that contains a single value
    Leaf = 0b100, // 0b100
}

impl NodeType {
    /// Converts a u8 value to a [`NodeType`]
    ///
    /// # Safety
    ///  - `src` must be a valid variant from the enum
    const unsafe fn from_u8(src: u8) -> Self {
        // SAFETY: `NodeType` is repr(u8)
        unsafe { core::mem::transmute::<u8, Self>(src) }
    }

    /// Return true if an [`InnerNode`] with the given [`NodeType`] and
    /// specified number of children should be shrunk.
    ///
    /// # Panics
    ///  - Panics if `node_type` equals [`NodeType::Leaf`]
    pub fn should_shrink_inner_node(self, num_children: usize) -> bool {
        match self {
            Self::Node4 => false,
            Self::Leaf => panic!("cannot shrink leaf"),
            _ => num_children < *self.capacity_range().start(),
        }
    }

    /// Return the range of number of children that each node type accepts.
    pub const fn capacity_range(self) -> RangeInclusive<usize> {
        match self {
            Self::Node4 => 2..=4,
            Self::Node16 => 5..=16,
            Self::Node48 => 17..=48,
            Self::Node256 => 49..=256,
            Self::Leaf => 0..=0,
        }
    }
}

/// The kind of an inner node in the tree.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum InnerNodeType {
    /// Node that references between 2 and 4 children.
    Node4,
    /// Node that references between 5 and 16 children.
    Node16,
    /// Node that references between 17 and 48 children.
    Node48,
    /// Node that references between 49 and 256 children.
    Node256,
}

impl InnerNodeType {
    /// Convert a [`NodeType`] into an [`InnerNodeType`], returning `None` for [`NodeType::Leaf`].
    pub(crate) const fn from_node_type(node_type: NodeType) -> Option<Self> {
        Some(match node_type {
            NodeType::Node4 => Self::Node4,
            NodeType::Node16 => Self::Node16,
            NodeType::Node48 => Self::Node48,
            NodeType::Node256 => Self::Node256,
            NodeType::Leaf => return None,
        })
    }

    /// Convert into [`NodeType`].
    #[cfg(any(test, feature = "std"))]
    pub(crate) const fn to_node_type(self) -> NodeType {
        match self {
            Self::Node4 => NodeType::Node4,
            Self::Node16 => NodeType::Node16,
            Self::Node48 => NodeType::Node48,
            Self::Node256 => NodeType::Node256,
        }
    }

    /// Return the smallest [`InnerNode`] [`NodeType`] which can hold the
    /// given number of children.
    ///
    /// # Panics
    ///  - Panics if `num_children` is greater than 256
    pub(crate) const fn inner_node_type_for(num_children: usize) -> Self {
        match num_children {
            0..=4 => Self::Node4,
            5..=16 => Self::Node16,
            17..=48 => Self::Node48,
            49..=256 => Self::Node256,
            _ => panic!("inner nodes cannot hold more than 256 children"),
        }
    }
}

/// All nodes which contain a runtime tag that validates their type.
pub trait Node<const PREFIX_LEN: usize> {
    // TODO: See if possible to remove PREFIX_LEN generic from this trait

    /// The runtime type of the node.
    const TYPE: NodeType;

    /// The key type carried by the leaf nodes
    type Key;

    /// The value type carried by the leaf nodes
    type Value;
}

/// This struct represents a successful match against a prefix using the
/// [`InnerNodeCommon::match_full_prefix`] function.
#[derive(Debug)]
pub struct PrefixMatch {
    /// How many bytes were matched
    pub matched_bytes: usize,
}

/// Represents a prefix mismatch when looking at the entire prefix, including in
/// cases where it is read from a child leaf node.
pub struct ExplicitMismatch<K, V, const PREFIX_LEN: usize> {
    /// How many bytes were matched
    pub matched_bytes: usize,
    /// Value of the byte that made it not match
    pub prefix_byte: u8,
    /// Pointer to the leaf if the prefix was reconstructed
    pub leaf_ptr: OptionalLeafPtr<K, V, PREFIX_LEN>,
    /// Comparison between the full prefix and the relevant key segment
    pub node_prefix_comparison_to_search_key_segment: Ordering,
}

impl<K, V, const PREFIX_LEN: usize> PartialEq for ExplicitMismatch<K, V, PREFIX_LEN> {
    fn eq(&self, other: &Self) -> bool {
        self.matched_bytes == other.matched_bytes
            && self.prefix_byte == other.prefix_byte
            && self.leaf_ptr == other.leaf_ptr
            && self.node_prefix_comparison_to_search_key_segment
                == other.node_prefix_comparison_to_search_key_segment
    }
}

impl<K, V, const PREFIX_LEN: usize> ExplicitMismatch<K, V, PREFIX_LEN> {
    /// Build the mismatch for a node prefix which differs from the search key segment at
    /// `matched_bytes`.
    ///
    /// `key_segment` is a portion of the key bytes, starting at the depth where `prefix` starts.
    /// `matched_bytes` is the number of common leading bytes between `prefix` and `key_segment`.
    ///
    /// # Panics
    /// If `matched_bytes` is not less than `prefix.len()`.
    pub fn new(
        prefix: &[u8],
        key_segment: &[u8],
        matched_bytes: usize,
        leaf_ptr: OptionalLeafPtr<K, V, PREFIX_LEN>,
    ) -> Self {
        let prefix_byte = prefix[matched_bytes];

        let node_prefix_comparison_to_search_key_segment = match key_segment.get(matched_bytes) {
            Some(key_byte) => prefix_byte.cmp(key_byte),
            None => Ordering::Greater,
        };

        debug_assert_ne!(
            node_prefix_comparison_to_search_key_segment,
            Ordering::Equal,
            "if there was a mismatch, the prefix must not be equal"
        );

        Self {
            matched_bytes,
            prefix_byte,
            leaf_ptr,
            node_prefix_comparison_to_search_key_segment,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize> Clone for ExplicitMismatch<K, V, PREFIX_LEN> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V, const PREFIX_LEN: usize> Copy for ExplicitMismatch<K, V, PREFIX_LEN> {}

impl<K, V, const PREFIX_LEN: usize> fmt::Debug for ExplicitMismatch<K, V, PREFIX_LEN> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Mismatch")
            .field("matched_bytes", &self.matched_bytes)
            .field("prefix_byte", &self.prefix_byte)
            .field("leaf_ptr", &self.leaf_ptr)
            .finish()
    }
}

/// A `(key_byte, child_pointer)` pair which represents an edge in the tree from an inner node to
/// one of its children.
pub type ChildEdge<K, V, const PREFIX_LEN: usize> = (u8, OpaqueNodePtr<K, V, PREFIX_LEN>);

/// This trait contains all the functions/types that every inner node must
/// implement.
///
/// This doesn't necessarily mean that the specific type will be used as an
/// inner node, since that requires assigning it a [`NodeType`] and determining
/// its "grow"/"shrink" order. See [`InnerNode`] for those details.
///
/// # Safety
///
/// All structures that implement this trait must be `repr(C)` and have a
/// [`Header`] as the first field of the struct.
pub unsafe trait InnerNodeCommon<K, V, const PREFIX_LEN: usize>: Sized {
    /// Create a new inner node with no children, using the prefix from `header`.
    ///
    /// The child count stored in the given `header` must be reset to zero by the
    /// implementation, since the returned node has no children and not resetting
    /// can cause UB.
    ///
    /// Prefer [`from_two_children`](Self::from_two_children), which upholds the
    /// contract below.
    ///
    /// # Safety
    ///
    /// The new inner node has zero children, which violates assumptions that other inner node
    /// operations make that every inner node has at least two distinct children. Until two distinct
    /// children are inserted into the inner node, callers may only:
    ///  - write children to the node (`write_child` or a type-specific `write_child_unchecked`),
    ///  - read [`header`](Self::header) from the node
    ///  - move, allocate, or store a pointer to the node
    ///
    /// Calling any other method on the node before it has two distinct children is undefined
    /// behavior.
    unsafe fn from_header(header: Header<PREFIX_LEN>) -> Self;

    /// Create a new inner node with the given prefix and exactly two
    /// children.
    ///
    /// # Panics
    ///
    /// Panics if both entries have the same key byte.
    fn from_two_children(
        prefix: &[u8],
        prefix_len: usize,
        first: ChildEdge<K, V, PREFIX_LEN>,
        second: ChildEdge<K, V, PREFIX_LEN>,
    ) -> Self {
        assert_ne!(
            first.0, second.0,
            "The two children of a new inner node must have distinct key bytes"
        );

        // SAFETY: Only `write_child` is called before the node is returned, and
        // the assert above ensures the two writes leave it with two children.
        let mut node = unsafe { Self::from_header(Header::new(prefix, prefix_len)) };
        node.write_child(first.0, first.1);
        node.write_child(second.0, second.1);
        node
    }

    /// Get the `Header` from the [`InnerNode`]
    fn header(&self) -> &Header<PREFIX_LEN>;

    /// Search through this node for a child node that corresponds to the given
    /// key fragment.
    fn lookup_child(&self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>>;

    /// Write a child pointer with key fragment to this inner node.
    ///
    /// If the key fragment already exists in the node, overwrite the existing
    /// child pointer.
    ///
    /// # Panics
    ///  - Panics when the node is full.
    fn write_child(&mut self, key_fragment: u8, child_pointer: OpaqueNodePtr<K, V, PREFIX_LEN>);

    /// Prepare this inner node to be deallocated.
    ///
    /// The preparation is different per node type, but is mainly a requirement for calling
    /// [`Self::pop_child`] or [`Self::pop_inner_child`] and then later calling
    /// [`Self::write_backup_slot`].
    ///
    /// # Safety
    ///
    ///  - This inner node can't be used for normal operation after this point, the only functions
    ///    that can be called are `write_backup_slot`, `read_backup_slot`, `pop_child`,
    ///    `pop_inner_child`, and `NodePtr::deallocate_node_ptr`.
    ///  - This function cannot be called more than once per inner node.
    unsafe fn dealloc_prepare(&mut self);

    /// Store the given node pointer in an unused child slot.
    ///
    /// The backup slot is used to store a pointer to the parent inner node in cases where we need
    /// to traverse the tree without a DFS stack. The reason we need to call `dealloc_prepare` +
    /// `pop_child` and the node can't be full is so that there is an open slot in a predictable
    /// location in the inner node storage.
    ///
    /// # Safety
    ///
    ///  - This inner node can't be full, there must be a prior call to [`Self::pop_child`] or
    ///    [`Self::pop_inner_child`] that returned a child.
    unsafe fn write_backup_slot(&mut self, node_ptr: OpaqueNodePtr<K, V, PREFIX_LEN>);

    /// Read out the pointer from the backup slot.
    ///
    /// See [`Self::write_backup_slot`] for more details.
    ///
    /// # Safety
    ///
    ///  - This function must only be called after a call to [`Self::write_backup_slot`], otherwise
    ///    we'll read uninit data or panic.
    unsafe fn read_backup_slot(&self) -> OpaqueNodePtr<K, V, PREFIX_LEN>;

    /// Remove an arbitrary child node.
    ///
    /// This function is used during deallocation and will remove an arbitrary child node from this
    /// inner node. There is no guaranteed order to the removal. The caller is responsible for
    /// deallocating the child node.
    ///
    /// If the function returns `None`, then this inner node is empty.
    ///
    /// # Safety
    ///
    ///  - Before this function is called, the caller must have called [`Self::dealloc_prepare`] on
    ///    this inner node.
    ///  - This function must not be called after [`Self::pop_inner_child`] was called on this inner
    ///    node.
    unsafe fn pop_child(&mut self) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>>;

    /// Remove an arbitrary child node that is an inner node, discarding any leaf children that are
    /// found before it.
    ///
    /// This function is used in place of [`Self::pop_child`] when only the inner nodes of a tree
    /// are being deallocated. The discarded leaf children are not deallocated. There is no
    /// guaranteed order to the removal. The caller is responsible for deallocating the returned
    /// child node.
    ///
    /// If the function returns `None`, then there are no more inner node children. The number of
    /// children in the header is unspecified after calling this function.
    ///
    /// # Safety
    ///
    ///  - Before this function is called, the caller must have called [`Self::dealloc_prepare`] on
    ///    this inner node.
    #[inline]
    unsafe fn pop_inner_child(&mut self) -> Option<ConcreteInnerNodePtr<K, V, PREFIX_LEN>> {
        loop {
            // SAFETY: Caller requirement covers the prior call to `dealloc_prepare`. This default
            // implementation only removes children using `pop_child`, so calling it again after a
            // previous `pop_inner_child` is the same as calling `pop_child` repeatedly.
            let child = unsafe { self.pop_child() }?;
            match_concrete_node_ptr!(match (child.to_node_ptr()) {
                InnerNode(inner_node_ptr) => return Some(inner_node_ptr.into()),
                LeafNode(_leaf_node_ptr) => {},
            });
        }
    }

    /// Attempt to remove a child pointer at the key fragment from this inner
    /// node.
    ///
    /// If the key fragment does not exist in this node, return `None`.
    fn remove_child(&mut self, key_fragment: u8) -> Option<OpaqueNodePtr<K, V, PREFIX_LEN>>;

    /// Create an iterator over all `(key bytes, child pointers)` in this inner
    /// node.
    fn iter(&self) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator;

    /// Create an iterator over a subset of `(key bytes, child pointers)`, using
    /// the given `bound` as a restriction on the set of key bytes.
    fn range(
        &self,
        bound: impl RangeBounds<u8>,
    ) -> impl DoubleEndedIterator<Item = ChildEdge<K, V, PREFIX_LEN>> + FusedIterator;

    /// Compares the compressed path of a node with the key and returns the
    /// number of equal bytes.
    ///
    /// This function will read the full prefix for this inner node, even if it
    /// needs to search a descendant leaf node to find implicit bytes.
    ///
    /// # Safety
    /// `current_depth` must be less than or equal to `key.len()`
    ///
    /// # Errors
    /// This function returns an error if there is a mismatch between the
    /// provided key and the full prefix.
    #[inline]
    unsafe fn match_full_prefix(
        &self,
        key: &[u8],
        current_depth: usize,
    ) -> Result<PrefixMatch, ExplicitMismatch<K, V, PREFIX_LEN>>
    where
        K: AsBytes,
    {
        unsafe {
            // SAFETY: Since we are iterating the key and prefixes, we
            // expect that the depth never exceeds the key len.
            // Because if this happens we ran out of bytes in the key to match
            // and the whole process should be already finished
            core::hint::assert_unchecked(current_depth <= key.len());
        }

        let (prefix, leaf_ptr) = self.read_full_prefix(current_depth);

        let matched_bytes = if leaf_ptr.is_some() {
            // The prefix was reconstructed from a leaf, so it is longer than `PREFIX_LEN`
            longest_common_prefix_len(prefix, &key[current_depth..])
        } else {
            short_common_prefix_len(prefix, &key[current_depth..])
        };

        if matched_bytes < prefix.len() {
            Err(ExplicitMismatch::new(
                prefix,
                &key[current_depth..],
                matched_bytes,
                leaf_ptr,
            ))
        } else {
            Ok(PrefixMatch { matched_bytes })
        }
    }

    /// Read the prefix as a whole, by reconstructing it if necessary from a
    /// leaf
    #[inline]
    fn read_full_prefix<'b>(&'b self, current_depth: usize) -> NodePrefix<'b, K, V, PREFIX_LEN>
    where
        K: AsBytes + 'b,
        V: 'b,
    {
        let header = &self.header();
        let len = header.prefix_len();
        if likely(len <= PREFIX_LEN) {
            (header.read_prefix(), None)
        } else {
            // SAFETY: Given we have a shared reference to this leaf node, there must be no
            // concurrent mutation on this node or any child node of this node.
            let leaf_ptr = unsafe { any_subtree_leaf(self) };

            // SAFETY: Since have a shared reference is safe to create a shared reference
            // from it
            let leaf = unsafe { leaf_ptr.as_ref() };
            let leaf = leaf.key_ref().as_bytes();

            assert!(
                current_depth <= leaf.len(),
                "current_depth [{current_depth}] must not exceed leaf key length [{}]; leaf must \
                 be a descendant of this node",
                leaf.len()
            );
            assert!(
                current_depth + len <= leaf.len(),
                "current_depth [{current_depth}] + prefix_len [{len}] must not exceed leaf key \
                 length [{}]; leaf must be a descendant of this node",
                leaf.len()
            );
            let leaf = &leaf[current_depth..(current_depth + len)];
            (leaf, Some(leaf_ptr))
        }
    }

    /// Returns the minimum child pointer from this node and it's key
    ///
    /// Since this is a [`InnerNode`] we assume that the we have at least one
    /// child, (more strictly we have 2, because with one child the node would
    /// have collapsed) so in this way we can avoid the [`Option`]. This is safe
    /// because if we had no children this current node should have been
    /// deleted.
    fn min(&self) -> ChildEdge<K, V, PREFIX_LEN>;

    /// Returns the maximum child pointer from this node and it's key
    ///
    /// Since this is a [`InnerNode`] we assume that the we have at least one
    /// child, (more strictly we have 2, because with one child the node would
    /// have collapsed) so in this way we can avoid the [`Option`]. This is safe
    /// because if we had, no children this current node should have been
    /// deleted.
    fn max(&self) -> ChildEdge<K, V, PREFIX_LEN>;

    /// Returns any child pointer from this node, preferring children that are
    /// pointers to leaf nodes.
    ///
    /// This function is useful in context where we need to quickly find a leaf
    /// of a subtree, but don't care how we get there.
    fn any_child_prefer_leaf(&self) -> OpaqueNodePtr<K, V, PREFIX_LEN> {
        // The minimum child is a valid choice
        self.min().1
    }

    /// Return the nearest sibling to the given child key byte.
    ///
    /// The given key byte doesn't need to exist as a child in this inner node.
    ///
    /// # Panics
    ///
    /// Panics if this node has no child other than the one at `child_key_byte`.
    fn nearest_sibling(&self, child_key_byte: u8) -> Sibling<K, V, PREFIX_LEN> {
        let Some(sib) = self
            .range((Bound::Excluded(child_key_byte), Bound::Unbounded))
            .next()
            .map(|(_, next_node)| Sibling::Next(next_node))
            .or_else(|| {
                self.range((Bound::Unbounded, Bound::Excluded(child_key_byte)))
                    .next_back()
                    .map(|(_, previous_node)| Sibling::Previous(previous_node))
            })
        else {
            panic!("Inner node has no child other than key byte [{child_key_byte}]")
        };

        sib
    }
}

/// Represents the nearby inner node child that was found relative to some original search.
pub enum Sibling<K, V, const PREFIX_LEN: usize> {
    /// The found inner node child was after (key byte larger) than the search start.
    Next(OpaqueNodePtr<K, V, PREFIX_LEN>),
    /// The found inner node child was before (key byte smaller) than the search start.
    Previous(OpaqueNodePtr<K, V, PREFIX_LEN>),
}

impl<K, V, const PREFIX_LEN: usize> fmt::Debug for Sibling<K, V, PREFIX_LEN> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Next(node) => f.debug_tuple("Next").field(node).finish(),
            Self::Previous(node) => f.debug_tuple("Previous").field(node).finish(),
        }
    }
}

/// Common methods implemented by all inner nodes that will be used in the tree.
///
/// To contrast with [`InnerNodeCommon`], this trait:
///   - Incorporates a set value of [`NodeType`], accessible via [`Node::TYPE`].
///   - Specifies where the inner node sits in the "growth order", via [`InnerNode::GrownNode`] and
///     [`InnerNode::ShrunkNode`].
pub trait InnerNode<const PREFIX_LEN: usize>:
    Node<PREFIX_LEN> + Sized + fmt::Debug + InnerNodeCommon<Self::Key, Self::Value, PREFIX_LEN>
{
    /// The type of the next larger node type.
    type GrownNode: InnerNode<PREFIX_LEN, Key = Self::Key, Value = Self::Value>;

    /// The type of the next smaller node type.
    type ShrunkNode: InnerNode<PREFIX_LEN, Key = Self::Key, Value = Self::Value>;

    /// Grow this node into the next larger class, copying over children and
    /// prefix information.
    fn grow(&self) -> Self::GrownNode;

    /// Shrink this node into the next smaller class, copying over children and
    /// prefix information.
    ///
    /// # Panics
    ///  - Panics if the new, smaller node size does not have enough capacity to hold all the
    ///    children.
    fn shrink(&self) -> Self::ShrunkNode;

    /// Returns true if this node has no more space to store children.
    fn is_full(&self) -> bool {
        self.header().num_children() >= *Self::TYPE.capacity_range().end()
    }
}

/// This type represents the contents of an [`InnerNode`] prefix, either read
/// directly from the prefix or fetched from a leaf node descendant.
///
/// The second value is the tuple will be `Some(_)` if the value was fetched
/// from a leaf node.
pub type NodePrefix<'a, K, V, const PREFIX_LEN: usize> = (
    &'a [u8],
    Option<NodePtr<PREFIX_LEN, LeafNode<K, V, PREFIX_LEN>>>,
);

/// This enum represents different kinds of tree paths pointing to a leaf node.
///
/// Each variant contains information that is useful when inserting or deleting
/// a leaf at the implied location.
pub enum TreePath<K, V, const PREFIX_LEN: usize> {
    /// This variant indicates a tree with only a single leaf node as root.
    ///
    /// It has no grandparent or parent node.
    Root,
    /// This variant indicates a tree with a non-leaf root, and the leaf node
    /// we're pointed to is a direct child of the root.
    ///
    /// The leaf has no grandparent node.
    ChildOfRoot {
        /// A pointer to the root node of the tree.
        parent: OpaqueNodePtr<K, V, PREFIX_LEN>,
        /// The key byte which selects the leaf node when used as lookup in
        /// the root parent.
        child_key_byte: u8,
    },
    /// This variant covers all other tree cases, where the leaf node has both a
    /// parent and a grandparent node.
    Normal {
        /// A pointer to the grandparent node.
        grandparent: OpaqueNodePtr<K, V, PREFIX_LEN>,
        /// The key byte which selects the parent node when used as lookup in
        /// the grandparent.
        parent_key_byte: u8,
        /// A pointer to the parent node.
        parent: OpaqueNodePtr<K, V, PREFIX_LEN>,
        /// The key byte which selects the leaf node when used as lookup in
        /// the parent.
        child_key_byte: u8,
    },
}

impl<K, V, const PREFIX_LEN: usize> Copy for TreePath<K, V, PREFIX_LEN> {}

impl<K, V, const PREFIX_LEN: usize> Clone for TreePath<K, V, PREFIX_LEN> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K, V, const PREFIX_LEN: usize> fmt::Debug for TreePath<K, V, PREFIX_LEN> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Root => write!(f, "Root"),
            Self::ChildOfRoot {
                parent,
                child_key_byte,
            } => f
                .debug_struct("ChildOfRoot")
                .field("parent", parent)
                .field("child_key_byte", child_key_byte)
                .finish(),
            Self::Normal {
                grandparent,
                parent_key_byte,
                parent,
                child_key_byte,
            } => f
                .debug_struct("Normal")
                .field("grandparent", grandparent)
                .field("parent_key_byte", parent_key_byte)
                .field("parent", parent)
                .field("child_key_byte", child_key_byte)
                .finish(),
        }
    }
}

/// This type is used to track the parent and grandparent when searching down
/// the tree.
#[derive(Debug)]
pub struct TreePathSearch<K, V, const PREFIX_LEN: usize> {
    current_grandparent: Option<(OpaqueNodePtr<K, V, PREFIX_LEN>, u8)>,
    current_parent: Option<(OpaqueNodePtr<K, V, PREFIX_LEN>, u8)>,
}

impl<K, V, const PREFIX_LEN: usize> Default for TreePathSearch<K, V, PREFIX_LEN> {
    fn default() -> Self {
        Self {
            current_grandparent: None,
            current_parent: None,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize> TreePathSearch<K, V, PREFIX_LEN> {
    /// Register that the search procedure passed an inner node, and update the
    /// current parent and grandparent.
    pub fn visit_inner_node(&mut self, inner_node: OpaqueNodePtr<K, V, PREFIX_LEN>, key_byte: u8) {
        self.current_grandparent = self.current_parent;
        self.current_parent = Some((inner_node, key_byte));
    }

    /// Complete the tree search and return a [`TreePath`] which has the parent
    /// + grandparent information.
    #[inline]
    pub fn finish(self) -> TreePath<K, V, PREFIX_LEN> {
        match (self.current_grandparent, self.current_parent) {
            (None, None) => TreePath::Root,
            (None, Some((parent, child_key_byte))) => TreePath::ChildOfRoot {
                parent,
                child_key_byte,
            },
            (Some((grandparent, parent_key_byte)), Some((parent, child_key_byte))) => {
                TreePath::Normal {
                    grandparent,
                    parent_key_byte,
                    parent,
                    child_key_byte,
                }
            },
            (Some(_), None) => {
                unreachable!("Impossible for grandparent to present while parent is not")
            },
        }
    }
}

/// Check that the given range bounds are valid, if not then panic.
///
/// Validity means:
///  1. Range bounds are not completely empty
///  2. Start bound is not greater than end bound
fn assert_valid_range_bounds(bound: &impl RangeBounds<u8>) {
    {
        match (bound.start_bound(), bound.end_bound()) {
            (Bound::Excluded(s), Bound::Excluded(e)) if s == e => {
                panic!("range start and end are equal and excluded: ({s:?})")
            },
            (Bound::Included(s) | Bound::Excluded(s), Bound::Included(e) | Bound::Excluded(e))
                if s > e =>
            {
                panic!("range start ({s:?}) is greater than range end ({e:?})")
            },
            _ => {},
        }
    }
}

/// Returns the number of leading bytes that are equal in `a` and `b`, comparing
/// one byte at a time.
///
/// Use this for inputs with a small length bound, like the prefix stored in an
/// inner node header (at most `PREFIX_LEN` bytes). It is always inlined, so the
/// comparison does not add a function call to the hot search loops. For inputs
/// without a small bound, use [`longest_common_prefix_len`].
#[inline(always)]
pub fn short_common_prefix_len(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(a, b)| a == b).count()
}

/// Returns the number of leading bytes that are equal in `a` and `b`, comparing
/// 16 bytes at a time.
///
/// Use this for inputs which can be long, like whole keys or prefixes
/// reconstructed from a leaf. It is kept out of line, so callers do not pay for
/// the larger comparison loop in their own code. For inputs with a small length
/// bound, use [`short_common_prefix_len`].
#[inline(never)]
pub fn longest_common_prefix_len(a: &[u8], b: &[u8]) -> usize {
    /// Return the number of leading bytes that are equal in the two words.
    ///
    /// Little endian loads put the earliest bytes in the lowest bits on every
    /// platform, so the trailing zeros of the difference count the equal bytes.
    #[inline(always)]
    fn word_common_prefix_len(a: &[u8; 8], b: &[u8; 8]) -> Option<usize> {
        let diff = u64::from_le_bytes(*a) ^ u64::from_le_bytes(*b);
        (diff != 0).then(|| (diff.trailing_zeros() / 8) as usize)
    }

    let len = a.len().min(b.len());
    let (a, b) = (&a[..len], &b[..len]);
    let (Some(a_last), Some(b_last)) = (a.last_chunk::<8>(), b.last_chunk::<8>()) else {
        return short_common_prefix_len(a, b);
    };

    // Compare 16 bytes per iteration, as two words
    let mut matched = 0;
    for (a_chunk, b_chunk) in a.as_chunks::<16>().0.iter().zip(b.as_chunks::<16>().0) {
        let diff = u128::from_le_bytes(*a_chunk) ^ u128::from_le_bytes(*b_chunk);
        if diff != 0 {
            return matched + (diff.trailing_zeros() / 8) as usize;
        }
        matched += 16;
    }

    // At most 15 bytes are left, compare one more word if there are at least 8
    if let (Some(a_word), Some(b_word)) = (
        a[matched..].first_chunk::<8>(),
        b[matched..].first_chunk::<8>(),
    ) {
        if let Some(word_matched) = word_common_prefix_len(a_word, b_word) {
            return matched + word_matched;
        }
        matched += 8;
    }

    if matched == len {
        return len;
    }

    // Compare the last 8 bytes, which overlap the end of the last full chunk.
    // The overlapping bytes are already known to be equal, so any difference
    // is after them.
    match word_common_prefix_len(a_last, b_last) {
        Some(last_matched) => len - 8 + last_matched,
        None => len,
    }

    // TODO: I should simplify some of this function, or run more comprehensive benchmarks to see
    // if its really worthwhile to have all these different chunk sizes (could we just replace the
    // end bit with a call to `short_common_prefix_len`?)
}

/// Return any leaf in the subtree rooted at `node`, or `node` itself if it is a
/// leaf.
///
/// # Safety
///  - This function cannot be called concurrently with any mutating operation on `node` or any
///    child node of `node`.
pub(crate) unsafe fn any_leaf<K, V, const PREFIX_LEN: usize>(
    node: OpaqueNodePtr<K, V, PREFIX_LEN>,
) -> NodePtr<PREFIX_LEN, LeafNode<K, V, PREFIX_LEN>> {
    match_concrete_node_ptr!(match (node.to_node_ptr()) {
        // SAFETY: Covered by the safety requirements of this function
        InnerNode(inner_ptr) => unsafe { any_subtree_leaf(inner_ptr.as_ref()) },
        LeafNode(leaf_ptr) => leaf_ptr,
    })
}

/// Find any leaf in the subtree rooted by `root`.
///
/// # Safety
///  - This function cannot be called concurrently with any mutating operation on `root` or any
///    child node of `root`. This function will arbitrarily read to any child in the given tree.
#[inline]
unsafe fn any_subtree_leaf<N, K, V, const PREFIX_LEN: usize>(
    root: &N,
) -> NodePtr<PREFIX_LEN, LeafNode<K, V, PREFIX_LEN>>
where
    N: InnerNodeCommon<K, V, PREFIX_LEN>,
{
    let mut current_node = root.any_child_prefer_leaf();

    loop {
        current_node = match_concrete_node_ptr!(match (current_node.to_node_ptr()) {
            // SAFETY: No other concurrent mutation will happen, the reference returned from
            // `as_ref` is also bounded to this loop, not returned outside.
            InnerNode(inner_node) => unsafe { inner_node.as_ref().any_child_prefer_leaf() },
            LeafNode(leaf_node) => {
                return leaf_node;
            },
        });
    }
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec::Vec};
    use core::mem;

    use super::*;

    #[test]
    fn longest_common_prefix_len_matches_short() {
        fn check(a: &[u8], b: &[u8]) {
            let expected = short_common_prefix_len(a, b);
            assert_eq!(
                longest_common_prefix_len(a, b),
                expected,
                "a: {a:?}, b: {b:?}"
            );
            assert_eq!(
                longest_common_prefix_len(b, a),
                expected,
                "a: {b:?}, b: {a:?}"
            );
        }

        let base: Vec<u8> = (0..40u8).collect();
        for len in 0..=base.len() {
            let a = &base[..len];

            // Inputs of different lengths, where one is a prefix of the other
            check(a, &base);

            // A mismatch at every position, in every 16 byte chunk, the trailing
            // 8 byte word, and the remaining bytes. Flipping only the lowest or
            // highest bit checks that a bit difference maps to the right byte.
            for mismatch_at in 0..len {
                for flip in [0x01, 0x80, 0xFF] {
                    let mut b = a.to_vec();
                    b[mismatch_at] ^= flip;
                    check(a, &b);
                    check(a, &b[..=mismatch_at]);
                }
            }
        }
    }

    #[test]
    #[cfg(target_pointer_width = "64")]
    fn node_sizes() {
        const DEFAULT_PREFIX_LEN: usize = 10;
        assert_eq!(mem::size_of::<Header<DEFAULT_PREFIX_LEN>>(), 16);

        const EXPECTED_HEADER_SIZE: usize = DEFAULT_PREFIX_LEN.next_multiple_of(4) + 8;
        assert_eq!(EXPECTED_HEADER_SIZE, 20);

        // key map: 4 * (1 byte) = 4 bytes
        // child map: 4 * (8 bytes (on 64-bit platform)) = 32
        //
        // 4 bytes of padding are inserted after the `keys` field to align the field to
        // an 8 byte boundary.
        assert_eq!(
            mem::size_of::<InnerNode4<Box<[u8]>, usize, DEFAULT_PREFIX_LEN>>(),
            EXPECTED_HEADER_SIZE + 36
        );
        // key map: 16 * (1 byte) = 16 bytes
        // child map: 16 * (8 bytes (on 64-bit platform)) = 128
        assert_eq!(
            mem::size_of::<InnerNode16<Box<[u8]>, usize, DEFAULT_PREFIX_LEN>>(),
            EXPECTED_HEADER_SIZE + 140
        );
        // key map: 256 * (1 byte) = 256 bytes
        // child map: 48 * (8 bytes (on 64-bit platform)) = 384
        assert_eq!(
            mem::size_of::<InnerNode48<Box<[u8]>, usize, DEFAULT_PREFIX_LEN>>(),
            EXPECTED_HEADER_SIZE + 636
        );
        // child & key map: 256 * (8 bytes (on 64-bit platform)) = 2048
        assert_eq!(
            mem::size_of::<InnerNodeDirect<Box<[u8]>, usize, DEFAULT_PREFIX_LEN>>(),
            EXPECTED_HEADER_SIZE + 2044
        );

        // Assert that pointer is expected size and has non-null optimization
        assert_eq!(
            mem::size_of::<Option<OpaqueNodePtr<Box<[u8]>, (), DEFAULT_PREFIX_LEN>>>(),
            8
        );
        assert_eq!(
            mem::size_of::<OpaqueNodePtr<Box<[u8]>, (), DEFAULT_PREFIX_LEN>>(),
            8
        );
    }

    #[test]
    fn inner_node_type_for() {
        for node_type in [
            InnerNodeType::Node4,
            InnerNodeType::Node16,
            InnerNodeType::Node48,
            InnerNodeType::Node256,
        ] {
            for num_children in node_type.to_node_type().capacity_range() {
                assert_eq!(InnerNodeType::inner_node_type_for(num_children), node_type);
            }
        }
        assert_eq!(InnerNodeType::inner_node_type_for(0), InnerNodeType::Node4);
        assert_eq!(InnerNodeType::inner_node_type_for(1), InnerNodeType::Node4);
    }

    #[test]
    #[should_panic]
    fn inner_node_type_for_too_many_children_panic() {
        InnerNodeType::inner_node_type_for(257);
    }

    #[test]
    fn node_alignment() {
        assert_eq!(mem::align_of::<InnerNode4<Box<[u8]>, u8, 16>>(), 8);
        assert_eq!(mem::align_of::<InnerNode16<Box<[u8]>, u8, 16>>(), 8);
        assert_eq!(mem::align_of::<InnerNode48<Box<[u8]>, u8, 16>>(), 8);
        assert_eq!(mem::align_of::<InnerNodeDirect<Box<[u8]>, u8, 16>>(), 8);
        assert_eq!(mem::align_of::<LeafNode<Box<[u8]>, u8, 16>>(), 8);
        assert_eq!(mem::align_of::<Header<16>>(), 4);

        assert_eq!(
            mem::align_of::<InnerNode4<Box<[u8]>, u8, 16>>(),
            mem::align_of::<OpaqueValue>()
        );
        assert_eq!(
            mem::align_of::<InnerNode16<Box<[u8]>, u8, 16>>(),
            mem::align_of::<OpaqueValue>()
        );
        assert_eq!(
            mem::align_of::<InnerNode48<Box<[u8]>, u8, 16>>(),
            mem::align_of::<OpaqueValue>()
        );
        assert_eq!(
            mem::align_of::<InnerNodeDirect<Box<[u8]>, u8, 16>>(),
            mem::align_of::<OpaqueValue>()
        );
        assert_eq!(
            mem::align_of::<LeafNode<Box<[u8]>, u8, 16>>(),
            mem::align_of::<OpaqueValue>()
        );

        let mut leaf = LeafNode::<Box<[u8]>, (), 16>::new(vec![].into(), ());
        let leaf_ptr = NodePtr::from(&mut leaf).to_opaque();

        let n4 = InnerNode4::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );
        let n16 = InnerNode4::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );
        let n48 = InnerNode4::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );
        let n256 = InnerNode4::<Box<[u8]>, (), 16>::from_two_children(
            &[],
            0,
            (0, leaf_ptr),
            (1, leaf_ptr),
        );

        let n4_ptr = (&n4 as *const InnerNode4<Box<[u8]>, (), 16>).addr();
        let n16_ptr = (&n16 as *const InnerNode4<Box<[u8]>, (), 16>).addr();
        let n48_ptr = (&n48 as *const InnerNode4<Box<[u8]>, (), 16>).addr();
        let n256_ptr = (&n256 as *const InnerNode4<Box<[u8]>, (), 16>).addr();

        // Ensure that there are 3 bits of unused space in the node pointer because of
        // the alignment.
        assert!(n4_ptr.trailing_zeros() >= 3);
        assert!(n16_ptr.trailing_zeros() >= 3);
        assert!(n48_ptr.trailing_zeros() >= 3);
        assert!(n256_ptr.trailing_zeros() >= 3);
    }

    pub(crate) fn inner_node_write_child_test<const PREFIX_LEN: usize, N>(num_children: usize)
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = (0..num_children)
            .map(|_| LeafNode::new(vec![].into(), ()))
            .collect();

        let leaf_pointers: Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>> = leaves
            .iter_mut()
            .map(|leaf| NodePtr::from(leaf).to_opaque())
            .collect();

        let mut node = N::from_two_children(&[], 0, (0, leaf_pointers[0]), (1, leaf_pointers[1]));

        assert!(!node.is_full());

        for (idx, leaf_pointer) in leaf_pointers[2..].iter().copied().enumerate() {
            node.write_child(u8::try_from(idx + 2).unwrap(), leaf_pointer);
        }

        for (idx, leaf_pointer) in leaf_pointers.iter().copied().enumerate() {
            assert_eq!(
                node.lookup_child(u8::try_from(idx).unwrap()),
                Some(leaf_pointer)
            );
        }

        assert!(node.is_full());
    }

    pub fn inner_node_remove_child_test<const PREFIX_LEN: usize, N>(num_children: usize)
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = (0..num_children)
            .map(|_| LeafNode::new(vec![].into(), ()))
            .collect();

        let leaf_pointers: Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>> = leaves
            .iter_mut()
            .map(|leaf| NodePtr::from(leaf).to_opaque())
            .collect();

        let mut node = N::from_two_children(&[], 0, (0, leaf_pointers[0]), (1, leaf_pointers[1]));

        assert!(!node.is_full());

        for (idx, leaf_pointer) in leaf_pointers[2..].iter().copied().enumerate() {
            node.write_child(u8::try_from(idx + 2).unwrap(), leaf_pointer);
        }

        for (idx, leaf_pointer) in leaf_pointers.iter().copied().enumerate() {
            assert_eq!(
                node.lookup_child(u8::try_from(idx).unwrap()),
                Some(leaf_pointer)
            );
        }

        for (idx, leaf_pointer) in leaf_pointers.iter().copied().enumerate() {
            assert_eq!(
                node.remove_child(u8::try_from(idx).unwrap()),
                Some(leaf_pointer)
            );

            assert_eq!(node.lookup_child(u8::try_from(idx).unwrap()), None);
        }

        assert!(!node.is_full());
    }

    /// Run `check` on different cases of inner nodes of type `N`.
    ///
    /// Every third child of the node is an inner node and the rest are leaves.
    /// `dealloc_prepare` is called prior to handing the node to `check`, along
    /// with the inner node children and then the leaf children that the node had.
    fn for_each_dealloc_prepared_node<const PREFIX_LEN: usize, N>(
        check: impl Fn(
            N,
            Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>>,
            Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>>,
        ),
    ) where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        let capacity = *N::TYPE.capacity_range().end();
        let full: Vec<u8> = (0..=u8::MAX).take(capacity).collect();
        let full_highest_keys: Vec<u8> = (0..=u8::MAX).rev().take(capacity).collect();
        let half_full_spread_out: Vec<u8> = (0..=u8::MAX)
            .step_by(256 / (capacity / 2))
            .take(capacity / 2)
            .collect();
        let every_third: Vec<u8> = full.iter().copied().step_by(3).collect();

        // Each case is the keys to insert, then the keys to remove
        let cases: [(&[u8], &[u8]); 6] = [
            (&full, &[]),
            (&full_highest_keys, &[]),
            (&half_full_spread_out, &[]),
            (&[0, 1], &[]),
            (&[255, 100], &[]),
            (&full, &every_third),
        ];

        for (inserted_keys, removed_keys) in cases {
            let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = inserted_keys
                .iter()
                .map(|_| LeafNode::new(vec![].into(), ()))
                .collect();

            // These are never dereferenced through the node, they only need to be inner node
            // pointers.
            let mut inner_children: Vec<InnerNode4<Box<[u8]>, (), PREFIX_LEN>> = inserted_keys
                .iter()
                .map(|_| {
                    let leaf = NodePtr::from(&mut leaves[0]).to_opaque();
                    InnerNode4::from_two_children(&[], 0, (0, leaf), (1, leaf))
                })
                .collect();

            // The leaves and inner children will be cleaned up by drop at the end of this loop
            // block, so the node is only valid until that point.
            let mut children: Vec<ChildEdge<Box<[u8]>, (), PREFIX_LEN>> = inserted_keys
                .iter()
                .copied()
                .zip(leaves.iter_mut().zip(inner_children.iter_mut()))
                .enumerate()
                .map(|(idx, (key, (leaf, inner)))| {
                    if idx % 3 == 2 {
                        (key, NodePtr::from(inner).to_opaque())
                    } else {
                        (key, NodePtr::from(leaf).to_opaque())
                    }
                })
                .collect();

            let mut node = N::from_two_children(&[], 0, children[0], children[1]);
            for (key, child) in &children[2..] {
                node.write_child(*key, *child);
            }

            for key in removed_keys {
                assert!(node.remove_child(*key).is_some());
            }
            children.retain(|(key, _)| !removed_keys.contains(key));

            // SAFETY: This is called once, and `check` only uses the node for deallocation
            unsafe { node.dealloc_prepare() };

            let (leaf_children, inner_children) = children
                .into_iter()
                .map(|(_, child)| child)
                .partition(|child| child.is::<LeafNode<Box<[u8]>, (), PREFIX_LEN>>());
            check(node, inner_children, leaf_children);
        }
    }

    fn take_remaining_child<const PREFIX_LEN: usize>(
        remaining: &mut Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>>,
        child: OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>,
    ) {
        let idx = remaining
            .iter()
            .position(|other| *other == child)
            .expect("popped pointer should be a child that was not popped before");
        remaining.swap_remove(idx);
    }

    /// For the given inner node type (specified by `N`), check that `pop_child` returns every child
    /// node pointer exactly once, then returns `None`.
    pub(crate) fn inner_node_pop_child_test<const PREFIX_LEN: usize, N>()
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        for_each_dealloc_prepared_node::<PREFIX_LEN, N>(|mut node, inner, leaves| {
            let mut remaining = [inner, leaves].concat();
            // SAFETY: `dealloc_prepare` was already called on this node
            while let Some(child) = unsafe { node.pop_child() } {
                take_remaining_child(&mut remaining, child);
                assert_eq!(node.header().num_children(), remaining.len());
            }

            assert!(remaining.is_empty(), "not all children were popped");
            // SAFETY: Same as above
            assert_eq!(unsafe { node.pop_child() }, None);
            // check that the `None` is persistent
            // SAFETY: Same as above
            assert_eq!(unsafe { node.pop_child() }, None);
        });
    }

    /// For the given inner node type (specified by `N`), check that the backup slot keeps its value
    /// across different scenarios of mutations (or not).
    pub(crate) fn inner_node_backup_slot_test<const PREFIX_LEN: usize, N>()
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        // The node never dereferences the backup pointer, so leaves can be used as "parent nodes"
        let mut parent_a = LeafNode::new(vec![].into(), ());
        let mut parent_b = LeafNode::new(vec![].into(), ());
        let parent_a = NodePtr::from(&mut parent_a).to_opaque();
        let parent_b = NodePtr::from(&mut parent_b).to_opaque();

        for_each_dealloc_prepared_node::<PREFIX_LEN, N>(|mut node, inner, leaves| {
            let mut remaining = [inner, leaves].concat();
            // SAFETY: `dealloc_prepare` was already called on this node
            let child = unsafe { node.pop_child() }.unwrap();
            take_remaining_child(&mut remaining, child);

            // SAFETY: A child was popped, so the node is not full
            unsafe { node.write_backup_slot(parent_a) };
            // SAFETY: The backup slot was written above
            assert_eq!(unsafe { node.read_backup_slot() }, parent_a);

            // SAFETY: `dealloc_prepare` was already called on this node
            while let Some(child) = unsafe { node.pop_child() } {
                take_remaining_child(&mut remaining, child);
                // SAFETY: The backup slot was written above
                assert_eq!(unsafe { node.read_backup_slot() }, parent_a);
            }
            assert!(remaining.is_empty(), "not all children were popped");

            // The slot can be written again, and the last write wins
            // SAFETY: The node is empty
            unsafe { node.write_backup_slot(parent_b) };
            // SAFETY: The backup slot was written above
            assert_eq!(unsafe { node.read_backup_slot() }, parent_b);
        });
    }

    /// For the given inner node type (specified by `N`), check that `pop_inner_child` returns every
    /// inner node child exactly once and no leaf children, then returns `None`.
    pub(crate) fn inner_node_pop_inner_child_test<const PREFIX_LEN: usize, N>()
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        // The node never dereferences the backup pointer, so a leaf can be used as "parent node"
        let mut parent = LeafNode::new(vec![].into(), ());
        let parent = NodePtr::from(&mut parent).to_opaque();

        for_each_dealloc_prepared_node::<PREFIX_LEN, N>(
            |mut node, mut remaining_inner, _leaves| {
                // SAFETY: `dealloc_prepare` was already called on this node
                while let Some(child) = unsafe { node.pop_inner_child() } {
                    // This panics for leaf children, since they are not in `remaining_inner`
                    take_remaining_child(&mut remaining_inner, child.to_opaque());

                    // SAFETY: A child was popped, so the node is not full
                    unsafe { node.write_backup_slot(parent) };
                    // SAFETY: The backup slot was written above
                    assert_eq!(unsafe { node.read_backup_slot() }, parent);
                }

                assert!(
                    remaining_inner.is_empty(),
                    "not all inner children were popped"
                );
                // check that the `None` is persistent
                // SAFETY: Same as above
                assert!(unsafe { node.pop_inner_child() }.is_none());
            },
        );
    }

    pub(crate) fn inner_node_shrink_test<const PREFIX_LEN: usize, N>(num_children: usize)
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = (0..num_children)
            .map(|_| LeafNode::new(vec![].into(), ()))
            .collect();

        let leaf_pointers: Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>> = leaves
            .iter_mut()
            .map(|leaf| NodePtr::from(leaf).to_opaque())
            .collect();

        let mut node = N::from_two_children(&[], 0, (0, leaf_pointers[0]), (1, leaf_pointers[1]));

        for (idx, leaf_pointer) in leaf_pointers[2..].iter().copied().enumerate() {
            node.write_child(u8::try_from(idx + 2).unwrap(), leaf_pointer);
        }

        let shrunk_node = node.shrink();

        for (idx, leaf_pointer) in leaf_pointers.into_iter().enumerate() {
            assert_eq!(
                shrunk_node.lookup_child(u8::try_from(idx).unwrap()),
                Some(leaf_pointer)
            );
        }
    }

    pub(crate) fn inner_node_min_max_test<const PREFIX_LEN: usize, N>(num_children: usize)
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        assert!(
            num_children >= 2,
            "test harness must specify more than 1 child"
        );

        let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = (0..num_children)
            .map(|_| LeafNode::new(vec![].into(), ()))
            .collect();

        let leaf_pointers: Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>> = leaves
            .iter_mut()
            .map(|leaf| NodePtr::from(leaf).to_opaque())
            .collect();

        let mut node = N::from_two_children(&[], 0, (0, leaf_pointers[0]), (1, leaf_pointers[1]));

        for (idx, leaf_pointer) in leaf_pointers[2..].iter().copied().enumerate() {
            node.write_child(u8::try_from(idx + 2).unwrap(), leaf_pointer);
        }

        assert_eq!(node.header().num_children(), num_children);

        // generate list of interleaved `[(0, num_children - 1), (1, num_children -
        // 2), (2, num_children - 3), ..., (midpoint, num_children - midpoint + 1)]`
        let midpoint = num_children / 2;
        let interleaved = (0..midpoint).zip((midpoint..num_children).rev());

        for (min_idx, max_idx) in interleaved {
            let (min_key_fragment, min_leaf_node) = node.min();
            assert_eq!(min_leaf_node, node.remove_child(min_key_fragment).unwrap());
            let expected_min_leaf_node =
                NodePtr::from(leaves.get_mut(min_idx).unwrap()).to_opaque();
            assert_eq!(expected_min_leaf_node, min_leaf_node);

            let (max_key_fragment, max_leaf_node) = node.max();
            assert_eq!(max_leaf_node, node.remove_child(max_key_fragment).unwrap());
            let expected_max_leaf_node =
                NodePtr::from(leaves.get_mut(max_idx).unwrap()).to_opaque();
            assert_eq!(expected_max_leaf_node, max_leaf_node);
        }

        assert_eq!(node.header().num_children(), 0);
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum SiblingKey {
        Next(u8),
        Previous(u8),
    }

    pub(crate) fn nearest_sibling_keys<const PREFIX_LEN: usize, N>(
        child_keys: &[u8],
        queries: impl IntoIterator<Item = u8>,
    ) -> Vec<SiblingKey>
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        assert!(
            child_keys.len() >= 2,
            "test harness must specify at least 2 children"
        );

        let mut leaves: Vec<LeafNode<Box<[u8]>, (), PREFIX_LEN>> = child_keys
            .iter()
            .map(|_| LeafNode::new(vec![].into(), ()))
            .collect();

        let leaf_pointers: Vec<OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>> = leaves
            .iter_mut()
            .map(|leaf| NodePtr::from(leaf).to_opaque())
            .collect();

        let mut node = N::from_two_children(
            &[],
            0,
            (child_keys[0], leaf_pointers[0]),
            (child_keys[1], leaf_pointers[1]),
        );

        for (key, leaf_pointer) in child_keys.iter().zip(&leaf_pointers).skip(2) {
            node.write_child(*key, *leaf_pointer);
        }

        assert_eq!(node.header().num_children(), child_keys.len());

        let key_for_pointer = |ptr: OpaqueNodePtr<Box<[u8]>, (), PREFIX_LEN>| {
            let idx = leaf_pointers.iter().position(|p| *p == ptr).unwrap();
            child_keys[idx]
        };

        queries
            .into_iter()
            .map(|query| match node.nearest_sibling(query) {
                Sibling::Next(ptr) => SiblingKey::Next(key_for_pointer(ptr)),
                Sibling::Previous(ptr) => SiblingKey::Previous(key_for_pointer(ptr)),
            })
            .collect()
    }

    pub(crate) fn inner_node_nearest_sibling_test<const PREFIX_LEN: usize, N>(child_keys: &[u8])
    where
        N: InnerNode<PREFIX_LEN, Key = Box<[u8]>, Value = ()>,
    {
        let results = nearest_sibling_keys::<PREFIX_LEN, N>(child_keys, 0..=u8::MAX);

        for (query, result) in (0..=u8::MAX).zip(results) {
            let successor = child_keys.iter().copied().filter(|k| *k > query).min();
            let predecessor = child_keys.iter().copied().filter(|k| *k < query).max();

            match result {
                SiblingKey::Next(key) => assert_eq!(
                    Some(key),
                    successor,
                    "query [{query}] returned a next sibling that is not the successor"
                ),
                SiblingKey::Previous(key) => assert_eq!(
                    Some(key),
                    predecessor,
                    "query [{query}] returned a previous sibling that is not the predecessor"
                ),
            }
        }
    }

    // --------------------------------------- ITERATORS
    // ---------------------------------------

    pub(crate) type FixtureReturn<Node, const N: usize> = (
        Node,
        [LeafNode<Box<[u8]>, (), 16>; N],
        [OpaqueNodePtr<Box<[u8]>, (), 16>; N],
    );
}
