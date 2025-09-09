//! This module contains the implementation of `clone()` for the trie.

use alloc::vec::Vec;

use crate::{
    allocator::Allocator,
    raw::{InnerNode, InnerNodeOp, LeafNode, Node, NodePtr, OpaqueNodePtr, Shape},
    AsBytes,
};

/// The result of cloning a trie
#[derive(Debug)]
pub struct CloneResult<SHAPE: Shape, const PREFIX_LEN: usize> {
    /// The new root node of the trie
    pub root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    /// The first leaf in the trie, aka the leaf with the minimum key
    pub min_leaf: NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>,
    /// The last leaf in the trie, aka the leaf with the maximum key
    pub max_leaf: NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>,
}

/// Clone the given trie and all the key-values paired contained.
///
/// This function does not use recursion to clone, so it should not cause stack
/// overflow when cloning a deep trie.
///
/// # Safety
///
/// This function can only be called while there are no mutable references to
/// any of the nodes in this trie.
pub unsafe fn clone_unchecked<SHAPE: Shape, A: Allocator, const PREFIX_LEN: usize>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    alloc: &A,
) -> CloneResult<SHAPE, PREFIX_LEN>
where
    SHAPE::Key: Clone + AsBytes,
    SHAPE::Value: Clone,
{
    // (expected number of children, Pointer to inner node)
    let mut unfinished_nodes_stack: Vec<(usize, OpaqueNodePtr<SHAPE, PREFIX_LEN>)> = Vec::new();
    // (Key byte of this node, node pointer)
    let mut dfs_stack: Vec<(u8, OpaqueNodePtr<SHAPE, PREFIX_LEN>)> = Vec::new();

    let mut new_root_node: Option<OpaqueNodePtr<SHAPE, PREFIX_LEN>> = None;
    let mut first_leaf: Option<NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>> = None;
    let mut previous_leaf: Option<NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>> = None;

    // We're okay to fabricate a key_byte for the root, since it will never be
    // inserted into a parent node
    dfs_stack.push((u8::MAX, root));

    while let Some((key_byte, current_ptr)) = dfs_stack.pop() {
        // SAFETY: The `clone_unchecked` safety comment covers other mutable references
        // to the original trie, and we guarantee here there are no mutable references
        // to nodes in the `unfinished_node_stack`.
        //
        //
        if let Err((leaf_node_ptr, _)) = unsafe {
            current_ptr.map_inner_node(CloneInnerNode {
                unfinished_nodes_stack: &mut unfinished_nodes_stack,
                dfs_stack: &mut dfs_stack,
                new_root_node: &mut new_root_node,
                key_byte,
                alloc,
            })
        } {
            // SAFETY: The `clone_unchecked` safety comment covers other mutable references
            // to the original trie
            let leaf = unsafe { leaf_node_ptr.as_ref() };

            let new_leaf = leaf.clone_without_siblings();
            let new_leaf_ptr = NodePtr::allocate_node_ptr(new_leaf, alloc);
            if let Some(previous_ptr) = previous_leaf {
                // SAFETY: The `clone_unchecked` safety comment covers other mutable references
                // to the original trie
                unsafe { LeafNode::insert_after(new_leaf_ptr, previous_ptr) };
            }
            previous_leaf = Some(new_leaf_ptr);
            let _ = first_leaf.get_or_insert(new_leaf_ptr);

            // SAFETY: There are no mutable references to any nodes in the
            // `unfinished_nodes_stack`. Also, the `CloneInnerNode::call` function will only
            // add inner nodes to the `unfinished_nodes_stack`.
            unsafe {
                update_parent(
                    &mut unfinished_nodes_stack,
                    &mut new_root_node,
                    key_byte,
                    new_leaf_ptr,
                )
            };
        }
    }

    assert!(
        unfinished_nodes_stack.is_empty(),
        "The list of unfinished nodes must be empty when exiting the loop"
    );

    CloneResult {
        root: new_root_node.expect("there should be at least one cloned node"),
        min_leaf: first_leaf.expect("should visit at least one leaf in a non-empty trie"),
        max_leaf: previous_leaf.expect("should visit at least one leaf in a non-empty trie"),
    }
}

/// Update the current parent node with the newly cloned child, inserting it
/// at the given key byte.
///
/// If the parent is finished, meaning it has the expected number of
/// children, this function pops that node off the unfinished stack.
///
/// This function also updates the "new root node", which is inferred by
/// recording the node that is passed when the unfinished stack is empty.
///
/// # Safety
///
/// This function can only be called while there are no other mutable
/// references to the nodes of the cloned (in-progress) trie.
///
/// Additionally, the `unfinished_nodes_stack` must only contain inner nodes, no
/// leaf nodes.
unsafe fn update_parent<N, SHAPE: Shape, const PREFIX_LEN: usize>(
    unfinished_nodes_stack: &mut Vec<(usize, OpaqueNodePtr<SHAPE, PREFIX_LEN>)>,
    new_root_node: &mut Option<OpaqueNodePtr<SHAPE, PREFIX_LEN>>,
    key_byte: u8,
    new_node_ptr: NodePtr<SHAPE, PREFIX_LEN, N>,
) where
    N: Node<SHAPE, PREFIX_LEN>,
{
    let Some((expected_num_children, parent)) = unfinished_nodes_stack.last() else {
        debug_assert!(
            new_root_node.is_none(),
            "First cloned node [{new_root_node:?}] is present while unfinished node stack is empty",
        );
        // We know this is the root node since it has no parent
        *new_root_node = Some(new_node_ptr.to_opaque());
        return;
    };

    // SAFETY: Covered by function safety doc AND the lifetime of this mutable
    // reference is scoped to this block, and does not escape
    let updated_num_children =
        match unsafe { parent.inner_node_write_child(key_byte, new_node_ptr.to_opaque()) } {
            Ok(v) => v,
            Err(_) => {
                unreachable!("function preconditions require stack to only contain inner node")
            },
        };

    debug_assert!(
        updated_num_children <= *expected_num_children,
        "should never add more [{updated_num_children}] than the expected number of children \
         [{expected_num_children}]"
    );
    if updated_num_children == *expected_num_children {
        // This inner node is finished, all the children have been added
        let _ = unfinished_nodes_stack.pop().expect("last was Some");
    }
}

/// See [`CloneInnerNode::call`] (see the concrete impl docs, not the trait method docs, needs [rust#74563](https://github.com/rust-lang/rust/issues/74563)).
#[derive(Debug)]
struct CloneInnerNode<'a, SHAPE: Shape, const PREFIX_LEN: usize, A> {
    unfinished_nodes_stack: &'a mut Vec<(usize, OpaqueNodePtr<SHAPE, PREFIX_LEN>)>,
    dfs_stack: &'a mut Vec<(u8, OpaqueNodePtr<SHAPE, PREFIX_LEN>)>,
    new_root_node: &'a mut Option<OpaqueNodePtr<SHAPE, PREFIX_LEN>>,
    key_byte: u8,
    alloc: &'a A,
}

impl<'a, SHAPE: Shape, const PREFIX_LEN: usize, A> InnerNodeOp<SHAPE, PREFIX_LEN>
    for CloneInnerNode<'a, SHAPE, PREFIX_LEN, A>
where
    A: Allocator,
{
    type Output = ();

    /// This function starts cloning the inner node, and updates the various
    /// stacks so that the new node will be updated as tree traversal continues.
    ///
    /// This function will only append inner nodes to the
    /// `unfinished_node_stack`.
    ///
    /// # Safety
    ///
    ///  - This function can only be called while there are no mutable
    ///    references to any of the nodes in the trie referenced by `inner_ptr`.
    ///  - There must not be any other mutable references to nodes in the
    ///    `unfinished_nodes_stack` stack.
    ///  - More of a post-condition, but the `unfinished_nodes_stack` must only
    ///    contain inner nodes.
    #[inline]
    unsafe fn call<N: InnerNode<SHAPE, PREFIX_LEN>>(
        self,
        inner_node_ptr: NodePtr<SHAPE, PREFIX_LEN, N>,
    ) -> Self::Output {
        let Self {
            unfinished_nodes_stack,
            dfs_stack,
            new_root_node,
            key_byte,
            alloc,
        } = self;

        // SAFETY: Covered by function safety comment
        let inner = unsafe { inner_node_ptr.as_ref() };

        // We add the node children in reverse order so that the first child lands on
        // the top of the stack. That ensures we iterate DFS and visit the nodes
        // in-order, not reversed
        dfs_stack.extend(inner.iter().rev());

        let mut header = inner.header().clone();
        header.reset_num_children();
        let new_node = N::from_header(header);
        // At this point the header records 0 children, but has a copy of the prefix
        // from the original node There are no child pointers in the node

        let new_node_ptr = NodePtr::allocate_node_ptr(new_node, alloc);

        // SAFETY: Covered by function safety doc, since there are no other mutable
        // references to nodes in the `unfinished_nodes_stack` stack. The safety docs
        // also cover the condition that the `unfinished_nodes_stack` must only contain
        // inner nodes.
        unsafe {
            update_parent(
                unfinished_nodes_stack,
                new_root_node,
                key_byte,
                new_node_ptr,
            )
        };

        // Get the expected number of children from the original header
        let expected_num_children = inner.header().num_children();
        unfinished_nodes_stack.push((expected_num_children, new_node_ptr.to_opaque()));
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use alloc::boxed::Box;
    use core::fmt;

    use super::*;
    use crate::{
        testing::{
            generate_key_fixed_length, generate_key_with_prefix, generate_keys_skewed, swap,
            PrefixExpansion,
        },
        visitor::WellFormedChecker,
        TreeMap,
    };

    #[track_caller]
    fn check<K: AsBytes + Clone + PartialEq + fmt::Debug>(keys: impl IntoIterator<Item = K>) {
        let mut tree = TreeMap::new();
        for (key, value) in keys.into_iter().enumerate().map(swap) {
            tree.try_insert(key, value).unwrap();
        }

        let new_tree = tree.clone();

        for (key, expected_value) in &tree {
            assert_eq!(tree.get(key).unwrap(), expected_value);
        }

        assert_eq!(new_tree.len(), tree.len());
        assert_eq!(new_tree, tree);

        let _ = WellFormedChecker::check(&new_tree).expect("tree should be well-formed");
    }

    #[test]
    fn clone_small_trees() {
        check([[0u8, 0], [171, 171], [65, 229]]);
        check(generate_key_fixed_length(if cfg!(miri) {
            [3; 2]
        } else {
            [17; 2]
        }));
        check(generate_keys_skewed(if cfg!(miri) { 16 } else { 127 }));
    }

    #[test]
    fn clone_empty_tree() {
        check::<Box<[u8]>>([])
    }

    #[test]
    fn clone_singleton_tree() {
        check([[0, 0, 0, 0, 0]])
    }

    #[test]
    fn clone_tree_with_prefixes() {
        check(generate_key_with_prefix(
            [2; 3],
            [PrefixExpansion {
                base_index: 0,
                expanded_length: 3,
            }],
        ))
    }
}
