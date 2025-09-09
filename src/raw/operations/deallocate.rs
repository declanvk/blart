use alloc::vec::Vec;

use crate::{
    allocator::Allocator,
    raw::{InnerNode, InnerNodeOp, LeafNode, NodePtr, OpaqueNodePtr, RawIterator, Shape},
};

/// Deallocate all the leaf nodes in the linked list starting that are within
/// the given iterator.
///
/// # Safety
///  - This function must only be called once for this `start` node and all
///    following leaf nodes in the linked list, otherwise a double-free could
///    result.
///  - This function should not be called concurrently with any read of the
///    tree, otherwise it could result in a use-after-free.
///  - `alloc` must be the same allocator which was used to allocate all the
///    leaves of the tree.
pub unsafe fn deallocate_leaves<SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator>(
    mut leaf_range: RawIterator<SHAPE, PREFIX_LEN>,
    alloc: &A,
) {
    // SAFETY: Covered by function safety doc
    while let Some(leaf_ptr) = unsafe { leaf_range.next() } {
        // SAFETY: Covered by function safety doc
        let _ = unsafe { NodePtr::deallocate_node_ptr(leaf_ptr, alloc) };
    }
}

/// Deallocate the given node and all children of the given node except for
/// leaf nodes.
///
/// # Safety
///  - This function must only be called once for this root node and all
///    descendants, otherwise a double-free could result.
///  - This function should not be called concurrently with any read of the
///    tree, otherwise it could result in a use-after-free.
///  - `alloc` must be the same allocator which was used to allocate all the
///    inner nodes of the tree.
pub unsafe fn deallocate_tree_non_leaves<SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    alloc: &A,
) {
    #[inline]
    fn not_leaf<SHAPE: Shape, const PREFIX_LEN: usize>(
        node: &OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    ) -> bool {
        !node.is::<LeafNode<SHAPE, PREFIX_LEN>>()
    }

    if root.is::<LeafNode<SHAPE, PREFIX_LEN>>() {
        return;
    }

    let mut stack = Vec::new();

    stack.push(root);

    while let Some(next_node_ptr) = stack.pop() {
        // SAFETY: Covered by function safety doc
        if let Err(_) = unsafe {
            next_node_ptr.map_inner_node(DeallocateInnerNode {
                stack: &mut stack,
                filter_children: not_leaf,
                alloc,
            })
        } {
            unreachable!("should never encounter a leaf node")
        }
    }
}

/// Deallocate the given node and all children of the given node.
///
/// This will also deallocate the leaf nodes with their value type data.
/// This function returns the number of leaf nodes deallocated.
///
/// # Safety
///  - This function must only be called once for this root node and all
///    descendants, otherwise a double-free could result.
///  - This function should not be called concurrently with any read of the
///    tree, otherwise it could result in a use-after-free.
///  - `alloc` must be the same allocator which was used to allocate all the
///    nodes of the tree.
pub unsafe fn deallocate_tree<SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    alloc: &A,
) -> usize {
    #[inline]
    fn accept_all<SHAPE: Shape, const PREFIX_LEN: usize>(
        _: &OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    ) -> bool {
        true
    }

    let mut count = 0;
    let mut stack = Vec::new();

    stack.push(root);

    while let Some(next_node_ptr) = stack.pop() {
        // SAFETY: Covered by function safety doc
        if let Err((leaf_node_ptr, _)) = unsafe {
            next_node_ptr.map_inner_node(DeallocateInnerNode {
                stack: &mut stack,
                filter_children: accept_all,
                alloc,
            })
        } {
            // SAFETY: The single call per node requirement is enforced by the safety
            // requirements on this function.
            drop(unsafe { NodePtr::deallocate_node_ptr(leaf_node_ptr, alloc) });
            count += 1;
        }
    }
    count
}

/// See [`DeallocateInnerNode::call`] (see the concrete impl docs, not the trait method docs, needs [rust#74563](https://github.com/rust-lang/rust/issues/74563)).
#[derive(Debug)]
struct DeallocateInnerNode<'a, SHAPE: Shape, const PREFIX_LEN: usize, A> {
    stack: &'a mut Vec<OpaqueNodePtr<SHAPE, PREFIX_LEN>>,
    filter_children: for<'b> fn(&'b OpaqueNodePtr<SHAPE, PREFIX_LEN>) -> bool,
    alloc: &'a A,
}

impl<'a, SHAPE: Shape, const PREFIX_LEN: usize, A> InnerNodeOp<SHAPE, PREFIX_LEN>
    for DeallocateInnerNode<'a, SHAPE, PREFIX_LEN, A>
where
    A: Allocator,
{
    type Output = ();

    /// This function will read an [`InnerNode`] and place all children that
    /// satisfy the `filter_children` predicate on the `stack`. Then it will
    /// deallocate the given [`InnerNode`].
    ///
    /// # Safety
    ///  - This function must only be called once for this inner node
    ///  - This function cannot be called concurrently with any read of
    ///    modification of the trie.
    #[inline]
    unsafe fn call<N: InnerNode<SHAPE, PREFIX_LEN>>(
        self,
        inner_node_ptr: NodePtr<SHAPE, PREFIX_LEN, N>,
    ) -> Self::Output {
        let Self {
            stack,
            filter_children,
            alloc,
        } = self;
        {
            // SAFETY: The scope of this reference is bounded and we enforce that no
            // mutation of the reference memory takes place within the lifetime. The
            // deallocation of the node happens outside of this block, after the lifetime
            // ends.
            let inner_node = unsafe { inner_node_ptr.as_ref() };

            // SAFETY: This iterator only lives for this block, a subset of the shared
            // lifetime of the `inner_node` variable. By the safety requirements of the
            // `deallocate_inner_node` function, no other mutation of this node can happen
            // while this iterator is live.
            let iter = inner_node.iter();
            stack.extend(iter.map(|(_, child)| child).filter(filter_children));
        }

        // SAFETY: The single call per node requirement is enforced by the safety
        // requirements on this function.
        drop(unsafe { NodePtr::deallocate_node_ptr(inner_node_ptr, alloc) });
    }
}
