use core::alloc::Allocator;

use crate::raw::{
    ConcreteInnerNodePtr, InnerNode, NodePtr, OpaqueNodePtr, match_concrete_inner_node_ptr,
    match_concrete_node_ptr,
};

/// Deallocate the given node and all children of the given node except for
/// leaf nodes.
///
/// # Safety
///  - This function must only be called once for this root node and all descendants, otherwise a
///    double-free could result.
///  - This function should not be called concurrently with any read of the tree, otherwise it could
///    result in a use-after-free.
///  - `alloc` must be the same allocator which was used to allocate all the inner nodes of the
///    tree.
pub unsafe fn deallocate_tree_non_leaves<K, V, const PREFIX_LEN: usize, A: Allocator>(
    root: OpaqueNodePtr<K, V, PREFIX_LEN>,
    alloc: &A,
) {
    // SAFETY:
    //  - caller requirement covers no concurrent access
    //  - caller requirement covers only calling once
    //  - caller requirement covers `alloc` being same allocator which was used to allocate all the
    //    inner nodes of the tree. We don't care about leaf nodes in this case, since
    //    `DEALLOCATE_LEAVES` is `false`.
    let _ = unsafe { deallocate_tree_dfw::<_, _, _, _, false>(root, alloc) };
}

/// Deallocate the given node and all children of the given node.
///
/// This will also deallocate the leaf nodes with their value type data.
/// This function returns the amount of leaf nodes deallocated.
///
///
/// If the `Drop` implementation of either `K` or `V` panics while deallocating the tree, then all
/// the inner and leaf nodes which have not yet been deallocated will be left. In that scenario, the
/// tree rooted by `root` must never be accessed ever again, else there could be a use-after-free.
///
/// # Safety
///  - This function must only be called once for this root node and all descendants, otherwise a
///    double-free could result.
///  - This function should not be called concurrently with any read of the tree, otherwise it could
///    result in a use-after-free.
///  - `alloc` must be the same allocator which was used to allocate all the nodes of the tree.
pub unsafe fn deallocate_tree<K, V, const PREFIX_LEN: usize, A: Allocator>(
    root: OpaqueNodePtr<K, V, PREFIX_LEN>,
    alloc: &A,
) -> usize {
    // SAFETY:
    //  - caller requirement covers no concurrent access
    //  - caller requirement covers only calling once
    //  - caller requirement covers `alloc` being same allocator that created the tree
    unsafe { deallocate_tree_dfw::<_, _, _, _, true>(root, alloc) }
}

/// Deallocate all inner nodes and (contingent on `DEALLOCATE_LEAVES`) leaf nodes in the given tree.
///
/// Returns the number of leaves deallocated, which is always 0 if `DEALLOCATE_LEAVES` is `false`.
///
/// This function does not allocate scratch space to traverse the tree.
///
/// # Safety
///
///  - No other concurrent access to the `root` node or any of its descendants
///  - This function should only be called once for the `root` and then never again on the `root` or
///    any child node of the `root`.
///  - `alloc` must be the same allocator which was used to allocate all the nodes of the tree. Leaf
///    nodes are not included in this condition if `DEALLOCATE_LEAVES` is `false`.
unsafe fn deallocate_tree_dfw<
    K,
    V,
    const PREFIX_LEN: usize,
    A: Allocator,
    const DEALLOCATE_LEAVES: bool,
>(
    root: OpaqueNodePtr<K, V, PREFIX_LEN>,
    alloc: &A,
) -> usize {
    /// This enum encodes the control flow of the deallocation algorithm.
    enum Step<K, V, const PREFIX_LEN: usize> {
        /// The tree visit is completed
        Finished,
        /// We need to move up in tree because we've finished visiting all the children of the
        /// current inner node
        Ascend {
            parent: ConcreteInnerNodePtr<K, V, PREFIX_LEN>,
        },
        /// We need to move down in the tree because we discovered a new inner node child
        Descend {
            child: ConcreteInnerNodePtr<K, V, PREFIX_LEN>,
        },
    }

    /// This enum indicates to the `visit` function where we're entering the new node from.
    enum EntryFrom<K, V, const PREFIX_LEN: usize> {
        /// The new node is the child of the given parent node.
        Parent {
            parent: ConcreteInnerNodePtr<K, V, PREFIX_LEN>,
        },
        /// We're ascending from the child node and need to recover the parent node from the backup
        /// slot.
        Child,
    }

    /// Visit the given inner node to deallocate or continue the deallocation process.
    ///
    /// # Safety
    ///
    ///  - `node_ptr` must point to a live inner node and there must be no concurrent access.
    ///  - The first call to this function for a given `node_ptr` must pass [`EntryFrom::Parent`],
    ///    and the `parent` argument must be the node's parent, or the node itself if it is the
    ///    root.
    ///  - Every later call for a given `node_ptr` must pass [`EntryFrom::Child`], provided that the
    ///    previous `visit` call for the same `node_ptr` returned [`Step::Descend`] and the child
    ///    from that result has been deallocated.
    ///  - If this function returns [`Step::Ascend`] or [`Step::Finished`], then the node has been
    ///    deallocated and must not be used again.
    ///  - `alloc` must be the same allocator which was used to allocate all the nodes of the tree.
    ///    Leaf nodes are not included in this condition if `DEALLOCATE_LEAVES` is `false`.
    #[inline(always)]
    unsafe fn visit<K, V, N, A: Allocator, const PREFIX_LEN: usize, const DEALLOCATE_LEAVES: bool>(
        node_ptr: NodePtr<PREFIX_LEN, N>,
        entry_from: EntryFrom<K, V, PREFIX_LEN>,
        alloc: &A,
        num_leaves_deallocated: &mut usize,
    ) -> Step<K, V, PREFIX_LEN>
    where
        N: InnerNode<PREFIX_LEN, Key = K, Value = V>,
    {
        let parent = {
            // SAFETY:
            //  1. The lifetime of the mutable reference is bounded to this block and the reference
            //     won't exist when the inner node is deallocated later in this function.
            //  2. By caller requirement, there is no concurrent access to `node_ptr`
            let node = unsafe { node_ptr.as_mut() };

            let parent = match entry_from {
                EntryFrom::Parent { parent } => {
                    // SAFETY:
                    //  1. Within this function, the inner node is not used for anything outside the
                    //     restricted list. Caller requirement ensures that no other uses are
                    //     applied to it outside this function.
                    //  2. Caller requirement ensures that `entry` is not `EntryFrom::Parent` more
                    //     than once per `node_ptr`.
                    unsafe { node.dealloc_prepare() };

                    parent
                },
                EntryFrom::Child => {
                    // SAFETY: The previous call for this node returned `Step::Descend`, which means
                    // that `write_backup_slot` must have been called prior.
                    match_concrete_node_ptr!(match (unsafe { node.read_backup_slot() }
                        .to_node_ptr())
                    {
                        InnerNode(inner_node_ptr) => inner_node_ptr.into(),
                        LeafNode(_leaf_node_ptr) =>
                            unreachable!("we should never store a leaf node to the backup slot"),
                    })
                },
            };

            // Caller requirement means that `entry` is `EntryFrom::Parent` only a single
            // time per `node_ptr` and always only on the first call, thus `dealloc_prepare` has
            // been called exactly once at this point.
            let next_inner_child = if DEALLOCATE_LEAVES {
                loop {
                    // SAFETY: `dealloc_prepare` was called as described above, and
                    // `pop_inner_child` is never called if `DEALLOCATE_LEAVES` is `true`.
                    let Some(child) = (unsafe { node.pop_child() }) else {
                        break None;
                    };

                    match_concrete_node_ptr!(match (child.to_node_ptr()) {
                        InnerNode(child_inner_ptr) => break Some(child_inner_ptr.into()),
                        LeafNode(child_leaf_ptr) => {
                            // SAFETY: Caller requirement ensures that
                            //  1. no leaf node pointer gets passed to `deallocate_node_ptr` more
                            //     than once, `pop_child` only returns each child node a single
                            //     time.
                            //  2. `alloc` is the same allocator as was use to allocate the node in
                            //     the first place.
                            drop(unsafe { NodePtr::deallocate_node_ptr(child_leaf_ptr, alloc) });
                            *num_leaves_deallocated += 1;
                        },
                    });
                }
            } else {
                // SAFETY: `dealloc_prepare` was called as described above
                unsafe { node.pop_inner_child() }
            };

            if let Some(child) = next_inner_child {
                // SAFETY: A child was popped just prior to this point
                unsafe { node.write_backup_slot(parent.to_opaque()) };

                return Step::Descend { child };
            }

            parent
        };

        let is_root = node_ptr.to_opaque() == parent.to_opaque();
        // SAFETY: Caller requirement ensures that
        //  1. no node pointer reaches this deallocate function more than once
        //  2. `alloc` is the same allocator as was use to allocate the node in the first place.
        drop(unsafe { NodePtr::deallocate_node_ptr(node_ptr, alloc) });
        if is_root {
            Step::Finished
        } else {
            Step::Ascend { parent }
        }
    }

    let root: ConcreteInnerNodePtr<_, _, _> =
        match_concrete_node_ptr!(match (root.to_node_ptr()) {
            InnerNode(inner_node_ptr) => inner_node_ptr.into(),
            LeafNode(leaf_node_ptr) => {
                if DEALLOCATE_LEAVES {
                    // SAFETY: Caller requirement ensures that
                    //  1. no leaf node pointer gets passed to this function more than once
                    //  2. `alloc` is the same allocator as was use to allocate the node in the
                    //     first place.
                    drop(unsafe { NodePtr::deallocate_node_ptr(leaf_node_ptr, alloc) });
                    return 1;
                }
                return 0;
            },
        });

    let mut num_leaves_deallocated = 0;
    let mut cur = root;
    let mut entry_from = EntryFrom::Parent { parent: root };

    loop {
        match_concrete_inner_node_ptr!(match (cur) {
            InnerNode(cur_node_ptr) => {
                // SAFETY:
                //  - Caller requirement covers concurrent access
                //  - For each `node_ptr`, `entry` is `EntryFrom::Parent` once when descending (and
                //    incoming for root), and then `EntryFrom::Child` every time we ascend back to
                //    the inner node
                //  - Caller requirement means that the tree of node must never be re-accessed
                //    after, so there is no chance of using it in normal operation.
                //  - Caller requirement covers condition of "`dealloc_node_ptr` only once per node
                //    pointer"
                //  - Caller requirement covers "`alloc` must be the same allocator"
                match unsafe {
                    visit::<_, _, _, _, _, DEALLOCATE_LEAVES>(
                        cur_node_ptr,
                        entry_from,
                        alloc,
                        &mut num_leaves_deallocated,
                    )
                } {
                    Step::Finished => break,
                    Step::Ascend { parent: new_cur } => {
                        cur = new_cur;
                        entry_from = EntryFrom::Child;
                    },
                    Step::Descend { child } => {
                        entry_from = EntryFrom::Parent { parent: cur };
                        cur = child;
                    },
                }
            },
        });
    }

    num_leaves_deallocated
}
