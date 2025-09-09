use core::{fmt, marker::PhantomData};

use super::PrefixMatchBehavior;
use crate::{
    allocator::Allocator,
    raw::{
        operations::lookup, InnerNode, InnerNodeOp, LeafNode, NodePtr, OpaqueNodePtr, Shape,
        TreePath, TreePathSearch,
    },
    AsBytes,
};

/// See [`RemoveChildFromInnerNodeAndCompress::call`] (see the concrete impl docs, not the trait method docs, needs [rust#74563](https://github.com/rust-lang/rust/issues/74563)).
#[derive(Debug)]
struct RemoveChildFromInnerNodeAndCompress<'a, SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator>
{
    key_fragment: u8,
    #[cfg(debug_assertions)]
    expected_leaf_node: NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>,
    alloc: &'a A,
    _marker: PhantomData<(SHAPE, [(); PREFIX_LEN])>,
}

impl<'a, SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator> InnerNodeOp<SHAPE, PREFIX_LEN>
    for RemoveChildFromInnerNodeAndCompress<'a, SHAPE, PREFIX_LEN, A>
{
    type Output = Option<OpaqueNodePtr<SHAPE, PREFIX_LEN>>;

    /// Remove a child node from the given inner node, return the child node
    /// pointer if it was compressed.
    ///
    /// The inner node will be compressed if there was only a single child
    /// remaining after the delete. Compressing the node involves prepending the
    /// inner node key prefix and child key byte to the child's key prefix.
    ///
    /// # Safety
    ///  - `inner_node_ptr` must be a unique pointer to the node and must not
    ///    have any other mutable references.
    ///  - There must not be any mutable references to the children of the given
    ///    inner node either.
    ///  - `alloc` must be the same allocator that was used to allocate the
    ///    nodes of the trie.
    unsafe fn call<N: InnerNode<SHAPE, PREFIX_LEN>>(
        self,
        inner_node_ptr: NodePtr<SHAPE, PREFIX_LEN, N>,
    ) -> Self::Output {
        let Self {
            key_fragment,
            #[cfg(debug_assertions)]
            expected_leaf_node,
            alloc,
            _marker,
        } = self;
        // SAFETY: The `inner_node` reference is scoped to this function and dropped
        // before cases where the inner node is deallocated. It is a unique reference,
        // by the safety requirements of the containing function.
        let inner_node = unsafe { inner_node_ptr.as_mut() };

        let _removed = inner_node.remove_child(key_fragment);

        #[cfg(debug_assertions)]
        {
            debug_assert!(
                _removed.is_some(),
                "child must be present at [{key_fragment}] in inner node [{inner_node:?}]"
            );
            let removed = _removed.unwrap();
            debug_assert!(
                removed.is::<LeafNode<SHAPE, PREFIX_LEN>>(),
                "child at [{key_fragment}] in inner node [{inner_node:?}] must be a leaf node"
            );
            debug_assert_eq!(
                removed,
                expected_leaf_node.to_opaque(),
                "child at [{key_fragment}] in inner node [{inner_node:?}] should be [{:?}]",
                expected_leaf_node.to_opaque()
            );
        }

        if inner_node.header().num_children() == 1 {
            // need to compress node into child

            // SAFETY: The iterator only lasts until the remaining child is pulled out, then
            // dropped. The scope does not overlap with any mutating operations on the inner
            // node.
            let mut children = inner_node.iter();
            let (child_key_byte, child_node_ptr) = children.next().expect("expected single child");
            debug_assert!(
                children.next().is_none(),
                "expected only a single child, not more"
            );
            drop(children);

            // SAFETY: By the safety requirements of the function, there are no other
            // references to this child node. The reference only lasts for the scope of this
            // `if` block.
            if let Some(child_header) = unsafe { child_node_ptr.header_mut() } {
                // Construct the new prefix, by concatenating the parent header, child_key_byte,
                // child header.
                //
                // Here we can use the fact that the header of both the child and the parent can
                // hold up to PREFIX_LEN, so if for example the parent header len >=
                // PREFIX_LEN, the new child header will hold only this bytes since
                // the size is already greater than the capacity.
                //
                // so we can "clear" the child prefix, by setting the len to 0 and repopulate by
                // pushing the parent header, child_key_byte, child prefix. If the
                // header if already full we don't copy, just increment the len by
                // the size.
                let parent_header = inner_node.header();
                let parent_prefix = parent_header.read_prefix();
                let parent_len = parent_header.prefix_len();

                let (old_prefix, old_len, old_capped_len) = child_header.clear_prefix();
                child_header.push_prefix(parent_prefix, parent_len);
                child_header.push_prefix(&[child_key_byte], 1);
                child_header.push_prefix(&old_prefix[..old_capped_len], old_len);
            }
            // the else case here is that the child does not have a header, and
            // is a leaf

            // SAFETY: Since this function requires a unique pointer to the original
            // `inner_node_ptr`, we know that no other code will deallocate the pointer
            unsafe {
                drop(NodePtr::deallocate_node_ptr(inner_node_ptr, alloc));
            }

            Some(child_node_ptr)
        } else if N::TYPE.should_shrink_inner_node(inner_node.header().num_children()) {
            let new_inner_node = inner_node.shrink();

            let new_inner_node_ptr = NodePtr::allocate_node_ptr(new_inner_node, alloc).to_opaque();

            // SAFETY: Since this function requires a unique pointer to the original
            // `inner_node_ptr`, we know that no other code will deallocate the pointer
            unsafe {
                drop(NodePtr::deallocate_node_ptr(inner_node_ptr, alloc));
            }

            Some(new_inner_node_ptr)
        } else {
            None
        }
    }
}

/// Delete the given non-root leaf node.
///
/// # Safety
///  - `parent_node_ptr` must be a unique pointer to the node and must not have
///    any other mutable references.
///  - There must not be any other mutable references to any children of the
///    `parent_node_ptr` either.
///  - `grandparent_node_ptr` must be a unique pointer to the node and must not
///    have any other mutable references.
///  - `leaf_node_ptr` must be a unique pointer to the node and not have any
///    other mutable references.
///  - `alloc` must be the same allocator that was used to allocate the nodes of
///    the trie.
unsafe fn inner_delete_non_root_unchecked<SHAPE: Shape, const PREFIX_LEN: usize, A: Allocator>(
    leaf_node_ptr: NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>,
    parent_node_ptr: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    child_key_byte: u8,
    grandparent_node_ptr: Option<(OpaqueNodePtr<SHAPE, PREFIX_LEN>, u8)>,
    original_root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    alloc: &A,
) -> DeleteResult<SHAPE, PREFIX_LEN> {
    // SAFETY: Covered by function safety doc.
    let new_parent_node_ptr = match unsafe {
        parent_node_ptr.map_inner_node(RemoveChildFromInnerNodeAndCompress {
            key_fragment: child_key_byte,
            #[cfg(debug_assertions)]
            expected_leaf_node: leaf_node_ptr,
            alloc,
            _marker: PhantomData,
        })
    } {
        Ok(v) => v,
        Err(_) => unreachable!("Cannot have delete from leaf node"),
    };

    // If the parent node was changed to something else, we have to write the new
    // value to the grandparent
    if let Some(new_parent_node_ptr) = new_parent_node_ptr {
        if let Some((grandparent_node_ptr, parent_key_byte)) = grandparent_node_ptr {
            // SAFETY: The function safety doc sorta covers this
            unsafe {
                if let Err(_) = grandparent_node_ptr
                    .inner_node_write_child(parent_key_byte, new_parent_node_ptr)
                {
                    unreachable!("Cannot modify children of a leaf node")
                };
            }
        }
    }

    // SAFETY: Function safety doc covers the no concurrent read or modification of
    // this leaf node.
    unsafe { LeafNode::remove_self(leaf_node_ptr) }

    // SAFETY: `leaf_node_ptr` is a unique pointer to the leaf node, no other code
    // will deallocate this
    let leaf_node = unsafe { NodePtr::deallocate_node_ptr(leaf_node_ptr, alloc) };

    let new_root = match (new_parent_node_ptr, grandparent_node_ptr) {
        (Some(new_parent_node_ptr), None) => new_parent_node_ptr,
        _ => original_root,
    };

    DeleteResult {
        new_root: Some(new_root),
        deleted_leaf: leaf_node,
    }
}

/// The results of a successful delete operation
pub struct DeleteResult<SHAPE: Shape, const PREFIX_LEN: usize> {
    /// The new root node for the tree, after the delete has been applied.
    ///
    /// If `None`, that means the tree is now empty.
    pub new_root: Option<OpaqueNodePtr<SHAPE, PREFIX_LEN>>,

    /// The leaf node that was successfully deleted.
    pub deleted_leaf: LeafNode<SHAPE, PREFIX_LEN>,
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> fmt::Debug for DeleteResult<SHAPE, PREFIX_LEN>
where
    SHAPE::Key: fmt::Debug,
    SHAPE::Value: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeleteResult")
            .field("new_root", &self.new_root)
            .field("deleted_leaf", &self.deleted_leaf)
            .finish()
    }
}

/// This struct represents a location in the trie that can be deleted.
pub struct DeletePoint<SHAPE: Shape, const PREFIX_LEN: usize> {
    /// The path to the leaf node to delete.
    pub path: TreePath<SHAPE, PREFIX_LEN>,

    /// The node to delete.
    pub leaf_node_ptr: NodePtr<SHAPE, PREFIX_LEN, LeafNode<SHAPE, PREFIX_LEN>>,
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> fmt::Debug for DeletePoint<SHAPE, PREFIX_LEN> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DeletePoint")
            .field("path", &self.path)
            .field("leaf_node_ptr", &self.leaf_node_ptr)
            .finish()
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> DeletePoint<SHAPE, PREFIX_LEN> {
    /// Handle the logic of deleting a leaf node from the tree, after it has
    /// been found.
    ///
    /// # Safety
    ///  - The `root` [`OpaqueNodePtr`] must be a unique pointer to the
    ///    underlying tree
    ///  - This function cannot be called concurrently to any reads or writes of
    ///    the `root` node or any child node of `root`. This function will
    ///    arbitrarily read or write to any child in the given tree.
    ///  - `alloc` must be the same allocator that was used to allocate the
    ///    nodes of the trie.
    ///  - This function may invalidate existing pointers into the trie when
    ///    leaves are deleted and when inner nodes are deleted or shrunk.
    ///    Callers must ensure that they delete invalidated pointers, the new
    ///    pointers are returned in [`DeleteResult`].
    pub unsafe fn apply<A: Allocator>(
        self,
        root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
        alloc: &A,
    ) -> DeleteResult<SHAPE, PREFIX_LEN> {
        match self.path {
            TreePath::Root => {
                // The leaf node was also the root node. We don't need to remove the leaf from
                // the linked list here because the `previous` and `next` pointers should both
                // be `None`, since it is the only leaf.

                // SAFETY: The original `root` node pointer is a unique pointer to the tree
                // (required by safety doc), which means that leaf_node_ptr is also unique and
                // can be deallocated.
                let leaf_node = unsafe { NodePtr::deallocate_node_ptr(self.leaf_node_ptr, alloc) };

                DeleteResult {
                    new_root: None,
                    deleted_leaf: leaf_node,
                }
            },
            TreePath::ChildOfRoot {
                parent: root_parent,
                child_key_byte,
            } => unsafe {
                // SAFETY: `root` is a unique pointer to the tree and there will be no
                // concurrent reads or writes to any portion of the tree, so all these child
                // nodes will be unique pointers and not read/written.
                inner_delete_non_root_unchecked(
                    self.leaf_node_ptr,
                    root_parent,
                    child_key_byte,
                    None,
                    root,
                    alloc,
                )
            },
            TreePath::Normal {
                grandparent,
                parent_key_byte,
                parent,
                child_key_byte,
            } => unsafe {
                // SAFETY: `root` is a unique pointer to the tree and there will be no
                // concurrent reads or writes to any portion of the tree, so all these child
                // nodes will be unique pointers and not read/written.
                inner_delete_non_root_unchecked(
                    self.leaf_node_ptr,
                    parent,
                    child_key_byte,
                    Some((grandparent, parent_key_byte)),
                    root,
                    alloc,
                )
            },
        }
    }
}

/// Search in the given tree for the leaf node to delete, returning `None` if it
/// does not exist.
///
/// This function also returns information that will be required in the delete
/// process, like the parent and possibly grandparent nodes.
///
/// # Safety
/// This function cannot be called concurrently with any mutating operation
/// on `root` or any child node of `root`. This function will arbitrarily
/// read to any child in the given tree.
pub unsafe fn search_for_delete_point<SHAPE: Shape, const PREFIX_LEN: usize>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
    key_bytes: &[u8],
) -> Option<DeletePoint<SHAPE, PREFIX_LEN>>
where
    SHAPE::Key: AsBytes,
{
    let mut path = TreePathSearch::default();
    let mut current_node = root;
    let mut current_depth = 0;
    let mut prefix_match_state = PrefixMatchBehavior::default();

    loop {
        // SAFETY: No concurrent mutation is covered by function safety doc.
        let next_node = match unsafe {
            current_node.map_inner_node(lookup::CheckPrefixLookupChild {
                key_bytes,
                current_depth: &mut current_depth,
                prefix_match_behavior: &mut prefix_match_state,
                _marker: PhantomData,
            })
        } {
            Ok(next_node) => next_node,
            Err((leaf_node_ptr, _)) => {
                // SAFETY: The created reference doesn't escape the block and there are no
                // concurrent mutable references.
                let leaf = unsafe { leaf_node_ptr.as_ref() };

                // Specifically we are matching the leaf node stored key against the full search
                // key to confirm that it is the right value.
                if prefix_match_state.matches_leaf_key(leaf, key_bytes, current_depth) {
                    return Some(DeletePoint {
                        path: path.finish(),
                        leaf_node_ptr,
                    });
                } else {
                    return None;
                }
            },
        }?;

        debug_assert!(
            current_depth > 0,
            "for a non-leaf node, there should be some amount of key"
        );

        // This should not panic because the current_depth will be greater than zero
        let last_key_byte = key_bytes[current_depth - 1];

        path.visit_inner_node(current_node, last_key_byte);
        current_node = next_node;
    }
}

/// Find the minimum leaf in the tree and return the information necessary to
/// delete it.
///
/// # Safety
///  - This function cannot be called concurrently with any mutating operation
///    on `root` or any child node of `root`. This function will arbitrarily
///    read to any child in the given tree.
#[inline]
pub unsafe fn find_minimum_to_delete<SHAPE: Shape, const PREFIX_LEN: usize>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
) -> DeletePoint<SHAPE, PREFIX_LEN> {
    let mut path = TreePathSearch::default();
    let mut current_node = root;

    loop {
        // SAFETY: We hold a mutable reference, so creating a shared reference is safe
        let (last_key_byte, next_node) = match unsafe { current_node.inner_node_min_child() } {
            Ok(v) => v,
            Err(leaf_node_ptr) => {
                return DeletePoint {
                    path: path.finish(),
                    leaf_node_ptr,
                };
            },
        };

        path.visit_inner_node(current_node, last_key_byte);
        current_node = next_node;
    }
}

/// Find the maximum leaf in the tree and return the information necessary to
/// delete it.
///
/// # Safety
///  - This function cannot be called concurrently with any mutating operation
///    on `root` or any child node of `root`. This function will arbitrarily
///    read to any child in the given tree.
#[inline]
pub unsafe fn find_maximum_to_delete<SHAPE: Shape, const PREFIX_LEN: usize>(
    root: OpaqueNodePtr<SHAPE, PREFIX_LEN>,
) -> DeletePoint<SHAPE, PREFIX_LEN> {
    let mut path = TreePathSearch::default();
    let mut current_node = root;

    loop {
        // SAFETY: We hold a mutable reference, so creating
        // a shared reference is safe
        let (last_key_byte, next_node) = match unsafe { current_node.inner_node_max_child() } {
            Ok(v) => v,
            Err(leaf_node_ptr) => {
                return DeletePoint {
                    path: path.finish(),
                    leaf_node_ptr,
                };
            },
        };

        path.visit_inner_node(current_node, last_key_byte);
        current_node = next_node;
    }
}

#[cfg(test)]
mod tests;
