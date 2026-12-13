//! The leaf linked list of a [`TreeMap`][crate::TreeMap].
//!
//! Each leaf of the map stores a [`LinkedLeafValue`], which holds the value and
//! pointers to the previous and next leaves in key order.

use crate::{
    OpaqueNodePtr,
    raw::{LeafNode, NodePtr},
};

/// This type alias represents a leaf node that has pointers to previous and next siblings.
pub(crate) type LinkedLeafNode<K, V, const PREFIX_LEN: usize> =
    LeafNode<K, LinkedLeafValue<K, V, PREFIX_LEN>, PREFIX_LEN>;

/// This type alias represents a pointer to a leaf node which has previous and next sibling
/// pointers.
pub(crate) type OptionalLinkedLeafPtr<K, V, const PREFIX_LEN: usize> =
    Option<NodePtr<PREFIX_LEN, LinkedLeafNode<K, V, PREFIX_LEN>>>;

/// This type alias represents an opaque pointer (a pointer to either leaf or other type of inner
/// node), where the leaf nodes in the tree have previous and next sibling pointers.
pub(crate) type LinkedOpaqueNodePtr<K, V, const PREFIX_LEN: usize> =
    OpaqueNodePtr<K, LinkedLeafValue<K, V, PREFIX_LEN>, PREFIX_LEN>;

/// A leaf-value wrapper that includes optional pointers to the previous and next leaf nodes in the
/// trie.
#[derive(Debug)]
pub struct LinkedLeafValue<K, V, const PREFIX_LEN: usize> {
    /// The leaf value.
    value: V,

    /// Pointer to the previous leaf node in the trie. If the value is `None`,
    /// then this is the first leaf.
    pub(crate) previous: OptionalLinkedLeafPtr<K, V, PREFIX_LEN>,

    /// Pointer to the next leaf node in the trie. If the value is `None`,
    /// then this is the last leaf.
    pub(crate) next: OptionalLinkedLeafPtr<K, V, PREFIX_LEN>,
}

impl<K, V, const PREFIX_LEN: usize> LinkedLeafValue<K, V, PREFIX_LEN> {
    /// Wrap the given value, with no sibling links
    pub fn new(value: V) -> Self {
        LinkedLeafValue {
            value,
            previous: None,
            next: None,
        }
    }

    /// Returns a shared reference to the value, without the sibling links
    pub fn value_ref(&self) -> &V {
        &self.value
    }

    /// Returns a mutable reference to the value, without the sibling links
    pub fn value_mut(&mut self) -> &mut V {
        &mut self.value
    }

    /// Consume this and return the value, discarding the sibling links
    pub fn into_value(self) -> V {
        self.value
    }
}

impl<K, V, const PREFIX_LEN: usize> LinkedLeafNode<K, V, PREFIX_LEN> {
    /// Insert the leaf node pointed to by `this_ptr` into the linked list that
    /// `previous_sibling_ptr` belongs to, placing the "this" leaf node after
    /// the "previous sibling" in the list.
    ///
    /// # Safety
    ///
    /// This function requires that no other operation is concurrently modifying
    /// or reading the `this_ptr` leaf node, the `previous_sibling_ptr` leaf
    /// node, and the sibling leaf node of `previous_sibling_ptr`.
    pub unsafe fn insert_after(
        this_ptr: NodePtr<PREFIX_LEN, Self>,
        previous_sibling_ptr: NodePtr<PREFIX_LEN, Self>,
    ) {
        // SAFETY: Covered by safety doc of this function
        let (this, previous_sibling) =
            unsafe { (this_ptr.as_mut(), previous_sibling_ptr.as_mut()) };

        if cfg!(debug_assertions) {
            debug_assert!(
                this.value_ref().previous.is_none(),
                "previous ptr should be None on insert into linked list"
            );
            debug_assert!(
                this.value_ref().next.is_none(),
                "next ptr should be None on insert into linked list"
            );
        }

        this.value_mut().previous = Some(previous_sibling_ptr);
        this.value_mut().next = previous_sibling.value_ref().next;

        if let Some(next_sibling_ptr) = previous_sibling.value_ref().next {
            // SAFETY: Covered by safety doc of this function
            let next_sibling = unsafe { next_sibling_ptr.as_mut() };
            next_sibling.value_mut().previous = Some(this_ptr);
        }
        previous_sibling.value_mut().next = Some(this_ptr);
    }

    /// Insert the leaf node pointed to by `this_ptr` into the linked list that
    /// `next_sibling_ptr` belongs to, placing the "this" leaf node before
    /// the "next sibling" in the list.
    ///
    /// # Safety
    ///
    /// This function requires that no other operation is concurrently modifying
    /// or reading the `this_ptr` leaf node, the `next_sibling_ptr` leaf
    /// node, and the sibling leaf node of `next_sibling_ptr`.
    pub unsafe fn insert_before(
        this_ptr: NodePtr<PREFIX_LEN, Self>,
        next_sibling_ptr: NodePtr<PREFIX_LEN, Self>,
    ) {
        // SAFETY: Covered by safety doc of this function
        let (this, next_sibling) = unsafe { (this_ptr.as_mut(), next_sibling_ptr.as_mut()) };

        if cfg!(debug_assertions) {
            debug_assert!(
                this.value_ref().previous.is_none(),
                "previous ptr should be None on insert into linked list"
            );
            debug_assert!(
                this.value_ref().next.is_none(),
                "next ptr should be None on insert into linked list"
            );
        }

        this.value_mut().previous = next_sibling.value_ref().previous;
        this.value_mut().next = Some(next_sibling_ptr);

        if let Some(previous_sibling_ptr) = next_sibling.value_ref().previous {
            // SAFETY: Covered by safety doc of this function
            let previous_sibling = unsafe { previous_sibling_ptr.as_mut() };
            previous_sibling.value_mut().next = Some(this_ptr);
        }
        next_sibling.value_mut().previous = Some(this_ptr);
    }

    /// Insert the leaf node pointed to by `this_ptr` into the linked list between
    /// `previous_ptr` and `next_ptr`, which must be adjacent in the list once
    /// this function returns.
    ///
    /// # Safety
    ///
    /// This function requires that no other operation is concurrently modifying
    /// or reading the `this_ptr`, `previous_ptr`, or `next_ptr` leaf nodes.
    pub unsafe fn insert_between(
        this_ptr: NodePtr<PREFIX_LEN, Self>,
        previous_ptr: OptionalLinkedLeafPtr<K, V, PREFIX_LEN>,
        next_ptr: OptionalLinkedLeafPtr<K, V, PREFIX_LEN>,
    ) {
        {
            // SAFETY: Covered by safety doc of this function. The reference only lasts for this
            // block, so it does not overlap with the references to the siblings below.
            let this = unsafe { this_ptr.as_mut() };

            if cfg!(debug_assertions) {
                debug_assert!(
                    this.value_ref().previous.is_none(),
                    "previous ptr should be None on insert into linked list"
                );
                debug_assert!(
                    this.value_ref().next.is_none(),
                    "next ptr should be None on insert into linked list"
                );
            }

            this.value_mut().previous = previous_ptr;
            this.value_mut().next = next_ptr;
        }

        if let Some(previous_ptr) = previous_ptr {
            // SAFETY: Covered by safety doc of this function
            unsafe { previous_ptr.as_mut() }.value_mut().next = Some(this_ptr);
        }

        if let Some(next_ptr) = next_ptr {
            // SAFETY: Covered by safety doc of this function
            unsafe { next_ptr.as_mut() }.value_mut().previous = Some(this_ptr);
        }
    }

    /// Insert the leaf node pointed to by `this_ptr` into the linked list
    /// position that `old_leaf` currently occupies, and then remove `old_leaf`
    /// from the linked list.
    ///
    /// # Safety
    ///
    /// This function requires that no other operation is concurrently modifying
    /// or reading the `this_ptr` leaf node and the sibling leaf nodes of the
    /// `old_leaf`.
    pub unsafe fn replace(this_ptr: NodePtr<PREFIX_LEN, Self>, old_leaf: &mut Self) {
        // SAFETY: Covered by safety doc of this function
        let this = unsafe { this_ptr.as_mut() };

        if cfg!(debug_assertions) {
            debug_assert!(
                this.value_ref().previous.is_none(),
                "previous ptr should be None on insert into linked list"
            );
            debug_assert!(
                this.value_ref().next.is_none(),
                "next ptr should be None on insert into linked list"
            );
        }

        this.value_mut().next = old_leaf.value_ref().next;
        this.value_mut().previous = old_leaf.value_ref().previous;

        if let Some(prev_leaf_ptr) = this.value_ref().previous {
            // SAFETY: Covered by safety doc of this function
            let prev_leaf = unsafe { prev_leaf_ptr.as_mut() };
            prev_leaf.value_mut().next = Some(this_ptr);
        }

        if let Some(next_leaf_ptr) = this.value_ref().next {
            // SAFETY: Covered by safety doc of this function
            let next_leaf = unsafe { next_leaf_ptr.as_mut() };
            next_leaf.value_mut().previous = Some(this_ptr);
        }

        old_leaf.value_mut().next = None;
        old_leaf.value_mut().previous = None;
    }

    /// Create a new leaf node with the given value and no siblings.
    pub fn with_no_siblings(key: K, value: V) -> Self {
        LeafNode::new(key, LinkedLeafValue::new(value))
    }

    /// This function removes this leaf node from its linked list.
    ///
    /// # Safety
    ///
    /// This function requires that no other operation is concurrently modifying
    /// or reading the `this_ptr` leaf node and its sibling leaf nodes.
    pub unsafe fn remove_self(this_ptr: NodePtr<PREFIX_LEN, Self>) {
        // SAFETY: Covered by safety doc of this function
        let this = unsafe { this_ptr.as_mut() };

        if let Some(sibling_ptr) = this.value_ref().previous {
            // SAFETY: Covered by safety doc of this function
            let sibling = unsafe { sibling_ptr.as_mut() };
            sibling.value_mut().next = this.value_ref().next;
        }

        if let Some(sibling_ptr) = this.value_ref().next {
            // SAFETY: Covered by safety doc of this function
            let sibling = unsafe { sibling_ptr.as_mut() };
            sibling.value_mut().previous = this.value_ref().previous;
        }

        // Normally this is where I would reset the `previous`/`next` pointers
        // to `None`, but it is useful in the delete case to keep this
        // information around.
    }

    /// Create a copy of this leaf node with the sibling references removed.
    pub fn clone_without_siblings(&self) -> Self
    where
        K: Clone,
        V: Clone,
    {
        // We don't clone the sibling links, since its unlikely that the cloned leaf should point to
        // the old linked list of leaves
        LeafNode::new(
            self.key_ref().clone(),
            LinkedLeafValue::new(self.value_ref().value.clone()),
        )
    }
}

impl<K, V, const PREFIX_LEN: usize> NodePtr<PREFIX_LEN, LinkedLeafNode<K, V, PREFIX_LEN>> {
    /// Returns a shared reference to the key and value of the pointed to
    /// [`LeafNode`].
    ///
    /// # Safety
    ///  - You must enforce Rust’s aliasing rules, since the returned lifetime 'a is arbitrarily
    ///    chosen and does not necessarily reflect the actual lifetime of the data. In particular,
    ///    for the duration of this lifetime, the memory the pointer points to must not get mutated
    ///    (except inside `UnsafeCell`).
    pub unsafe fn as_linked_key_value_ref<'a>(self) -> (&'a K, &'a V) {
        // SAFETY: Safety requirements are covered by the containing function.
        let leaf = unsafe { self.as_ref() };

        (leaf.key_ref(), leaf.value_ref().value_ref())
    }

    /// Returns a unique mutable reference to the key and value of the
    /// pointed to [`LeafNode`].
    ///
    /// # Safety
    ///  - You must enforce Rust’s aliasing rules, since the returned lifetime 'a is arbitrarily
    ///    chosen and does not necessarily reflect the actual lifetime of the node. In particular,
    ///    for the duration of this lifetime, the node the pointer points to must not get accessed
    ///    (read or written) through any other pointer.
    pub unsafe fn as_linked_key_ref_value_mut<'a>(self) -> (&'a K, &'a mut V) {
        // SAFETY: Safety requirements are covered by the containing function.
        let leaf = unsafe { self.as_mut() };

        let (key, value) = leaf.entry_mut();
        (key, value.value_mut())
    }

    /// Returns a unique mutable reference to the key and value of the
    /// pointed to [`LeafNode`].
    ///
    /// # Safety
    ///  - You must enforce Rust’s aliasing rules, since the returned lifetime 'a is arbitrarily
    ///    chosen and does not necessarily reflect the actual lifetime of the data. In particular,
    ///    for the duration of this lifetime, the memory the pointer points to must not get mutated
    ///    (except inside `UnsafeCell`).
    pub unsafe fn as_linked_value_ref<'a>(self) -> &'a V
    where
        K: 'a,
        V: 'a,
    {
        // SAFETY: Safety requirements are covered by the containing function.
        let leaf = unsafe { self.as_ref() };

        leaf.value_ref().value_ref()
    }

    /// Returns a unique mutable reference to the key and value of the
    /// pointed to [`LeafNode`].
    ///
    /// # Safety
    ///  - You must enforce Rust’s aliasing rules, since the returned lifetime 'a is arbitrarily
    ///    chosen and does not necessarily reflect the actual lifetime of the node. In particular,
    ///    for the duration of this lifetime, the node the pointer points to must not get accessed
    ///    (read or written) through any other pointer.
    pub unsafe fn as_linked_value_mut<'a>(self) -> &'a mut V
    where
        K: 'a,
        V: 'a,
    {
        // SAFETY: Safety requirements are covered by the containing function.
        let leaf = unsafe { self.as_mut() };

        leaf.value_mut().value_mut()
    }
}
