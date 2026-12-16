//! Module containing implementations of the `Tree` and associated types/fns.
//!
//! A [`Tree`] is similar to a [`TreeMap`][crate::TreeMap], but reduced in functionality. One
//! important difference is the lack of iteration support, which lets us drop the need for a
//! linked-list connecting all leaves. The leaf linked-list makes iteration easy, but costs two
//! pointers per leaf node (16 bytes overhead per entry on a 64-bit platform). Also, there is some
//! small additional cost associated with fixing up the linked list on tree mutations, that the
//! `Tree` type doesn't have to pay.
//!
//! Connected to iteration, `Tree` also doesn't support any comparison traits (`PartialEq`, `Eq`,
//! `PartialOrd`, `Ord`) or `Hash`, since those are implemented via iteration. It also doesn't track
//! the number of entries in the tree, just as another minor cost savings.

use alloc::{alloc::Global, vec::Vec};
use core::{alloc::Allocator, borrow::Borrow, fmt::Debug, ops::Index, panic::UnwindSafe};

use crate::{
    AsBytes, NoPrefixesBytes, OpaqueNodePtr,
    raw::{
        DeletePoint, DeleteResult, InsertPoint, InsertPrefixError, InsertResult, LeafNode, NodePtr,
        PrefixInsertPoint, SplitOffResult, clone_unchecked, deallocate_tree,
        find_maximum_to_delete, find_minimum_to_delete, maximum_unchecked, minimum_unchecked,
        prefix_search_unchecked, search_for_delete_point, search_for_insert_point,
        search_for_prefix_insert_point, search_unchecked, split_off_unchecked,
    },
};

/// This is the default number of bytes that are used in each inner node for
/// storing key prefixes.
pub const DEFAULT_PREFIX_LEN: usize = 10;

/// An ordered tree based on an adaptive radix tree.
pub struct Tree<K, V, const PREFIX_LEN: usize = DEFAULT_PREFIX_LEN, A: Allocator = Global> {
    /// A pointer to the tree root, if present.
    pub(crate) state: Option<NonEmptyTree<K, V, PREFIX_LEN>>,
    /// The allocator which will be used to alloc and dealloc tree nodes.
    alloc: A,
}

pub(crate) struct NonEmptyTree<K, V, const PREFIX_LEN: usize> {
    pub(crate) root: OpaqueNodePtr<K, V, PREFIX_LEN>,
}

// Need to implement this manually because `NonEmptyTree` contains `NonNull`
// pointers which are used to mutate the tree.
//
// It is safe in this case since we always maintain a mutable reference to the
// tree as a whole when we do mutations.
impl<K: UnwindSafe, V: UnwindSafe, const PREFIX_LEN: usize> UnwindSafe
    for NonEmptyTree<K, V, PREFIX_LEN>
{
}

impl<K, V> Tree<K, V> {
    /// Create a new, empty [`Tree`] with the default number of prefix
    /// bytes (10).
    ///
    /// This function will not pre-allocate anything.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let tree = Tree::<Box<[u8]>, ()>::new();
    /// assert!(tree.is_empty());
    /// ```
    pub fn new() -> Self {
        Self::with_prefix_len()
    }
}

impl<K, V, A: Allocator> Tree<K, V, DEFAULT_PREFIX_LEN, A> {
    /// Create a new, empty [`Tree`] with the default number of prefix bytes
    /// (10), which will allocate tree nodes using the given allocator.
    ///
    /// This function will not pre-allocate anything.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::{Tree, tree::DEFAULT_PREFIX_LEN};
    /// use std::alloc::System;
    ///
    /// let mut tree = Tree::<_, i32, DEFAULT_PREFIX_LEN, _>::new_in(System);
    /// assert!(tree.is_empty());
    /// tree.insert(c"abc", 0);
    /// assert_eq!(*tree.get(c"abc").unwrap(), 0);
    /// ```
    pub fn new_in(alloc: A) -> Self {
        Self::with_prefix_len_in(alloc)
    }
}

impl<K, V, const PREFIX_LEN: usize> Tree<K, V, PREFIX_LEN> {
    /// Create a new, empty [`Tree`] with a non-default node prefix
    /// length.
    ///
    /// This function will not pre-allocate anything. The prefix length is
    /// inferred as a const-generic parameter on the type.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let tree = Tree::<Box<[u8]>, (), 8>::with_prefix_len();
    /// assert!(tree.is_empty());
    /// ```
    pub fn with_prefix_len() -> Self {
        Tree {
            state: None,
            alloc: Global,
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, A: Allocator> Tree<K, V, PREFIX_LEN, A> {
    /// Returns a reference to the underlying allocator.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::{Tree, tree::DEFAULT_PREFIX_LEN};
    /// use std::alloc::System;
    ///
    /// let tree = Tree::<Box<[u8]>, i32, DEFAULT_PREFIX_LEN, _>::new_in(System);
    /// assert!(matches!(tree.allocator(), &System));
    /// ```
    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    /// Create a new, empty [`Tree`] with a non-default node prefix
    /// length, and the given allocator for allocating tree nodes.
    ///
    /// This function will not pre-allocate anything. The prefix length is
    /// inferred as a const-generic parameter on the type.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    /// use std::alloc::System;
    ///
    /// let tree = Tree::<Box<[u8]>, i32, 8, _>::with_prefix_len_in(System);
    /// assert!(matches!(tree.allocator(), &System));
    /// ```
    pub fn with_prefix_len_in(alloc: A) -> Self {
        Tree { state: None, alloc }
    }

    /// Clear the tree, removing all elements.
    ///
    /// If dropping a key or value panics, the tree will be left empty and any elements which were
    /// not dropped yet will be leaked.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert!(tree.contains_key([1, 2, 3].as_ref()));
    ///
    /// tree.clear();
    /// assert!(tree.is_empty());
    /// assert!(tree.get([1, 2, 3].as_ref()).is_none());
    /// ```
    pub fn clear(&mut self) {
        // Remove the state before deallocating anything. If dropping a key or value panics, then
        // the remaining nodes are leaked, instead of leaving a root that points to deallocated
        // nodes.
        if let Some(state) = self.state.take() {
            // SAFETY:
            //  - Since we have a mutable reference to the tree, we know that there are no other
            //    mutable references to any node in the tree, meaning we can deallocate all of them.
            //  - `self.alloc` was used to allocate all the nodes of the tree
            unsafe {
                deallocate_tree(state.root, &self.alloc);
            }
        }
    }

    /// Returns `true` if the tree contains no elements.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let tree = Tree::<Box<[u8]>, ()>::new();
    /// assert!(tree.is_empty());
    /// ```
    pub fn is_empty(&self) -> bool {
        self.state.is_none()
    }

    /// Returns a reference to the value corresponding to the key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert_eq!(*tree.get([1, 2, 3].as_ref()).unwrap(), 'a');
    /// ```
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        Some(self.get_key_value(key)?.1)
    }

    /// Returns the key-value pair corresponding to the supplied key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert_eq!(tree.get_key_value([1, 2, 3].as_ref()).unwrap(), (&Box::from([1, 2, 3]), &'a'));
    /// ```
    pub fn get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have an immutable reference to the `Tree` object, that
            // means there can only exist other immutable references aside from this one,
            // and no mutable references. That means that no mutating operations can occur
            // on the root node or any child of the root node.
            let search_result = unsafe { search_unchecked(state.root, key.as_bytes())? };

            // SAFETY: The lifetime chosen the value reference is bounded by the lifetime of
            // the immutable reference to the `Tree`. The memory of the value will not be
            // mutated since it is only owned by the `Tree` and there can only be other
            // immutable references at this time (no mutable references to the `Tree`).
            Some(unsafe { search_result.as_key_value_ref() })
        } else {
            None
        }
    }

    /// Returns a mutable reference to the value corresponding to the key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert_eq!(tree[[1, 2, 3].as_ref()], 'a');
    ///
    /// *tree.get_mut([1, 2, 3].as_ref()).unwrap() = 'b';
    /// assert_eq!(tree[[1, 2, 3].as_ref()], 'b');
    /// ```
    ///
    /// While an element from the tree is mutably referenced, no other operation
    /// on the tree can happen.
    ///
    /// ```rust,compile_fail
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    ///
    ///
    /// let value = tree.get_mut(&[1, 2, 3]).unwrap();
    /// assert_eq!(*value, 'a');
    ///
    /// assert_eq!(*tree[[1, 2, 3].as_ref()], 'a');
    ///
    /// *value = 'b';
    /// drop(value);
    /// ```
    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree` object, that
            // means there cannot exist any other reference (mutable or immutable) to the
            // same `Tree`. Which means that no other mutating operations could be
            // happening during the `search_unchecked` call.
            let search_result = unsafe { search_unchecked(state.root, key.as_bytes())? };

            // SAFETY: The lifetime chosen the value reference is bounded by the lifetime of
            // the mutable reference to the `Tree`. The value pointed to by the returned
            // mutable reference will not be accessed (read or written) through any other
            // pointer because of the existing mutable reference on the `Tree`.
            let leaf_node_ref = unsafe { search_result.as_mut() };

            Some(leaf_node_ref.value_mut())
        } else {
            None
        }
    }

    /// Returns a reference to the value corresponding to the leaf that prefixes
    /// the given key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert_eq!(*tree.prefix_get([1, 2, 3, 4, 5].as_ref()).unwrap(), 'a');
    /// ```
    pub fn prefix_get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        Some(self.prefix_get_key_value(key)?.1)
    }

    /// Returns the key-value pair corresponding to the value of the leaf that
    /// prefixes the given key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// assert_eq!(
    ///     tree.prefix_get_key_value([1, 2, 3, 4, 5].as_ref()).map(|(k, v)| (k.as_ref(), v)),
    ///     Some(([1, 2, 3].as_ref(), &'a'))
    /// );
    /// ```
    pub fn prefix_get_key_value<Q>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have an immutable reference to the `Tree` object, that
            // means there can only exist other immutable references aside from this one,
            // and no mutable references. That means that no mutating operations can occur
            // on the root node or any child of the root node.
            let search_result = unsafe { prefix_search_unchecked(state.root, key.as_bytes())? };

            // SAFETY: The lifetime chosen the value reference is bounded by the lifetime of
            // the immutable reference to the `Tree`. The memory of the value will not be
            // mutated since it is only owned by the `Tree` and there can only be other
            // immutable references at this time (no mutable references to the `Tree`).
            Some(unsafe { search_result.as_key_value_ref() })
        } else {
            None
        }
    }

    /// Returns the key-value pair, with the value as a mutable reference,
    /// corresponding to the value of the leaf that prefixes the given key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// let value = tree.prefix_get_key_value_mut([1, 2, 3, 4, 5].as_ref()).unwrap();
    /// if value.0.last() == Some(&3) {
    ///     *value.1 = 'b';
    /// }
    /// assert_eq!(tree.get([1, 2, 3].as_ref()), Some(&'b'));
    /// ```
    pub fn prefix_get_key_value_mut<Q>(&mut self, key: &Q) -> Option<(&K, &mut V)>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree` object, that
            // means there cannot exist any other reference (mutable or immutable) to the
            // same `Tree`. Which means that no other mutating operations could be
            // happening during the `prefix_search_unchecked` call.
            let search_result = unsafe { prefix_search_unchecked(state.root, key.as_bytes())? };

            // SAFETY: The lifetime chosen for the value reference is bounded by the lifetime
            // of the mutable reference to the `Tree`. The value pointed to by the returned
            // mutable reference will not be accessed (read or written) through any other
            // pointer because of the existing mutable reference on the `Tree`.
            Some(unsafe { search_result.as_key_ref_value_mut() })
        } else {
            None
        }
    }

    /// Returns a mutable reference to the value corresponding to the leaf that
    /// prefixes the given key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    ///
    /// *tree.prefix_get_mut([1, 2, 3, 4].as_ref()).unwrap() = 'b';
    /// assert_eq!(tree[[1, 2, 3].as_ref()], 'b');
    /// ```
    pub fn prefix_get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree` object, that
            // means there cannot exist any other reference (mutable or immutable) to the
            // same `Tree`. Which means that no other mutating operations could be
            // happening during the `search_unchecked` call.
            let search_result = unsafe { prefix_search_unchecked(state.root, key.as_bytes())? };

            // SAFETY: The lifetime chosen the value reference is bounded by the lifetime of
            // the mutable reference to the `Tree`. The value pointed to by the returned
            // mutable reference will not be accessed (read or written) through any other
            // pointer because of the existing mutable reference on the `Tree`.
            let leaf_node_ref = unsafe { search_result.as_mut() };

            Some(leaf_node_ref.value_mut())
        } else {
            None
        }
    }

    /// Returns true if the tree contains a value for the specified key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    ///
    /// assert!(tree.contains_key([1, 2, 3].as_ref()));
    /// ```
    pub fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        // TODO(#18): Optimize this with a specific underlying method which just check
        // for existing leaf, does not return it
        self.get(key).is_some()
    }

    /// Returns the first key-value pair in the tree. The key in this pair is the
    /// minimum key in the tree.
    ///
    /// If the tree is empty, returns None.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    ///
    /// assert_eq!(tree.first_key_value().unwrap(), (&[1, 2, 3].into(), &'a'));
    /// ```
    pub fn first_key_value(&self) -> Option<(&K, &V)> {
        if let Some(state) = &self.state {
            // SAFETY: Since we have an immutable reference to the tree as a whole, there will not
            // be any other mutable reference or concurrent mutable operation on `root`.
            //
            // The lifetime of the `leaf_node_ref` (and derived references) is bounded by the
            // lifetime of the `&self` reference. Since it is a shared reference, there can also be
            // no other mutable reference to the tree.
            let leaf_node_ref = unsafe { minimum_unchecked(state.root).as_ref() };

            Some(leaf_node_ref.entry_ref())
        } else {
            None
        }
    }

    /// Removes and returns the first element in the tree. The key of this
    /// element is the minimum key that was in the tree.
    ///
    /// If the tree is empty, returns None.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    ///
    /// assert_eq!(tree.pop_first().unwrap(), (Box::from([1, 2, 3]), 'a'));
    /// ```
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree`, we are guaranteed
            // that there are no other references (mutable or immutable) to this same
            // object. Meaning that our access to the root node is unique and there are no
            // other accesses to any node in the tree.
            let delete_point = unsafe { find_minimum_to_delete(state.root) };

            // SAFETY: We're not holding any pointers into the tree that we intend to use
            let delete_result = unsafe { self.apply_delete_point(delete_point) };
            let (key, value) = delete_result.deleted_leaf.into_entry();
            Some((key, value))
        } else {
            None
        }
    }

    /// Returns the last key-value pair in the tree. The key in this pair is the
    /// maximum key in the tree.
    ///
    /// If the tree is empty, returns None.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// tree.try_insert(Box::new([2, 3, 4]), 'b').unwrap();
    ///
    /// assert_eq!(tree.last_key_value().unwrap(), (&Box::from([2, 3, 4]), &'b'));
    /// ```
    pub fn last_key_value(&self) -> Option<(&K, &V)> {
        if let Some(state) = &self.state {
            // SAFETY: Since we have an immutable reference to the tree as a whole, there will not
            // be any other mutable reference or concurrent mutable operation on `root`.
            //
            // The lifetime of the `leaf_node_ref` (and derived references) is bounded by the
            // lifetime of the `&self` reference. Since it is a shared reference, there can also be
            // no other mutable reference to the tree.
            let leaf_node_ref = unsafe { maximum_unchecked(state.root).as_ref() };

            Some(leaf_node_ref.entry_ref())
        } else {
            None
        }
    }

    /// Removes and returns the last element in the tree. The key of this element
    /// is the maximum key that was in the tree.
    ///
    /// If the tree is empty, returns None.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// tree.try_insert(Box::new([2, 3, 4]), 'b').unwrap();
    ///
    /// assert_eq!(tree.pop_last().unwrap(), (Box::from([2, 3, 4]), 'b'));
    /// ```
    pub fn pop_last(&mut self) -> Option<(K, V)> {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree`, we are guaranteed
            // that there are no other references (mutable or immutable) to this same
            // object. Meaning that our access to the root node is unique and there are no
            // other accesses to any node in the tree.
            let delete_point = unsafe { find_maximum_to_delete(state.root) };
            // SAFETY: We're not holding any pointers into the tree that we intend to use
            let delete_result = unsafe { self.apply_delete_point(delete_point) };
            let (key, value) = delete_result.deleted_leaf.into_entry();
            Some((key, value))
        } else {
            None
        }
    }

    fn init_tree(&mut self, key: K, value: V) -> NodePtr<PREFIX_LEN, LeafNode<K, V, PREFIX_LEN>> {
        let leaf = NodePtr::allocate_node_ptr(LeafNode::new(key, value), &self.alloc);
        let state = NonEmptyTree {
            root: leaf.to_opaque(),
        };
        self.state = Some(state);
        leaf
    }

    /// Add the given insert point to the tree, and update the tree root
    /// afterwards.
    ///
    /// # Safety
    ///
    /// This function may invalidate existing pointers into the tree when inner
    /// nodes are grown and the old inner node is deleted.
    ///
    /// Callers must ensure that they delete invalidated pointers, the new
    /// pointers are returned in [`InsertResult`].
    unsafe fn apply_insert_point(
        &mut self,
        insert_point: InsertPoint<K, V, PREFIX_LEN>,
        key: K,
        value: V,
    ) -> InsertResult<'_, K, V, PREFIX_LEN>
    where
        K: AsBytes,
    {
        // SAFETY:
        //  - This call is safe because we have a mutable reference on the tree, so no other
        //    operation can be concurrent with this one.
        //  - The same allocator is used for all inserts and deletes
        let insert_result = unsafe { insert_point.apply(key, value, &self.alloc) };

        // SAFETY: We have a mutable reference to the tree, and `insert_result` was just returned
        // by an insert on this tree.
        unsafe { self.apply_insert_result(insert_result) }
    }

    fn apply_prefix_insert_point(
        &mut self,
        insert_point: PrefixInsertPoint<K, V, PREFIX_LEN>,
        key: K,
        value: V,
    ) -> InsertResult<'_, K, V, PREFIX_LEN>
    where
        K: AsBytes,
    {
        if let PrefixInsertPoint::OverwritePoint(_) = &insert_point {
            // Overwriting a subtree drops its keys and values before the rest of the tree is
            // updated. Remove the state first, so that if one of those drops panics then the
            // remaining nodes are leaked, instead of leaving pointers to deallocated nodes in the
            // tree. The call to `apply_insert_result` below adds the state back.
            self.state = None;
        }

        // SAFETY:
        //  - This call is safe because we have a mutable reference on the tree, so no other
        //    operation can be concurrent with this one.
        //  - The same allocator is used for all inserts and deletes
        let insert_result = unsafe { insert_point.apply(key, value, &self.alloc) };

        // SAFETY: We have a mutable reference to the tree, and `insert_result` was just returned
        // by an insert on this tree.
        unsafe { self.apply_insert_result(insert_result) }
    }

    /// Update the tree root after an insert.
    ///
    /// # Safety
    ///  - `insert_result` must be the result of the most recent insert into this tree.
    unsafe fn apply_insert_result<'a>(
        &mut self,
        insert_result: InsertResult<'a, K, V, PREFIX_LEN>,
    ) -> InsertResult<'a, K, V, PREFIX_LEN>
    where
        K: AsBytes,
    {
        match &mut self.state {
            Some(state) => {
                state.root = insert_result.new_root;
            },
            None => {
                self.state = Some(NonEmptyTree {
                    root: insert_result.new_root,
                })
            },
        }

        insert_result
    }

    /// Remove the given delete point from the tree, and update the tree root
    /// afterwards.
    ///
    /// # Safety
    ///
    /// This function may invalidate existing pointers into the trie when leaves
    /// are deleted and when inner nodes are deleted or shrunk.
    ///
    /// Callers must ensure that they delete invalidated pointers, the new
    /// pointers are returned in [`DeleteResult`].
    #[inline]
    unsafe fn apply_delete_point(
        &mut self,
        delete_point: DeletePoint<K, V, PREFIX_LEN>,
    ) -> DeleteResult<K, V, PREFIX_LEN> {
        // SAFETY:
        // - The root is sure to not be `None`, since the we somehow got a `DeletePoint`. So the
        //   caller must have checked this. Also, since we have a mutable reference to the tree, no
        //   other read or write operation can be happening concurrently.
        // - `self.alloc` is the same allocator which is used for all inserts and deletes on this
        //   tree
        // - Invalidated pointers covered by this caller's functions requirements
        let root = unsafe { self.state.as_ref().unwrap_unchecked().root };

        // SAFETY: Covered by the safety comment above.
        let delete_result = unsafe { delete_point.apply(root, &self.alloc) };

        match &mut self.state {
            Some(state) => {
                if let Some(new_root) = delete_result.new_root {
                    state.root = new_root;
                } else {
                    self.state = None;
                }
            },
            None => unreachable!("a successful deletion requires a non-empty tree"),
        }

        delete_result
    }

    /// Insert a key-value pair into the tree.
    ///
    /// If the tree did not have this key present, Ok(None) is returned.
    ///
    /// If the tree did have this key present, the value is updated, and the old
    /// value is returned.
    ///
    /// Unlike [`try_insert`][crate::Tree::try_insert], this function will
    /// not return an error, because the contract of the [`NoPrefixesBytes`]
    /// ensures that the given key type will never be a prefix of an existing
    /// value.
    ///
    /// # Panics
    ///
    /// This function may panic if the key type's [`AsBytes`] implementation is
    /// not deterministic.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<u128, char>::new();
    ///
    /// assert!(tree.insert(123, 'a').is_none());
    /// assert!(tree.insert(234, 'b').is_none());
    /// assert_eq!(tree.insert(234, 'c'), Some('b'));
    ///
    /// assert_eq!(tree.get(&123), Some(&'a'));
    /// assert_eq!(tree.get(&234), Some(&'c'));
    /// ```
    pub fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: NoPrefixesBytes,
    {
        // `NoPrefixesBytes` means this only fails if `AsBytes` returned inconsistent bytes, which
        // can make the search see a stored key as a prefix of the new key. That must not be UB.
        match self.try_insert(key, value) {
            Ok(old_value) => old_value,
            Err(_) => inconsistent_no_prefixes_bytes(),
        }
    }

    /// Inserts a key-value pair into the tree.
    ///
    /// If the tree did not have this key present, Ok(None) is returned.
    ///
    /// If the tree did have this key present, the value is updated, and the old
    /// value is returned.
    ///
    /// # Errors
    ///  - If the tree has an existing key, such that the new key is a prefix of the existing key or
    ///    vice versa, then it returns an error.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// assert!(tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap().is_none());
    /// assert!(tree.try_insert(Box::new([2, 3, 4]), 'b').unwrap().is_none());
    /// // This function call errors because the key is a prefix of the existing key
    /// assert!(tree.try_insert(Box::new([2, 3, 4, 5]), 'c').is_err());
    /// assert_eq!(tree.try_insert(Box::new([2, 3, 4]), 'd').unwrap(), Some('b'));
    ///
    /// assert_eq!(tree.get([1, 2, 3].as_ref()), Some(&'a'));
    /// assert_eq!(tree.get([2, 3, 4].as_ref()), Some(&'d'));
    /// ```
    pub fn try_insert(&mut self, key: K, value: V) -> Result<Option<V>, InsertPrefixError>
    where
        K: AsBytes,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree`, we are guaranteed
            // that there are no other references (mutable or immutable) to this same
            // object. Meaning that our access to the root node is unique and there are no
            // other accesses to any node in the tree.
            let insert_point = unsafe { search_for_insert_point(state.root, key.as_bytes()) }?;
            // SAFETY: We're not holding any pointers into the tree that we intend to use
            let insert_result = unsafe { self.apply_insert_point(insert_point, key, value) };
            Ok(insert_result
                .leaf_placement
                .into_replaced_leaf()
                .map(|leaf| leaf.into_entry().1))
        } else {
            self.init_tree(key, value);
            Ok(None)
        }
    }

    /// Force inserts a key-value pair into the tree.
    ///
    /// If the given key is not a prefix of any keys in the tree, this function
    /// behaves just like [`Self::try_insert`]. If the given key is a prefix
    /// of some keys in the tree, or the other way around, all these key
    /// value pairs are removed and this key value pair is inserted in their
    /// place.
    ///
    /// If dropping one of the removed keys or values panics, the tree may be left empty and any
    /// elements which were not dropped yet will be leaked.
    ///
    /// See also: [`Self::prefix_get`] and friends.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.prefix_insert(Box::new([1, 2, 3]), 'a');
    /// tree.prefix_insert(Box::new([2, 3, 4, 5]), 'b');
    /// tree.prefix_insert(Box::new([2, 3, 4, 6]), 'b');
    /// // [2, 3, 4, 5] and [2, 3, 4, 6] are removed and ([2, 3, 4], 'c') is inserted.
    /// tree.prefix_insert(Box::new([2, 3, 4]), 'c');
    /// assert!(tree.get([2, 3, 4, 5].as_ref()).is_none());
    /// assert!(tree.get([2, 3, 4, 6].as_ref()).is_none());
    /// // ([1, 2, 3], 'a') is replaced by ([1, 2], 'd')
    /// tree.prefix_insert(Box::new([1, 2]), 'd');
    ///
    /// assert!(tree.get([1, 2, 3].as_ref()).is_none());
    /// assert_eq!(tree.get([1, 2].as_ref()), Some(&'d'));
    /// assert_eq!(tree.get([2, 3, 4].as_ref()), Some(&'c'));
    /// ```
    pub fn prefix_insert(&mut self, key: K, value: V)
    where
        K: AsBytes,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree`, we are guaranteed
            // that there are no other references (mutable or immutable) to this same
            // object. Meaning that our access to the root node is unique and there are no
            // other accesses to any node in the tree.
            // The same allocator is used for all inserts and deletes
            let _ = unsafe {
                let insert_point = search_for_prefix_insert_point(state.root, key.as_bytes());
                self.apply_prefix_insert_point(insert_point, key, value)
            };
        } else {
            self.init_tree(key, value);
        }
    }

    /// Removes a key from the tree, returning the stored key and value if the
    /// key was previously in the tree.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// tree.try_insert(Box::new([2, 3, 4]), 'b').unwrap();
    ///
    /// assert_eq!(tree.remove_entry([2, 3, 4].as_ref()).unwrap(), (Box::from([2, 3, 4]), 'b'))
    /// ```
    pub fn remove_entry<Q>(&mut self, key: &Q) -> Option<(K, V)>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        if let Some(state) = &self.state {
            // SAFETY: Since we have a mutable reference to the `Tree`, we are guaranteed
            // that there are no other references (mutable or immutable) to this same
            // object. Meaning that our access to the root node is unique and there are no
            // other accesses to any node in the tree.
            let delete_point = unsafe { search_for_delete_point(state.root, key.as_bytes())? };
            // SAFETY: We're not holding any pointers into the tree that we intend to use
            let delete_result = unsafe { self.apply_delete_point(delete_point) };
            let (key, value) = delete_result.deleted_leaf.into_entry();
            Some((key, value))
        } else {
            None
        }
    }

    /// Removes a key from the tree, returning the value at the key if the key
    /// was previously in the tree.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut tree = Tree::<Box<[u8]>, char>::new();
    ///
    /// tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
    /// tree.try_insert(Box::new([2, 3, 4]), 'b').unwrap();
    ///
    /// assert_eq!(tree.remove([2, 3, 4].as_ref()).unwrap(), 'b');
    /// assert_eq!(tree.remove([2, 3, 4].as_ref()), None);
    /// ```
    pub fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
    {
        self.remove_entry(key).map(|(_, v)| v)
    }

    /// Splits the collection into two at the given key. Returns everything
    /// after the given key, including the key.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use blart::Tree;
    ///
    /// let mut a = Tree::new();
    /// a.try_insert(1, "a").unwrap();
    /// a.try_insert(2, "b").unwrap();
    /// a.try_insert(3, "c").unwrap();
    /// a.try_insert(17, "d").unwrap();
    /// a.try_insert(41, "e").unwrap();
    ///
    /// let b = a.split_off(&3);
    ///
    /// assert_eq!(a[&1], "a");
    /// assert_eq!(a[&2], "b");
    ///
    /// assert_eq!(b[&3], "c");
    /// assert_eq!(b[&17], "d");
    /// assert_eq!(b[&41], "e");
    /// ```
    pub fn split_off<Q>(&mut self, split_key: &Q) -> Tree<K, V, PREFIX_LEN, A>
    where
        K: Borrow<Q> + AsBytes,
        Q: AsBytes + ?Sized,
        A: Clone,
    {
        match &mut self.state {
            Some(state) => {
                let key_bytes = split_key.as_bytes();
                // SAFETY: We hold a mutable reference to the tree, so there is no other access to
                // it, and every node was allocated with `self.alloc`. `state.root` is replaced by
                // the roots in the result below.
                let split_off_result =
                    unsafe { split_off_unchecked(state.root, key_bytes, &self.alloc) };

                match split_off_result {
                    SplitOffResult::NormalSplit {
                        less_than_root,
                        greater_than_or_equal_root,
                        ..
                    } => {
                        state.root = less_than_root;

                        Tree {
                            state: Some(NonEmptyTree {
                                root: greater_than_or_equal_root,
                            }),
                            alloc: self.alloc.clone(),
                        }
                    },
                    SplitOffResult::OnlyLessThan { less_than_root } => {
                        // This assignment is pretty much redundant, but nice because it emphasizes
                        // that the elements left in the current tree are all less than the split
                        // key.
                        state.root = less_than_root;

                        Tree::with_prefix_len_in(self.alloc.clone())
                    },
                    SplitOffResult::OnlyGreaterThanOrEqual {
                        greater_than_or_equal_root,
                    } => {
                        // This case means that whole contents of the tree are greater than or equal
                        // to the split key, so everything gets moved over to the new tree and the
                        // current tree is rendered empty.

                        let new_tree = Tree {
                            alloc: self.alloc.clone(),
                            state: Some(NonEmptyTree {
                                root: greater_than_or_equal_root,
                            }),
                        };

                        self.state = None;

                        new_tree
                    },
                }
            },
            None => Tree::with_prefix_len_in(self.alloc.clone()),
        }
    }
}

#[cold]
#[inline(never)]
fn inconsistent_no_prefixes_bytes() -> ! {
    panic!("`NoPrefixesBytes` key was found to be a prefix, `AsBytes` impl is inconsistent")
}

impl<K, V, const PREFIX_LEN: usize, A: Allocator> Drop for Tree<K, V, PREFIX_LEN, A> {
    fn drop(&mut self) {
        self.clear();
    }
}

impl<K, V, A, const PREFIX_LEN: usize> Clone for Tree<K, V, PREFIX_LEN, A>
where
    K: Clone + AsBytes,
    V: Clone,
    A: Allocator + Clone,
{
    fn clone(&self) -> Self {
        match &self.state {
            Some(state) => {
                let clone_leaf = |leaf: &LeafNode<K, V, PREFIX_LEN>| {
                    NodePtr::allocate_node_ptr(leaf.clone(), &self.alloc)
                };

                // SAFETY:
                //  - We have a shared reference to the tree, so there are no mutable references to
                //    any of its nodes.
                //  - `clone_leaf` returns a newly allocated leaf, using the same allocator that is
                //    passed to `clone_unchecked`.
                let root = unsafe { clone_unchecked(state.root, &self.alloc, clone_leaf) };

                Tree {
                    state: Some(NonEmptyTree { root }),
                    alloc: self.alloc.clone(),
                }
            },
            None => Tree {
                state: None,
                alloc: self.alloc.clone(),
            },
        }
    }
}

impl<K, V, A, const PREFIX_LEN: usize> Debug for Tree<K, V, PREFIX_LEN, A>
where
    A: Allocator,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.state {
            Some(_) => f.debug_map().finish_non_exhaustive(),
            None => f.debug_map().finish(),
        }
    }
}

impl<K, V, const PREFIX_LEN: usize> Default for Tree<K, V, PREFIX_LEN> {
    fn default() -> Self {
        Self::with_prefix_len()
    }
}

impl<'a, K, V, A, const PREFIX_LEN: usize> Extend<(&'a K, &'a V)> for Tree<K, V, PREFIX_LEN, A>
where
    K: Copy + NoPrefixesBytes,
    V: Copy,
    A: Allocator,
{
    fn extend<T: IntoIterator<Item = (&'a K, &'a V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            let _ = self.insert(*key, *value);
        }
    }
}

impl<K, V, A, const PREFIX_LEN: usize> Extend<(K, V)> for Tree<K, V, PREFIX_LEN, A>
where
    K: NoPrefixesBytes,
    A: Allocator,
{
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            let _ = self.insert(key, value);
        }
    }
}

impl<K, V, const PREFIX_LEN: usize, const N: usize> From<[(K, V); N]> for Tree<K, V, PREFIX_LEN>
where
    K: NoPrefixesBytes,
{
    fn from(arr: [(K, V); N]) -> Self {
        let mut tree = Tree::with_prefix_len();
        for (key, value) in arr {
            let _ = tree.insert(key, value);
        }
        tree
    }
}

impl<K, V, const PREFIX_LEN: usize> From<Vec<(K, V)>> for Tree<K, V, PREFIX_LEN>
where
    K: NoPrefixesBytes,
{
    fn from(arr: Vec<(K, V)>) -> Self {
        let mut tree = Tree::with_prefix_len();
        for (key, value) in arr {
            let _ = tree.insert(key, value);
        }
        tree
    }
}

impl<K, V, const PREFIX_LEN: usize> FromIterator<(K, V)> for Tree<K, V, PREFIX_LEN>
where
    K: NoPrefixesBytes,
{
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut tree = Tree::with_prefix_len();
        for (key, value) in iter {
            let _ = tree.insert(key, value);
        }
        tree
    }
}

impl<Q, K, V, A, const PREFIX_LEN: usize> Index<&Q> for Tree<K, V, PREFIX_LEN, A>
where
    K: Borrow<Q> + AsBytes,
    Q: AsBytes + ?Sized,
    A: Allocator,
{
    type Output = V;

    fn index(&self, index: &Q) -> &Self::Output {
        self.get(index).unwrap()
    }
}

// SAFETY: This is safe to implement if `K` and `V` are also `Send`.
// This container is safe to `Send` for the same reasons why other container
// are also safe
unsafe impl<K, V, A, const PREFIX_LEN: usize> Send for Tree<K, V, PREFIX_LEN, A>
where
    K: Send,
    V: Send,
    A: Send + Allocator,
{
}

// SAFETY: This is safe to implement if `K` and `V` are also `Sync`.
// This container is safe to `Sync` for the same reasons why other container
// are also safe
unsafe impl<K, V, A, const PREFIX_LEN: usize> Sync for Tree<K, V, PREFIX_LEN, A>
where
    K: Sync,
    V: Sync,
    A: Sync + Allocator,
{
}

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, vec::Vec};

    use super::*;
    use crate::{
        Tree,
        testing::{
            PrefixExpansion, generate_key_fixed_length, generate_key_with_prefix,
            generate_keys_skewed, swap,
        },
        visitor::WellFormedTreeChecker,
    };

    /// Removes every entry from the tree, in ascending key order.
    ///
    /// `Tree` has no iterators, so this is how the tests inspect its contents.
    fn into_entries<K: AsBytes, V, const PREFIX_LEN: usize, A: Allocator>(
        mut tree: Tree<K, V, PREFIX_LEN, A>,
    ) -> Vec<(K, V)> {
        core::iter::from_fn(|| tree.pop_first()).collect()
    }

    /// Returns a copy of every entry in the tree, in ascending key order.
    fn entries<K, V, const PREFIX_LEN: usize, A>(tree: &Tree<K, V, PREFIX_LEN, A>) -> Vec<(K, V)>
    where
        K: Clone + AsBytes,
        V: Clone,
        A: Allocator + Clone,
    {
        into_entries(tree.clone())
    }

    #[test]
    fn tree_is_send_sync_unwind_safe() {
        fn is_send<T: Send>() {}
        fn is_sync<T: Sync>() {}
        fn is_unwind_safe<T: UnwindSafe>() {}

        fn tree_is_send<K: Send, V: Send>() {
            is_send::<Tree<K, V>>();
        }

        fn tree_is_sync<K: Sync, V: Sync>() {
            is_sync::<Tree<K, V>>();
        }

        fn tree_is_unwind_safe<K: UnwindSafe, V: UnwindSafe>() {
            is_unwind_safe::<Tree<K, V>>();
        }

        tree_is_send::<[u8; 3], usize>();
        tree_is_sync::<[u8; 3], usize>();
        tree_is_unwind_safe::<[u8; 3], usize>();
    }

    #[test]
    fn tree_create_empty() {
        let tree = Tree::<Box<[u8]>, ()>::new();

        assert!(tree.is_empty());
    }

    #[test]
    fn default_tree_is_empty() {
        let default = Tree::<(), usize, 16>::default();

        assert!(default.is_empty());
    }

    #[test]
    fn tree_get_non_existent_entry_different_keys_types() {
        let tree = Tree::<Box<[u8]>, ()>::new();

        assert_eq!(tree.get(&Box::from(*b"123456789")), None);
        let k = b"123456789".to_vec();
        assert_eq!(tree.get(k.as_slice()), None);
        assert_eq!(tree.get([1u8, 2, 3, 4, 5, 6, 7, 8, 9].as_ref()), None);
    }

    #[test]
    fn tree_insert_get_modify_remove_len() {
        fn tree_test_insert_get_remove_len<const N: usize>(keys: [&[u8]; N]) {
            let mut tree = Tree::<&[u8], _>::new();

            assert!(tree.is_empty());

            for (index, key) in keys.iter().enumerate() {
                assert!(tree.try_insert(key, index).unwrap().is_none());

                for other_key in keys.iter().skip(index + 1) {
                    assert!(tree.get(other_key).is_none(), "{tree:?} {other_key:?}");
                }

                assert_eq!(*tree.get(key).unwrap(), index);
            }

            for (value, key) in keys.iter().enumerate() {
                assert_eq!(*tree.get(key).unwrap(), value);

                let value = tree.get_mut(key).unwrap();
                *value *= 2;
            }

            for (index, key) in keys.iter().enumerate() {
                assert_eq!(tree.remove(key).unwrap(), index * 2);

                for other_key in keys.iter().skip(index + 1) {
                    assert!(tree.get(other_key).is_some());
                }

                assert!(tree.get(key).is_none());
            }

            assert!(tree.is_empty());
        }

        tree_test_insert_get_remove_len([
            b"0000", b"0001", b"0002", b"0003", b"0004", b"0010", b"0011", b"0012", b"0013",
            b"0014",
        ]);

        tree_test_insert_get_remove_len([
            b"0",
            b"10",
            b"110",
            b"1110",
            b"11110",
            b"111110",
            b"1111110",
            b"11111110",
            b"111111110",
            b"1111111110",
        ]);
    }

    fn build_tree<const N: usize>(keys: [&[u8]; N]) -> Tree<Box<[u8]>, usize> {
        let mut tree = Tree::new();

        for (value, key) in keys.into_iter().enumerate() {
            assert!(tree.try_insert(key.into(), value).unwrap().is_none());
        }

        tree
    }

    #[test]
    fn tree_check_entries_eq_with_reflexive() {
        let tree_a = build_tree([
            b"0000", b"0001", b"0002", b"0003", b"0004", b"0005", b"0010", b"0011", b"0012",
            b"0013", b"0014", b"0015",
        ]);
        let tree_b = build_tree([b"0003", b"0004", b"0005", b"0010", b"0011", b"0012"]);
        let tree_c = build_tree([
            b"0000", b"0001", b"0002", b"0003", b"0004", b"0005", b"0010", b"0011", b"0012",
        ]);
        let tree_d = build_tree([b"0003", b"0004", b"0005", b"0010", b"0011", b"0012"]);

        assert_eq!(entries(&tree_a), entries(&tree_a));
        assert_ne!(entries(&tree_a), entries(&tree_b));
        assert_ne!(entries(&tree_a), entries(&tree_c));
        assert_ne!(entries(&tree_a), entries(&tree_d));

        assert_ne!(entries(&tree_b), entries(&tree_a));
        assert_eq!(entries(&tree_b), entries(&tree_b));
        assert_ne!(entries(&tree_b), entries(&tree_c));
        assert_eq!(entries(&tree_b), entries(&tree_d));

        assert_ne!(entries(&tree_c), entries(&tree_a));
        assert_ne!(entries(&tree_c), entries(&tree_b));
        assert_eq!(entries(&tree_c), entries(&tree_c));
        assert_ne!(entries(&tree_c), entries(&tree_d));

        assert_ne!(entries(&tree_d), entries(&tree_a));
        assert_eq!(entries(&tree_d), entries(&tree_b));
        assert_ne!(entries(&tree_d), entries(&tree_c));
        assert_eq!(entries(&tree_d), entries(&tree_d));
    }

    #[test]
    fn clone_tree_skewed() {
        let mut tree: Tree<Box<[u8]>, usize> = Tree::new();
        for (v, k) in
            generate_keys_skewed(if cfg!(miri) { 64 } else { u8::MAX as usize }).enumerate()
        {
            tree.try_insert(k, v).unwrap();
        }
        let new_tree = tree.clone();
        assert_eq!(into_entries(tree), into_entries(new_tree));
    }

    #[test]
    fn clone_tree_fixed_length() {
        const KEY_DEPTH: usize = if cfg!(miri) { 4 } else { 8 };
        let mut tree: Tree<_, usize> = Tree::new();
        for (v, k) in generate_key_fixed_length([2; KEY_DEPTH]).enumerate() {
            tree.try_insert(k, v).unwrap();
        }
        let new_tree = tree.clone();
        assert_eq!(into_entries(tree), into_entries(new_tree));
    }

    #[test]
    fn clone_tree_with_prefix() {
        const KEY_DEPTH: usize = if cfg!(miri) { 4 } else { 8 };
        let mut tree: Tree<Box<[u8]>, usize> = Tree::new();
        for (v, k) in generate_key_with_prefix(
            [2; KEY_DEPTH],
            [
                PrefixExpansion {
                    base_index: 1,
                    expanded_length: if cfg!(miri) { 3 } else { 12 },
                },
                PrefixExpansion {
                    base_index: 3,
                    expanded_length: if cfg!(miri) { 2 } else { 8 },
                },
            ],
        )
        .enumerate()
        {
            tree.try_insert(k, v).unwrap();
        }
        let new_tree = tree.clone();
        assert_eq!(into_entries(tree), into_entries(new_tree));
    }

    #[test]
    fn regression_29a4f553e0689f886010df5a425384b757d612ed() {
        // [
        //     Extend(
        //         [
        //             [
        //                 0,
        //             ],
        //             [
        //                 171,
        //                 171,
        //             ],
        //             [
        //                 65,
        //                 229,
        //             ],
        //         ],
        //     ),
        //     PopMinimum,
        //     Clone,
        //     PopMinimum,
        //     Clear,
        // ]

        let mut tree = Tree::<Box<[u8]>, u32>::new();
        let _ = tree.try_insert(Box::new([0]), 0);
        let _ = tree.try_insert(Box::new([171, 171]), 1);
        let _ = tree.try_insert(Box::new([65, 229]), 2);

        let minimum = tree.pop_first().unwrap();
        assert_eq!(minimum.0.as_ref(), &[0]);

        tree = tree.clone();

        let minimum = tree.pop_first().unwrap();
        assert_eq!(minimum.0.as_ref(), &[65, 229]);

        tree.clear();
        assert_eq!(tree.pop_first(), None);
    }

    #[test]
    fn tree_contains_key_false() {
        let mut tree: Tree<Box<[u8]>, i32> = Tree::new();
        tree.try_insert(Box::from(*b"foo"), 1).unwrap();
        assert!(!tree.contains_key(b"bar" as &[u8]));
    }

    #[test]
    fn tree_extend_and_from() {
        let mut tree = Tree::<[u8; 4], i32>::new();
        let data = vec![([0; 4], 1i32), ([1; 4], 2)];

        // Test extending from an iterator of references
        // The `.map(...)` call looks like identity, but its actually taking `&([u8; 4],
        // i32)` and turning it into `(&[u8; 4], &i32)`
        tree.extend(data.iter().map(|(k, v)| (k, v)));

        // Test `FromIterator`
        let tree2 = Tree::<[u8; 4], i32>::from_iter(data.clone());
        assert_eq!(entries(&tree), entries(&tree2));

        // Test `From` an array
        let tree3 = Tree::<[u8; 4], i32>::from([([0; 4], 1), ([1; 4], 2)]);
        assert_eq!(entries(&tree), entries(&tree3));

        // Test extending from an iterator of owned values
        let mut tree4 = Tree::<[u8; 4], i32>::new();
        tree4.extend(data);
        assert_eq!(entries(&tree), entries(&tree4));
    }

    #[test]
    fn tree_entries_different_values() {
        let tree1 = Tree::<[u8; 4], i32>::from_iter(vec![([0; 4], 1), ([1; 4], 2)]);
        let tree2 = Tree::<[u8; 4], i32>::from_iter(vec![([0; 4], 3), ([1; 4], 4)]);
        assert_ne!(entries(&tree1), entries(&tree2));
    }

    #[test]
    fn test_get_prefix() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
        assert_eq!(*tree.prefix_get([1, 2, 3, 4, 5].as_ref()).unwrap(), 'a');
    }

    #[test]
    fn test_get_prefix_key_value() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
        assert_eq!(
            tree.prefix_get_key_value([1, 2, 3, 4, 5].as_ref())
                .map(|(k, v)| (k.as_ref(), v)),
            Some(([1, 2, 3].as_ref(), &'a'))
        );
    }

    #[test]
    fn test_get_prefix_mut() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();

        *tree.prefix_get_mut([1, 2, 3, 4].as_ref()).unwrap() = 'b';
        assert_eq!(tree[[1, 2, 3].as_ref()], 'b');
    }

    #[test]
    fn test_prefix_insert() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.prefix_insert(Box::new([1, 2, 3]), 'a');
        tree.prefix_insert(Box::new([2, 3, 4, 5]), 'b');
        tree.prefix_insert(Box::new([2, 3, 4, 6]), 'b');
        tree.prefix_insert(Box::new([2, 3, 4]), 'c');
        assert!(tree.get([2, 3, 4, 5].as_ref()).is_none());
        assert!(tree.get([2, 3, 4, 6].as_ref()).is_none());
        tree.prefix_insert(Box::new([1, 2]), 'd');
        assert!(tree.get([1, 2, 3].as_ref()).is_none());
        assert_eq!(tree.get([1, 2].as_ref()), Some(&'d'));
    }

    #[test]
    fn prefix_insert_overwrite_subtree_links() {
        #[track_caller]
        fn check(tree: &Tree<Box<[u8]>, u32>, expected: &[(&[u8], u32)]) {
            let _ = WellFormedTreeChecker::check(tree).expect("tree should be well-formed");

            for (key, value) in expected {
                assert_eq!(tree.get(*key), Some(value));
            }
        }

        let mut tree = Tree::<Box<[u8]>, u32>::new();
        for (idx, key) in [
            [1, 1, 1],
            [2, 1, 1],
            [2, 1, 2],
            [2, 2, 1],
            [3, 1, 1],
            [4, 1, 1],
            [4, 1, 2],
        ]
        .into_iter()
        .enumerate()
        {
            tree.try_insert(Box::new(key), idx as u32).unwrap();
        }

        // Overwrite a subtree in the middle, with leaves on both sides
        tree.prefix_insert(Box::new([2]), 10);
        check(
            &tree,
            &[
                (&[1, 1, 1], 0),
                (&[2], 10),
                (&[3, 1, 1], 4),
                (&[4, 1, 1], 5),
                (&[4, 1, 2], 6),
            ],
        );

        // Overwrite a subtree at the end, which contains the maximum leaf
        tree.prefix_insert(Box::new([4]), 11);
        check(
            &tree,
            &[(&[1, 1, 1], 0), (&[2], 10), (&[3, 1, 1], 4), (&[4], 11)],
        );

        // Overwrite a subtree at the start, which contains the minimum leaf
        tree.try_insert(Box::new([1, 2, 1]), 12).unwrap();
        tree.prefix_insert(Box::new([1]), 13);
        check(
            &tree,
            &[(&[1], 13), (&[2], 10), (&[3, 1, 1], 4), (&[4], 11)],
        );

        // Overwrite the whole tree
        tree.prefix_insert(Box::new([]), 14);
        check(&tree, &[(&[], 14)]);
    }

    #[test]
    fn test_empty_key_get_prefix() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
        tree.try_insert(Box::new([2, 3, 4, 5]), 'b').unwrap();
        tree.try_insert(Box::new([2, 3, 4, 6]), 'b').unwrap();
        assert!(tree.prefix_get([].as_ref()).is_none());
    }

    #[test]
    fn test_prefix_insert_resize_inner() {
        let mut tree = Tree::<Box<[u8]>, char>::new();

        tree.try_insert(Box::new([1, 2, 3]), 'a').unwrap();
        tree.try_insert(Box::new([1, 2, 4]), 'b').unwrap();
        tree.try_insert(Box::new([1, 2, 5]), 'b').unwrap();
        tree.try_insert(Box::new([1, 2, 6]), 'b').unwrap();
        tree.prefix_insert(Box::new([1, 2, 7]), 'b');
    }

    #[test]
    fn tree_split_off_existing_key() {
        let mut tree: Tree<_, _> = generate_key_fixed_length([15, 3])
            .enumerate()
            .map(swap)
            .collect();

        let after = tree.split_off(&[8, 0]);

        let _ = WellFormedTreeChecker::check(&tree).unwrap();
        let _ = WellFormedTreeChecker::check(&after).unwrap();

        assert!(
            generate_key_fixed_length([15, 3])
                .take(32)
                .flat_map(|k| tree.get(&k))
                .copied()
                .eq(0..32)
        );
        assert!(
            generate_key_fixed_length([15, 3])
                .skip(32)
                .flat_map(|k| after.get(&k))
                .copied()
                .eq(32..64)
        );
    }

    #[test]
    fn tree_split_off_nonexisting_key() {
        let mut tree: Tree<_, _> = generate_key_fixed_length([15, 3])
            .enumerate()
            .map(swap)
            .collect();
        assert_eq!(tree.remove(&[8, 0]).unwrap(), 32);

        let after = tree.split_off(&[8, 0]);

        let _ = WellFormedTreeChecker::check(&tree).unwrap();
        let _ = WellFormedTreeChecker::check(&after).unwrap();

        assert!(
            generate_key_fixed_length([15, 3])
                .take(32)
                .flat_map(|k| tree.get(&k))
                .copied()
                .eq(0..32)
        );
        assert!(
            generate_key_fixed_length([15, 3])
                .skip(33)
                .flat_map(|k| after.get(&k))
                .copied()
                .eq(33..64)
        );
    }

    #[test]
    fn tree_split_off_edges() {
        let mut tree: Tree<_, _> = generate_key_fixed_length([15, 3])
            .enumerate()
            .map(swap)
            .collect();

        // First key
        let mut split_all = tree.split_off(&[0, 0]);

        assert!(tree.is_empty());
        assert_eq!(entries(&split_all).len(), 64);
        let _ = WellFormedTreeChecker::check(&tree).unwrap();
        let _ = WellFormedTreeChecker::check(&split_all).unwrap();
        assert!(entries(&split_all).into_iter().map(|(_, v)| v).eq(0..64));

        // One after the last key
        let split_none = split_all.split_off(&[15, 4]);

        assert_eq!(entries(&split_all).len(), 64);
        assert!(split_none.is_empty());
        let _ = WellFormedTreeChecker::check(&split_all).unwrap();
        let _ = WellFormedTreeChecker::check(&split_none).unwrap();
        assert!(entries(&split_all).into_iter().map(|(_, v)| v).eq(0..64));
    }

    #[test]
    fn tree_split_off_implicit_prefix_bytes() {
        let mut tree = Tree::<_, _, 0>::with_prefix_len();
        for (value, key) in generate_key_with_prefix(
            [3, 3, 3],
            [PrefixExpansion {
                base_index: 0,
                expanded_length: 4,
            }],
        )
        .enumerate()
        {
            let _ = tree.try_insert(key, value).unwrap();
        }
        let num_entries = entries(&tree).len();

        // Splits between subtrees with long implicit prefixes, then inside one of them
        let mut after = tree.split_off([2u8, 2, 2, 2, 0, 0].as_slice());
        let last = after.split_off([3u8, 3, 3, 3, 1, 2].as_slice());

        assert_eq!(
            entries(&tree).len() + entries(&after).len() + entries(&last).len(),
            num_entries
        );
        for tree in [&tree, &after, &last] {
            let _ = WellFormedTreeChecker::check(tree).unwrap();
        }

        assert!(
            entries(&tree)
                .iter()
                .all(|(key, _)| key.as_ref() < [2u8, 2, 2, 2, 0, 0].as_slice())
        );
        assert!(entries(&after).iter().all(|(key, _)| {
            [2u8, 2, 2, 2, 0, 0].as_slice() <= key.as_ref()
                && key.as_ref() < [3u8, 3, 3, 3, 1, 2].as_slice()
        }));
        assert!(
            entries(&last)
                .iter()
                .all(|(key, _)| [3u8, 3, 3, 3, 1, 2].as_slice() <= key.as_ref())
        );
        assert!(!tree.is_empty() && !after.is_empty() && !last.is_empty());
    }

    #[test]
    fn tree_split_off_panicking_as_bytes_leaves_tree_intact() {
        use std::{
            panic::{AssertUnwindSafe, catch_unwind},
            sync::atomic::{AtomicBool, Ordering},
        };

        static PANIC_IN_AS_BYTES: AtomicBool = AtomicBool::new(false);

        #[derive(Debug, Clone)]
        struct PanicKey(Box<[u8]>);

        impl AsBytes for PanicKey {
            fn as_bytes(&self) -> &[u8] {
                assert!(
                    !PANIC_IN_AS_BYTES.load(Ordering::Relaxed),
                    "boom: PanicKey::as_bytes called"
                );
                &self.0
            }
        }

        impl Borrow<[u8]> for PanicKey {
            fn borrow(&self) -> &[u8] {
                &self.0
            }
        }

        // `split_off` reads key bytes from the leaves before it modifies any nodes, so a panic
        // there must leave the original tree untouched.
        fn check<const PREFIX_LEN: usize>() {
            let keys: Vec<Box<[u8]>> = generate_key_with_prefix(
                [3, 3],
                [PrefixExpansion {
                    base_index: 0,
                    expanded_length: 3,
                }],
            )
            .collect();

            let mut tree = Tree::<PanicKey, usize, PREFIX_LEN>::with_prefix_len();
            for (value, key) in keys.iter().enumerate() {
                let _ = tree.try_insert(PanicKey(key.clone()), value).unwrap();
            }

            // Splitting at an existing key means the search reaches a leaf and reads its key
            let split_key = keys[keys.len() / 2].clone();
            PANIC_IN_AS_BYTES.store(true, Ordering::Relaxed);
            let result = catch_unwind(AssertUnwindSafe(|| tree.split_off(split_key.as_ref())));
            PANIC_IN_AS_BYTES.store(false, Ordering::Relaxed);

            assert!(result.is_err(), "split_off should have panicked");
            assert!(
                entries(&tree)
                    .into_iter()
                    .map(|(key, _)| key.0)
                    .eq(keys.iter().cloned())
            );
            let _ = WellFormedTreeChecker::check(&tree).unwrap();
        }

        check::<16>();
        // With no prefix capacity, inner node prefixes are read from a leaf key, so the panic
        // happens while searching
        check::<0>();
    }

    /// A value that panics when it is dropped, if `panic_on_drop` is set.
    #[derive(Debug)]
    struct PanicOnDrop {
        panic_on_drop: bool,
        // Heap allocated so that Miri notices if this is dropped twice
        _data: Box<u8>,
    }

    impl PanicOnDrop {
        fn new(panic_on_drop: bool) -> Self {
            Self {
                panic_on_drop,
                _data: Box::new(0),
            }
        }
    }

    impl Drop for PanicOnDrop {
        fn drop(&mut self) {
            assert!(!self.panic_on_drop, "boom: PanicOnDrop dropped");
        }
    }

    #[test]
    #[cfg_attr(
        miri,
        ignore = "leaks the nodes which were not deallocated before the panic"
    )]
    fn tree_clear_panicking_drop_leaves_tree_empty() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

        let mut tree = Tree::<[u8; 2], PanicOnDrop>::new();
        for idx in 0..3 {
            tree.try_insert([1, idx], PanicOnDrop::new(idx == 1))
                .unwrap();
        }

        let result = catch_unwind(AssertUnwindSafe(|| tree.clear()));

        assert!(result.is_err(), "clear should have panicked");
        assert!(tree.is_empty());

        // The tree is still usable
        assert!(
            tree.try_insert([1, 1], PanicOnDrop::new(false))
                .unwrap()
                .is_none()
        );
        let _ = WellFormedTreeChecker::check(&tree).unwrap();
    }

    #[test]
    #[cfg_attr(
        miri,
        ignore = "leaks the nodes which were not deallocated before the panic"
    )]
    fn tree_prefix_insert_panicking_drop_leaves_tree_empty() {
        use std::panic::{AssertUnwindSafe, catch_unwind};

        // Overwrite a subtree below the root, then the root itself
        for overwrite_key in [[1].as_slice(), &[]] {
            let mut tree = Tree::<Box<[u8]>, PanicOnDrop>::new();
            for idx in 0..3 {
                tree.try_insert(Box::new([1, idx]), PanicOnDrop::new(idx == 1))
                    .unwrap();
            }
            tree.try_insert(Box::new([2, 0]), PanicOnDrop::new(false))
                .unwrap();

            let result = catch_unwind(AssertUnwindSafe(|| {
                tree.prefix_insert(overwrite_key.into(), PanicOnDrop::new(false));
            }));

            assert!(result.is_err(), "prefix_insert should have panicked");
            assert!(tree.is_empty());

            // The tree is still usable
            tree.prefix_insert(Box::new([1]), PanicOnDrop::new(false));
            let _ = WellFormedTreeChecker::check(&tree).unwrap();
        }
    }

    #[test]
    fn tree_from_vec() {
        let entries: Vec<_> = [c"abc", c"hello", c"", c"my name is"]
            .into_iter()
            .enumerate()
            .map(swap)
            .collect();

        let tree = Tree::<_, _, 16>::from(entries);

        assert_eq!(*tree.get(c"abc").unwrap(), 0);
        assert_eq!(*tree.get(c"hello").unwrap(), 1);
        assert_eq!(*tree.get(c"").unwrap(), 2);
        assert_eq!(*tree.get(c"my name is").unwrap(), 3);
    }
}

#[cfg(test)]
#[cfg_attr(test, mutants::skip)]
mod custom_allocator_tests {
    use alloc::boxed::Box;
    use core::{
        alloc::{AllocError, Layout},
        cell::{Cell, UnsafeCell},
        marker::PhantomPinned,
        mem::MaybeUninit,
        num::NonZeroUsize,
        pin::Pin,
        ptr::{NonNull, addr_of_mut},
    };

    use super::*;

    struct BumpAllocator<const N: usize> {
        block: UnsafeCell<MaybeUninit<[u8; N]>>,

        // Points to start of block
        start: Cell<NonNull<u8>>,
        // Points to end of block
        end: Cell<NonNull<u8>>,
        // Points somewhere between `start` and `end`, is
        // the end of the next allocation
        ptr: Cell<NonNull<u8>>,

        alloc_count: Cell<usize>,
        dealloc_count: Cell<usize>,

        // Prevent Unpin
        _marker: PhantomPinned,
    }

    impl<const N: usize> BumpAllocator<N> {
        fn new() -> Pin<Box<Self>> {
            let mut alloc = Box::new(Self {
                block: UnsafeCell::new(MaybeUninit::uninit()),

                // These three will be fixed up after allocating the allocator
                start: Cell::new(NonNull::dangling()),
                end: Cell::new(NonNull::dangling()),
                ptr: Cell::new(NonNull::dangling()),

                alloc_count: Cell::new(0),
                dealloc_count: Cell::new(0),

                _marker: PhantomPinned,
            });

            let alloc_start = NonNull::new(addr_of_mut!(alloc.block).cast::<u8>()).unwrap();
            alloc.start.set(alloc_start);
            alloc.end.set(
                NonNull::new(unsafe { alloc_start.as_ptr().offset(N.try_into().unwrap()) })
                    .unwrap(),
            );
            alloc.ptr.set(alloc.end.get());

            Box::into_pin(alloc)
        }
    }

    unsafe impl<const N: usize> Allocator for Pin<Box<BumpAllocator<N>>> {
        #[inline]
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.alloc_count.set(self.alloc_count.get() + 1);

            let size = layout.size();
            let align = layout.align();

            debug_assert!(align > 0);
            debug_assert!(align.is_power_of_two());

            let ptr = self.ptr.get().addr();

            let new_ptr = ptr.get().checked_sub(size).unwrap();

            // Round down to the requested alignment.
            let new_ptr = NonZeroUsize::new(new_ptr & !(align - 1)).unwrap();

            let start = self.start.get().addr();
            if new_ptr < start {
                // Didn't have enough capacity!
                return Err(AllocError);
            }

            self.ptr.set(self.ptr.get().with_addr(new_ptr));
            Ok(NonNull::slice_from_raw_parts(self.ptr.get(), size))
        }

        #[inline]
        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
            self.dealloc_count.set(self.dealloc_count.get() + 1);
        }
    }

    // Just a simple test to make sure the allocator works as expected outside of
    // the tree
    #[test]
    fn non_tree_allocation() {
        let allocator = BumpAllocator::<64>::new();

        let ptr = allocator.allocate(Layout::new::<[u8; 32]>());
        assert!(ptr.is_ok());
        let ptr = allocator.allocate(Layout::new::<[u8; 32]>());
        assert!(ptr.is_ok());
        let ptr = allocator.allocate(Layout::new::<[u8; 1]>());
        assert!(ptr.is_err());
        let ptr = allocator.allocate(Layout::new::<[u8; 0]>());
        assert!(ptr.is_ok());

        assert_eq!(allocator.alloc_count.get(), 4);
        assert_eq!(allocator.dealloc_count.get(), 0);
    }

    #[test]
    fn small_tree() {
        let allocator = BumpAllocator::<
            {
                core::mem::size_of::<
                    crate::raw::InnerNode4<
                        &core::ffi::CStr,
                        i32,
                        { crate::tree::DEFAULT_PREFIX_LEN },
                    >,
                >() + (2 * core::mem::size_of::<
                    crate::raw::LeafNode<
                        &core::ffi::CStr,
                        i32,
                        { crate::tree::DEFAULT_PREFIX_LEN },
                    >,
                >())
            },
        >::new();

        let mut tree = Tree::new_in(allocator);
        tree.insert(c"abc", 0);
        tree.insert(c"xyz", 1);
        assert_eq!(tree.get(c"abc").unwrap(), &0);
        assert_eq!(tree.get(c"xyz").unwrap(), &1);

        // 1 Node4, 2 LeafNodes
        // assert_eq!(tree.allocator().alloc_count.get(), 3);
        // assert_eq!(tree.allocator().dealloc_count.get(), 0);

        drop(tree);

        // Each node alloc and dealloced
        // assert_eq!(allocator.alloc_count.get(), 3);
        // assert_eq!(allocator.dealloc_count.get(), 3);
    }
}
