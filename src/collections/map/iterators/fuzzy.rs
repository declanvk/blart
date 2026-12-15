use alloc::{alloc::Global, boxed::Box, vec::Vec};
use core::{alloc::Allocator, iter::FusedIterator, marker::PhantomData, mem::MaybeUninit};

use crate::{
    AsBytes, TreeMap,
    collections::map::linked_leaf::LinkedOpaqueNodePtr,
    map::DEFAULT_PREFIX_LEN,
    raw::{InnerNode, LeafNode, OpaqueNodePtr, match_concrete_node_ptr},
};

pub(crate) struct StackArena<A: Allocator> {
    data: Vec<MaybeUninit<usize>, A>,
    n: usize,
}

impl<A: Allocator> StackArena<A> {
    pub fn new(n: usize, alloc: A) -> Self {
        Self {
            data: Vec::new_in(alloc),
            n,
        }
    }

    pub fn size(&self) -> usize {
        self.n
    }

    pub fn push(&mut self) -> &mut [MaybeUninit<usize>] {
        let old_len = self.data.len();
        let new_len = old_len + self.n;
        self.data.resize_with(new_len, MaybeUninit::uninit);
        // SAFETY: We just resized the vector, so it's safe
        // to get a slice
        unsafe { self.data.get_unchecked_mut(old_len..new_len) }
    }

    /// Copy the most recently pushed row into `buffer` and pop it, returning the
    /// now-initialized `buffer` (or `None` if the arena is empty).
    ///
    /// # Safety
    ///
    /// - This function must only be called after a matching [`Self::push`], so that the arena's
    ///   length is always an exact multiple of `n`.
    /// - `buffer` must have exactly the same length as the arena's `n`.
    pub unsafe fn pop_copy<'a, 'b>(
        &mut self,
        buffer: &'a mut &'b mut [MaybeUninit<usize>],
    ) -> Option<&'a mut &'b mut [usize]> {
        unsafe {
            // SAFETY: The caller only calls this after a matching `Self::push`, and every
            // `Self::push` extends the vector by `self.n` while every pop removes `self.n`, so
            // the length is always an exact multiple of `self.n`.
            core::hint::assert_unchecked(self.data.len().is_multiple_of(self.n));
        }

        if self.data.is_empty() {
            return None;
        }

        let begin = self.data.len() - self.n;
        let end = self.data.len();
        // SAFETY: We just checked that the vector is not empty
        // so we are sure that we have at least on `entry` (in
        // this case `self.n`) elements in the vector
        let s = unsafe { &self.data.get_unchecked(begin..end) };

        unsafe {
            // SAFETY: By this function's safety contract, `buffer.len() == self.n`, and `s` is a
            // single row of length `self.n`.
            core::hint::assert_unchecked(buffer.len() == s.len());
        }

        buffer.copy_from_slice(s);

        // SAFETY: The caller guarantees a matching `Self::push`, so popping the row we just
        // copied removes a row that was actually pushed.
        unsafe { self.pop() };

        // SAFETY: We just copied the data from the vector, and since we
        // expect after the `Self::push` call that the returned buffer is
        // filled with initialized data, them is safe to transmute here
        Some(unsafe {
            core::mem::transmute::<&mut &mut [core::mem::MaybeUninit<usize>], &mut &mut [usize]>(
                buffer,
            )
        })
    }

    /// Remove the most recently pushed row from the arena.
    ///
    /// # Safety
    ///
    /// This function must only be called after a matching [`Self::push`], so that there are at
    /// least `self.n` elements to remove.
    pub unsafe fn pop(&mut self) {
        // SAFETY: The inner type (`MaybeUninit<usize>`) is trivial, so no drop glue is skipped,
        // and the caller guarantees a matching `push`, so `self.data.len() >= self.n`.
        unsafe { self.data.set_len(self.data.len() - self.n) }
    }
}

/// Compute one row of the Levenshtein edit-distance table.
///
/// # Safety
///
/// - `old` and `new` must have the same length, which must be >= 1.
/// - `key.len() + 1` must equal the length of `old` (and therefore `new`).
#[inline]
pub(crate) unsafe fn edit_dist(
    key: &[u8],
    c: u8,
    old: &[usize],
    new: &mut [MaybeUninit<usize>],
    max_edit_dist: usize,
) -> bool {
    unsafe {
        // SAFETY: Guaranteed by this function's safety contract.
        core::hint::assert_unchecked(old.len() == new.len());
        core::hint::assert_unchecked(!old.is_empty());
        core::hint::assert_unchecked(key.len() + 1 == old.len());
    }

    let first = *new[0].write(old[0] + 1);
    let mut keep = first <= max_edit_dist;
    for i in 1..new.len() {
        // SAFETY: Given all of the safety requirements of the
        // function this `unchecked` operations are safe
        unsafe {
            let b = *key.get_unchecked(i - 1) == c;

            let k1: usize = b.into();
            let k2: usize = (!b).into();

            let substitution = *old.get_unchecked(i - 1);
            let insertion = *old.get_unchecked(i);
            let deletion = new.get_unchecked(i - 1).assume_init();

            let v1 = k1 * substitution;
            // For some reason doing the operation in this exact order
            // generates better asm
            let v2 = k2 * (substitution.min(insertion).min(deletion) + 1);
            let v = *new.get_unchecked_mut(i).write(v1 + v2);

            // This generates worse asm than doing two multiplications
            // let substitution = *old.get_unchecked(i - 1) + !b as usize;
            // let insertion = *old.get_unchecked(i) + 1;
            // let deletion = new.get_unchecked(i - 1).assume_init() + 1;
            // let edit_dist = insertion.min(substitution).min(deletion);
            // let v = *new.get_unchecked_mut(i).write(edit_dist);

            keep |= v <= max_edit_dist;
        }
    }
    keep
}

/// SAFETY: `old_row` length == `new_row` length
#[inline]
unsafe fn swap(old_row: &mut &mut [usize], new_row: &mut &mut [MaybeUninit<usize>]) {
    // SAFETY: It's safe to transmute initialized data to uninitialized
    let temp = unsafe {
        core::mem::transmute::<&mut &mut [usize], &mut &mut [core::mem::MaybeUninit<usize>]>(
            old_row,
        )
    };
    core::mem::swap(temp, new_row);
}

trait FuzzySearch<K: AsBytes, V, const PREFIX_LEN: usize> {
    fn fuzzy_search<A: Allocator>(
        &self,
        arena: &mut StackArena<&A>,
        key: &[u8],
        old_row: &mut &mut [usize],
        new_row: &mut &mut [MaybeUninit<usize>],
        nodes_to_search: &mut Vec<OpaqueNodePtr<K, V, PREFIX_LEN>, &A>,
        max_edit_dist: usize,
    ) -> bool;

    #[inline]
    fn fuzzy_search_prefix(
        &self,
        key: &[u8],
        old_row: &mut &mut [usize],
        new_row: &mut &mut [MaybeUninit<usize>],
        max_edit_dist: usize,
    ) -> bool
    where
        Self: InnerNode<PREFIX_LEN>,
        Self::Key: AsBytes,
    {
        // We can use the fact that the first entry in the old_row holds,
        // the length of how many bytes we used so far, so this becomes de depth

        // SAFETY: `old_row` length >= 1, since it's length is defined as
        // key len + 1
        let (prefix, _) = unsafe { self.read_full_prefix(*old_row.first().unwrap_unchecked()) };
        let mut keep = true;
        for k in prefix {
            // SAFETY: `old_row` and `new_row` are the search's two arena rows; both have length
            // `key.len() + 1` (>= 1), satisfying `edit_dist`'s contract.
            keep &= unsafe { edit_dist(key, *k, old_row, new_row, max_edit_dist) };
            // SAFETY: We know that `old_row` length == `new_row` length
            unsafe { swap(old_row, new_row) };
        }
        keep
    }
}

impl<K: AsBytes, V, const PREFIX_LEN: usize, N: InnerNode<PREFIX_LEN>> FuzzySearch<K, V, PREFIX_LEN>
    for N
where
    Self: InnerNode<PREFIX_LEN, Key = K, Value = V>,
{
    fn fuzzy_search<A: Allocator>(
        &self,
        arena: &mut StackArena<&A>,
        key: &[u8],
        old_row: &mut &mut [usize],
        new_row: &mut &mut [MaybeUninit<usize>],
        nodes_to_search: &mut Vec<OpaqueNodePtr<K, V, PREFIX_LEN>, &A>,
        max_edit_dist: usize,
    ) -> bool {
        if !self.fuzzy_search_prefix(key, old_row, new_row, max_edit_dist) {
            return false;
        }

        for (k, node) in self.iter() {
            let new_row = arena.push();
            // SAFETY: The arena's `n` is `key.len() + 1`, so the freshly pushed `new_row` and
            // `old_row` both have length `key.len() + 1` (>= 1), satisfying `edit_dist`.
            if unsafe { edit_dist(key, k, old_row, new_row, max_edit_dist) } {
                nodes_to_search.push(node);
            } else {
                // SAFETY: We called `arena.push()` immediately above, so this is a matching pop.
                unsafe { arena.pop() };
            }
        }
        false
    }
}

impl<K: AsBytes, V, const PREFIX_LEN: usize> FuzzySearch<K, V, PREFIX_LEN>
    for LeafNode<K, V, PREFIX_LEN>
{
    fn fuzzy_search<A: Allocator>(
        &self,
        _arena: &mut StackArena<&A>,
        key: &[u8],
        old_row: &mut &mut [usize],
        new_row: &mut &mut [MaybeUninit<usize>],
        _nodes_to_search: &mut Vec<OpaqueNodePtr<K, V, PREFIX_LEN>, &A>,
        max_edit_dist: usize,
    ) -> bool {
        // The first value of `old_row` is the number of key bytes examined on the path to this leaf
        let current_len = old_row[0];
        // Previously we had a `get_unchecked` here that could be exploited to do an out of bounds
        // access. Thats because the `AsBytes::as_bytes` could be adversarial and return a different
        // set of bytes than originally, at a different length than `current_len. Using `get`
        // downgrades the issue to just be the same as a not matching key.
        let Some(remaining_key) = self.key_ref().as_bytes().get(current_len..) else {
            return false;
        };
        for k in remaining_key {
            // SAFETY: `old_row` and `new_row` are the search's two arena rows; both have length
            // `key.len() + 1` (>= 1), satisfying `edit_dist`'s contract.
            unsafe { edit_dist(key, *k, old_row, new_row, max_edit_dist) };
            // SAFETY: We know that `old_row` length == `new_row` length
            unsafe { swap(old_row, new_row) };
        }
        // SAFETY: By the construction `old_row` always has at least one
        // element
        let edit_dist = unsafe { *old_row.last().unwrap_unchecked() };

        edit_dist <= max_edit_dist
    }
}

macro_rules! gen_iter {
    ($name:ident, $tree:ty, $ret:ty, $op:ident) => {
        /// An iterator over all the `LeafNode`s within a specific edit distance
        pub struct $name<
            'a,
            'b,
            K,
            V,
            const PREFIX_LEN: usize = DEFAULT_PREFIX_LEN,
            A: Allocator = Global,
        > {
            nodes_to_search: Vec<LinkedOpaqueNodePtr<K, V, PREFIX_LEN>, &'a A>,
            old_row: Box<[MaybeUninit<usize>], &'a A>,
            new_row: Box<[MaybeUninit<usize>], &'a A>,
            arena: StackArena<&'a A>,
            max_edit_dist: usize,
            key: &'b [u8],

            size: usize,
            _tree: PhantomData<$tree>,
        }

        impl<'a, 'b, K: AsBytes, V, const PREFIX_LEN: usize, A: Allocator>
            $name<'a, 'b, K, V, PREFIX_LEN, A>
        {
            pub(crate) fn new(tree: $tree, key: &'b [u8], max_edit_dist: usize) -> Self {
                let mut arena = StackArena::new(key.len() + 1, tree.allocator());
                let n = arena.size();
                let s = arena.push();

                for i in 0..n {
                    s[i].write(i);
                }

                let nodes_to_search = {
                    let mut v = Vec::with_capacity_in(1, tree.allocator());
                    if let Some(root) = tree.state.as_ref().map(|state| state.root) {
                        v.push(root)
                    }
                    v
                };

                let create_row = || {
                    let mut v = Vec::with_capacity_in(arena.size(), tree.allocator());
                    // SAFETY: I've set the vector length equal to the capacity, which I'm able to
                    // safely do because the element type (`MaybeUninit<usize>`) can be
                    // uninitialized.
                    unsafe { v.set_len(v.capacity()) }
                    v.into_boxed_slice()
                };

                Self {
                    nodes_to_search,
                    old_row: create_row(),
                    new_row: create_row(),
                    arena,
                    max_edit_dist,
                    key,

                    size: tree.num_entries,
                    _tree: PhantomData,
                }
            }
        }

        impl<'a, 'b, K: AsBytes, V, A: Allocator, const PREFIX_LEN: usize> Iterator
            for $name<'a, 'b, K, V, PREFIX_LEN, A>
        {
            type Item = $ret;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                let mut old_row = self.old_row.as_mut();
                let mut new_row = self.new_row.as_mut();

                // SAFETY: The arena and `nodes_to_search` are pushed in tandem (each searched
                // node has a matching pushed row, starting with the initial row pushed in
                // `new`), so `pop_copy` is only ever reached after a matching `push`. `old_row`
                // is `self.old_row`, whose length equals the arena's `n`.
                while let (Some(node), Some(old_row)) = (self.nodes_to_search.pop(), unsafe {
                    self.arena.pop_copy(&mut old_row)
                }) {
                    match_concrete_node_ptr!(match (node.to_node_ptr()) {
                        InnerNode(inner_ptr) => {
                            // SAFETY: Since `Self` holds a mutable/shared reference
                            // is safe to create a shared reference from it
                            let inner_node = unsafe { inner_ptr.as_ref() };
                            inner_node.fuzzy_search(
                                &mut self.arena,
                                self.key,
                                old_row,
                                &mut new_row,
                                &mut self.nodes_to_search,
                                self.max_edit_dist,
                            );
                        },
                        LeafNode(inner_ptr) => {
                            self.size -= 1;

                            // SAFETY: Since `Self` holds a mutable/shared reference
                            // is safe to create a shared reference from it
                            let inner_node = unsafe { inner_ptr.as_ref() };
                            if inner_node.fuzzy_search(
                                &mut self.arena,
                                self.key,
                                old_row,
                                &mut new_row,
                                &mut self.nodes_to_search,
                                self.max_edit_dist,
                            ) {
                                return unsafe { Some(inner_ptr.$op()) };
                            }
                        },
                    });
                }

                None
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, Some(self.size))
            }
        }

        impl<'a, 'b, K: AsBytes, V, A: Allocator, const PREFIX_LEN: usize> FusedIterator
            for $name<'a, 'b, K, V, PREFIX_LEN, A>
        {
        }
    };
}

// SAFETY: Since we hold a shared reference is safe to
// create a shared reference to the leaf
gen_iter!(
    Fuzzy,
    &'a TreeMap<K, V, PREFIX_LEN, A>,
    (&'a K, &'a V),
    as_linked_key_value_ref
);

// SAFETY: This iterator is safe to `Send` across threads when the `K` and `V`
// are `Sync` because it holds a `&TreeMap<K, V>`. `&TreeMap<K, V>` is `Send`
// when `TreeMap<K, V>` is `Sync`.
//
// The other parts of this iterator are safe to send cross thread.
unsafe impl<K, V, A, const PREFIX_LEN: usize> Send for Fuzzy<'_, '_, K, V, PREFIX_LEN, A>
where
    K: Sync,
    V: Sync,
    A: Sync + Allocator,
{
}

// SAFETY: This iterator is safe to share immutable across threads because there
// is no interior mutability and the underlying tree reference is `Send`.
unsafe impl<K, V, A, const PREFIX_LEN: usize> Sync for Fuzzy<'_, '_, K, V, PREFIX_LEN, A>
where
    K: Sync,
    V: Sync,
    A: Sync + Allocator,
{
}

// SAFETY: Since we hold a mutable reference is safe to
// create a mutable reference to the leaf
gen_iter!(
    FuzzyMut,
    &'a mut TreeMap<K, V, PREFIX_LEN, A>,
    (&'a K, &'a mut V),
    as_linked_key_ref_value_mut
);

// SAFETY:
//  1. `FuzzyMut` holds a mutable reference to the original tree
//  2. `&mut T` is `Send` when `T` is `Send`
//  3. `TreeMap<K, V, PREFIX_LEN, A>` is `Send` if `K`, `V`, and `A` are all `Send`
unsafe impl<K, V, A, const PREFIX_LEN: usize> Send for FuzzyMut<'_, '_, K, V, PREFIX_LEN, A>
where
    K: Send,
    V: Send,
    A: Send + Allocator,
{
}

// SAFETY:
//  1. `FuzzyMut` holds a mutable reference to the original tree
//  2. `&mut T` is `Sync` if and only if `T` is `Sync`
//  3. `TreeMap<K, V, PREFIX_LEN, A>` is `Sync` if `K`, `V`, and `A` are all `Sync`
unsafe impl<K, V, A, const PREFIX_LEN: usize> Sync for FuzzyMut<'_, '_, K, V, PREFIX_LEN, A>
where
    K: Sync,
    V: Sync,
    A: Sync + Allocator,
{
}

#[cfg(test)]
mod tests;
