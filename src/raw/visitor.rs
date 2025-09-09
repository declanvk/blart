//! Utilities for inspecting the trie structure.

#[cfg(feature = "std")]
mod pretty_printer;
mod tree_stats;
#[cfg(feature = "std")]
mod well_formed;

#[cfg(feature = "std")]
pub use pretty_printer::*;
pub use tree_stats::*;
#[cfg(feature = "std")]
pub use well_formed::*;

use super::{
    InnerNode, InnerNode16, InnerNode256, InnerNode4, InnerNode48, LeafNode, Node, NodePtr,
    OpaqueNodePtr,
};
use crate::raw::{InnerNodeOp, Shape};

/// The `Visitable` trait allows [`Visitor`]s to traverse the structure of the
/// implementing type and produce some output.
pub trait Visitable<SHAPE: Shape, const PREFIX_LEN: usize> {
    /// This function provides the default traversal behavior for the
    /// implementing type.
    ///
    /// The implementation should call `visit_with(visitor)` for all relevant
    /// sub-fields of the type. If there are no relevant sub-fields, it should
    /// just produce the default output.
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output;

    /// This function will traverse the implementing type and execute any
    /// specific logic from the given [`Visitor`].
    ///
    /// This function should be override for types that have corresponding hooks
    /// in the [`Visitor`] trait. For example the [`Visitable`] implementation
    /// for [`InnerNode4`] looks like:
    ///
    /// ```rust,compile_fail
    /// impl<SHAPE: Shape> Visitable<SHAPE, PREFIX_LEN> for InnerNode4<SHAPE> {
    ///     ...
    ///
    ///     fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
    ///         visitor.visit_node4(self)
    ///     }
    /// }
    /// ```
    ///
    /// The call to `visitor.visit_node4(self)` allows the visitor to execute
    /// specific handling logic.
    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        self.super_visit_with(visitor)
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for OpaqueNodePtr<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        #[derive(Debug)]
        struct Op<'a, V> {
            visitor: &'a mut V,
        }

        impl<'a, V, SHAPE: Shape, const PREFIX_LEN: usize> InnerNodeOp<SHAPE, PREFIX_LEN> for Op<'a, V>
        where
            V: Visitor<SHAPE, PREFIX_LEN>,
        {
            type Output = V::Output;

            /// This function will visit the concrete inner node type with the
            /// given visitor.
            ///
            /// # Safety
            ///
            /// FIXME(https://github.com/declanvk/blart/issues/34): same cause as below
            unsafe fn call<N: InnerNode<SHAPE, PREFIX_LEN>>(
                self,
                inner_node_ptr: NodePtr<SHAPE, PREFIX_LEN, N>,
            ) -> Self::Output {
                inner_node_ptr.visit_with(self.visitor)
            }
        }

        // FIXME(https://github.com/declanvk/blart/issues/34): same cause as below
        match unsafe { self.map_inner_node(Op { visitor }) } {
            Ok(output) => output,
            Err((leaf_node_ptr, op)) => leaf_node_ptr.visit_with(op.visitor),
        }
    }
}

impl<
        SHAPE: Shape,
        const PREFIX_LEN: usize,
        N: Node<SHAPE, PREFIX_LEN> + Visitable<SHAPE, PREFIX_LEN>,
    > Visitable<SHAPE, PREFIX_LEN> for NodePtr<SHAPE, PREFIX_LEN, N>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        // FIXME(https://github.com/declanvk/blart/issues/34): This is broken in a couple ways:
        //  1. The `Visitor`/`Visitable` trait methods likely all need to be marked
        //     unsafe, since they are operating on the raw nodes of the tree. The
        //     visitor implementations so far include "Safety" doc-comments requiring
        //     read-only access, but it probably should be recorded in the function
        //     signature
        //  2. The `visit_with` functions work better when they're using a reference
        //     pointing to the actual location of `N`, not a local copy on the stack.
        //     For example, the DotPrinter will attempt to print node addresses by
        //     converting the given reference into a pointer, but this only really works
        //     if the reference points to the actual node location.
        // let inner = self.read();
        // inner.visit_with(visitor)
        unsafe { self.as_ref().visit_with(visitor) }
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for InnerNode4<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        combine_inner_node_child_output(self.iter(), visitor)
    }

    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.visit_node4(self)
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for InnerNode16<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        combine_inner_node_child_output(self.iter(), visitor)
    }

    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.visit_node16(self)
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for InnerNode48<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        combine_inner_node_child_output(self.iter(), visitor)
    }

    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.visit_node48(self)
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for InnerNode256<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        combine_inner_node_child_output(self.iter(), visitor)
    }

    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.visit_node256(self)
    }
}

impl<SHAPE: Shape, const PREFIX_LEN: usize> Visitable<SHAPE, PREFIX_LEN>
    for LeafNode<SHAPE, PREFIX_LEN>
{
    fn super_visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.default_output()
    }

    fn visit_with<V: Visitor<SHAPE, PREFIX_LEN>>(&self, visitor: &mut V) -> V::Output {
        visitor.visit_leaf(self)
    }
}

/// The `Visitor` trait allows creating new operations on the radix tree by
/// overriding specific handling methods for each of the node types.
pub trait Visitor<SHAPE: Shape, const PREFIX_LEN: usize>: Sized {
    /// The type of value that the visitor produces.
    type Output;

    /// Produce the default value of the [`Self::Output`] type.
    fn default_output(&self) -> Self::Output;

    /// Combine two instances of the [`Self::Output`] type for this [`Visitor`].
    fn combine_output(&self, o1: Self::Output, o2: Self::Output) -> Self::Output;

    /// Visit a [`InnerNode4`].
    fn visit_node4(&mut self, t: &InnerNode4<SHAPE, PREFIX_LEN>) -> Self::Output {
        t.super_visit_with(self)
    }

    /// Visit a [`InnerNode16`].
    fn visit_node16(&mut self, t: &InnerNode16<SHAPE, PREFIX_LEN>) -> Self::Output {
        t.super_visit_with(self)
    }

    /// Visit a [`InnerNode48`].
    fn visit_node48(&mut self, t: &InnerNode48<SHAPE, PREFIX_LEN>) -> Self::Output {
        t.super_visit_with(self)
    }

    /// Visit a [`InnerNode256`].
    fn visit_node256(&mut self, t: &InnerNode256<SHAPE, PREFIX_LEN>) -> Self::Output {
        t.super_visit_with(self)
    }

    /// Visit a [`LeafNode`].
    fn visit_leaf(&mut self, t: &LeafNode<SHAPE, PREFIX_LEN>) -> Self::Output {
        t.super_visit_with(self)
    }
}

fn combine_inner_node_child_output<
    SHAPE: Shape,
    const PREFIX_LEN: usize,
    V: Visitor<SHAPE, PREFIX_LEN>,
>(
    mut iter: impl Iterator<Item = (u8, OpaqueNodePtr<SHAPE, PREFIX_LEN>)>,
    visitor: &mut V,
) -> V::Output {
    if let Some((_, first)) = iter.next() {
        let mut accum = first.visit_with(visitor);
        for (_, child) in iter {
            let output = child.visit_with(visitor);
            accum = visitor.combine_output(accum, output);
        }

        accum
    } else {
        visitor.default_output()
    }
}
