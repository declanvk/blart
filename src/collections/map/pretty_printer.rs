//! Print a [`TreeMap`] in "dot" notation.

use core::{alloc::Allocator, marker::PhantomData};
use std::{
    fmt,
    io::{self, Write},
};

use crate::{
    TreeMap,
    collections::map::linked_leaf::LinkedLeafValue,
    raw::visitor::{DotPrinterSettings, print_tree},
};

/// Prints a [`TreeMap`] in "dot" notation.
///
/// See ['DOT Language | Graphviz'](https://graphviz.org/doc/info/lang.html) for
/// information about syntax and example of the language.
#[derive(Debug)]
pub struct DotPrinter<K, V> {
    _marker: PhantomData<fn(K, V)>,
}

impl<K, V> DotPrinter<K, V> {
    /// Write the dot-format of the given tree to the given output.
    pub fn print<O: Write, const PREFIX_LEN: usize, A: Allocator>(
        output: O,
        tree: &TreeMap<K, V, PREFIX_LEN, A>,
        settings: DotPrinterSettings,
    ) -> Option<io::Result<()>>
    where
        K: fmt::Display,
        V: fmt::Display,
    {
        Self::print_with_fmt(
            output,
            tree,
            settings,
            <K as fmt::Display>::fmt,
            <V as fmt::Display>::fmt,
        )
    }

    /// Write the dot-format of the given tree to the given output.
    pub fn print_with_fmt<O: Write, const PREFIX_LEN: usize, A: Allocator>(
        output: O,
        tree: &TreeMap<K, V, PREFIX_LEN, A>,
        settings: DotPrinterSettings,
        key_fmt: fn(&K, &mut fmt::Formatter<'_>) -> fmt::Result,
        value_fmt: fn(&V, &mut fmt::Formatter<'_>) -> fmt::Result,
    ) -> Option<io::Result<()>> {
        let linked_value_fmt = |value: &LinkedLeafValue<K, V, PREFIX_LEN>,
                                f: &mut fmt::Formatter<'_>| {
            value_fmt(value.value_ref(), f)
        };

        tree.state.as_ref().map(|state| {
            // SAFETY: Since we get a reference to the `TreeMap`, we know the
            // node and all descendants will not be mutated
            unsafe { print_tree(output, state.root, settings, key_fmt, &linked_value_fmt) }
        })
    }
}

#[cfg(test)]
mod tests {
    use alloc::{string::String, vec::Vec};

    #[cfg(not(miri))]
    use expect_test::expect_file;

    use super::*;
    use crate::{testing::swap, visitor::debug_as_display_fmt};

    #[test]
    #[cfg(not(miri))]
    fn simple_tree_output_to_dot() {
        let tree: TreeMap<_, _> = crate::testing::generate_key_fixed_length([3, 3])
            .enumerate()
            .map(swap)
            .collect();

        let mut buffer = Vec::new();

        DotPrinter::print_with_fmt(
            &mut buffer,
            &tree,
            DotPrinterSettings {
                display_node_address: false,
            },
            debug_as_display_fmt,
            <usize as fmt::Display>::fmt,
        )
        .unwrap()
        .unwrap();

        let output = String::from_utf8(buffer).unwrap();
        expect_file!["./pretty_printer/simple_tree_output_to_dot.expect"].assert_eq(&output);
    }

    #[test]
    fn print_empty_tree_returns_none() {
        let tree: TreeMap<u8, u8> = TreeMap::new();
        let mut buffer = Vec::new();

        let result = DotPrinter::print_with_fmt(
            &mut buffer,
            &tree,
            DotPrinterSettings::default(),
            debug_as_display_fmt,
            debug_as_display_fmt,
        );

        assert!(result.is_none());
        assert!(buffer.is_empty());
    }
}
