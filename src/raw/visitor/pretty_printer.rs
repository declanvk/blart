use std::{
    fmt,
    io::{self, Write},
    ptr,
};

use crate::{
    AsBytes,
    raw::{
        InnerNode, LeafNode, NodeType, OpaqueNodePtr,
        visitor::{Visitable, Visitor},
    },
};

/// Settings which customize the output of the [`DotPrinter`][crate::visitor::DotPrinter] visitor.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct DotPrinterSettings {
    /// Add node address to output in graphs
    pub display_node_address: bool,
}

/// The type of function used to format the value stored in each leaf, see
/// [`print_tree`].
pub(crate) type ValueFmt<'a, T> = &'a dyn Fn(&T, &mut fmt::Formatter<'_>) -> fmt::Result;

/// A visitor of the radix trie that will print the tree in "dot" notation.
///
/// See ['DOT Language | Graphviz'](https://graphviz.org/doc/info/lang.html) for
/// information about syntax and example of the language.
struct DotVisitor<'a, O, K, T> {
    output: O,
    next_id: usize,
    settings: DotPrinterSettings,
    key_fmt: fn(&K, &mut fmt::Formatter<'_>) -> fmt::Result,
    value_fmt: ValueFmt<'a, T>,
}

/// Write the dot-format of the given tree to the given output.
///
/// `value_fmt` formats the value stored in each leaf.
///
/// # Safety
///  - For the duration of this function, the given node and all its children nodes must not get
///    mutated.
// TODO: Add a public entry point once there is a public type that owns a tree
// without linked leaves.
pub(crate) unsafe fn print_tree<O: Write, K, T, const PREFIX_LEN: usize>(
    output: O,
    tree: OpaqueNodePtr<K, T, PREFIX_LEN>,
    settings: DotPrinterSettings,
    key_fmt: fn(&K, &mut fmt::Formatter<'_>) -> fmt::Result,
    value_fmt: ValueFmt<'_, T>,
) -> io::Result<()> {
    let mut visitor = DotVisitor {
        output,
        next_id: 0,
        settings,
        key_fmt,
        value_fmt,
    };

    visitor.output_prelude()?;
    let _ = tree.visit_with(&mut visitor)?;
    visitor.output_epilogue()
}

impl<O: Write, K, T> DotVisitor<'_, O, K, T> {
    fn output_prelude(&mut self) -> io::Result<()> {
        writeln!(self.output, "strict digraph G {{")?;
        writeln!(self.output, "node [shape=record]")
    }

    fn output_epilogue(&mut self) -> io::Result<()> {
        writeln!(self.output, "}}")
    }

    fn get_id(&mut self) -> usize {
        let new_id = self.next_id;
        self.next_id += 1;
        new_id
    }

    fn write_inner_node<N, const PREFIX_LEN: usize>(&mut self, inner_node: &N) -> io::Result<usize>
    where
        N: InnerNode<PREFIX_LEN, Key = K, Value = T>,
    {
        let header = inner_node.header();
        let node_id = self.get_id();
        write!(self.output, "n{node_id} ")?;
        write!(self.output, "[label=\"{{")?;
        // write header line
        if self.settings.display_node_address {
            write!(
                self.output,
                "{{<h0> {:p}}}  | {{{:?} | {:?} | {:?}}} | {{",
                ptr::from_ref(inner_node),
                N::TYPE,
                header.prefix_len(),
                header.read_prefix()
            )?;
        } else {
            write!(
                self.output,
                "{{<h0> {:?} | {:?} | {:?}}} | {{",
                N::TYPE,
                header.prefix_len(),
                header.read_prefix()
            )?;
        }

        // SAFETY: The `child_it` does not live beyond the following loop and will not
        // overlap with any mutating access or operation, which is guaranteed by the
        // `print_tree` caller requirements.
        let child_it = inner_node.iter();
        for (idx, (key_fragment, _)) in child_it.enumerate() {
            if idx == 0 {
                write!(self.output, "<c{idx}> {key_fragment}")?;
            } else {
                write!(self.output, "| <c{idx}> {key_fragment}")?;
            }
        }
        writeln!(self.output, "}}}}\"]")?;

        // SAFETY: The `child_it` does not live beyond the following loop and will not
        // overlap with any mutating access or operation, which is guaranteed by the
        // `print_tree` caller requirements.
        let child_it = inner_node.iter();
        for (key_frag_id, (_, child)) in child_it.enumerate() {
            let child_id = child.visit_with(self)?;

            writeln!(self.output, "n{node_id}:c{key_frag_id} -> n{child_id}:h0")?;
        }

        Ok(node_id)
    }
}

impl<K, T, O, const PREFIX_LEN: usize> Visitor<K, T, PREFIX_LEN> for DotVisitor<'_, O, K, T>
where
    O: Write,
{
    type Output = io::Result<usize>;

    fn default_output(&self) -> Self::Output {
        unimplemented!("this visitor should never use the default output")
    }

    fn combine_output(&self, _: Self::Output, _: Self::Output) -> Self::Output {
        unimplemented!("this visitor should never combine outputs")
    }

    fn visit_inner_node<N>(&mut self, t: &N) -> Self::Output
    where
        N: InnerNode<PREFIX_LEN, Key = K, Value = T> + Visitable<K, T, PREFIX_LEN>,
    {
        self.write_inner_node(t)
    }

    fn visit_leaf(&mut self, t: &LeafNode<K, T, PREFIX_LEN>) -> Self::Output {
        let key = OverrideDisplay {
            value: t.key_ref(),
            fmt_fn: self.key_fmt,
        };
        let value = OverrideDisplay {
            value: t.value_ref(),
            fmt_fn: self.value_fmt,
        };

        let node_id = self.get_id();
        write!(self.output, "n{node_id} ")?;
        write!(self.output, "[label=\"{{")?;
        // write header line
        if self.settings.display_node_address {
            writeln!(
                self.output,
                "{{<h0> {:p}}} | {{{:?}}} | {{{}}} | {{{}}} }}\"]",
                ptr::from_ref(t),
                NodeType::Leaf,
                key,
                value,
            )?;
        } else {
            writeln!(
                self.output,
                "{{<h0> {:?}}} | {{{}}} | {{{}}}}}\"]",
                NodeType::Leaf,
                key,
                value
            )?;
        }

        Ok(node_id)
    }
}

struct OverrideDisplay<'a, T, F> {
    value: &'a T,
    fmt_fn: F,
}

impl<T, F> fmt::Display for OverrideDisplay<'_, T, F>
where
    F: Fn(&T, &mut fmt::Formatter<'_>) -> fmt::Result,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (self.fmt_fn)(self.value, f)
    }
}

/// Print a given value using the [`Debug::fmt`] implementation.
///
/// This function can be used to override the formatting of key or value types
/// when printing with [`DotPrinter`][crate::visitor::DotPrinter].
///
/// # Errors
///
/// This function returns an error if the provided [`fmt::Formatter`] returns
/// `Err`.
///
/// [`Debug::fmt`]: std::fmt::Debug::fmt
pub fn debug_as_display_fmt(value: &impl fmt::Debug, f: &mut fmt::Formatter) -> fmt::Result {
    value.fmt(f)
}

/// Print the string "\[null\]".
///
/// This function can be used to override the formatting of key or value types
/// when printing with [`DotPrinter`][crate::visitor::DotPrinter].
///
/// # Errors
///
/// This function returns an error if the provided [`fmt::Formatter`] returns
/// `Err`.
pub fn null_display_fmt(_value: &impl fmt::Debug, f: &mut fmt::Formatter) -> fmt::Result {
    write!(f, "[null]")
}

/// Print the byte representation of the given value as returned by [`AsBytes`].
///
/// This function can be used to override the formatting of key or value types
/// when printing with [`DotPrinter`][crate::visitor::DotPrinter].
///
/// # Errors
///
/// This function returns an error if the provided [`fmt::Formatter`] returns
/// `Err`.
pub fn bytes_display_fmt(value: &impl AsBytes, f: &mut fmt::Formatter) -> fmt::Result {
    write!(f, "{:?}", value.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn debug_display_fmt_works() {
        struct TestFmt;

        impl fmt::Debug for TestFmt {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "This is the Debug impl!")
            }
        }

        let output = format!(
            "{}",
            OverrideDisplay {
                value: &TestFmt,
                fmt_fn: debug_as_display_fmt,
            }
        );
        assert_eq!(output, "This is the Debug impl!");
    }

    #[test]
    fn null_display_fmt_works() {
        let output = format!(
            "{}",
            OverrideDisplay {
                value: &(),
                fmt_fn: null_display_fmt,
            }
        );
        assert_eq!(output, "[null]");
    }

    #[test]
    fn bytes_display_fmt_works() {
        #[derive(Copy, Clone)]
        struct MyBytes(&'static [u8]);

        impl AsBytes for MyBytes {
            fn as_bytes(&self) -> &[u8] {
                self.0
            }
        }

        let value = MyBytes(&[0x01, 0x02, 0x03, 0x04]);
        let output = format!(
            "{}",
            OverrideDisplay {
                value: &value,
                fmt_fn: bytes_display_fmt
            }
        );
        assert_eq!(output, "[1, 2, 3, 4]");
    }
}
