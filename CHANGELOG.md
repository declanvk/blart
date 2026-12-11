# Change Log

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](http://keepachangelog.com/)
and this project adheres to [Semantic Versioning](http://semver.org/).

<!-- next-header -->

## [Unreleased] - ReleaseDate

### Removed

- Removed `TreeMap::{into_raw, into_raw_with_allocator, from_raw, from_raw_unchecked, from_raw_in, from_raw_in_unchecked}`,
  these had no practical purpose, since they required the user to also unlock
  lots of the internals of the crate.

## [0.7.0] - 2026-12-06

### Added

- `WellFormedChecker::check_without_ordering` checks the tree well-formed-ness,
  but doesn't check the `K::as_bytes` ordering at all.
- Implement `Clone` for `TreeMap` iterators `Iter`, `Keys`, `Values`,
  `IntoIter`, `IntoKeys`, and `IntoValues`.
- Added the `_internal` feature, which makes the `raw` module public. The `raw`
  module is intended for mucking about with the crate internals, so it doesn't
  have the same SemVer guarantees as the rest of the crate.

### Changed

- Update MSRV to `1.90`, then bumped to `1.100`.
- Update crate edition to 2024.
- Within the visitor module, replaced some uses of `NodeType` (which is now
  private) with a new enum that only contains variants for inner node kinds
  called `InnerNodeType`.
- Optimized the `TreeMap::split_off` function so that now it splits "in place",
  instead of creating a whole new tree and removing the necessary entries from
  the old tree. This is much faster, using about 96-98% fewer instructions in
  the project's benchmarks.
- `TreeMap::{insert, entry}` may now panic if the key type's `AsBytes`
  implementation is not deterministic.
- If node allocation fails, the library calls `alloc::alloc::handle_alloc_error`
  which may abort or panic, depending on whether the library is linked against
  `std` or not. Previously it always panicked.
- Custom allocators now work on stable Rust (MSRV greater than `1.100`) without
  any feature flag and the `nightly` feature flag is no longer required for this
  purpose.
- `NoPrefixesBytes` and `OrderedBytes` are now safe traits, since no unsafe code
  relies on their correct implementation. However, an incorrect implementation
  is still a logic error and may return incorrect results.

### Removed

- Removed the unsound `OrderedBytes` implementations for `Path` and `PathBuf`.
- Made the `Visitor`, `Visitable`, and `TreeStatsCollector::collect_ptr` items
  all private.
- The `raw` module is now private by default, but `OpaqueNodePtr` is publicly
  exported. You can enable the `_internal` crate feature to re-pub `raw`.
- Removed `allocator-api2` feature and switched to using the (now stable!!!)
  `core::alloc::Allocator`.

### Fixed

- Fixed undefined behavior that a non-deterministic `AsBytes` implementation
  could trigger from safe code in `TreeMap::{insert, entry, fuzzy, extract_if}`.
- Cloning a `TreeMap` or `TreeSet` no longer leaks memory if a key or value's
  `Clone` implementation panics partway through.
- Panicking `AsBytes` implementations no longer corrupt the tree or leak memory
  on the insert path.

## [0.6.0] - 2026-09-21

### Added

- `TreeSet` added, a set data structure that uses `TreeMap` under the hoods and
  has an interface which mirrors that of `std::collections::BTreeSet`. This
  include set operation iterators like `union`, `intersection`, `difference`,
  and `symmetric_difference`.

### Changed

- Implement `FusedIterator` for `TreeMap` iterators `IntoKeys` and `IntoValues`.

### Fixed

- `TreeMap::range` iterator had bugs in a couple of places, specifically around
  determining bounds when the initial lookup terminated in an inner node. I
  added some better fuzz coverage for this iterator that helped with finding
  these issues.
- `#![no_std]` builds were broken (reported in [issue 75]) because the
  `raw::visitor::tree_stats` module had references to `std::vec::Vec` and
  `std::collections::HashMap`. I fixed it by swapping to a different data
  structure and updated CI to actually test `no_std` case.

[issue 75]: https://github.com/declanvk/blart/issues/75

## [0.5.0] - 2026-04-16

### Added

- `#![no_std]` support with `std` feature flag that is enabled by default.
- `impl From<Vec<(K, V)>> for TreeMap<K, V>`
- `TreeMap::{prefix_get_key_value_mut, prefix_entry}` APIs were added, adding
  new methods for querying and manipulating trees with keys that prefix or are
  prefixes of keys in a tree.

### Changed

- `TreeMap::{get_prefix, get_prefix_key_value, get_prefix_mut, force_insert}`
  were renamed to
  `TreeMap::{prefix_get, prefix_get_key_value, prefix_get_mut, prefix_insert}`.
  This makes it clear that they're all centered around the theme of manipulating
  or querying key prefixes.
- Update MSRV to 1.85

### Fixed

- `TreeMap::prefix` iterator was broken (see the [issue 66]) because a refactor
  stopped distinguishing between different cases of inner nodes matching or not
  matching the prefix.

[issue 66]: https://github.com/declanvk/blart/issues/66

## [0.4.0] - 2025-07-10

### Added

- Added `TreeMap::{extract_if, retain, split_off}` methods.
- Add an optional feature to allow custom allocator support for use with
  collections. If the `nightly` feature flag is enabled and the `nightly`
  toolchain is used, then any type which implements `std::alloc::Allocator` can
  be used as the custom allocator. If the `allocator-api2` feature flag is
  enabled, then any type which implements `allocator_api2::alloc::Allocator` can
  be used as the custom allocator.
  - The `nightly` feature flag takes precedence over the `allocator-api2`
    feature flag.
  - The `allocator-api2` feature flag works on stable, while the `nightly`
    feature flag does not.

### Changed

- `DotPrinter` now allows directly providing the `fmt` function for key/value
  display, instead of wrapping existing types.
- Update MSRV to 1.82.

### Removed

- Removed the `TreeMap::{try_entry_ref, entry_ref}` functions. The value of
  `*entry_ref` was that you could pass a `&Q` to do the lookup, just like the
  `get` method. Then on insert, the `&Q` would be converted to a `K`. I didn't
  think the value of that delayed conversion was worth keeping the whole module
  around, since you can emulate the `entry*` interface using `get`/`insert`
  calls directly.
- Removed the glob import of the `nodes` module from the top-level of the crate.
  Most of the types that were there previously can now be found under the `raw`
  module (which was renamed from `nodes` internally).

## [0.3.0] - 2024-09-21

### Added

- Added `TreeMap::{range, range_mut}` iterators. These iterators allow for
  querying subsections of the trie, using the natural keys as bounds and even
  the Rust range syntax.

### Changed

- Marked `MalformedTreeError` as `#[non_exhaustive]` and added some new variants
  relating to a linked list of leaf nodes.
- Modified the leaf nodes to have a doubly-linked list for fast iteration. This
  added some extra work in the insert and delete operations, but made it a lot
  cheaper to iterate. See [#33](https://github.com/declanvk/blart/pull/33) for
  more details and benchmarks
  - Modified the existing
    `TreeMap::{iter, iter_mut, prefix, prefix_mut, into_iter, into_keys, into_values, iter, iter_mut, key, values, values_mut}`
    to use this new linked list to speed up iteration
- Optimize lookup (and "find delete point" and range iteration) by only reading
  prefix bytes from the inner node header. Previously, when a lookup encountered
  a prefix that was longer than the fixed number of bytes in the header, the
  procedure would go look up those missing bytes from a descendant leaf node.
  - Now these functions will track whether or not these implicit bytes are used
    and just perform a final comparison with the leaf node key to make sure
    there were no mismatches. This "optimistic" behavior gets the lookup to the
    leaf node quicker, but could hit false positives in some cases.

### Removed

- Removed the
  `TreeMap::{fuzzy_keys, fuzzy_values, fuzzy_values_mut, prefix_keys, prefix_values, prefix_values_mut}`
  and the associated iterator types. These functions didn't provide a lot of added value versus just
  appending a `.map(...)` combinator on one of the iterators that return the key-value tuples.

## [0.2.0] - 2024-08-18

The 0.2.0 has been entirely (99%) contributed by @Gab-Menezes, thank you for all
the new features!

Some of the most exciting work they did was to reimplement much of the inner
node lookups using SIMD-accelerated searches! The `nightly` feature turns on
these optimizations using the new `std::simd` modules. The optimization here
also include tactical use of the `likely`, `unlikely`, and `assume` hints to
provide the compiler with better optimization material.

They also implemented the "implicit" prefix optimization from the original ART
paper, where inner node prefixes longer than X bytes are only stored to X bytes.
This means removing the `SmallVec<[u8; X]>` that was previously used to store
bytes, which removes the allocation, and overall reduces the memory used.

### Added

- `TreeMap::entry*` API was added with `try_entry` and `entry_ref` variants.
  This allows for query and mutating with a single `TreeMap` API call, and can
  reduce the overhead of a read + mutation.
- Added `TreeMap::fuzzy*` iterator APIs which iterate over keys based on an
  initial key and a bound on the Levenshtein distance from the original key.
- Added `TreeMap::prefix*` iterator APIs which iterate over keys whose prefix is
  equal to a given argument
- The `ConcatTuple` type been added so that users can quickly construct a
  `BytesMapping` for a collection of heterogeneous types that individually
  implement `BytesMapping`. The `ConcatTuple` uses a little bit of type-level
  mapping, so the generated docs are not the cleanest.
- Implement `BytesMapping` for a restricted set of integer arrays and integer
  types, which need to be transformed in order for their byte representation to
  satisfy the `OrderedBytes` trait.

### Changed

- Increase MSRV to 1.78
- Added new `const PREFIX_LEN: usize` const generic to the `TreeMap` type, with
  a default value of `16`. This type controls the number of bytes used in each
  inner node header for storing compressed prefixes. More bytes means storing
  longer prefixes without falling back to the implicit prefix, which
  makes some insertion cases slower. Less bytes means less overall memory usage,
  and could possibly speed-up lookups.
  - This type parameter was added to a lot of other places as well, other
    functions and traits.
- For the visitor types (`DotPrinter`, `WellFormedChecker`,
  `TreeStatsCollector`) the functions used to run the visitor on the `TreeMap`
  are now safe.
- The `TreeStatsCollector` now returns additional stats, grouped by node type.
- Reworked the `BytesMapping` trait so that it is generic over the input type as
  well, allowing for transformations which can convert multiple different types
  into bytes.

### Removed

- Removed implementation of `OrderedBytes` on
  `[{bool,char,NonZero<*>,i/u-integers}]`. This was replaced in favor of
  restricted implementations on `Vec<T>` or `Box<[T]>` instead.
- Removed the unimplemented `DrainFilter` and some other iterator types that
  were just stub implementations.

## [0.1.2] - 2023-02-13

### Changed

- Added more folder (`.github/` & others) to the crate `exclude` list so they
  aren't included in the packaged crate.

## [0.1.1] - 2023-02-13

### Changed

- Updated crate description

## [0.1.0] - 2023-02-13

### Added

The `blart` crate is an implementation of an adaptive radix tree (ART) which is
a fast and space-efficient in-memory indexing structure.

The `0.1.0` release includes:

- An implementation of a `TreeMap` interface, mirroring the `BTreeMap` interface
  that `std` provides
- Access to the raw node-level types of the tree
- Visitor types for visualizing the tree, gathering statistics about the nodes
  in the tree, and checked the well-formed-ness of the tree.
- Traits for transforming common types into byte slices to use as keys into the
  tree
- Feature flags for switching between nightly APIs and stable APIs. By default
  the crate works with stable, but can opt-in to nightly usage in some places.

The minimum supported Rust version at this version is 1.67.

The crate is tested several ways:

- Fuzz tests running separately on the node-level interface and the map-level
  interface
- The GitHub Actions CI runs `miri` on the unit test suite
- There are tests using `dhat-rs` that assert on the maximum heap usage of the
  tree, and unit tests for the sizes of the different node types.

<!-- next-url -->
[Unreleased]: https://github.com/declanvk/blart/compare/v0.7.0...HEAD
[0.7.0]: https://github.com/declanvk/blart/compare/v0.6.0...v0.7.0
[0.6.0]: https://github.com/declanvk/blart/compare/v0.5.0...v0.6.0
[0.5.0]: https://github.com/declanvk/blart/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/declanvk/blart/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/declanvk/blart/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/declanvk/blart/compare/v0.1.2...v0.2.0
[0.1.2]: https://github.com/declanvk/blart/compare/v0.1.1...v0.1.2
[0.1.1]: https://github.com/declanvk/blart/compare/v0.1.0...v0.1.1
[0.1.0]: https://github.com/declanvk/blart/compare/54af3b8...v0.1.0
