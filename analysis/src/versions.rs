/// Version of the blart path dependency (format: `<semver>[+<git-sha>][+dirt]`).
pub const BLART_VERSION: &str = env!("BLART_ANALYSIS_BLART_VERSION");

/// Resolved version of the `art` crate from Cargo.lock.
pub const ART_VERSION: &str = env!("BLART_ANALYSIS_ART_VERSION");

/// Resolved version of the `brie-tree` crate from Cargo.lock.
pub const BRIE_TREE_VERSION: &str = env!("BLART_ANALYSIS_BRIE_TREE_VERSION");

/// Resolved version of the `pstd` crate from Cargo.lock.
pub const PSTD_VERSION: &str = env!("BLART_ANALYSIS_PSTD_VERSION");

/// Active rustc toolchain version string (output of `rustc --version`).
///
/// For nightly builds this includes the commit hash and date, e.g.
/// `rustc 1.97.0-nightly (cb40c25f6 2026-05-04)`.
pub const RUSTC_VERSION: &str = env!("BLART_ANALYSIS_RUSTC_VERSION");
