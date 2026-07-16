use std::{env, path::Path, process::Command};

fn main() {
    let metadata = cargo_metadata::MetadataCommand::new()
        .exec()
        .expect("cargo metadata failed");

    let workspace_root = metadata.workspace_root.as_std_path();

    // Rerun if git state or the lock file changes.
    let git_dir = workspace_root.join(".git");
    println!("cargo:rerun-if-changed={}", git_dir.join("HEAD").display());
    println!(
        "cargo:rerun-if-changed={}",
        workspace_root.join("Cargo.lock").display()
    );
    println!("cargo:rerun-if-env-changed=RUSTC");

    let rustc_version = resolve_rustc_version();

    // Find each package by name in the resolved dependency graph.
    let find_pkg = |name: &str| {
        metadata
            .packages
            .iter()
            .find(|p| p.name.as_str() == name)
            .unwrap_or_else(|| panic!("package '{name}' not found in cargo metadata"))
    };

    let blart_pkg = find_pkg("blart");
    let art_pkg = find_pkg("art");
    let brie_tree_pkg = find_pkg("brie-tree");
    let pstd_pkg = find_pkg("pstd");

    let blart_src_dir = blart_pkg
        .manifest_path
        .parent()
        .expect("manifest_path has no parent")
        .as_std_path()
        .join("src");
    println!("cargo:rerun-if-changed={}", blart_src_dir.display());

    let blart_version = resolve_blart_version(blart_pkg, workspace_root);

    println!("cargo:rustc-env=BLART_ANALYSIS_RUSTC_VERSION={rustc_version}");
    println!(
        "cargo:rustc-env=BLART_ANALYSIS_ART_VERSION={}",
        art_pkg.version
    );
    println!(
        "cargo:rustc-env=BLART_ANALYSIS_BRIE_TREE_VERSION={}",
        brie_tree_pkg.version
    );
    println!(
        "cargo:rustc-env=BLART_ANALYSIS_PSTD_VERSION={}",
        pstd_pkg.version
    );
    println!("cargo:rustc-env=BLART_ANALYSIS_BLART_VERSION={blart_version}");
}

fn resolve_rustc_version() -> String {
    let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let output = Command::new(&rustc)
        .arg("--version")
        .output()
        .expect("failed to run rustc --version");
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

/// Compute the blart version string: `<version>[+<sha>][+dirt]`.
fn resolve_blart_version(pkg: &cargo_metadata::Package, workspace_root: &Path) -> String {
    let version = pkg.version.to_string();
    let tag = format!("v{version}");
    // The src/ folder is adjacent to the package's Cargo.toml.
    let pkg_root = pkg
        .manifest_path
        .parent()
        .expect("manifest_path has no parent")
        .as_std_path();
    let src_rel = pkg_root
        .strip_prefix(workspace_root)
        .map(|rel| rel.join("src"))
        .unwrap_or_else(|_| pkg_root.join("src"));
    // git paths are relative to the workspace root; use a consistent string form.
    let src_str = src_rel.display().to_string();

    let git = |args: &[&str]| {
        Command::new("git")
            .arg("-C")
            .arg(workspace_root)
            .args(args)
            .output()
    };

    // Check for commits on src/ since the version tag.
    let has_commits_since_tag = git(&["log", &format!("{tag}..HEAD"), "--oneline", "--", &src_str])
        .map(|o| !o.stdout.is_empty())
        .unwrap_or(false);

    let mut result = version;

    if has_commits_since_tag {
        let sha = git(&["log", "-1", "--format=%h", "HEAD", "--", &src_str])
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .unwrap_or_default();
        if !sha.is_empty() {
            result.push('+');
            result.push_str(&sha);
        }
    }

    // Check for uncommitted changes in src/ (unstaged, staged, or untracked).
    let unstaged_dirty = git(&["diff", "--quiet", "--", &src_str])
        .map(|o| !o.status.success())
        .unwrap_or(false);

    let staged_dirty = git(&["diff", "--cached", "--quiet", "--", &src_str])
        .map(|o| !o.status.success())
        .unwrap_or(false);

    let has_untracked = git(&["ls-files", "--others", "--exclude-standard", "--", &src_str])
        .map(|o| !o.stdout.is_empty())
        .unwrap_or(false);

    if unstaged_dirty || staged_dirty || has_untracked {
        result.push_str("+dirt");
    }

    result
}
