//! Deterministic, `.gitignore`-aware repository walking with parallel file reads.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use ignore::overrides::OverrideBuilder;
use rayon::prelude::*;
use vein_core::SourceLanguage;
use vein_core::workspace::manifest_declares_workspace;

/// Directory names never descended into (in addition to hidden directories).
const SKIP_DIRS: &[&str] = &[
    "target",
    "vendor",
    "node_modules",
    "result",
    "lake-packages",
];

/// Directory names skipped unless `--include-tests` is passed.
const TEST_DIRS: &[&str] = &["tests", "benches", "examples", "fixtures"];

/// Which paths the walker visits.
#[derive(Debug, Clone, Default)]
pub struct WalkOptions {
    pub include_tests: bool,
    pub excludes: Vec<String>,
}

/// One source file read from a repository.
#[derive(Debug, Clone)]
pub struct SourceFile {
    /// Repository-relative path using `/` separators.
    pub rel_path: String,
    pub source: String,
}

fn should_skip_dir(name: &str, opts: &WalkOptions) -> bool {
    SKIP_DIRS.contains(&name)
        || (!opts.include_tests && TEST_DIRS.contains(&name))
        || name.starts_with('.')
        || name.starts_with("vendor")
        || name.starts_with("result-")
}

/// Resolve a path to its canonical form when accessible, otherwise returning the path as-is.
pub(crate) fn canonical_or_self(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

pub(crate) use vein_core::fleet_index::truncate_utf8_bytes as bound_utf8_snippet;

/// Resolve a stable repository name from its directory (canonicalizing `.`).
pub fn resolve_repo_name(repo_dir: &Path) -> String {
    if let Some(name) = repo_dir.file_name().and_then(|n| n.to_str()) {
        return name.to_owned();
    }
    fs::canonicalize(repo_dir)
        .ok()
        .and_then(|canonical| canonical.file_name()?.to_str().map(str::to_owned))
        .unwrap_or_else(|| "repo".to_owned())
}

/// Find the nearest enclosing directory (including `dir` itself) containing a `Cargo.toml`
/// with a `[workspace]` table.
pub fn find_enclosing_cargo_workspace_root(dir: &Path) -> Option<PathBuf> {
    let canonical = fs::canonicalize(dir).ok()?;
    for ancestor in canonical.ancestors() {
        let manifest = ancestor.join("Cargo.toml");
        if manifest.is_file()
            && let Ok(text) = fs::read_to_string(&manifest)
            && manifest_declares_workspace(&text)
        {
            return Some(ancestor.to_path_buf());
        }
    }
    None
}

/// One resolved repository scan target: its repo identity, root directory (workspace root
/// when sibling workspace crates are grouped under `--cross-crate`), and the specific
/// directories to walk paired with their repo-relative prefix (`""` for the whole root).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRepoTarget {
    pub repo_name: String,
    pub repo_root: PathBuf,
    pub scan_dirs: Vec<(PathBuf, String)>,
}

fn rel_prefix_str(root: &Path, sub: &Path) -> Option<String> {
    let rel = sub.strip_prefix(root).ok()?;
    if rel.as_os_str().is_empty() {
        Some(String::new())
    } else {
        Some(rel.to_string_lossy().replace('\\', "/"))
    }
}

/// Deduplicate `scan_dirs` so an ancestor directory subsumes any descendant directory
/// (preventing duplicate indexing when both a workspace root and a member crate are passed).
fn dedup_scan_dirs(mut dirs: Vec<(PathBuf, String)>) -> Vec<(PathBuf, String)> {
    dirs.sort_by(|a, b| a.1.len().cmp(&b.1.len()).then_with(|| a.1.cmp(&b.1)));
    let mut kept: Vec<(PathBuf, String)> = Vec::new();
    for (dir, prefix) in dirs {
        let covered = kept.iter().any(|(_, existing)| {
            existing.is_empty()
                || existing == &prefix
                || prefix
                    .strip_prefix(existing.as_str())
                    .is_some_and(|rest| rest.starts_with('/'))
        });
        if !covered {
            kept.push((dir, prefix));
        }
    }
    kept.sort_by(|a, b| a.1.cmp(&b.1));
    kept
}

/// Resolve CLI repository paths into [`ResolvedRepoTarget`]s.
///
/// When `group_by_workspace` is `true` (e.g. under `--cross-crate`), multiple input paths
/// that share an enclosing Cargo workspace root (`[workspace]` in `Cargo.toml`) are grouped
/// under that shared workspace root and repo name, with each input directory scanned under
/// its workspace-relative prefix (e.g. `crates/a`, `crates/b`).
pub fn resolve_repo_targets(
    repo_dirs: &[PathBuf],
    group_by_workspace: bool,
) -> Result<Vec<ResolvedRepoTarget>, String> {
    let mut workspace_counts: BTreeMap<PathBuf, usize> = BTreeMap::new();
    let mut dir_workspaces: Vec<Option<PathBuf>> = Vec::with_capacity(repo_dirs.len());
    for dir in repo_dirs {
        let ws = if group_by_workspace {
            find_enclosing_cargo_workspace_root(dir)
        } else {
            None
        };
        if let Some(ref root) = ws {
            *workspace_counts.entry(root.clone()).or_default() += 1;
        }
        dir_workspaces.push(ws);
    }

    let mut targets: Vec<ResolvedRepoTarget> = Vec::new();
    let mut grouped_index: BTreeMap<PathBuf, usize> = BTreeMap::new();
    for (dir, ws) in repo_dirs.iter().zip(dir_workspaces) {
        if let Some(ws_root) = ws
            && workspace_counts.get(&ws_root).copied().unwrap_or(0) >= 2
            && let Some(canonical_dir) = fs::canonicalize(dir).ok()
            && let Some(prefix) = rel_prefix_str(&ws_root, &canonical_dir)
        {
            if let Some(&idx) = grouped_index.get(&ws_root) {
                targets[idx].scan_dirs.push((canonical_dir, prefix));
            } else {
                let idx = targets.len();
                grouped_index.insert(ws_root.clone(), idx);
                targets.push(ResolvedRepoTarget {
                    repo_name: resolve_repo_name(&ws_root),
                    repo_root: ws_root,
                    scan_dirs: vec![(canonical_dir, prefix)],
                });
            }
            continue;
        }
        targets.push(ResolvedRepoTarget {
            repo_name: resolve_repo_name(dir),
            repo_root: dir.clone(),
            scan_dirs: vec![(dir.clone(), String::new())],
        });
    }
    for target in &mut targets {
        if target.scan_dirs.len() > 1 {
            let dirs = std::mem::take(&mut target.scan_dirs);
            target.scan_dirs = dedup_scan_dirs(dirs);
        }
    }

    let mut by_name: BTreeMap<&str, Vec<&PathBuf>> = BTreeMap::new();
    for target in &targets {
        by_name
            .entry(target.repo_name.as_str())
            .or_default()
            .push(&target.repo_root);
    }
    let ambiguous: Vec<String> = by_name
        .iter()
        .filter(|(_, dirs)| dirs.len() > 1)
        .map(|(name, dirs)| {
            let paths: Vec<String> = dirs.iter().map(|d| d.display().to_string()).collect();
            format!(
                "ambiguous repository name `{name}` for multiple input paths: {}",
                paths.join(", ")
            )
        })
        .collect();
    if ambiguous.is_empty() {
        Ok(targets)
    } else {
        Err(ambiguous.join("; "))
    }
}

/// Collect every `.rs` file under `root` in sorted relative-path order.
#[cfg(test)]
pub fn walk_rs_files(root: &Path, opts: &WalkOptions) -> Result<Vec<SourceFile>, String> {
    let languages = BTreeSet::from([SourceLanguage::Rust]);
    Ok(walk_source_files(root, opts, &languages)?
        .into_iter()
        .map(|(file, _)| file)
        .collect())
}

/// Language of `path` when it is one of `languages`.
///
/// Rust keeps the exact, case-sensitive `.rs` match the scanner has always used; other
/// languages use [`SourceLanguage::from_path`] (case-insensitive extensions).
pub(crate) fn language_of(
    path: &Path,
    languages: &BTreeSet<SourceLanguage>,
) -> Option<SourceLanguage> {
    let lang = if path.extension().and_then(|e| e.to_str()) == Some("rs") {
        SourceLanguage::Rust
    } else {
        match SourceLanguage::from_path(path.to_str()?)? {
            SourceLanguage::Rust => return None,
            other => other,
        }
    };
    languages.contains(&lang).then_some(lang)
}

/// Whether `dir` at `depth > 0` is a nested Cargo crate root (contains its own
/// `Cargo.toml`) that should be skipped when scanning a dependency package checkout.
pub fn is_nested_cargo_crate_dir(dir: &Path, depth: usize) -> bool {
    if depth == 0 {
        return false;
    }
    fs::symlink_metadata(dir.join("Cargo.toml"))
        .is_ok_and(|meta| meta.file_type().is_file() || meta.file_type().is_symlink())
}

/// Collect every source file of `languages` under `root`, paired with its language, in
/// sorted relative-path order.
///
/// Respects `.gitignore`/`.ignore` (even outside a git checkout), skips hidden entries,
/// symlinks, build/vendor/result directories, test-only directories unless requested,
/// and `--exclude` globs. Files are read in parallel but returned in sorted order so
/// downstream analysis is fully deterministic.
///
/// Fails if `root` is not an existing directory, and reports every traversal or read
/// error (sorted) instead of silently skipping unreadable entries.
pub fn walk_source_files(
    root: &Path,
    opts: &WalkOptions,
    languages: &BTreeSet<SourceLanguage>,
) -> Result<Vec<(SourceFile, SourceLanguage)>, String> {
    walk_dep_source_files(root, opts, languages, false)
}

/// Like [`walk_source_files`], with optional nested Cargo crate skipping for dependency
/// package roots.
///
/// When `skip_nested_cargo_crates` is `true`, any subdirectory at `depth > 0` containing
/// its own `Cargo.toml` is skipped so monorepo git checkouts do not double-scan sibling
/// workspace crates.
pub fn walk_dep_source_files(
    root: &Path,
    opts: &WalkOptions,
    languages: &BTreeSet<SourceLanguage>,
    skip_nested_cargo_crates: bool,
) -> Result<Vec<(SourceFile, SourceLanguage)>, String> {
    let files = walk_and_read(root, opts, skip_nested_cargo_crates, |path| {
        language_of(path, languages)
    })?;
    Ok(files
        .into_iter()
        .map(|(rel_path, source, lang)| (SourceFile { rel_path, source }, lang))
        .collect())
}

/// Collect every `Cargo.toml` under `root` as sorted `(rel_path, contents)` pairs, with
/// the same skipping rules as [`walk_source_files`].
pub fn walk_cargo_manifests(
    root: &Path,
    opts: &WalkOptions,
) -> Result<Vec<(String, String)>, String> {
    let manifests = walk_and_read(root, opts, false, |path| {
        (path.file_name().and_then(|n| n.to_str()) == Some("Cargo.toml")).then_some(())
    })?;
    Ok(manifests
        .into_iter()
        .map(|(rel_path, text, ())| (rel_path, text))
        .collect())
}

struct WalkEntries<T> {
    paths: Vec<(String, PathBuf, T)>,
    errors: Vec<String>,
}

/// Walk `root` and collect sorted `(rel_path, abs_path, tag)` entries for regular files
/// accepted by `keep`, applying `.gitignore`, hidden-entry, symlink, exclude-glob,
/// directory-skip, and optional nested-Cargo-crate filtering without reading file contents.
pub(crate) fn walk_filtered_paths<T>(
    root: &Path,
    opts: &WalkOptions,
    skip_nested_cargo_crates: bool,
    keep: impl Fn(&Path) -> Option<T>,
) -> Result<Vec<(String, PathBuf, T)>, String> {
    let WalkEntries { paths, mut errors } =
        walk_entries(root, opts, skip_nested_cargo_crates, keep)?;
    if !errors.is_empty() {
        errors.sort();
        return Err(format!(
            "failed to scan repository {}:\n  {}",
            root.display(),
            errors.join("\n  ")
        ));
    }
    Ok(paths)
}

fn is_nonfatal_ignore_glob_error(err: &ignore::Error) -> bool {
    match err {
        ignore::Error::Partial(inner) => {
            !inner.is_empty() && inner.iter().all(is_nonfatal_ignore_glob_error)
        }
        ignore::Error::WithPath { err, .. } | ignore::Error::WithLineNumber { err, .. } => {
            is_nonfatal_ignore_glob_error(err)
        }
        ignore::Error::WithDepth { err, .. } => is_nonfatal_ignore_glob_error(err),
        ignore::Error::Glob { .. } | ignore::Error::InvalidDefinition => true,
        _ => false,
    }
}

/// Core directory walk shared by [`walk_filtered_paths`] and [`walk_and_read`].
fn walk_entries<T>(
    root: &Path,
    opts: &WalkOptions,
    skip_nested_cargo_crates: bool,
    keep: impl Fn(&Path) -> Option<T>,
) -> Result<WalkEntries<T>, String> {
    if !fs::metadata(root).is_ok_and(|meta| meta.is_dir()) {
        return Err(format!(
            "repository path does not exist or is not a directory: {}",
            root.display()
        ));
    }
    let mut builder = WalkBuilder::new(root);
    builder
        .hidden(true)
        .follow_links(false)
        .git_ignore(true)
        .parents(false)
        .git_exclude(true)
        .git_global(false)
        .require_git(false);
    if !opts.excludes.is_empty() {
        let mut overrides = OverrideBuilder::new(root);
        for glob in &opts.excludes {
            overrides
                .add(&format!("!{glob}"))
                .map_err(|e| format!("invalid --exclude glob `{glob}`: {e}"))?;
        }
        let overrides = overrides
            .build()
            .map_err(|e| format!("invalid --exclude globs: {e}"))?;
        builder.overrides(overrides);
    }

    let filter_opts = opts.clone();
    let walker = builder
        .filter_entry(move |entry| {
            let is_dir = entry.file_type().is_some_and(|t| t.is_dir());
            if entry.depth() == 0 || !is_dir {
                return true;
            }
            if entry
                .file_name()
                .to_str()
                .is_some_and(|name| should_skip_dir(name, &filter_opts))
            {
                return false;
            }
            !(skip_nested_cargo_crates && is_nested_cargo_crate_dir(entry.path(), entry.depth()))
        })
        .build();

    let mut errors: Vec<String> = Vec::new();
    let mut paths: Vec<(String, PathBuf, T)> = Vec::new();
    for entry in walker {
        let entry = match entry {
            Ok(entry) => entry,
            Err(e) if is_nonfatal_ignore_glob_error(&e) => continue,
            Err(e) => {
                errors.push(format!("failed to walk {}: {e}", root.display()));
                continue;
            }
        };
        if !entry.file_type().is_some_and(|t| t.is_file()) {
            continue;
        }
        let Some(tag) = keep(entry.path()) else {
            continue;
        };
        let path = entry.into_path();
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        paths.push((rel, path, tag));
    }
    paths.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(WalkEntries { paths, errors })
}

/// Walk `root`, keep regular files `keep` tags, and read them in parallel into sorted
/// `(rel_path, contents, tag)` triples.
fn walk_and_read<T: Send>(
    root: &Path,
    opts: &WalkOptions,
    skip_nested_cargo_crates: bool,
    keep: impl Fn(&Path) -> Option<T>,
) -> Result<Vec<(String, String, T)>, String> {
    let WalkEntries { paths, mut errors } =
        walk_entries(root, opts, skip_nested_cargo_crates, keep)?;

    let files: Vec<Result<(String, String, T), String>> = paths
        .into_par_iter()
        .map(|(rel_path, path, tag)| {
            fs::read_to_string(&path)
                .map(|source| (rel_path, source, tag))
                .map_err(|e| format!("failed to read {}: {e}", path.display()))
        })
        .collect();
    let mut sources = Vec::with_capacity(files.len());
    for file in files {
        match file {
            Ok(file) => sources.push(file),
            Err(e) => errors.push(e),
        }
    }
    if errors.is_empty() {
        return Ok(sources);
    }
    errors.sort();
    Err(format!(
        "failed to scan repository {}:\n  {}",
        root.display(),
        errors.join("\n  ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};
    use vein_core::Analyzer;
    use vein_core::index::AnalysisConfig;

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(label: &str) -> Self {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("vein-walk-{label}-{}-{nonce}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const SAMPLE: &str =
        "pub fn compute(x: usize) -> usize { let a = x + 1; let b = a * 2; b + a }\n";

    fn write(path: &Path) {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, SAMPLE).unwrap();
    }

    fn rel_paths(root: &Path, opts: &WalkOptions) -> Vec<String> {
        walk_rs_files(root, opts)
            .unwrap()
            .into_iter()
            .map(|f| f.rel_path)
            .collect()
    }

    #[test]
    fn missing_or_non_directory_root_is_an_error() {
        let root = TempDir::new("missing");
        let missing = root.0.join("does-not-exist");
        let err = walk_rs_files(&missing, &WalkOptions::default()).unwrap_err();
        assert!(err.contains("does not exist"), "{err}");
        assert!(err.contains(&missing.display().to_string()), "{err}");

        let file = root.0.join("file.rs");
        write(&file);
        let err = walk_rs_files(&file, &WalkOptions::default()).unwrap_err();
        assert!(err.contains("not a directory"), "{err}");
    }

    #[test]
    fn unreadable_rust_file_is_reported_not_skipped() {
        let root = TempDir::new("unreadable");
        write(&root.0.join("src/lib.rs"));
        fs::write(root.0.join("src/latin1.rs"), [0xff, 0xfe, b'\n']).unwrap();
        let err = walk_rs_files(&root.0, &WalkOptions::default()).unwrap_err();
        assert!(err.contains("failed to read"), "{err}");
        assert!(err.contains("latin1.rs"), "{err}");
    }

    #[test]
    fn walk_source_files_tags_selected_languages_in_sorted_order() {
        let root = TempDir::new("langs");
        for rel in [
            "src/lib.rs",
            "src/UPPER.RS",
            "nix/default.nix",
            "cfg/policy.ncl",
            "py/tool.py",
            "web/app.ts",
            "web/view.tsx",
            "web/node_modules/dep/index.ts",
            "lean/Core.lean",
            "lake-packages/std/Std.lean",
            "README.md",
        ] {
            write(&root.0.join(rel));
        }
        let walk = |languages: &[SourceLanguage]| -> Vec<(String, SourceLanguage)> {
            let languages: BTreeSet<_> = languages.iter().copied().collect();
            walk_source_files(&root.0, &WalkOptions::default(), &languages)
                .unwrap()
                .into_iter()
                .map(|(file, lang)| (file.rel_path, lang))
                .collect()
        };
        use SourceLanguage::*;
        // Rust keeps its exact-case `.rs` match, so `UPPER.RS` stays out of Rust scans.
        assert_eq!(walk(&[Rust]), [("src/lib.rs".to_owned(), Rust)]);
        assert_eq!(
            walk(&SourceLanguage::ALL),
            [
                ("cfg/policy.ncl".to_owned(), Nickel),
                ("lean/Core.lean".to_owned(), Lean),
                ("nix/default.nix".to_owned(), Nix),
                ("py/tool.py".to_owned(), Python),
                ("src/lib.rs".to_owned(), Rust),
                ("web/app.ts".to_owned(), TypeScript),
                ("web/view.tsx".to_owned(), TypeScript),
            ]
        );
        assert_eq!(
            walk(&[Python, Nix]),
            [
                ("nix/default.nix".to_owned(), Nix),
                ("py/tool.py".to_owned(), Python),
            ]
        );
    }

    #[test]
    fn walk_rs_files_skips_hidden_worktrees_direnv_result_and_symlinks() {
        let root = TempDir::new("skip");
        let external = TempDir::new("ext");
        write(&root.0.join("src/lib.rs"));
        write(&root.0.join(".direnv/flake-inputs/abc-source/src/lib.rs"));
        write(&root.0.join(".pi/worktrees/feat/src/lib.rs"));
        write(&root.0.join(".worktrees/feat/src/lib.rs"));
        write(&root.0.join("result-check/src/lib.rs"));
        write(&root.0.join("result/src/lib.rs"));
        write(&root.0.join("target/debug/build.rs"));
        write(&root.0.join("vendor-cargo-deps/x/src/lib.rs"));
        write(&external.0.join("lib.rs"));
        #[cfg(unix)]
        std::os::unix::fs::symlink(&external.0, root.0.join("linked_dep")).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(external.0.join("lib.rs"), root.0.join("src/linked.rs"))
            .unwrap();

        let files = walk_rs_files(&root.0, &WalkOptions::default()).unwrap();
        let mut analyzer = Analyzer::new(AnalysisConfig::default());
        for f in &files {
            analyzer.ingest_source("demo", &f.rel_path, &f.source);
        }
        let report = analyzer.finish();

        assert_eq!(report.files_indexed, 1);
        assert!(report.matches.is_empty());
        assert_eq!(files[0].rel_path, "src/lib.rs");
    }

    #[test]
    fn walk_respects_gitignore_without_git_checkout() {
        let root = TempDir::new("gitignore");
        fs::write(root.0.join(".gitignore"), "generated/\n/src/skip_me.rs\n").unwrap();
        write(&root.0.join("src/lib.rs"));
        write(&root.0.join("src/skip_me.rs"));
        write(&root.0.join("generated/out.rs"));
        write(&root.0.join("crates/a/generated/nested.rs"));
        write(&root.0.join("crates/a/src/lib.rs"));

        assert_eq!(
            rel_paths(&root.0, &WalkOptions::default()),
            vec!["crates/a/src/lib.rs".to_owned(), "src/lib.rs".to_owned()]
        );
    }

    #[test]
    fn test_dirs_are_opt_in_and_excludes_apply() {
        let root = TempDir::new("tests-excludes");
        write(&root.0.join("src/lib.rs"));
        write(&root.0.join("src/gen/big.rs"));
        write(&root.0.join("tests/it.rs"));
        write(&root.0.join("benches/b.rs"));
        write(&root.0.join("examples/e.rs"));
        write(&root.0.join("fixtures/f.rs"));

        assert_eq!(
            rel_paths(&root.0, &WalkOptions::default()),
            vec!["src/gen/big.rs".to_owned(), "src/lib.rs".to_owned()]
        );
        let with_tests = WalkOptions {
            include_tests: true,
            excludes: vec!["src/gen/**".to_owned(), "fixtures".to_owned()],
        };
        assert_eq!(
            rel_paths(&root.0, &with_tests),
            vec![
                "benches/b.rs".to_owned(),
                "examples/e.rs".to_owned(),
                "src/lib.rs".to_owned(),
                "tests/it.rs".to_owned(),
            ]
        );
    }

    #[test]
    fn cargo_manifest_walk_reads_members_and_skips_ignored_dirs() {
        let root = TempDir::new("manifests");
        let external = TempDir::new("manifests-ext");
        let manifest = |path: &str, name: &str| {
            let full = root.0.join(path);
            fs::create_dir_all(full.parent().unwrap()).unwrap();
            fs::write(full, format!("[package]\nname = \"{name}\"\n")).unwrap();
        };
        manifest("Cargo.toml", "root");
        manifest("crates/a/Cargo.toml", "a");
        manifest("target/package/a-0.1.0/Cargo.toml", "stale");
        manifest("vendor/dep/Cargo.toml", "vendored");
        manifest(".worktrees/feat/Cargo.toml", "worktree");
        manifest("tests/fixtures/fake/Cargo.toml", "fixture");
        manifest("result/Cargo.toml", "nix-out");
        write(&root.0.join("crates/a/src/lib.rs"));
        fs::write(external.0.join("Cargo.toml"), "[package]\nname = \"ext\"\n").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&external.0, root.0.join("crates/linked")).unwrap();

        let found = walk_cargo_manifests(&root.0, &WalkOptions::default()).unwrap();
        let paths: Vec<&str> = found.iter().map(|(p, _)| p.as_str()).collect();
        assert_eq!(paths, ["Cargo.toml", "crates/a/Cargo.toml"]);
        assert!(found[1].1.contains("name = \"a\""));

        // An excluded directory with a non-UTF-8 Cargo.toml must not abort the walk.
        fs::create_dir_all(root.0.join("excluded_dir")).unwrap();
        fs::write(root.0.join("excluded_dir/Cargo.toml"), [0xff, 0xfe, b'\n']).unwrap();
        let opts = WalkOptions {
            include_tests: false,
            excludes: vec!["excluded_dir/**".to_owned()],
        };
        let found = walk_cargo_manifests(&root.0, &opts).unwrap();
        let paths: Vec<&str> = found.iter().map(|(p, _)| p.as_str()).collect();
        assert_eq!(paths, ["Cargo.toml", "crates/a/Cargo.toml"]);
    }

    #[test]
    fn walk_dep_source_files_skips_nested_cargo_crates_only_when_requested() {
        let root = TempDir::new("dep-nested");
        fs::write(root.0.join("Cargo.toml"), "[package]\nname = \"root\"\n").unwrap();
        write(&root.0.join("src/lib.rs"));
        write(&root.0.join("src/sub/mod.rs"));
        write(&root.0.join("build.rs"));

        // Nested sibling crate directly under root and deeply under `crates/`.
        fs::create_dir_all(root.0.join("subcrate/src")).unwrap();
        fs::write(
            root.0.join("subcrate/Cargo.toml"),
            "[package]\nname = \"subcrate\"\n",
        )
        .unwrap();
        write(&root.0.join("subcrate/src/lib.rs"));

        fs::create_dir_all(root.0.join("crates/sibling/src")).unwrap();
        fs::write(
            root.0.join("crates/sibling/Cargo.toml"),
            "[package]\nname = \"sibling\"\n",
        )
        .unwrap();
        write(&root.0.join("crates/sibling/src/lib.rs"));
        write(&root.0.join("crates/sibling/src/deep/helper.rs"));

        // A non-crate directory under `crates/` without its own Cargo.toml is still scanned.
        write(&root.0.join("crates/plain_mod/util.rs"));

        let langs = BTreeSet::from([SourceLanguage::Rust]);
        let skipped: Vec<String> =
            walk_dep_source_files(&root.0, &WalkOptions::default(), &langs, true)
                .unwrap()
                .into_iter()
                .map(|(f, _)| f.rel_path)
                .collect();
        assert_eq!(
            skipped,
            vec![
                "build.rs".to_owned(),
                "crates/plain_mod/util.rs".to_owned(),
                "src/lib.rs".to_owned(),
                "src/sub/mod.rs".to_owned(),
            ]
        );

        let full: Vec<String> =
            walk_dep_source_files(&root.0, &WalkOptions::default(), &langs, false)
                .unwrap()
                .into_iter()
                .map(|(f, _)| f.rel_path)
                .collect();
        assert_eq!(
            full,
            vec![
                "build.rs".to_owned(),
                "crates/plain_mod/util.rs".to_owned(),
                "crates/sibling/src/deep/helper.rs".to_owned(),
                "crates/sibling/src/lib.rs".to_owned(),
                "src/lib.rs".to_owned(),
                "src/sub/mod.rs".to_owned(),
                "subcrate/src/lib.rs".to_owned(),
            ]
        );
    }

    #[test]
    fn malformed_gitignore_glob_does_not_abort_walk() {
        let root = TempDir::new("bad-gitignore");
        fs::create_dir_all(root.0.join(".git/info")).unwrap();
        fs::write(root.0.join(".git/info/exclude"), "{\n}\n/10}\n").unwrap();
        fs::create_dir_all(root.0.join("src")).unwrap();
        fs::write(root.0.join("src/lib.rs"), "pub fn ok() -> u32 { 1 }\n").unwrap();

        let files = walk_rs_files(&root.0, &WalkOptions::default()).unwrap();
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].rel_path, "src/lib.rs");
    }

    #[test]
    fn resolve_repo_targets_groups_sibling_crates_under_shared_cargo_workspace() {
        let root = TempDir::new("ws-group");
        let ws = root.0.join("my-ws");
        fs::create_dir_all(ws.join("crates/alpha/src")).unwrap();
        fs::create_dir_all(ws.join("crates/beta/src")).unwrap();
        fs::write(
            ws.join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/alpha\", \"crates/beta\"]\nresolver = \"2\"\n",
        )
        .unwrap();
        fs::write(
            ws.join("crates/alpha/Cargo.toml"),
            "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        fs::write(
            ws.join("crates/beta/Cargo.toml"),
            "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();

        let inputs = vec![ws.join("crates/alpha"), ws.join("crates/beta")];
        // Without workspace grouping: treated as two separate repos.
        let ungrouped = resolve_repo_targets(&inputs, false).unwrap();
        assert_eq!(ungrouped.len(), 2);
        assert_eq!(ungrouped[0].repo_name, "alpha");
        assert_eq!(ungrouped[1].repo_name, "beta");

        // With workspace grouping: collapsed into one workspace repo with relative crate prefixes.
        let grouped = resolve_repo_targets(&inputs, true).unwrap();
        assert_eq!(grouped.len(), 1);
        assert_eq!(grouped[0].repo_name, "my-ws");
        assert_eq!(grouped[0].repo_root, fs::canonicalize(&ws).unwrap());
        let prefixes: Vec<&str> = grouped[0]
            .scan_dirs
            .iter()
            .map(|(_, p)| p.as_str())
            .collect();
        assert_eq!(prefixes, vec!["crates/alpha", "crates/beta"]);
    }
}
