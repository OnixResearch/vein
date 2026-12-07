//! Deterministic, `.gitignore`-aware repository walking with parallel file reads.

use std::fs;
use std::path::{Path, PathBuf};

use ignore::WalkBuilder;
use ignore::overrides::OverrideBuilder;
use rayon::prelude::*;

/// Directory names never descended into (in addition to hidden directories).
const SKIP_DIRS: &[&str] = &["target", "vendor", "node_modules", "result"];

/// Directory names skipped unless `--include-tests` is passed.
const TEST_DIRS: &[&str] = &["tests", "benches", "examples", "fixtures"];

/// Which paths the walker visits.
#[derive(Debug, Clone, Default)]
pub struct WalkOptions {
    pub include_tests: bool,
    pub excludes: Vec<String>,
}

/// One Rust source file read from a repository.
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

/// Collect every `.rs` file under `root` in sorted relative-path order.
///
/// Respects `.gitignore`/`.ignore` (even outside a git checkout), skips hidden entries,
/// symlinks, build/vendor/result directories, test-only directories unless requested,
/// and `--exclude` globs. Files are read in parallel but returned in sorted order so
/// downstream analysis is fully deterministic.
///
/// Fails if `root` is not an existing directory, and reports every traversal or read
/// error (sorted) instead of silently skipping unreadable entries.
pub fn walk_rs_files(root: &Path, opts: &WalkOptions) -> Result<Vec<SourceFile>, String> {
    if !fs::metadata(root).is_ok_and(|meta| meta.is_dir()) {
        return Err(format!(
            "repository path does not exist or is not a directory: {}",
            root.display()
        ));
    }
    let mut overrides = OverrideBuilder::new(root);
    for glob in &opts.excludes {
        overrides
            .add(&format!("!{glob}"))
            .map_err(|e| format!("invalid --exclude glob `{glob}`: {e}"))?;
    }
    let overrides = overrides
        .build()
        .map_err(|e| format!("invalid --exclude globs: {e}"))?;

    let filter_opts = opts.clone();
    let walker = WalkBuilder::new(root)
        .hidden(true)
        .follow_links(false)
        .git_ignore(true)
        .parents(false)
        .git_exclude(true)
        .git_global(false)
        .require_git(false)
        .overrides(overrides)
        .filter_entry(move |entry| {
            let is_dir = entry.file_type().is_some_and(|t| t.is_dir());
            entry.depth() == 0
                || !is_dir
                || !entry
                    .file_name()
                    .to_str()
                    .is_some_and(|name| should_skip_dir(name, &filter_opts))
        })
        .build();

    let mut errors: Vec<String> = Vec::new();
    let mut paths: Vec<(String, PathBuf)> = Vec::new();
    for entry in walker {
        let entry = match entry {
            Ok(entry) => entry,
            Err(e) => {
                errors.push(format!("failed to walk {}: {e}", root.display()));
                continue;
            }
        };
        let is_rs_file = entry.file_type().is_some_and(|t| t.is_file())
            && entry.path().extension().and_then(|e| e.to_str()) == Some("rs");
        if !is_rs_file {
            continue;
        }
        let path = entry.into_path();
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        paths.push((rel, path));
    }
    paths.sort_by(|a, b| a.0.cmp(&b.0));

    let files: Vec<Result<SourceFile, String>> = paths
        .into_par_iter()
        .map(|(rel_path, path)| {
            fs::read_to_string(&path)
                .map(|source| SourceFile { rel_path, source })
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
}
