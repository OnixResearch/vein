//! End-to-end: incremental extraction cache, cross-crate placement advice, and refusal of
//! capabilities this build does not provide.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

const FN_ALPHA: &str = r#"
pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in input_bytes {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if expected_hex.is_empty() {
        return Err("empty".to_owned());
    }
    Ok(acc.wrapping_add(expected_hex.len()))
}
"#;

const FN_BETA: &str = r#"
pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("empty".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}
"#;

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "vein-cli-cache-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, content).unwrap();
}

/// `app -> core` and `tool -> core` (binary-only), with one clone in `app` and `tool`.
fn workspace_repo(root: &Path) -> PathBuf {
    let repo = root.join("fleet");
    write_file(
        &repo.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    );
    write_file(
        &repo.join("crates/core/Cargo.toml"),
        "[package]\nname = \"fleet-core\"\n",
    );
    write_file(&repo.join("crates/core/src/lib.rs"), "pub fn noop() {}\n");
    write_file(
        &repo.join("crates/app/Cargo.toml"),
        "[package]\nname = \"app\"\n[dependencies]\nfleet-core = { path = \"../core\" }\n",
    );
    write_file(&repo.join("crates/app/src/lib.rs"), FN_ALPHA);
    write_file(
        &repo.join("crates/tool/Cargo.toml"),
        "[package]\nname = \"tool\"\n[[bin]]\nname = \"tool\"\npath = \"src/main.rs\"\n[dependencies]\nfleet-core = { path = \"../core\" }\n",
    );
    write_file(
        &repo.join("crates/tool/src/main.rs"),
        &format!("{FN_BETA}\nfn main() {{}}\n"),
    );
    repo
}

fn run_vein(cache_home: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .env("XDG_CACHE_HOME", cache_home)
        .args(args)
        .output()
        .unwrap()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn warm_cache_hits_every_file_and_reproduces_the_report() {
    let root = TempRoot::new("warm");
    let repo = workspace_repo(&root.0);
    let cache_home = root.0.join("xdg-cache");
    let repo_arg = repo.to_str().unwrap();
    let args = ["--json", "--cache-stats", "--min-tokens", "20", repo_arg];

    let cold = run_vein(&cache_home, &args);
    assert!(cold.status.success(), "{}", stderr(&cold));
    assert!(
        stderr(&cold).contains("3 entries, 0 hits, 3 misses"),
        "{}",
        stderr(&cold)
    );
    assert!(cache_home.join("vein/extract-cache-v1.json").is_file());

    let warm = run_vein(&cache_home, &args);
    assert!(warm.status.success(), "{}", stderr(&warm));
    assert!(
        stderr(&warm).contains("3 entries, 3 hits, 0 misses"),
        "{}",
        stderr(&warm)
    );
    assert_eq!(cold.stdout, warm.stdout);
    let report: serde_json::Value = serde_json::from_slice(&warm.stdout).unwrap();
    assert_eq!(report["matches"].as_array().unwrap().len(), 1);

    // A different token threshold must not reuse the cached extractions.
    let retuned = run_vein(
        &cache_home,
        &["--cache-stats", "--min-tokens", "21", repo_arg],
    );
    assert!(
        stderr(&retuned).contains("0 hits, 3 misses"),
        "{}",
        stderr(&retuned)
    );

    let cleared = run_vein(
        &cache_home,
        &[
            "--json",
            "--clear-cache",
            "--no-cache",
            "--cache-stats",
            repo_arg,
        ],
    );
    assert!(cleared.status.success(), "{}", stderr(&cleared));
    assert!(stderr(&cleared).contains("0 hits"), "{}", stderr(&cleared));
    assert!(!cache_home.join("vein/extract-cache-v1.json").exists());
}

#[test]
fn corrupt_cache_file_is_replaced_without_failing_the_scan() {
    let root = TempRoot::new("corrupt");
    let repo = workspace_repo(&root.0);
    let cache_home = root.0.join("xdg-cache");
    let cache_file = cache_home.join("vein/extract-cache-v1.json");
    write_file(&cache_file, "{\"schema_version\": 1, \"entries\": [trunc");

    let args = ["--cache-stats", repo.to_str().unwrap()];
    let first = run_vein(&cache_home, &args);
    assert!(first.status.success(), "{}", stderr(&first));
    assert!(
        stderr(&first).contains("0 hits, 3 misses"),
        "{}",
        stderr(&first)
    );
    let second = run_vein(&cache_home, &args);
    assert!(
        stderr(&second).contains("3 hits, 0 misses"),
        "{}",
        stderr(&second)
    );
}

#[test]
fn human_report_recommends_the_common_core_crate_for_cross_crate_clones() {
    let root = TempRoot::new("placement");
    let repo = workspace_repo(&root.0);
    let output = run_vein(
        &root.0.join("xdg-cache"),
        &["--no-cache", "--min-tokens", "20", repo.to_str().unwrap()],
    );
    assert!(output.status.success(), "{}", stderr(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("=== SHARED-CRATE PLACEMENT ==="),
        "{stdout}"
    );
    assert!(
        stdout.contains(
            "fleet: app <-> tool -> extract into common dependency `fleet-core` (crates/core/)"
        ),
        "{stdout}"
    );
}

#[test]
fn unavailable_capability_flags_are_refused_not_ignored() {
    let root = TempRoot::new("features");
    let repo = workspace_repo(&root.0);
    let output = run_vein(
        &root.0.join("xdg-cache"),
        &[
            "--blocks",
            "--parameterize",
            "--max-params",
            "2",
            repo.to_str().unwrap(),
        ],
    );
    assert!(!output.status.success());
    let err = stderr(&output);
    assert!(err.contains("not available in this build"), "{err}");
    assert!(err.contains("--parameterize --max-params 2"), "{err}");
    assert!(err.contains("--blocks"), "{err}");
}
