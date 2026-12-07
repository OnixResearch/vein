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
fn blocks_and_explain_diffs_flags_work_end_to_end() {
    let root = TempRoot::new("wave2-scan");
    let repo = root.0.join("sample");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &repo.join("src/lib.rs"),
        r#"
pub fn process_left(items: &[u64], bias: u64) -> u64 {
    let mut sum = bias.wrapping_add(11);
    let mut extra = items.len() as u64;
    extra = extra.wrapping_mul(3).wrapping_add(7);
    for v in items {
        let step = v.wrapping_mul(31).wrapping_add(7);
        sum = sum.wrapping_add(step ^ (step >> 3));
        if sum % 2 == 0 {
            sum = sum.wrapping_add(1);
        }
    }
    sum.wrapping_add(extra)
}

pub fn process_right(values: &[u64], label: &str) -> u64 {
    let mut total = label.len() as u64;
    if label.starts_with("fast") {
        total = total.wrapping_mul(17);
    } else if label.starts_with("slow") {
        total = total.wrapping_add(99);
    }
    for x in values {
        let step = x.wrapping_mul(31).wrapping_add(7);
        total = total.wrapping_add(step ^ (step >> 3));
        if total % 2 == 0 {
            total = total.wrapping_add(1);
        }
    }
    total.rotate_left(2)
}

pub fn diff_alpha(xs: &[u8], tag: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in xs {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if tag.is_empty() {
        return Err("alpha-empty".to_owned());
    }
    Ok(acc.wrapping_add(tag.len()))
}

pub fn diff_beta(ys: &[u8], name: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for b in ys {
        total = total.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if name.is_empty() {
        return Err("beta-empty".to_owned());
    }
    Ok(total.wrapping_add(name.len()))
}
"#,
    );

    let out = run_vein(
        &cache_home,
        &[
            "--blocks",
            "--explain-diffs",
            "--min-tokens",
            "15",
            repo.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Block]"), "expected Block match: {stdout}");
    assert!(
        stdout.contains("=== NEAR-CLONE DIVERGENCE EXPLANATIONS ==="),
        "expected divergence explanations: {stdout}"
    );
    assert!(stdout.contains("alpha-empty"), "{stdout}");
    assert!(stdout.contains("beta-empty"), "{stdout}");
}

#[test]
fn wave2_extraction_flags_apply_and_verify_with_cargo_check() {
    let root = TempRoot::new("wave2-extract");
    let repo = root.0.join("crate_w2");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"crate_w2\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &repo.join("src/lib.rs"),
        r#"
pub fn lit_alpha(xs: &[u8], tag: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in xs {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if tag.is_empty() {
        return Err("alpha".to_owned());
    }
    Ok(acc.wrapping_add(tag.len()))
}

pub fn lit_beta(ys: &[u8], name: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for b in ys {
        total = total.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if name.is_empty() {
        return Err("beta".to_owned());
    }
    Ok(total.wrapping_add(name.len()))
}

pub struct Calc {
    pub scale: usize,
}

impl Calc {
    pub fn score_a(&self, xs: &[u8]) -> usize {
        let mut acc = self.scale;
        for b in xs {
            acc = acc.wrapping_add((*b as usize).wrapping_mul(17));
        }
        acc.wrapping_add(xs.len())
    }

    pub fn score_b(&self, ys: &[u8]) -> usize {
        let mut total = self.scale;
        for c in ys {
            total = total.wrapping_add((*c as usize).wrapping_mul(17));
        }
        total.wrapping_add(ys.len())
    }
}

fn priv_a(xs: &[u8]) -> usize {
    let mut s = 1usize;
    for b in xs {
        s = s.wrapping_mul(13).wrapping_add(*b as usize);
    }
    s
}

fn priv_b(ys: &[u8]) -> usize {
    let mut t = 1usize;
    for c in ys {
        t = t.wrapping_mul(13).wrapping_add(*c as usize);
    }
    t
}

pub fn caller(xs: &[u8]) -> usize {
    priv_a(xs) + priv_b(xs)
}
"#,
    );

    let out = run_vein(
        &cache_home,
        &[
            "--no-cache",
            "--json",
            "--min-tokens",
            "15",
            "--extract",
            "--parameterize",
            "--max-params",
            "2",
            "--extract-methods",
            "--inline-private",
            "--apply",
            "--verify",
            repo.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let actions = payload["plan"]["actions"].as_array().unwrap();
    assert!(
        actions.len() >= 3,
        "expected parameterized, method, and inline actions, got: {payload}"
    );
    let outcomes = payload["outcomes"].as_array().unwrap();
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true),
        "expected all actions applied+verified, got: {outcomes:?}"
    );
    let rewritten = fs::read_to_string(repo.join("src/lib.rs")).unwrap();
    assert!(rewritten.contains("_shared("), "{rewritten}");
    assert!(rewritten.contains("self.score_a("), "{rewritten}");
    assert!(!rewritten.contains("fn priv_b("), "{rewritten}");
}
