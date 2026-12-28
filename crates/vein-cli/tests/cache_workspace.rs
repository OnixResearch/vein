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
    assert!(cache_home.join("vein/extract-cache-v2.bin").is_file());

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
    assert!(!cache_home.join("vein/extract-cache-v2.bin").exists());
}

#[test]
fn corrupt_cache_file_is_replaced_without_failing_the_scan() {
    let root = TempRoot::new("corrupt");
    let repo = workspace_repo(&root.0);
    let cache_home = root.0.join("xdg-cache");
    let cache_file = cache_home.join("vein/extract-cache-v2.bin");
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
    let salt = extra.rotate_right(5) ^ 0x55aa;
    let guard = salt.saturating_sub(bias).wrapping_add(extra);
    if guard > 1000 {
        extra = extra.wrapping_add(salt ^ 13);
    }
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
            "--allow-additive",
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
    assert!(rewritten.contains("Self::score_a(self,"), "{rewritten}");
    assert!(!rewritten.contains("fn priv_b("), "{rewritten}");
}

#[test]
fn wave2_soundness_regressions_compile_cleanly_under_cargo_check() {
    let root = TempRoot::new("wave2-soundness");
    let repo = root.0.join("sound_w2");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"sound_w2\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &repo.join("src/extra.rs"),
        "pub fn from_include(xs: &[u8]) -> usize {\n    priv_b(xs)\n}\n",
    );
    write_file(
        &repo.join("src/lib.rs"),
        r#"#![deny(improper_ctypes_definitions)]

use std::pin::Pin;

// 1. Elided return lifetime + reference hole: must fall back to manual plan (no E0106).
pub fn label_a(input: &str) -> &str {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return "empty";
    }
    if trimmed.len() == 1 {
        return "empty";
    }
    trimmed
}

pub fn label_b(raw: &str) -> &str {
    let clean = raw.trim();
    if clean.is_empty() {
        return "missing";
    }
    if clean.len() == 1 {
        return "missing";
    }
    clean
}

// 1b. Nominal return types with elided lifetimes (`std::str::Chars`, `Slice`): must fall back (no E0106).
pub fn chars_a(input: &str) -> std::str::Chars {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return "empty".chars();
    }
    trimmed.chars()
}

pub fn chars_b(raw: &str) -> std::str::Chars {
    let clean = raw.trim();
    if clean.is_empty() {
        return "missing".chars();
    }
    clean.chars()
}

pub struct Slice<'a>(pub &'a str);

pub fn slice_a(input: &str) -> Slice {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Slice("empty");
    }
    Slice(trimmed)
}

pub fn slice_b(raw: &str) -> Slice {
    let clean = raw.trim();
    if clean.is_empty() {
        return Slice("missing");
    }
    Slice(clean)
}

// 2. Borrowed reference literal ('static rvalue promotion) via `&` and `by_ref` patterns: must fall back (no E0515).
pub fn list_a(flag: bool) -> &'static [&'static str] {
    let mut count = 0usize;
    if flag {
        count += 1;
    }
    if count > 0 {
        return &["alpha"];
    }
    &["alpha"]
}

pub fn list_b(enabled: bool) -> &'static [&'static str] {
    let mut hits = 0usize;
    if enabled {
        hits += 1;
    }
    if hits > 0 {
        return &["beta"];
    }
    &["beta"]
}

pub fn ref_let_a(flag: bool) -> &'static &'static str {
    let ref s = "alpha";
    let mut n = 0usize;
    if flag {
        n += 1;
    }
    if n > 0 {
        return s;
    }
    s
}

pub fn ref_let_b(enabled: bool) -> &'static &'static str {
    let ref t = "beta";
    let mut k = 0usize;
    if enabled {
        k += 1;
    }
    if k > 0 {
        return t;
    }
    t
}

pub fn ref_match_a(flag: bool) -> &'static &'static str {
    let mut n = 0usize;
    if flag {
        n += 1;
    }
    let out = match "alpha" {
        ref s => s,
    };
    if n > 0 {
        return out;
    }
    out
}

pub fn ref_match_b(enabled: bool) -> &'static &'static str {
    let mut k = 0usize;
    if enabled {
        k += 1;
    }
    let out = match "beta" {
        ref t => t,
    };
    if k > 0 {
        return out;
    }
    out
}

pub fn ref_if_let_a(flag: bool) -> &'static &'static str {
    let mut n = 0usize;
    if flag {
        n += 1;
    }
    if let ref s = "alpha" {
        if n > 0 {
            return s;
        }
        return s;
    }
    unreachable!()
}

pub fn ref_if_let_b(enabled: bool) -> &'static &'static str {
    let mut k = 0usize;
    if enabled {
        k += 1;
    }
    if let ref t = "beta" {
        if k > 0 {
            return t;
        }
        return t;
    }
    unreachable!()
}

// 3. Non-capturing `move` closure coerced to `fn() -> u8`: must fall back (no E0308).
pub fn mk_a(flag: bool) -> fn() -> u8 {
    let mut n = 0usize;
    if flag {
        n += 1;
    }
    if n > 0 {
        return move || 1u8;
    }
    move || 1u8
}

pub fn mk_b(enabled: bool) -> fn() -> u8 {
    let mut k = 0usize;
    if enabled {
        k += 1;
    }
    if k > 0 {
        return move || 2u8;
    }
    move || 2u8
}

// 4. `extern "C"` function with string hole: helper must strip `extern "C"` (passes deny lint).
pub extern "C" fn ext_a(x: usize) -> usize {
    let mut acc = x.wrapping_mul(31);
    acc = acc.wrapping_add("alpha".len());
    acc.wrapping_add(acc >> 3)
}

pub extern "C" fn ext_b(y: usize) -> usize {
    let mut total = y.wrapping_mul(31);
    total = total.wrapping_add("beta".len());
    total.wrapping_add(total >> 3)
}

// 5. Smart-pointer receiver colliding with `Pin::into_ref`: must emit UFCS `Self::into_ref(self)`.
pub struct State {
    pub value: usize,
}

impl State {
    pub fn into_ref(mut self: Pin<&mut Self>) -> Pin<&Self> {
        let mut acc = self.value;
        acc = acc.wrapping_add(7);
        self.as_mut().get_mut().value = acc;
        Pin::into_ref(self)
    }

    pub fn finalize(mut self: Pin<&mut Self>) -> Pin<&Self> {
        let mut total = self.value;
        total = total.wrapping_add(7);
        self.as_mut().get_mut().value = total;
        Pin::into_ref(self)
    }
}

// 6. Private duplicate in a module with `include!("extra.rs")`: must not delete `priv_b` (no E0425).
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

include!("extra.rs");
"#,
    );

    let out = run_vein(
        &cache_home,
        &[
            "--no-cache",
            "--json",
            "--min-tokens",
            "10",
            "--extract",
            "--allow-additive",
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
    assert_eq!(
        actions.len(),
        3,
        "expected ext_a/ext_b parameterized, State::finalize UFCS delegated, and priv_b delegated (not deleted): {payload}"
    );
    let outcomes = payload["outcomes"].as_array().unwrap();
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true),
        "expected all actions applied+verified, got: {outcomes:?}"
    );
    let manual = payload["plan"]["manual_plans"].as_array().unwrap();
    let literal_manual_symbols: Vec<&str> = manual
        .iter()
        .filter(|m| m["reason"]["reason"] == "literal-divergence")
        .filter_map(|m| m["left"]["symbol"].as_str())
        .collect();
    for expected in [
        "label_a",
        "chars_a",
        "slice_a",
        "list_a",
        "ref_let_a",
        "ref_match_a",
        "ref_if_let_a",
        "mk_a",
    ] {
        assert!(
            literal_manual_symbols.contains(&expected),
            "expected `{expected}` as a literal-divergence manual plan, got: {literal_manual_symbols:?}"
        );
    }

    let rewritten = fs::read_to_string(repo.join("src/lib.rs")).unwrap();
    assert!(rewritten.contains("fn ext_a_shared("), "{rewritten}");
    assert!(
        !rewritten.contains("extern \"C\" fn ext_a_shared"),
        "{rewritten}"
    );
    assert!(rewritten.contains("Self::into_ref(self)"), "{rewritten}");
    assert!(rewritten.contains("fn priv_b("), "{rewritten}");
    for forbidden in [
        "label_a_shared",
        "chars_a_shared",
        "slice_a_shared",
        "list_a_shared",
        "ref_let_a_shared",
        "ref_match_a_shared",
        "ref_if_let_a_shared",
        "mk_a_shared",
    ] {
        assert!(!rewritten.contains(forbidden), "{rewritten}");
    }
}

#[test]
fn exclude_glob_skips_unreadable_cargo_manifests_in_cross_crate_scan() {
    let root = TempRoot::new("exclude-manifest");
    let repo = workspace_repo(&root.0);
    let excluded = repo.join("excluded_dir");
    fs::create_dir_all(excluded.join("src")).unwrap();
    fs::write(excluded.join("Cargo.toml"), [0xff, 0xfe, b'\n']).unwrap();
    fs::write(excluded.join("src/lib.rs"), [0xff, 0xfe, b'\n']).unwrap();

    let output = run_vein(
        &root.0.join("xdg-cache"),
        &[
            "--no-cache",
            "--min-tokens",
            "20",
            "--exclude",
            "excluded_dir/**",
            repo.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{}", stderr(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("=== SHARED-CRATE PLACEMENT ==="),
        "{stdout}"
    );
    assert!(
        stdout.contains("fleet: app <-> tool -> extract into common dependency `fleet-core`"),
        "{stdout}"
    );
}

#[test]
fn wave4_cross_crate_shadowing_safety_passes_cargo_test() {
    let root = TempRoot::new("w4-shadow");
    let repo = root.0.join("ws");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\nresolver = \"2\"\n",
    );
    write_file(
        &repo.join("crates/core/Cargo.toml"),
        "[package]\nname = \"demo-core\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(&repo.join("crates/core/src/lib.rs"), "pub mod stats;\n");
    write_file(
        &repo.join("crates/core/src/stats.rs"),
        r#"use std::collections::HashMap;

pub fn tally(xs: &[u8]) -> usize {
    let mut m: HashMap<u8, usize> = HashMap::new();
    for b in xs {
        *m.entry(*b).or_insert(0) += 1;
    }
    m.len()
}
"#,
    );
    write_file(
        &repo.join("crates/app/Cargo.toml"),
        "[package]\nname = \"demo-app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &repo.join("crates/app/src/lib.rs"),
        r#"pub mod report;

#[cfg(test)]
mod tests {
    #[test]
    fn report_count_calls_external_crate_not_shadow_mod() {
        assert_eq!(crate::report::count(&[1, 2, 3]), 3);
    }
}
"#,
    );
    write_file(
        &repo.join("crates/app/src/report.rs"),
        r#"use std::collections::HashMap;

#[allow(dead_code)]
mod demo_core {
    pub mod vein_shared {
        pub fn count(_: &[u8]) -> usize {
            9999
        }
        pub fn tally(_: &[u8]) -> usize {
            9999
        }
    }
}

pub fn count(ys: &[u8]) -> usize {
    let mut n: HashMap<u8, usize> = HashMap::new();
    for b in ys {
        *n.entry(*b).or_insert(0) += 1;
    }
    n.len()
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
            "--cross-crate",
            "--extract",
            "--allow-additive",
            "--apply",
            "--verify",
            repo.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let outcomes = payload["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1, "{payload}");
    assert_eq!(outcomes[0]["status"], "applied", "{payload}");
    assert_eq!(outcomes[0]["verified"], true, "{payload}");
    let report_rs = fs::read_to_string(repo.join("crates/app/src/report.rs")).unwrap();
    assert!(
        report_rs.contains("::demo_core::vein_shared::"),
        "{report_rs}"
    );

    // Run `cargo test` in the modified workspace to prove no silent shadowing occurred.
    let cargo_test = Command::new("cargo")
        .arg("test")
        .current_dir(&repo)
        .output()
        .unwrap();
    assert!(
        cargo_test.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cargo_test.stdout),
        String::from_utf8_lossy(&cargo_test.stderr)
    );
}

#[test]
fn wave4_inline_cross_file_preserves_private_fn_called_by_hidden_macro() {
    let root = TempRoot::new("w4-macro-inline");
    let repo = root.0.join("mac_crate");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"mac_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &repo.join("src/lib.rs"),
        r#"#[macro_export]
macro_rules! call_hidden {
    () => {
        count_a(&[1, 2, 3])
    };
}

pub mod a;
pub mod b;
"#,
    );
    write_file(
        &repo.join("src/a.rs"),
        r#"use std::collections::HashMap;

fn count_a(xs: &[u8]) -> usize {
    let mut m: HashMap<u8, usize> = HashMap::new();
    for b in xs {
        *m.entry(*b).or_insert(0) += 1;
    }
    m.len()
}

pub fn caller() -> usize {
    crate::call_hidden!()
}
"#,
    );
    write_file(
        &repo.join("src/b.rs"),
        r#"use std::collections::HashMap;

fn count_b(ys: &[u8]) -> usize {
    let mut n: HashMap<u8, usize> = HashMap::new();
    for b in ys {
        *n.entry(*b).or_insert(0) += 1;
    }
    n.len()
}

pub fn use_b() -> usize {
    count_b(&[1, 2])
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
            "--extract-to",
            "src/vein_shared.rs",
            "--inline-cross-file",
            "--extract",
            "--allow-additive",
            "--apply",
            "--verify",
            repo.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "{}", stderr(&out));
    let payload: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let outcomes = payload["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1, "{payload}");
    assert_eq!(outcomes[0]["status"], "applied", "{payload}");
    assert_eq!(outcomes[0]["verified"], true, "{payload}");
    // `count_a` must be delegated (not deleted) because `caller` invokes `crate::call_hidden!()`.
    let a_rs = fs::read_to_string(repo.join("src/a.rs")).unwrap();
    assert!(a_rs.contains("fn count_a("), "{a_rs}");
    // `count_b` has no opaque macro and was cleanly inlined/deleted.
    let b_rs = fs::read_to_string(repo.join("src/b.rs")).unwrap();
    assert!(!b_rs.contains("fn count_b("), "{b_rs}");
}

#[cfg(unix)]
#[test]
fn wave4_clear_cache_refuses_symlinked_cache_dir() {
    let root = TempRoot::new("w4-clear-symlink");
    let repo = workspace_repo(&root.0);
    let victim_dir = root.0.join("victim_dir");
    fs::create_dir_all(&victim_dir).unwrap();
    let victim_file = victim_dir.join("extract-cache-v2.bin");
    fs::write(&victim_file, "precious-victim").unwrap();

    let cache_home = root.0.join("xdg-cache");
    fs::create_dir_all(&cache_home).unwrap();
    std::os::unix::fs::symlink(&victim_dir, cache_home.join("vein")).unwrap();

    let out = run_vein(
        &cache_home,
        &["--clear-cache", "--no-cache", repo.to_str().unwrap()],
    );
    assert!(
        !out.status.success(),
        "expected refusal on symlinked cache dir"
    );
    assert_eq!(fs::read_to_string(&victim_file).unwrap(), "precious-victim");
}

#[test]
fn wave4_repeated_extract_to_is_idempotent() {
    let root = TempRoot::new("w4-idempotent");
    let repo = root.0.join("idem_crate");
    let cache_home = root.0.join("xdg-cache");
    write_file(
        &repo.join("Cargo.toml"),
        "[package]\nname = \"idem_crate\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_file(
        &repo.join("src/lib.rs"),
        "pub mod a;\npub mod b;\npub mod c;\npub mod d;\n",
    );
    for (file, name, lhs, rhs) in [
        ("src/a.rs", "merge_a", "a1", "a2"),
        ("src/b.rs", "merge_b", "b1", "b2"),
        ("src/c.rs", "merge_c", "c1", "c2"),
        ("src/d.rs", "merge_d", "d1", "d2"),
    ] {
        write_file(
            &repo.join(file),
            &format!(
                "use std::collections::BTreeMap;\n\npub fn {name}<K: Ord + Clone, V: Clone>({lhs}: &BTreeMap<K, V>, {rhs}: &BTreeMap<K, V>) -> BTreeMap<K, V> {{\n    let mut out = {lhs}.clone();\n    for (k, v) in {rhs} {{\n        out.insert(k.clone(), v.clone());\n    }}\n    out\n}}\n"
            ),
        );
    }

    let args = [
        "--no-cache",
        "--json",
        "--min-tokens",
        "15",
        "--extract-to",
        "src/vein_shared.rs",
        "--extract",
        "--allow-additive",
        "--apply",
        "--verify",
        repo.to_str().unwrap(),
    ];
    let run1 = run_vein(&cache_home, &args);
    assert!(run1.status.success(), "{}", stderr(&run1));
    let p1: serde_json::Value = serde_json::from_slice(&run1.stdout).unwrap();
    assert_eq!(p1["plan"]["actions"].as_array().unwrap().len(), 1, "{p1}");
    assert_eq!(p1["outcomes"][0]["verified"], true, "{p1}");
    let shared_after_1 = fs::read_to_string(repo.join("src/vein_shared.rs")).unwrap();
    assert_eq!(shared_after_1.matches("fn ").count(), 1, "{shared_after_1}");

    let run2 = run_vein(&cache_home, &args);
    assert!(run2.status.success(), "{}", stderr(&run2));
    let p2: serde_json::Value = serde_json::from_slice(&run2.stdout).unwrap();
    assert!(
        p2["plan"]["actions"].as_array().unwrap().is_empty(),
        "Run 2 must be strictly idempotent, got: {p2}"
    );
    assert!(
        p2["plan"]["manual_plans"]
            .as_array()
            .unwrap()
            .iter()
            .all(|m| m["exact_ast_match"] == "near-clone"),
        "Run 2 must emit no exact-clone manual plans for delegating stubs, got: {p2}"
    );
    let shared_after_2 = fs::read_to_string(repo.join("src/vein_shared.rs")).unwrap();
    assert_eq!(shared_after_1, shared_after_2);
}
