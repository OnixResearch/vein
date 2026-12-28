//! End-to-end tests for iterative fixed-point extraction (`--fixpoint` / `--max-passes`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

const MINIMAL_CARGO_TOML: &str = r#"[package]
name = "vein-fixpoint-fixture"
version = "0.1.0"
edition = "2024"
"#;

/// Pass 1 (`--inline-private`) redirects `helper_b` calls to `helper_a` and deletes `helper_b`.
/// Only after `outer_two` calls `helper_a` instead of `helper_b` do `outer_one` and `outer_two`
/// become strictly alpha-equivalent, unlocking Pass 2 delegation (`outer_two` -> `outer_one`).
/// Pass 3 observes 0 remaining extractions and terminates with `converged`.
const CASCADING_LIB_RS: &str = r#"fn helper_a(input: &[u8], salt: usize) -> usize {
    let mut acc = salt.wrapping_add(7);
    for b in input {
        acc = acc.wrapping_mul(31).wrapping_add(*b as usize);
    }
    acc ^ (input.len().wrapping_mul(13))
}

fn helper_b(bytes: &[u8], seed: usize) -> usize {
    let mut total = seed.wrapping_add(7);
    for byte in bytes {
        total = total.wrapping_mul(31).wrapping_add(*byte as usize);
    }
    total ^ (bytes.len().wrapping_mul(13))
}

pub fn outer_one(data: &[u8], label: &str) -> Result<usize, String> {
    if label.is_empty() {
        return Err("empty".to_owned());
    }
    let mixed = helper_a(data, label.len());
    if mixed == 0 {
        return Err("zero".to_owned());
    }
    let folded = mixed.wrapping_add(label.len().wrapping_mul(17));
    Ok(folded ^ 0x55usize)
}

pub fn outer_two(raw: &[u8], tag: &str) -> Result<usize, String> {
    if tag.is_empty() {
        return Err("empty".to_owned());
    }
    let hashed = helper_b(raw, tag.len());
    if hashed == 0 {
        return Err("zero".to_owned());
    }
    let combined = hashed.wrapping_add(tag.len().wrapping_mul(17));
    Ok(combined ^ 0x55usize)
}
"#;

/// Single extractable duplicate pair for rollback / anti-loop tests.
const SINGLE_PAIR_LIB_RS: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in input_bytes {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if expected_hex.is_empty() {
        return Err("empty".to_owned());
    }
    if acc == 0 {
        return Err("zero".to_owned());
    }
    Ok(acc.wrapping_add(expected_hex.len()))
}

pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("empty".to_owned());
    }
    if total == 0 {
        return Err("zero".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}
"#;

/// Two independent exact clone pairs (`good_*` and `bad_*`) for selective rollback + blocking.
const TWO_INDEPENDENT_PAIRS_LIB_RS: &str = r#"pub fn good_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
    let mut acc = 0usize;
    for b in input_bytes {
        acc = acc.wrapping_add((*b as usize).wrapping_mul(31));
    }
    if expected_hex.is_empty() {
        return Err("empty".to_owned());
    }
    if acc == 0 {
        return Err("zero".to_owned());
    }
    Ok(acc.wrapping_add(expected_hex.len()))
}

pub fn good_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
    let mut total = 0usize;
    for byte in raw_data {
        total = total.wrapping_add((*byte as usize).wrapping_mul(31));
    }
    if target_digest.is_empty() {
        return Err("empty".to_owned());
    }
    if total == 0 {
        return Err("zero".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}

pub fn bad_alpha(values: &[u64], floor: u64) -> Result<u64, String> {
    let mut sum = floor;
    for v in values {
        sum = sum.wrapping_add(v.wrapping_mul(17));
    }
    if values.is_empty() {
        return Err("no-values".to_owned());
    }
    if sum < floor {
        return Err("underflow".to_owned());
    }
    Ok(sum ^ 0xA5u64)
}

pub fn bad_beta(items: &[u64], min_val: u64) -> Result<u64, String> {
    let mut acc = min_val;
    for item in items {
        acc = acc.wrapping_add(item.wrapping_mul(17));
    }
    if items.is_empty() {
        return Err("no-values".to_owned());
    }
    if acc < min_val {
        return Err("underflow".to_owned());
    }
    Ok(acc ^ 0xA5u64)
}
"#;

const CLEAN_NO_CLONES_LIB_RS: &str = r#"pub fn unique_alpha(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(1)
}
"#;

struct TempRepo(PathBuf);

impl TempRepo {
    fn new(label: &str, lib_rs: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-fixpoint-test-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(path.join("src")).expect("create src dir");
        let cargo_toml = MINIMAL_CARGO_TOML.replace(
            "vein-fixpoint-fixture",
            &format!("vein-fixpoint-fixture-{}-{id}", std::process::id()),
        );
        fs::write(path.join("Cargo.toml"), cargo_toml).expect("write Cargo.toml");
        fs::write(path.join("src/lib.rs"), lib_rs).expect("write src/lib.rs");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn read_lib(&self) -> String {
        fs::read_to_string(self.0.join("src/lib.rs")).expect("read src/lib.rs")
    }
}

impl Drop for TempRepo {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .arg("--no-cache")
        .args(args)
        .output()
        .expect("run vein binary")
}

fn describe(out: &Output) -> String {
    format!(
        "status={} stdout={} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn fixpoint_cascading_convergence_unlocks_pass_two_and_converges_on_pass_three() {
    let repo = TempRepo::new("cascade", CASCADING_LIB_RS);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--inline-private",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse fixpoint JSON");
    assert_eq!(payload["mode"], "apply");
    assert_eq!(payload["fixpoint_status"], "converged");
    assert_eq!(payload["passes_executed"], 3);
    assert_eq!(payload["total_plans_applied"], 2);
    assert_eq!(payload["total_plans_rolled_back"], 0);
    assert_eq!(payload["total_files_modified"], 1);
    assert!(
        payload["initial_clusters"].as_u64().unwrap() >= 1,
        "expected initial clusters >= 1: {payload}"
    );
    assert_eq!(payload["final_clusters"], 0);
    assert!(
        payload["final_non_ws_bytes"].as_u64().unwrap()
            < payload["initial_non_ws_bytes"].as_u64().unwrap(),
        "expected non_ws_bytes to shrink: {payload}"
    );

    let passes = payload["passes"].as_array().expect("passes array");
    assert_eq!(passes.len(), 3);
    assert_eq!(passes[0]["pass"], 1);
    assert_eq!(passes[0]["planned"], 1);
    assert_eq!(passes[0]["applied"], 1);
    assert_eq!(passes[0]["rolled_back"], 0);
    assert_eq!(passes[0]["blocked_skipped"], 0);

    assert_eq!(passes[1]["pass"], 2);
    assert_eq!(passes[1]["planned"], 1);
    assert_eq!(passes[1]["applied"], 1);
    assert_eq!(passes[1]["rolled_back"], 0);
    assert_eq!(passes[1]["blocked_skipped"], 0);

    assert_eq!(passes[2]["pass"], 3);
    assert_eq!(passes[2]["planned"], 0);
    assert_eq!(passes[2]["applied"], 0);
    assert_eq!(passes[2]["rolled_back"], 0);
    assert_eq!(passes[2]["blocked_skipped"], 0);

    let final_src = repo.read_lib();
    assert!(
        !final_src.contains("fn helper_b"),
        "expected helper_b to be inlined and removed:\n{final_src}"
    );
    assert!(
        final_src.contains("outer_one("),
        "expected outer_two to delegate to outer_one:\n{final_src}"
    );
}

#[test]
fn fixpoint_rollback_restores_exact_bytes_and_terminates_without_looping() {
    let repo = TempRepo::new("rollback", SINGLE_PAIR_LIB_RS);
    let repo_s = repo.path().to_str().expect("utf8 path");
    let before_bytes = fs::read(repo.path().join("src/lib.rs")).expect("read before bytes");

    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--verify-cmd",
        "false",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse fixpoint JSON");
    assert_eq!(payload["fixpoint_status"], "all_remaining_blocked");
    assert_eq!(payload["passes_executed"], 1);
    assert_eq!(payload["total_plans_applied"], 0);
    assert_eq!(payload["total_plans_rolled_back"], 1);
    assert_eq!(payload["total_files_modified"], 0);

    let passes = payload["passes"].as_array().expect("passes array");
    assert_eq!(passes.len(), 1);
    assert_eq!(passes[0]["planned"], 1);
    assert_eq!(passes[0]["applied"], 0);
    assert_eq!(passes[0]["rolled_back"], 1);
    assert_eq!(passes[0]["blocked_skipped"], 0);

    let after_bytes = fs::read(repo.path().join("src/lib.rs")).expect("read after bytes");
    assert_eq!(
        before_bytes, after_bytes,
        "rollback must restore exact original file bytes"
    );
}

#[test]
fn fixpoint_selective_verify_keeps_good_plan_and_blocks_failing_plan_across_passes() {
    let repo = TempRepo::new("selective-block", TWO_INDEPENDENT_PAIRS_LIB_RS);
    let repo_s = repo.path().to_str().expect("utf8 path");

    // Reject only edits that make `bad_beta` delegate to `bad_alpha`.
    let verify_cmd = "if grep -q 'bad_alpha(items' src/lib.rs; then exit 1; fi";
    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--verify-cmd",
        verify_cmd,
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse fixpoint JSON");
    assert_eq!(payload["fixpoint_status"], "all_remaining_blocked");
    assert_eq!(payload["passes_executed"], 2);
    assert_eq!(payload["total_plans_applied"], 1);
    assert_eq!(payload["total_plans_rolled_back"], 1);
    assert_eq!(payload["total_files_modified"], 1);

    let passes = payload["passes"].as_array().expect("passes array");
    assert_eq!(passes.len(), 2);
    assert_eq!(passes[0]["pass"], 1);
    assert_eq!(passes[0]["planned"], 2);
    assert_eq!(passes[0]["applied"], 1);
    assert_eq!(passes[0]["rolled_back"], 1);
    assert_eq!(passes[0]["blocked_skipped"], 0);

    assert_eq!(passes[1]["pass"], 2);
    assert_eq!(passes[1]["planned"], 1);
    assert_eq!(passes[1]["applied"], 0);
    assert_eq!(passes[1]["rolled_back"], 0);
    assert_eq!(passes[1]["blocked_skipped"], 1);

    let final_src = repo.read_lib();
    assert!(
        final_src.contains("good_alpha(raw_data, target_digest)"),
        "expected good_beta to delegate to good_alpha:\n{final_src}"
    );
    assert!(
        !final_src.contains("bad_alpha(items, min_val)"),
        "expected bad_beta rollback to remain untouched:\n{final_src}"
    );
}

#[test]
fn fixpoint_max_passes_cap_and_zero_rejection() {
    let repo = TempRepo::new("max-passes", CASCADING_LIB_RS);
    let repo_s = repo.path().to_str().expect("utf8 path");

    // `--max-passes 0` must fail closed.
    let zero_out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--max-passes",
        "0",
        repo_s,
    ]);
    assert!(!zero_out.status.success(), "{}", describe(&zero_out));

    // `--max-passes 1` must stop after Pass 1 with `max_passes_reached` even though Pass 2
    // would unlock `outer_two` -> `outer_one`.
    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--max-passes",
        "1",
        "--inline-private",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse fixpoint JSON");
    assert_eq!(payload["fixpoint_status"], "max_passes_reached");
    assert_eq!(payload["passes_executed"], 1);
    assert_eq!(payload["total_plans_applied"], 1);
    assert_eq!(payload["total_plans_rolled_back"], 0);
    assert_eq!(payload["total_files_modified"], 1);
    assert!(
        payload["final_clusters"].as_u64().unwrap() >= 1,
        "expected remaining unlocked cluster after max-passes 1: {payload}"
    );

    let after_pass_1 = repo.read_lib();
    assert!(
        !after_pass_1.contains("fn helper_b"),
        "pass 1 should have inlined helper_b:\n{after_pass_1}"
    );
    assert!(
        !after_pass_1.contains("outer_one(raw, tag)"),
        "pass 2 must not have executed under --max-passes 1:\n{after_pass_1}"
    );
}

#[test]
fn fixpoint_without_apply_fails_closed() {
    let repo = TempRepo::new("no-apply", SINGLE_PAIR_LIB_RS);
    let repo_s = repo.path().to_str().expect("utf8 path");

    for args in [
        &["--extract", "--fixpoint", repo_s][..],
        &["--fixpoint", repo_s][..],
    ] {
        let out = run_vein(args);
        assert!(!out.status.success(), "{}", describe(&out));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("--fixpoint requires --apply"),
            "unexpected stderr for {args:?}: {stderr}"
        );
    }
}

#[test]
fn fixpoint_human_output_and_already_converged_json_schema() {
    // 1. Human output on cascading repo
    let cascade = TempRepo::new("human", CASCADING_LIB_RS);
    let cascade_s = cascade.path().to_str().expect("utf8 path");
    let human_out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--inline-private",
        cascade_s,
    ]);
    assert!(human_out.status.success(), "{}", describe(&human_out));
    let stdout = String::from_utf8_lossy(&human_out.stdout);
    assert!(
        stdout.contains("=== FIXPOINT EXTRACTION SUMMARY ==="),
        "{stdout}"
    );
    assert!(
        stdout.contains(
            "status: converged | passes: 3 | applied: 2 | rolled-back: 0 | files-modified: 1"
        ),
        "{stdout}"
    );
    assert!(
        stdout.contains("pass 1: planned=1 applied=1 rolled_back=0 blocked_skipped=0"),
        "{stdout}"
    );
    assert!(
        stdout.contains("pass 2: planned=1 applied=1 rolled_back=0 blocked_skipped=0"),
        "{stdout}"
    );
    assert!(
        stdout.contains("pass 3: planned=0 applied=0 rolled_back=0 blocked_skipped=0"),
        "{stdout}"
    );

    // 2. Already-converged repo JSON schema check
    let clean = TempRepo::new("clean", CLEAN_NO_CLONES_LIB_RS);
    let clean_s = clean.path().to_str().expect("utf8 path");
    let json_out = run_vein(&["--extract", "--apply", "--fixpoint", "--json", clean_s]);
    assert!(json_out.status.success(), "{}", describe(&json_out));
    let payload: serde_json::Value =
        serde_json::from_slice(&json_out.stdout).expect("parse clean fixpoint JSON");
    assert_eq!(payload["mode"], "apply");
    assert_eq!(payload["fixpoint_status"], "converged");
    assert_eq!(payload["passes_executed"], 1);
    assert_eq!(payload["total_plans_applied"], 0);
    assert_eq!(payload["total_plans_rolled_back"], 0);
    assert_eq!(payload["total_files_modified"], 0);
    assert_eq!(payload["initial_clusters"], 0);
    assert_eq!(payload["final_clusters"], 0);
    assert_eq!(
        payload["initial_non_ws_bytes"],
        payload["final_non_ws_bytes"]
    );
    assert!(payload["report"].is_object());
    assert!(payload["plan"].is_object());
    assert!(payload["outcomes"].is_array());
    assert_eq!(payload["passes"].as_array().unwrap().len(), 1);
}

#[test]
fn fixpoint_cascading_converges_with_cache_enabled_no_stale_reads() {
    let repo = TempRepo::new("cache-fresh", CASCADING_LIB_RS);
    let cache_dir = repo.path().join(".xdg-cache");
    fs::create_dir_all(&cache_dir).expect("create cache dir");
    let repo_s = repo.path().to_str().expect("utf8 path");

    // Pre-warm the extraction cache with a normal scan, then run `--fixpoint` WITHOUT
    // `--no-cache` to verify pass > 1 always indexes freshly modified files.
    let warm = Command::new(env!("CARGO_BIN_EXE_vein"))
        .env("XDG_CACHE_HOME", &cache_dir)
        .args(["--json", repo_s])
        .output()
        .expect("warm cache");
    assert!(warm.status.success(), "{}", describe(&warm));

    let out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .env("XDG_CACHE_HOME", &cache_dir)
        .args([
            "--extract",
            "--apply",
            "--fixpoint",
            "--inline-private",
            "--json",
            repo_s,
        ])
        .output()
        .expect("run fixpoint with cache enabled");
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse cached fixpoint JSON");
    assert_eq!(payload["fixpoint_status"], "converged");
    assert_eq!(payload["passes_executed"], 3);
    assert_eq!(payload["total_plans_applied"], 2);
    assert_eq!(payload["final_clusters"], 0);
}

#[test]
fn fixpoint_parameterizes_copy_static_str_literal_inside_closure_and_converges_in_two_passes() {
    let src = r#"use std::path::Path;

pub fn has_unpkg_extension(path: &Path) -> bool {
    path.extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("unpkg"))
}

pub fn has_npkg_extension(path: &Path) -> bool {
    path.extension()
        .and_then(|s| s.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("npkg"))
}
"#;
    let repo = TempRepo::new("closure-str-lit", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--min-tokens",
        "10",
        "--extract",
        "--allow-additive",
        "--apply",
        "--fixpoint",
        "--parameterize",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse closure literal JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["passes_executed"], 2, "{payload}");
    assert_eq!(payload["total_plans_applied"], 1, "{payload}");
    assert_eq!(payload["total_plans_rolled_back"], 0, "{payload}");

    let final_src = repo.read_lib();
    assert!(
        final_src.contains("param_0: &'static str"),
        "expected shared helper with param_0: &'static str:\n{final_src}"
    );
    assert!(
        final_src.contains("ext.eq_ignore_ascii_case(param_0)"),
        "expected closure body to reference param_0:\n{final_src}"
    );
    assert!(
        final_src.contains("(\"unpkg\")") || final_src.contains(", \"unpkg\")"),
        "expected has_unpkg_extension call with \"unpkg\":\n{final_src}"
    );
    assert!(
        final_src.contains("(\"npkg\")") || final_src.contains(", \"npkg\")"),
        "expected has_npkg_extension call with \"npkg\":\n{final_src}"
    );
}

#[test]
fn fixpoint_parameterizes_move_closure_int_literals_with_and_without_semantic_and_compiles() {
    let src = r#"pub fn shift_suffixed_a(xs: &[u64]) -> Vec<u64> {
    xs.iter().copied().map(move |x| x + 10u64).collect()
}

pub fn shift_suffixed_b(ys: &[u64]) -> Vec<u64> {
    ys.iter().copied().map(move |y| y + 20u64).collect()
}

pub fn shift_inferred_a(xs: &[i32]) -> Vec<i32> {
    xs.iter().copied().map(move |x| x + 10).collect()
}

pub fn shift_inferred_b(ys: &[i32]) -> Vec<i32> {
    ys.iter().copied().map(move |y| y + 20).collect()
}
"#;
    let repo = TempRepo::new("move-closure-int", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--min-tokens",
        "10",
        "--extract",
        "--allow-additive",
        "--apply",
        "--fixpoint",
        "--parameterize",
        "--semantic",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse move closure JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["total_plans_applied"], 2, "{payload}");
    assert_eq!(payload["total_plans_rolled_back"], 0, "{payload}");

    let final_src = repo.read_lib();
    assert!(
        final_src.contains("param_0: u64") && final_src.contains("move |x| x + param_0"),
        "expected suffixed move closure helper:\n{final_src}"
    );
    assert!(
        final_src.contains("param_0: i32"),
        "expected --semantic-inferred move closure helper:\n{final_src}"
    );
}

#[test]
fn fixpoint_negative_controls_keep_pattern_array_len_const_macro_and_bare_fn_unrewritten() {
    let src = r#"pub fn match_pat_a(x: u32) -> u32 {
    match x {
        1 => x.wrapping_mul(3).wrapping_add(7),
        _ => x.wrapping_mul(5).wrapping_add(9),
    }
}

pub fn match_pat_b(y: u32) -> u32 {
    match y {
        2 => y.wrapping_mul(3).wrapping_add(7),
        _ => y.wrapping_mul(5).wrapping_add(9),
    }
}

pub fn array_len_a(fill: u8) -> usize {
    let buf = [fill; 4];
    buf.iter().map(|b| *b as usize).sum::<usize>()
}

pub fn array_len_b(fill: u8) -> usize {
    let buf = [fill; 8];
    buf.iter().map(|b| *b as usize).sum::<usize>()
}

pub fn const_item_a(x: u64) -> u64 {
    const TAG: u64 = 11u64;
    x.wrapping_mul(31).wrapping_add(TAG)
}

pub fn const_item_b(y: u64) -> u64 {
    const TAG: u64 = 22u64;
    y.wrapping_mul(31).wrapping_add(TAG)
}

pub fn macro_lit_a(x: usize) -> String {
    let n = x.wrapping_mul(3).wrapping_add(1);
    format!("foo-{n}")
}

pub fn macro_lit_b(y: usize) -> String {
    let m = y.wrapping_mul(3).wrapping_add(1);
    format!("bar-{m}")
}

pub fn bare_fn_a(flag: bool) -> fn() -> u8 {
    if flag {
        return move || 1u8;
    }
    move || 1u8
}

pub fn bare_fn_b(enabled: bool) -> fn() -> u8 {
    if enabled {
        return move || 2u8;
    }
    move || 2u8
}
"#;
    let repo = TempRepo::new("neg-controls", src);
    let repo_s = repo.path().to_str().expect("utf8 path");
    let before = repo.read_lib();

    let out = run_vein(&[
        "--min-tokens",
        "10",
        "--extract",
        "--allow-additive",
        "--apply",
        "--fixpoint",
        "--parameterize",
        "--semantic",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse negative controls JSON");
    assert_eq!(payload["total_plans_applied"], 0, "{payload}");
    assert_eq!(payload["total_plans_rolled_back"], 0, "{payload}");
    assert_eq!(
        before,
        repo.read_lib(),
        "negative controls must not be rewritten"
    );
}

#[test]
fn fixpoint_extract_blocks_widens_derived_locals_and_literal_divergent_blocks_with_verify() {
    let src = r#"pub fn scan_two_segments(tokens: &[u8]) -> usize {
    let mut idx = 0usize;
    while idx < tokens.len() {
        if tokens[idx] == b',' || tokens[idx] == b';' {
            break;
        }
        idx += 1;
    }
    let body_start = idx + 1;
    let mut body_end = body_start;
    while body_end < tokens.len() {
        if tokens[body_end] == b',' || tokens[body_end] == b';' {
            break;
        }
        body_end += 1;
    }
    body_end
}

pub fn collect_alpha_lines(items: &[&str], header: &str) -> Vec<String> {
    let mut out = Vec::<String>::new();
    if !header.is_empty() {
        out.push(header.to_ascii_uppercase());
    }
    for item in items {
        if item.starts_with("alpha:") && item.len() > 6 {
            out.push((*item).to_owned());
        }
    }
    out.sort();
    out.dedup();
    out
}

pub fn count_beta_lines(entries: &[&str], bonus: usize, scale: usize) -> usize {
    let mut buf = Vec::<String>::new();
    let baseline = bonus.wrapping_mul(scale).wrapping_add(13);
    for entry in entries {
        if entry.starts_with("beta:") && entry.len() > 6 {
            buf.push((*entry).to_owned());
        }
    }
    let chars: usize = buf.iter().map(|s| s.len()).sum();
    baseline.saturating_add(chars).saturating_add(buf.len())
}

pub fn macro_block_a(items: &[u64]) -> usize {
    let mut sum: usize = 0;
    for v in items {
        let _ = format!("a:{v}");
        sum += *v as usize;
    }
    sum
}

pub fn macro_block_b(vals: &[u64]) -> usize {
    let mut total: usize = 0;
    for w in vals {
        let _ = format!("b:{w}");
        total += *w as usize;
    }
    total
}
"#;
    let repo = TempRepo::new("extract-blocks-widened", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--min-tokens",
        "10",
        "--extract",
        "--allow-additive",
        "--extract-blocks",
        "--parameterize",
        "--apply",
        "--fixpoint",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse extract-blocks JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["total_plans_rolled_back"], 0, "{payload}");
    assert!(
        payload["total_plans_applied"].as_u64().unwrap() >= 2,
        "expected both derived-local and literal-divergent blocks to extract: {payload}"
    );

    let final_src = repo.read_lib();
    assert!(
        final_src.contains("fn scan_two_segments_block_shared(idx: &mut usize, tokens: &[u8])"),
        "expected derived-local while loop helper:\n{final_src}"
    );
    assert!(
        final_src.contains("while *idx < tokens.len()")
            && final_src.contains("tokens[*idx] == b','")
            && !final_src.contains("(*idx)"),
        "expected clean `*idx` derefs with zero unused_parens:\n{final_src}"
    );
    assert!(
        final_src.contains("fn collect_alpha_lines_block_shared(")
            && final_src.contains("param_0: &'static str")
            && final_src.contains("item.starts_with(param_0)"),
        "expected literal-parameterized sub-block helper:\n{final_src}"
    );
    // Negative control: macro-containing block must stay untouched.
    assert!(
        final_src.contains("format!(\"a:{v}\")") && final_src.contains("format!(\"b:{w}\")"),
        "macro-containing blocks must not be unsafely extracted:\n{final_src}"
    );

    // Real compiler gate under `-D warnings` must pass with 0 warnings (including unused_parens).
    let check = Command::new("cargo")
        .args(["check", "--manifest-path"])
        .arg(repo.path().join("Cargo.toml"))
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("run cargo check -D warnings");
    assert!(
        check.status.success(),
        "extracted crate must compile cleanly under -D warnings:\n{}\n--- src/lib.rs ---\n{final_src}",
        describe(&check)
    );
}

#[test]
fn fixpoint_extract_blocks_mut_ref_and_slice_vec_inference_compile_with_deny_warnings() {
    let src = r#"#![deny(warnings)]

pub fn scan_str_delimited(text: &str, pos: usize) -> usize {
    let bytes = text.as_bytes();
    let delim = bytes[pos];
    let mut idx = 0usize;
    while idx < bytes.len() {
        if bytes[idx] == delim || bytes[idx] == b';' {
            break;
        }
        idx += 1;
    }
    let next_start = idx + 1;
    let mut end = next_start;
    while end < bytes.len() {
        if bytes[end] == delim || bytes[end] == b';' {
            break;
        }
        end += 1;
    }
    end
}

pub fn count_vec_head_owned(buf: Vec<u8>, tag: &str) -> Vec<u64> {
    let slice = buf.as_slice();
    let head = buf[0];
    let mut hits = 0usize;
    let mut sum = 0u64;
    for b in slice {
        if *b == head {
            hits += 1;
            sum = sum.wrapping_add((*b as u64).wrapping_add(hits as u64));
        }
    }
    let mut result = Vec::new();
    if !tag.is_empty() {
        result.push(tag.len() as u64);
    }
    result.push(hits as u64);
    result.push(sum);
    result.sort();
    result.dedup();
    result
}

pub fn count_vec_head_ref(data: &Vec<u8>, bonus: usize, scale: usize) -> usize {
    let view = data.as_slice();
    let first = data.as_slice()[0];
    let mut total = 0usize;
    let mut acc = 0u64;
    let baseline = bonus.wrapping_mul(scale).wrapping_add(17);
    for byte in view {
        if *byte == first {
            total += 1;
            acc = acc.wrapping_add((*byte as u64).wrapping_add(total as u64));
        }
    }
    let adjusted = baseline.saturating_add(total).saturating_add(data.len());
    adjusted ^ (acc as usize)
}
"#;
    let repo = TempRepo::new("extract-blocks-deny-warnings", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--min-tokens",
        "10",
        "--extract",
        "--allow-additive",
        "--extract-blocks",
        "--parameterize",
        "--apply",
        "--fixpoint",
        "--verify",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));

    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse deny-warnings JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["total_plans_rolled_back"], 0, "{payload}");
    assert!(
        payload["total_plans_applied"].as_u64().unwrap() >= 2,
        "expected both as_bytes/index and as_slice/Vec-index block pairs to extract: {payload}"
    );

    let final_src = repo.read_lib();
    assert!(
        final_src.contains("fn scan_str_delimited_block_shared("),
        "expected str::as_bytes + bytes[pos] helper:\n{final_src}"
    );
    assert!(
        final_src.contains("fn count_vec_head_owned_block_shared("),
        "expected Vec::as_slice + buf[0] helper:\n{final_src}"
    );
    assert!(
        final_src.contains("while *idx < bytes.len()")
            && final_src.contains("bytes[*idx] == delim")
            && final_src.contains("*hits as u64")
            && final_src.contains("*sum = (*sum).wrapping_add(")
            && !final_src.contains("(*idx)")
            && !final_src.contains("(*hits)"),
        "expected context-aware deref rewriting with zero unused_parens:\n{final_src}"
    );

    let check = Command::new("cargo")
        .args(["check", "--manifest-path"])
        .arg(repo.path().join("Cargo.toml"))
        .env("RUSTFLAGS", "-D warnings")
        .output()
        .expect("run cargo check -D warnings");
    assert!(
        check.status.success(),
        "extracted crate with #![deny(warnings)] must compile cleanly under -D warnings:\n{}\n--- src/lib.rs ---\n{final_src}",
        describe(&check)
    );
}

/// Regression test for Bug 1: `--extract-traits` + `--min-tokens 12` under `--fixpoint`
/// on structs with identical 1-line getters MUST NEVER generate recursive `*_shared_1` /
/// `*_shared_2` wrapper towers and MUST converge cleanly in `<= 2` passes (even when
/// `--allow-additive` is enabled, proving the structural fix itself stops the tower).
#[test]
fn fixpoint_extract_traits_with_low_min_tokens_never_creates_wrapper_tower_on_getters() {
    let src = r#"pub struct HeaderA {
    pub count: u64,
    pub flags: u32,
}

pub struct HeaderB {
    pub count: u64,
    pub flags: u32,
}

impl HeaderA {
    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn flags_ref(&self) -> &u32 {
        &self.flags
    }
}

impl HeaderB {
    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn flags_ref(&self) -> &u32 {
        &self.flags
    }
}
"#;
    for extra in [&[][..], &["--allow-additive"][..]] {
        let repo = TempRepo::new("no-getter-tower", src);
        let repo_s = repo.path().to_str().expect("utf8 path");
        let mut args = vec![
            "--extract",
            "--apply",
            "--fixpoint",
            "--max-passes",
            "8",
            "--extract-traits",
            "--min-tokens",
            "12",
            "--json",
        ];
        args.extend_from_slice(extra);
        args.push(repo_s);

        let out = run_vein(&args);
        assert!(out.status.success(), "{}", describe(&out));
        let payload: serde_json::Value =
            serde_json::from_slice(&out.stdout).expect("parse getter tower JSON");
        assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
        assert!(
            payload["passes_executed"].as_u64().unwrap() <= 2,
            "expected convergence in <= 2 passes: {payload}"
        );
        let final_src = repo.read_lib();
        assert!(
            !final_src.contains("_shared_1") && !final_src.contains("_shared_2"),
            "must never create recursive wrapper towers:\n{final_src}"
        );
        assert_eq!(
            final_src, src,
            "trivial 1-line getters must not be rewritten into field helpers:\n{final_src}"
        );
    }
}

/// Regression test for Bug 2: net-additive 3-line block and short-getter/parameterized
/// extractions MUST be rejected by `--fixpoint` with zero byte bloat
/// (`final_non_ws_bytes <= initial_non_ws_bytes`).
#[test]
fn fixpoint_rejects_net_additive_small_block_and_param_extractions_with_zero_bloat() {
    let src = r#"pub fn scan_a(tokens: &[u8]) -> usize {
    let mut idx = 0usize;
    while idx < tokens.len() {
        if tokens[idx] == b',' {
            break;
        }
        idx += 1;
    }
    let mut end = idx + 1;
    while end < tokens.len() {
        if tokens[end] == b',' {
            break;
        }
        end += 1;
    }
    end
}

pub fn shift_a(xs: &[u64]) -> Vec<u64> {
    xs.iter().copied().map(move |x| x + 10u64).collect()
}

pub fn shift_b(ys: &[u64]) -> Vec<u64> {
    ys.iter().copied().map(move |y| y + 20u64).collect()
}
"#;
    let repo = TempRepo::new("no-net-bloat", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--extract-blocks",
        "--extract-traits",
        "--parameterize",
        "--min-tokens",
        "10",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));
    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse no-bloat JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["total_plans_applied"], 0, "{payload}");
    assert!(
        payload["final_non_ws_bytes"].as_u64().unwrap()
            <= payload["initial_non_ws_bytes"].as_u64().unwrap(),
        "fixpoint must never bloat non_ws_bytes: {payload}"
    );
    assert_eq!(repo.read_lib(), src);
}

/// Regression tests for Bug 3 & Bug 4:
/// - `--parameterize` MUST reject degenerate identity-function synthesis (`fn a() -> &'static str { "x" }`).
/// - `--extract-methods` MUST skip trivial constant-return predicates (`fn verified(&self) -> bool { false }`).
#[test]
fn fixpoint_rejects_degenerate_identity_parameterization_and_constant_method_delegation() {
    let src = r#"pub fn label_alpha() -> &'static str {
    "alpha"
}

pub fn label_beta() -> &'static str {
    "beta"
}

pub struct PolicyGate {
    _marker: u8,
}

impl PolicyGate {
    pub fn verified(&self) -> bool {
        false
    }

    pub fn admitted(&self) -> bool {
        false
    }
}
"#;
    let repo = TempRepo::new("no-identity-or-const-method", src);
    let repo_s = repo.path().to_str().expect("utf8 path");

    let out = run_vein(&[
        "--extract",
        "--apply",
        "--fixpoint",
        "--parameterize",
        "--extract-methods",
        "--allow-additive",
        "--min-tokens",
        "6",
        "--json",
        repo_s,
    ]);
    assert!(out.status.success(), "{}", describe(&out));
    let payload: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse identity/const JSON");
    assert_eq!(payload["fixpoint_status"], "converged", "{payload}");
    assert_eq!(payload["total_plans_applied"], 0, "{payload}");
    let final_src = repo.read_lib();
    assert!(!final_src.contains("label_alpha_shared"), "{final_src}");
    assert!(!final_src.contains("Self::verified"), "{final_src}");
    assert!(!final_src.contains("Self::admitted"), "{final_src}");
    assert_eq!(final_src, src);
}
