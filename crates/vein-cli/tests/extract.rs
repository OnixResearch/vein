use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

const SAME_FILE_EXACT: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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

const SAME_FILE_LITERAL_DIFF: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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
        return Err("missing".to_owned());
    }
    if total == 0 {
        return Err("blank".to_owned());
    }
    Ok(total.wrapping_add(target_digest.len()))
}
"#;

const FILE_A_EXACT: &str = r#"pub fn verify_digest_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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
"#;

const FILE_B_EXACT: &str = r#"pub fn check_hash_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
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

const MINIMAL_CARGO_TOML: &str = r#"[package]
name = "vein-fixture"
version = "0.1.0"
edition = "2024"
"#;

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "vein-extract-test-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn run_vein_json(args: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(["--json", "--no-cache"])
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "vein failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn dry_run_extract_does_not_modify_files_and_apply_verify_succeeds() {
    let root = TempRoot::new("same-file");
    let crate_dir = root.path().join("demo-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, SAME_FILE_EXACT);

    let crate_str = crate_dir.to_str().unwrap();

    // 1. Dry-run via `--fix` alias previews edit without touching disk
    let dry = run_vein_json(&["--fix", crate_str]);
    assert_eq!(dry["mode"], "dry-run");
    assert_eq!(dry["plan"]["actions"].as_array().unwrap().len(), 1);
    assert_eq!(dry["outcomes"][0]["status"], "dry-run");
    assert_eq!(fs::read_to_string(&lib_path).unwrap(), SAME_FILE_EXACT);

    // 2. Apply with real `cargo check --all-targets` verification
    let applied = run_vein_json(&["--extract", "--apply", "--verify", crate_str]);
    assert_eq!(applied["mode"], "apply");
    assert_eq!(applied["outcomes"][0]["status"], "applied");
    assert_eq!(applied["outcomes"][0]["verified"], true);

    let updated = fs::read_to_string(&lib_path).unwrap();
    assert!(updated.contains("verify_digest_alpha(raw_data, target_digest)"));
    assert_ne!(updated, SAME_FILE_EXACT);
}

#[test]
fn verify_failure_rolls_back_file_byte_for_byte() {
    let root = TempRoot::new("rollback");
    let crate_dir = root.path().join("rollback-crate");
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, SAME_FILE_EXACT);

    let crate_str = crate_dir.to_str().unwrap();
    let res = run_vein_json(&["--extract", "--apply", "--verify-cmd", "exit 1", crate_str]);
    assert_eq!(res["mode"], "apply");
    assert_eq!(res["outcomes"][0]["status"], "rolled-back");
    assert_eq!(fs::read_to_string(&lib_path).unwrap(), SAME_FILE_EXACT);
}

#[test]
fn cross_file_extract_to_module_compiles_with_cargo_check_and_rolls_back_new_file_on_failure() {
    let root = TempRoot::new("cross-file");
    let crate_dir = root.path().join("multi-file-crate");
    let lib_orig = "pub mod a;\npub mod b;\n";
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(&crate_dir.join("src/lib.rs"), lib_orig);
    write_file(&crate_dir.join("src/a.rs"), FILE_A_EXACT);
    write_file(&crate_dir.join("src/b.rs"), FILE_B_EXACT);

    let crate_str = crate_dir.to_str().unwrap();

    // 1. Failing verify command rolls back everything including deleting newly created src/vein_shared.rs
    let rolled = run_vein_json(&[
        "--extract",
        "--allow-additive",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify-cmd",
        "exit 1",
        crate_str,
    ]);
    assert_eq!(rolled["outcomes"][0]["status"], "rolled-back");
    assert!(!crate_dir.join("src/vein_shared.rs").exists());
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap(),
        lib_orig
    );
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/a.rs")).unwrap(),
        FILE_A_EXACT
    );
    assert_eq!(
        fs::read_to_string(crate_dir.join("src/b.rs")).unwrap(),
        FILE_B_EXACT
    );

    // 2. Real `--verify` (`cargo check --all-targets`) succeeds end-to-end
    let applied = run_vein_json(&[
        "--extract",
        "--allow-additive",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        crate_str,
    ]);
    assert_eq!(applied["outcomes"][0]["status"], "applied");
    assert_eq!(applied["outcomes"][0]["verified"], true);
    assert!(crate_dir.join("src/vein_shared.rs").exists());
    assert!(
        fs::read_to_string(crate_dir.join("src/lib.rs"))
            .unwrap()
            .contains("pub(crate) mod vein_shared;")
    );
    assert!(
        fs::read_to_string(crate_dir.join("src/a.rs"))
            .unwrap()
            .contains("crate::vein_shared::verify_digest_alpha(input_bytes, expected_hex)")
    );
    assert!(
        fs::read_to_string(crate_dir.join("src/b.rs"))
            .unwrap()
            .contains("crate::vein_shared::verify_digest_alpha(raw_data, target_digest)")
    );
}

#[test]
fn literal_divergence_emits_tier2_manual_plan_without_auto_edit() {
    let root = TempRoot::new("literal-plan");
    let crate_dir = root.path().join("plan-crate");
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, SAME_FILE_LITERAL_DIFF);

    let crate_str = crate_dir.to_str().unwrap();
    let res = run_vein_json(&["--extract", "--apply", crate_str]);
    assert!(res["plan"]["actions"].as_array().unwrap().is_empty());
    assert_eq!(res["plan"]["manual_plans"].as_array().unwrap().len(), 1);
    assert_eq!(
        res["plan"]["manual_plans"][0]["reason"]["reason"],
        "literal-divergence"
    );
    assert_eq!(
        fs::read_to_string(&lib_path).unwrap(),
        SAME_FILE_LITERAL_DIFF
    );
}

#[test]
fn multi_action_same_file_cluster_applies_sequentially_with_verify() {
    let root = TempRoot::new("cluster");
    let crate_dir = root.path().join("cluster-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let fn_gamma = r#"
pub fn sum_digest_gamma(slice: &[u8], hex_str: &str) -> Result<usize, String> {
    let mut sum = 0usize;
    for elem in slice {
        sum = sum.wrapping_add((*elem as usize).wrapping_mul(31));
    }
    if hex_str.is_empty() {
        return Err("empty".to_owned());
    }
    if sum == 0 {
        return Err("zero".to_owned());
    }
    Ok(sum.wrapping_add(hex_str.len()))
}
"#;
    let combined = format!("{SAME_FILE_EXACT}\n{fn_gamma}");
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, &combined);

    let crate_str = crate_dir.to_str().unwrap();
    let applied = run_vein_json(&["--extract", "--apply", "--verify", crate_str]);
    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 2);
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true)
    );

    let updated = fs::read_to_string(&lib_path).unwrap();
    assert!(updated.contains("verify_digest_alpha(raw_data, target_digest)"));
    assert!(updated.contains("verify_digest_alpha(slice, hex_str)"));
}

/// Finding #7: `fn b(a: u8)` delegating to `fn a` must not call its `u8` parameter.
#[test]
fn parameter_named_like_canonical_fn_delegates_via_self_path_and_compiles() {
    let root = TempRoot::new("param-shadow");
    let crate_dir = root.path().join("shadow-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let lib = r#"pub fn a(x: u8) -> u8 {
    let mut y = x;
    y = y.wrapping_add(1);
    y = y.wrapping_mul(3);
    y = y.rotate_left(2);
    y = y.wrapping_sub(7);
    if y > 100 {
        y = y.wrapping_div(2);
    }
    y
}

pub fn b(a: u8) -> u8 {
    let mut z = a;
    z = z.wrapping_add(1);
    z = z.wrapping_mul(3);
    z = z.rotate_left(2);
    z = z.wrapping_sub(7);
    if z > 100 {
        z = z.wrapping_div(2);
    }
    z
}
"#;
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, lib);

    let applied = run_vein_json(&[
        "--extract",
        "--apply",
        "--verify",
        "--min-tokens",
        "20",
        crate_dir.to_str().unwrap(),
    ]);
    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1, "{applied}");
    assert_eq!(outcomes[0]["status"], "applied", "{applied}");
    assert_eq!(outcomes[0]["verified"], true);
    let updated = fs::read_to_string(&lib_path).unwrap();
    assert!(
        updated.contains("pub fn b(a: u8) -> u8 {\n    self::a(a)\n}"),
        "{updated}"
    );
}

const PAIR_MAP: &str = r#"use std::collections::HashMap;

pub fn NAME(VAR: &[u8]) -> usize {
    let mut counts: HashMap<u8, usize> = HashMap::new();
    for b in VAR {
        *counts.entry(*b).or_insert(0) += 1;
    }
    let mut best = 0usize;
    for (_, n) in &counts {
        best = best.max(*n);
    }
    best.wrapping_add(counts.len())
}
"#;

const PAIR_READ: &str = r#"use std::io::Read;

pub fn NAME(VAR: &mut std::fs::File) -> usize {
    let mut bytes = Vec::new();
    let _ = VAR.read_to_end(&mut bytes);
    let mut total = 0usize;
    for b in &bytes {
        total = total.wrapping_add((*b as usize).wrapping_mul(17));
    }
    total.wrapping_add(bytes.len())
}
"#;

/// Findings #9 and #3: two clone pairs extracted into the same new module produce one
/// header, deduplicated imports (including the `Read` trait needed by `read_to_end`),
/// and compile under `cargo check`.
#[test]
fn two_extractions_into_one_new_module_compile_with_single_header_and_trait_import() {
    let root = TempRoot::new("shared-module");
    let crate_dir = root.path().join("shared-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(
        &crate_dir.join("src/lib.rs"),
        "pub mod a;\npub mod b;\npub mod c;\npub mod d;\n",
    );
    let fill =
        |template: &str, name: &str, var: &str| template.replace("NAME", name).replace("VAR", var);
    write_file(&crate_dir.join("src/a.rs"), &fill(PAIR_MAP, "mode_a", "xs"));
    write_file(&crate_dir.join("src/b.rs"), &fill(PAIR_MAP, "mode_b", "ys"));
    write_file(
        &crate_dir.join("src/c.rs"),
        &fill(PAIR_READ, "load_c", "file"),
    );
    write_file(
        &crate_dir.join("src/d.rs"),
        &fill(PAIR_READ, "load_d", "handle"),
    );

    let applied = run_vein_json(&[
        "--extract",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        "--min-tokens",
        "20",
        crate_dir.to_str().unwrap(),
    ]);
    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 2, "{applied}");
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true),
        "{applied}"
    );

    let shared = fs::read_to_string(crate_dir.join("src/vein_shared.rs")).unwrap();
    assert!(shared.starts_with("//! "), "{shared}");
    assert_eq!(shared.matches("//!").count(), 1, "{shared}");
    assert_eq!(
        shared.matches("use std::collections::HashMap;").count(),
        1,
        "{shared}"
    );
    assert_eq!(shared.matches("use std::io::Read;").count(), 1, "{shared}");
    assert!(shared.contains("pub(crate) fn mode_a("), "{shared}");
    assert!(shared.contains("pub(crate) fn load_c("), "{shared}");
    assert!(
        fs::read_to_string(crate_dir.join("src/d.rs"))
            .unwrap()
            .contains("crate::vein_shared::load_c(handle)")
    );
}

/// Round 2 Finding #1 & #2: dynamic format width captures (`{:w$}`) and `vec![Pair { a, b }; 3]`
/// shorthand struct fields with swapped locals must NEVER be auto-extracted.
#[test]
fn dynamic_format_width_and_vec_repeat_shorthand_swaps_are_not_auto_extracted() {
    let root = TempRoot::new("macro-soundness");
    let crate_dir = root.path().join("macro-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let lib = r#"#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub fn fmt_a(x: u32) -> String {
    let w = 4usize;
    let z = 8usize;
    let mut out = String::new();
    out.push_str(&format!("{:w$}", x));
    out.push_str(&format!("{:z$}", x));
    out
}

pub fn fmt_b(x: u32) -> String {
    let z = 4usize;
    let w = 8usize;
    let mut out = String::new();
    out.push_str(&format!("{:w$}", x));
    out.push_str(&format!("{:z$}", x));
    out
}

pub fn pairs_a(x: u32, y: u32) -> Vec<Pair> {
    let a = x.wrapping_add(1);
    let b = y.wrapping_add(2);
    let mut v = vec![Pair { a, b }; 3];
    v.push(Pair { a, b });
    v
}

pub fn pairs_b(x: u32, y: u32) -> Vec<Pair> {
    let b = x.wrapping_add(1);
    let a = y.wrapping_add(2);
    let mut v = vec![Pair { b, a }; 3];
    v.push(Pair { b, a });
    v
}
"#;
    let lib_path = crate_dir.join("src/lib.rs");
    write_file(&lib_path, lib);

    let res = run_vein_json(&[
        "--extract",
        "--apply",
        "--verify",
        "--min-tokens",
        "15",
        crate_dir.to_str().unwrap(),
    ]);
    assert!(
        res["plan"]["actions"].as_array().unwrap().is_empty(),
        "expected no auto-extractions, got: {res}"
    );
    assert_eq!(fs::read_to_string(&lib_path).unwrap(), lib);
}

/// Round 2 Findings #3, #4, #5: grouped vs flat `use` flattening, `use foo::{self as bar}`,
/// and inserting into an existing target module with multi-line `#![allow(...)]` + `/*! ... */`
/// + grouped `use` all compile cleanly under real `cargo check --all-targets`.
#[test]
fn flattened_uses_self_as_alias_and_multiline_existing_target_compile() {
    let root = TempRoot::new("import-hygiene");
    let crate_dir = root.path().join("import-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(
        &crate_dir.join("src/lib.rs"),
        "pub mod a;\npub mod b;\npub mod c;\npub mod d;\npub mod vein_shared;\n",
    );
    let existing_shared = r#"/*!
 * Existing shared helpers.
 */
// Leading comment before multi-line inner attribute
#![allow(
    dead_code,
)]
use std::collections::{BTreeMap, HashMap};

pub(crate) fn existing_helper() -> usize {
    let mut m: HashMap<u8, usize> = HashMap::new();
    m.insert(1, 2);
    m.len()
}
"#;
    write_file(&crate_dir.join("src/vein_shared.rs"), existing_shared);

    let pair1 = r#"use std::collections::{BTreeMap, HashMap};

pub fn NAME(VAR: &[u8]) -> usize {
    let mut hm: HashMap<u8, usize> = HashMap::new();
    let mut bm: BTreeMap<u8, usize> = BTreeMap::new();
    for b in VAR {
        *hm.entry(*b).or_insert(0) += 1;
        *bm.entry(*b).or_insert(0) += 2;
    }
    hm.len().wrapping_add(bm.len())
}
"#;
    let pair2 = r#"use std::collections::{self as col, hash_map};

pub fn NAME(VAR: &[u8]) -> usize {
    let mut out: col::BTreeSet<u8> = col::BTreeSet::new();
    for b in VAR {
        out.insert(b.wrapping_add(1));
    }
    out.len().wrapping_mul(3).wrapping_add(VAR.len())
}
"#;
    let fill = |t: &str, name: &str, var: &str| t.replace("NAME", name).replace("VAR", var);
    write_file(&crate_dir.join("src/a.rs"), &fill(pair1, "both_a", "xs"));
    write_file(&crate_dir.join("src/b.rs"), &fill(pair1, "both_b", "ys"));
    write_file(&crate_dir.join("src/c.rs"), &fill(pair2, "alias_c", "xs"));
    write_file(&crate_dir.join("src/d.rs"), &fill(pair2, "alias_d", "ys"));

    let applied = run_vein_json(&[
        "--extract",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        "--min-tokens",
        "15",
        crate_dir.to_str().unwrap(),
    ]);
    let outcomes = applied["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 2, "{applied}");
    assert!(
        outcomes
            .iter()
            .all(|o| o["status"] == "applied" && o["verified"] == true),
        "{applied}"
    );
    let shared = fs::read_to_string(crate_dir.join("src/vein_shared.rs")).unwrap();
    assert!(shared.contains("use std::collections as col;"), "{shared}");
    assert!(
        !shared.contains("std::collections::self as col"),
        "{shared}"
    );
    assert!(
        !shared.contains("use std::collections::HashMap;"),
        "{shared}"
    );
    assert!(
        !shared.contains("use std::collections::BTreeMap;"),
        "{shared}"
    );
}

/// Round 2 Finding #6: differing `where Tag: Check<T>` type heads across files (with no
/// method calls) must be rejected instead of producing `E0277`.
#[test]
fn cross_file_where_clause_conflict_is_rejected_without_broken_extract() {
    let root = TempRoot::new("where-conflict");
    let crate_dir = root.path().join("where-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(
        &crate_dir.join("src/lib.rs"),
        "pub mod m1;\npub mod m2;\npub mod a;\npub mod b;\n",
    );
    write_file(
        &crate_dir.join("src/m1.rs"),
        "pub trait Check<T> {}\npub struct Tag;\nimpl Check<u8> for Tag {}\n",
    );
    write_file(
        &crate_dir.join("src/m2.rs"),
        "use crate::m1::Check;\npub struct Tag;\nimpl Check<u16> for Tag {}\n",
    );
    write_file(
        &crate_dir.join("src/a.rs"),
        r#"use crate::m1::{Check, Tag};

pub fn eval_a<T>(_x: T) -> usize
where
    Tag: Check<T>,
{
    let mut acc = 1usize;
    acc = acc + 2;
    acc = acc * 3;
    acc = acc + 4;
    acc = acc * 5;
    acc
}
"#,
    );
    write_file(
        &crate_dir.join("src/b.rs"),
        r#"use crate::m1::Check;
use crate::m2::Tag;

pub fn eval_b<T>(_y: T) -> usize
where
    Tag: Check<T>,
{
    let mut total = 1usize;
    total = total + 2;
    total = total * 3;
    total = total + 4;
    total = total * 5;
    total
}
"#,
    );

    let res = run_vein_json(&[
        "--extract",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        "--min-tokens",
        "15",
        crate_dir.to_str().unwrap(),
    ]);
    assert!(
        res["plan"]["actions"].as_array().unwrap().is_empty(),
        "expected manual plan for conflicting `where` Tag, got: {res}"
    );
    assert!(!crate_dir.join("src/vein_shared.rs").exists());
}

/// Regression test for Bug 5: passing sibling crate directories (`crates/a crates/b`)
/// from a single Cargo workspace to `--cross-crate --extract` must resolve their common
/// enclosing workspace root and recognize them as same-workspace cross-crate clones.
#[test]
fn cross_crate_extract_resolves_enclosing_workspace_when_given_sibling_crate_dirs() {
    let root = TempRoot::new("ws-sibling-args");
    let ws = root.path().join("demo-ws");
    write_file(
        &ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/shared\", \"crates/alpha\", \"crates/beta\"]\nresolver = \"2\"\n",
    );
    write_file(
        &ws.join("crates/shared/Cargo.toml"),
        "[package]\nname = \"demo_shared\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &ws.join("crates/shared/src/lib.rs"),
        "pub const VERSION: u32 = 1;\n",
    );
    write_file(
        &ws.join("crates/alpha/Cargo.toml"),
        "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndemo_shared = { path = \"../shared\" }\n",
    );
    write_file(
        &ws.join("crates/beta/Cargo.toml"),
        "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndemo_shared = { path = \"../shared\" }\n",
    );
    // Large enough body so cross-crate extraction strictly shrinks non-whitespace bytes
    // without needing `--allow-additive`.
    let body = |fn_name: &str, bytes_var: &str, tag_var: &str| {
        format!(
            r#"pub fn {fn_name}({bytes_var}: &[u8], {tag_var}: &str) -> Result<u64, String> {{
    if {tag_var}.is_empty() {{
        return Err("missing tag".to_owned());
    }}
    let mut acc: u64 = 0xcbf2_9ce4_8422_2325;
    for b in {bytes_var} {{
        acc ^= u64::from(*b);
        acc = acc.wrapping_mul(0x0100_0000_01b3);
        acc ^= acc >> 17;
    }}
    for b in {tag_var}.as_bytes() {{
        acc ^= u64::from(*b);
        acc = acc.wrapping_mul(0x0100_0000_01b3);
        acc ^= acc >> 13;
    }}
    if acc == 0 {{
        return Err("zero digest".to_owned());
    }}
    let folded = acc.rotate_left(7).wrapping_add({bytes_var}.len() as u64);
    Ok(folded ^ ({tag_var}.len() as u64).wrapping_mul(31))
}}
"#
        )
    };
    write_file(
        &ws.join("crates/alpha/src/lib.rs"),
        &body("digest_alpha", "input_bytes", "label"),
    );
    write_file(
        &ws.join("crates/beta/src/lib.rs"),
        &body("digest_beta", "raw_payload", "domain"),
    );

    let alpha_dir = ws.join("crates/alpha");
    let beta_dir = ws.join("crates/beta");
    let res = run_vein_json(&[
        "--cross-crate",
        "--extract",
        "--apply",
        "--verify",
        "--min-tokens",
        "20",
        alpha_dir.to_str().unwrap(),
        beta_dir.to_str().unwrap(),
    ]);
    let actions = res["plan"]["actions"].as_array().unwrap();
    assert_eq!(
        actions.len(),
        1,
        "expected 1 cross-crate auto action, got: {res}"
    );
    assert_eq!(actions[0]["kind"], "cross-crate-extract", "{res}");
    assert_eq!(res["outcomes"][0]["status"], "applied", "{res}");
    assert_eq!(res["outcomes"][0]["verified"], true, "{res}");

    let shared_mod = fs::read_to_string(ws.join("crates/shared/src/vein_shared.rs")).unwrap();
    assert!(shared_mod.contains("pub fn digest_alpha("), "{shared_mod}");
    let alpha_after = fs::read_to_string(ws.join("crates/alpha/src/lib.rs")).unwrap();
    let beta_after = fs::read_to_string(ws.join("crates/beta/src/lib.rs")).unwrap();
    assert!(
        alpha_after.contains("::demo_shared::vein_shared::digest_alpha("),
        "{alpha_after}"
    );
    assert!(
        beta_after.contains("::demo_shared::vein_shared::digest_alpha("),
        "{beta_after}"
    );
}
