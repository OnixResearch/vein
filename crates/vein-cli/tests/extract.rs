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
        .arg("--json")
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
    let res = run_vein_json(&[
        "--extract",
        "--apply",
        "--verify-cmd",
        "exit 1",
        crate_str,
    ]);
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
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify-cmd",
        "exit 1",
        crate_str,
    ]);
    assert_eq!(rolled["outcomes"][0]["status"], "rolled-back");
    assert!(!crate_dir.join("src/vein_shared.rs").exists());
    assert_eq!(fs::read_to_string(crate_dir.join("src/lib.rs")).unwrap(), lib_orig);
    assert_eq!(fs::read_to_string(crate_dir.join("src/a.rs")).unwrap(), FILE_A_EXACT);
    assert_eq!(fs::read_to_string(crate_dir.join("src/b.rs")).unwrap(), FILE_B_EXACT);

    // 2. Real `--verify` (`cargo check --all-targets`) succeeds end-to-end
    let applied = run_vein_json(&[
        "--extract",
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
    assert!(outcomes.iter().all(|o| o["status"] == "applied" && o["verified"] == true));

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
    let fill = |template: &str, name: &str, var: &str| {
        template.replace("NAME", name).replace("VAR", var)
    };
    write_file(&crate_dir.join("src/a.rs"), &fill(PAIR_MAP, "mode_a", "xs"));
    write_file(&crate_dir.join("src/b.rs"), &fill(PAIR_MAP, "mode_b", "ys"));
    write_file(&crate_dir.join("src/c.rs"), &fill(PAIR_READ, "load_c", "file"));
    write_file(&crate_dir.join("src/d.rs"), &fill(PAIR_READ, "load_d", "handle"));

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
    assert_eq!(shared.matches("use std::collections::HashMap;").count(), 1, "{shared}");
    assert_eq!(shared.matches("use std::io::Read;").count(), 1, "{shared}");
    assert!(shared.contains("pub(crate) fn mode_a("), "{shared}");
    assert!(shared.contains("pub(crate) fn load_c("), "{shared}");
    assert!(
        fs::read_to_string(crate_dir.join("src/d.rs"))
            .unwrap()
            .contains("crate::vein_shared::load_c(handle)")
    );
}
