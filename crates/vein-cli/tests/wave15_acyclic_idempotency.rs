//! End-to-end Wave 15 CLI tests: Rust & Nickel 2-pass idempotency, Rust intra-file &
//! same-impl call-graph delegation-cycle prevention, and Rust cross-crate dependency-cycle
//! rejection.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::Value;

const MINIMAL_CARGO_TOML: &str = r#"[package]
name = "vein-wave15-fixture"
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
            "vein-wave15-{label}-{}-{nanos}",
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

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

fn run_vein_json(args: &[&str]) -> Value {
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

fn run_cargo_test(dir: &Path) {
    let target_dir = dir.join("target-test");
    let output = Command::new("cargo")
        .arg("test")
        .current_dir(dir)
        .env("CARGO_TARGET_DIR", &target_dir)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "cargo test failed in {}:\nstdout:\n{}\nstderr:\n{}",
        dir.display(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn nickel_available() -> bool {
    Command::new("nickel")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

// ---------------------------------------------------------------------------
// 1. Rust 2-pass idempotency (--extract --parameterize --extract-to --apply --verify)
// ---------------------------------------------------------------------------

#[test]
fn rust_two_pass_parameterize_extract_to_is_idempotent() {
    let root = TempRoot::new("rust-2pass");
    let crate_dir = root.path().join("idempotent-crate");
    write_file(&crate_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    write_file(
        &crate_dir.join("src/lib.rs"),
        "pub mod alpha;\npub mod beta;\n",
    );

    // Generic signatures ensure even the Pass-1 delegating wrappers stay well above
    // `--min-tokens 15`, actively exercising the terminal-delegation / Lyapunov guard on Pass 2.
    let alpha_rs = r#"use std::collections::BTreeMap;

pub fn merge_alpha<K: Ord + Clone, V: Clone>(
    lhs: &BTreeMap<K, V>,
    rhs: &BTreeMap<K, V>,
    limit: usize,
) -> BTreeMap<K, V> {
    let mut out = lhs.clone();
    for (k, v) in rhs {
        if out.len() >= limit.saturating_add(16usize) {
            break;
        }
        out.insert(k.clone(), v.clone());
    }
    if out.len() > 64usize {
        let _ = out.len().wrapping_mul(3usize);
    }
    out
}
"#;
    let beta_rs = r#"use std::collections::BTreeMap;

pub fn merge_beta<K: Ord + Clone, V: Clone>(
    left_map: &BTreeMap<K, V>,
    right_map: &BTreeMap<K, V>,
    cap: usize,
) -> BTreeMap<K, V> {
    let mut acc = left_map.clone();
    for (key, val) in right_map {
        if acc.len() >= cap.saturating_add(32usize) {
            break;
        }
        acc.insert(key.clone(), val.clone());
    }
    if acc.len() > 128usize {
        let _ = acc.len().wrapping_mul(3usize);
    }
    acc
}
"#;
    write_file(&crate_dir.join("src/alpha.rs"), alpha_rs);
    write_file(&crate_dir.join("src/beta.rs"), beta_rs);

    let crate_str = crate_dir.to_str().unwrap();

    // Pass 1: extract + parameterize + verify with real `cargo check --all-targets`.
    let pass1 = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--allow-additive",
        "--parameterize",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        crate_str,
    ]);
    assert_eq!(pass1["mode"], "apply", "{pass1}");
    assert_eq!(
        pass1["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass1}"
    );
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    let shared_after_1 = read(&crate_dir.join("src/vein_shared.rs"));
    let alpha_after_1 = read(&crate_dir.join("src/alpha.rs"));
    let beta_after_1 = read(&crate_dir.join("src/beta.rs"));
    assert!(
        shared_after_1.contains("pub(crate) fn merge_alpha_shared"),
        "{shared_after_1}"
    );
    assert!(
        alpha_after_1.contains("crate::vein_shared::merge_alpha_shared::<K, V>("),
        "{alpha_after_1}"
    );
    assert!(
        beta_after_1.contains("crate::vein_shared::merge_alpha_shared::<K, V>("),
        "{beta_after_1}"
    );

    // Pass 2: running the exact same command MUST produce 0 actions and leave files unchanged.
    let pass2 = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--allow-additive",
        "--parameterize",
        "--extract-to",
        "src/vein_shared.rs",
        "--apply",
        "--verify",
        crate_str,
    ]);
    assert!(
        pass2["plan"]["actions"].as_array().unwrap().is_empty(),
        "Pass 2 must be idempotent (0 actions), got:\n{pass2}"
    );
    assert_eq!(read(&crate_dir.join("src/vein_shared.rs")), shared_after_1);
    assert_eq!(read(&crate_dir.join("src/alpha.rs")), alpha_after_1);
    assert_eq!(read(&crate_dir.join("src/beta.rs")), beta_after_1);
}

// ---------------------------------------------------------------------------
// 2. Rust same-file call-graph cycle prevention (flip OR fail-closed)
// ---------------------------------------------------------------------------

#[test]
fn rust_same_file_call_graph_prevents_mutual_recursion() {
    // Subtest A: `alpha` calls `self::beta` (so `alpha -> beta`, `beta` does NOT reach `alpha`).
    // Vein must flip direction (`alpha -> beta`) instead of creating `beta -> alpha -> beta`.
    let root = TempRoot::new("rust-cycle");
    let flip_dir = root.path().join("flip-crate");
    write_file(&flip_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let flip_lib = r#"pub fn alpha(x: u32) -> u32 {
    if x == 0 {
        return 1;
    }
    let mut acc = x.wrapping_mul(31);
    acc = acc.wrapping_add(7);
    let sub = self::beta(x - 1);
    acc.wrapping_add(sub).wrapping_add(x)
}

pub fn beta(n: u32) -> u32 {
    if n == 0 {
        return 1;
    }
    let mut total = n.wrapping_mul(31);
    total = total.wrapping_add(7);
    let sub = self::beta(n - 1);
    total.wrapping_add(sub).wrapping_add(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_and_beta_terminate_without_mutual_recursion() {
        assert_eq!(alpha(5), beta(5));
        assert_eq!(alpha(0), 1);
    }
}
"#;
    write_file(&flip_dir.join("src/lib.rs"), flip_lib);

    let applied = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--apply",
        "--verify",
        flip_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        applied["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{applied}"
    );
    assert_eq!(applied["outcomes"][0]["status"], "applied", "{applied}");
    assert_eq!(applied["outcomes"][0]["verified"], true, "{applied}");
    let updated = read(&flip_dir.join("src/lib.rs"));
    assert!(
        updated.contains("pub fn alpha(x: u32) -> u32 {\n    self::beta(x)\n}"),
        "expected flipped delegation alpha -> beta:\n{updated}"
    );
    assert!(
        !updated.contains("self::alpha"),
        "must never delegate beta -> alpha:\n{updated}"
    );
    // Run `cargo test` to prove termination at runtime (zero stack overflow / cycle).
    run_cargo_test(&flip_dir);

    // Subtest B: mutual reachability through `dispatch` (`alpha -> dispatch -> beta` AND
    // `beta -> dispatch -> alpha`): Vein must fail closed to a ManualExtractionPlan.
    let mutual_dir = root.path().join("mutual-crate");
    write_file(&mutual_dir.join("Cargo.toml"), MINIMAL_CARGO_TOML);
    let mutual_lib = r#"pub fn alpha(x: u32) -> u32 {
    let mut acc = x.wrapping_mul(31);
    for i in 0..4u32 {
        acc = acc.wrapping_add(i).wrapping_mul(3);
    }
    if acc == 0 {
        return 1;
    }
    dispatch(acc)
}

pub fn beta(n: u32) -> u32 {
    let mut total = n.wrapping_mul(31);
    for j in 0..4u32 {
        total = total.wrapping_add(j).wrapping_mul(3);
    }
    if total == 0 {
        return 1;
    }
    dispatch(total)
}

fn dispatch(v: u32) -> u32 {
    if v > 10_000 {
        alpha(v % 5).wrapping_add(beta(v % 3))
    } else {
        v
    }
}
"#;
    write_file(&mutual_dir.join("src/lib.rs"), mutual_lib);

    let mutual = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--apply",
        "--verify",
        mutual_dir.to_str().unwrap(),
    ]);
    assert!(
        mutual["plan"]["actions"].as_array().unwrap().is_empty(),
        "mutually reachable pair must emit 0 actions:\n{mutual}"
    );
    let manual_plans = mutual["plan"]["manual_plans"].as_array().unwrap();
    assert!(
        manual_plans.iter().any(|p| {
            let detail = p["reason"]["detail"].as_str().unwrap_or("");
            detail.contains("mutual-recursion") && detail.contains("cycle")
        }),
        "expected manual plan mentioning mutual-recursion / cycle:\n{mutual}"
    );
    assert_eq!(read(&mutual_dir.join("src/lib.rs")), mutual_lib);
}

// ---------------------------------------------------------------------------
// 3. Rust cross-crate cycle rejection (A depends on B => never add B -> A)
// ---------------------------------------------------------------------------

#[test]
fn rust_cross_crate_extraction_never_creates_dependency_cycle() {
    let root = TempRoot::new("cross-crate-acyclic");
    let ws = root.path().join("workspace");

    write_file(
        &ws.join("Cargo.toml"),
        r#"[workspace]
members = ["crates/crate_a", "crates/crate_b"]
resolver = "2"
"#,
    );
    // `crate_a` ALREADY depends on `crate_b` (and sorts lexicographically before `crate_b`).
    write_file(
        &ws.join("crates/crate_a/Cargo.toml"),
        r#"[package]
name = "crate_a"
version = "0.1.0"
edition = "2024"

[dependencies]
crate_b = { path = "../crate_b" }
"#,
    );
    write_file(
        &ws.join("crates/crate_b/Cargo.toml"),
        r#"[package]
name = "crate_b"
version = "0.1.0"
edition = "2024"
"#,
    );

    let fn_a = r#"pub fn checksum_alpha(input_bytes: &[u8], expected_hex: &str) -> Result<usize, String> {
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
    let fn_b = r#"pub fn checksum_beta(raw_data: &[u8], target_digest: &str) -> Result<usize, String> {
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
    write_file(&ws.join("crates/crate_a/src/lib.rs"), fn_a);
    write_file(&ws.join("crates/crate_b/src/lib.rs"), fn_b);

    let ws_str = ws.to_str().unwrap();
    let pass1 = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--allow-additive",
        "--cross-crate",
        "--apply",
        "--verify",
        ws_str,
    ]);
    assert_eq!(pass1["mode"], "apply", "{pass1}");
    assert_eq!(
        pass1["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass1}"
    );
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    // Must extract into `crate_b` (keeping A -> B acyclic), NEVER adding `crate_b -> crate_a`.
    let crate_b_toml = read(&ws.join("crates/crate_b/Cargo.toml"));
    assert!(
        !crate_b_toml.contains("crate_a"),
        "extraction must never add reverse edge crate_b -> crate_a:\n{crate_b_toml}"
    );
    assert!(
        ws.join("crates/crate_b/src/vein_shared.rs").exists(),
        "expected shared helper in dependency crate_b"
    );
    assert!(
        !ws.join("crates/crate_a/src/vein_shared.rs").exists(),
        "must not extract into dependent crate_a"
    );
    let crate_a_lib = read(&ws.join("crates/crate_a/src/lib.rs"));
    assert!(
        crate_a_lib.contains("::crate_b::vein_shared::"),
        "expected crate_a to call crate_b::vein_shared:\n{crate_a_lib}"
    );

    // Pass 2 must be strictly idempotent (0 actions).
    let pass2 = run_vein_json(&[
        "--min-tokens",
        "15",
        "--extract",
        "--allow-additive",
        "--cross-crate",
        "--apply",
        "--verify",
        ws_str,
    ]);
    assert!(
        pass2["plan"]["actions"].as_array().unwrap().is_empty(),
        "cross-crate Pass 2 must emit 0 actions:\n{pass2}"
    );
}

// ---------------------------------------------------------------------------
// 4. Nickel 2-pass idempotency (--extract-nickel workflows/shared.ncl --apply)
// ---------------------------------------------------------------------------

#[test]
fn nickel_two_pass_extraction_is_idempotent() {
    let root = TempRoot::new("nickel-2pass");
    let repo = root.path().join("flows");

    let contracts = r#"let Port = { id | Number, label | String, type_tag | String } in
let Edge = { source | Number, target | Number } in
let Node = { id | Number, inputs | Array Port } in
"#;
    let flow_a = format!(
        "# Flow A\n{contracts}{{\n  nodes | Array Node = [{{ id = 1, inputs = [{{ id = 7, label = \"in\", type_tag = \"str\" }}] }}],\n  edges | Array Edge = [{{ source = 1, target = 2 }}],\n}}\n"
    );
    let flow_b = format!(
        "# Flow B\n{contracts}{{\n  nodes | Array Node = [],\n  edges | Array Edge = [{{ source = 2, target = 3 }}],\n}}\n"
    );
    write_file(&repo.join("workflows/a.ncl"), &flow_a);
    write_file(&repo.join("workflows/b.ncl"), &flow_b);

    let repo_arg = repo.to_str().unwrap();
    let verify_cmd = if nickel_available() {
        "nickel export workflows/a.ncl >/dev/null && nickel export workflows/b.ncl >/dev/null"
    } else {
        "grep -q 'Port = ' workflows/shared.ncl && grep -q 'shared.ncl\").Node' workflows/a.ncl"
    };

    // Pass 1: apply Nickel extraction.
    let pass1 = run_vein_json(&[
        "--extract-nickel",
        "workflows/shared.ncl",
        "--apply",
        "--verify-cmd",
        verify_cmd,
        repo_arg,
    ]);
    assert_eq!(pass1["mode"], "apply", "{pass1}");
    assert_eq!(
        pass1["plan"]["actions"].as_array().unwrap().len(),
        1,
        "{pass1}"
    );
    assert_eq!(pass1["outcomes"][0]["status"], "applied", "{pass1}");
    assert_eq!(pass1["outcomes"][0]["verified"], true, "{pass1}");

    let shared_after_1 = read(&repo.join("workflows/shared.ncl"));
    let a_after_1 = read(&repo.join("workflows/a.ncl"));
    let b_after_1 = read(&repo.join("workflows/b.ncl"));
    assert!(shared_after_1.contains("Port = "), "{shared_after_1}");
    assert!(a_after_1.contains("import \"./shared.ncl\""), "{a_after_1}");
    assert!(b_after_1.contains("import \"./shared.ncl\""), "{b_after_1}");

    // Pass 2: running the exact same command MUST produce 0 actions and leave files unchanged.
    let pass2 = run_vein_json(&[
        "--extract-nickel",
        "workflows/shared.ncl",
        "--apply",
        "--verify-cmd",
        verify_cmd,
        repo_arg,
    ]);
    assert!(
        pass2["plan"]["actions"].as_array().unwrap().is_empty(),
        "Nickel Pass 2 must be idempotent (0 actions):\n{pass2}"
    );
    assert!(
        pass2["plan"]["manual_plans"].as_array().unwrap().is_empty(),
        "Nickel Pass 2 must emit 0 manual plans:\n{pass2}"
    );
    assert_eq!(read(&repo.join("workflows/shared.ncl")), shared_after_1);
    assert_eq!(read(&repo.join("workflows/a.ncl")), a_after_1);
    assert_eq!(read(&repo.join("workflows/b.ncl")), b_after_1);
}
