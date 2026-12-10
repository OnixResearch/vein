//! End-to-end Wave 9 integration tests:
//! - Test 1 (Upgrade A): `--deps direct --extract --delegate-deps --apply --verify`
//!   mechanically delegates publicly reachable `src/lib.rs`, nested `pub mod`, and
//!   `pub use` re-exported dependency functions, leaves private-mod duplicates as Tier 2
//!   manual plans, keeps the dependency crate byte-for-byte untouched, and passes real
//!   `cargo check --all-targets`.
//! - Test 2 (Upgrade B1): `#![no_std]` cross-crate extraction rewrites `std::cmp::Ordering`
//!   to `core::cmp::Ordering`, rejects `std::path::PathBuf` cleanly into Tier 2, and passes
//!   real `cargo check --all-targets`.
//! - Test 3 (Upgrade B2): Cross-file (`--extract-to`) and cross-crate (`--cross-crate`)
//!   `--parameterize --semantic --apply --verify` lift unsuffixed numeric literals into
//!   parameters and pass real `cargo check --all-targets`.
//! - Test 4 (Upgrade C): `--plan-shared-libs --emit-extract-dag <DIR>` emits
//!   `extract-plan.ncl`, `manifest.json`, compilable `libs/<slug>` crate (verified with
//!   real `cargo test --all-targets`), per-consumer `edits.json` + `changes.diff`, and
//!   passes real `lattice import --check` when `lattice` is available on `PATH`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::Value;

static TEST_NONCE: AtomicU64 = AtomicU64::new(0);

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let seq = TEST_NONCE.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-wave9-{label}-{}-{nanos}-{seq}",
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

fn run_vein(cache_home: &Path, target_dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .env("XDG_CACHE_HOME", cache_home)
        .env("CARGO_TARGET_DIR", target_dir)
        .args(args)
        .output()
        .unwrap()
}

fn run_cargo(dir: &Path, target_dir: &Path, args: &[&str]) -> Output {
    Command::new("cargo")
        .env("CARGO_TARGET_DIR", target_dir)
        .current_dir(dir)
        .args(args)
        .output()
        .unwrap()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn snapshot_tree(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fn walk(base: &Path, dir: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
        for entry in fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if path.is_dir() {
                walk(base, &path, out);
            } else {
                let rel = path.strip_prefix(base).unwrap().to_path_buf();
                out.insert(rel, fs::read(&path).unwrap());
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(root, root, &mut out);
    out
}

// ============================================================================
// Test 1: Upgrade A — Tier 1 DelegateToDependency (`--delegate-deps`)
// ============================================================================

#[test]
fn upgrade_a_delegate_deps_rewrites_reachable_pub_fns_and_protects_dep_crate() {
    let root = TempRoot::new("upgrade-a");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let dep_dir = root.0.join("dep-crate");
    let app_dir = root.0.join("app");

    write_file(
        &dep_dir.join("Cargo.toml"),
        "[package]\nname = \"dep-crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n",
    );
    write_file(
        &dep_dir.join("src/lib.rs"),
        r#"pub mod sub;
mod internal;
mod hidden;

pub use internal::reexported_score;

pub fn root_hash_bytes(input: &[u8], salt: u64) -> Result<u64, String> {
    if input.is_empty() {
        return Err("empty input".to_owned());
    }
    let mut acc = salt.wrapping_add(0x9e37_79b9);
    for (idx, b) in input.iter().enumerate() {
        let lane = (*b as u64).wrapping_mul(31).wrapping_add(idx as u64);
        acc = acc.rotate_left(5) ^ lane;
        if acc.is_multiple_of(7) {
            acc = acc.wrapping_add(13);
        }
    }
    Ok(acc)
}

pub fn keep_hidden_used(v: &[i64], bias: i64) -> i64 {
    hidden::hidden_mix(v, bias)
}
"#,
    );
    write_file(&dep_dir.join("src/sub/mod.rs"), "pub mod leaf;\n");
    write_file(
        &dep_dir.join("src/sub/leaf.rs"),
        r#"pub fn nested_checksum(chunks: &[u32], seed: u32) -> u32 {
    let mut h = seed ^ 0x1234_5678;
    for c in chunks {
        let mixed = c.wrapping_mul(0x45d9_f3b).rotate_right(3);
        h = h.wrapping_add(mixed);
        if h & 1 == 0 {
            h ^= 0xa5a5_5a5a;
        }
    }
    h
}
"#,
    );
    write_file(
        &dep_dir.join("src/internal.rs"),
        r#"pub fn reexported_score(samples: &[u64], limit: u64) -> Result<u64, String> {
    if limit == 0 {
        return Err("zero limit".to_owned());
    }
    let mut best = 0u64;
    for s in samples {
        let candidate = s.wrapping_mul(29).wrapping_add(3) % limit;
        if candidate > best {
            best = candidate;
        }
    }
    Ok(best.wrapping_add(samples.len() as u64))
}
"#,
    );
    write_file(
        &dep_dir.join("src/hidden.rs"),
        r#"pub fn hidden_mix(values: &[i64], bias: i64) -> i64 {
    let mut total = bias.wrapping_mul(3);
    for v in values {
        let step = v.wrapping_add(17).wrapping_mul(11);
        if step > 0 {
            total = total.wrapping_add(step);
        } else {
            total = total.wrapping_sub(step.wrapping_neg());
        }
    }
    total ^ 0x55aa
}
"#,
    );

    write_file(
        &app_dir.join("Cargo.toml"),
        &format!(
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ndep-crate = {{ path = \"{}\" }}\n",
            dep_dir.display()
        ),
    );
    write_file(
        &app_dir.join("src/lib.rs"),
        r#"pub fn local_root_hash(data: &[u8], seed: u64) -> Result<u64, String> {
    if data.is_empty() {
        return Err("empty input".to_owned());
    }
    let mut state = seed.wrapping_add(0x9e37_79b9);
    for (i, byte) in data.iter().enumerate() {
        let lane = (*byte as u64).wrapping_mul(31).wrapping_add(i as u64);
        state = state.rotate_left(5) ^ lane;
        if state.is_multiple_of(7) {
            state = state.wrapping_add(13);
        }
    }
    Ok(state)
}

pub fn local_nested_checksum(words: &[u32], init: u32) -> u32 {
    let mut acc = init ^ 0x1234_5678;
    for w in words {
        let mixed = w.wrapping_mul(0x45d9_f3b).rotate_right(3);
        acc = acc.wrapping_add(mixed);
        if acc & 1 == 0 {
            acc ^= 0xa5a5_5a5a;
        }
    }
    acc
}

pub fn local_reexported_score(items: &[u64], cap: u64) -> Result<u64, String> {
    if cap == 0 {
        return Err("zero limit".to_owned());
    }
    let mut top = 0u64;
    for item in items {
        let cand = item.wrapping_mul(29).wrapping_add(3) % cap;
        if cand > top {
            top = cand;
        }
    }
    Ok(top.wrapping_add(items.len() as u64))
}

pub fn local_hidden_mix(nums: &[i64], offset: i64) -> i64 {
    let mut sum = offset.wrapping_mul(3);
    for n in nums {
        let delta = n.wrapping_add(17).wrapping_mul(11);
        if delta > 0 {
            sum = sum.wrapping_add(delta);
        } else {
            sum = sum.wrapping_sub(delta.wrapping_neg());
        }
    }
    sum ^ 0x55aa
}
"#,
    );

    let dep_before = snapshot_tree(&dep_dir);

    let output = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--extract",
            "--delegate-deps",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "20",
            app_dir.to_str().unwrap(),
        ],
    );
    assert!(
        output.status.success(),
        "vein failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&output),
        stderr(&output)
    );

    let json: Value = serde_json::from_str(&stdout(&output)).expect("valid JSON output");
    let actions = json["plan"]["actions"].as_array().expect("actions array");
    let outcomes = json["outcomes"].as_array().expect("outcomes array");
    let manuals = json["plan"]["manual_plans"]
        .as_array()
        .expect("manual_plans array");

    assert_eq!(
        actions.len(),
        3,
        "expected exactly 3 DelegateToDependency actions; actions={actions:#?}\nmanuals={manuals:#?}"
    );
    for action in actions {
        assert_eq!(
            action["kind"].as_str(),
            Some("delegate-to-dependency"),
            "unexpected action kind: {action:#?}"
        );
    }
    assert_eq!(outcomes.len(), 3);
    for outcome in outcomes {
        assert_eq!(outcome["status"].as_str(), Some("applied"), "{outcome:#?}");
        assert_eq!(outcome["verified"].as_bool(), Some(true), "{outcome:#?}");
    }

    // Hidden-mod duplicate must remain a Tier 2 ReplaceWithDependency manual plan.
    assert!(
        manuals.iter().any(|m| {
            m["reason"]["reason"].as_str() == Some("replace-with-dependency")
                && (m["left"]["symbol"].as_str() == Some("local_hidden_mix")
                    || m["right"]["symbol"].as_str() == Some("local_hidden_mix"))
        }),
        "expected hidden_mix duplicate to remain a Tier 2 ReplaceWithDependency plan; manuals={manuals:#?}"
    );

    // Check rewritten first-party source.
    let rewritten = fs::read_to_string(app_dir.join("src/lib.rs")).unwrap();
    assert!(
        rewritten.contains("::dep_crate::root_hash_bytes(data, seed)"),
        "missing root delegation:\n{rewritten}"
    );
    assert!(
        rewritten.contains("::dep_crate::sub::leaf::nested_checksum(words, init)"),
        "missing nested pub mod delegation:\n{rewritten}"
    );
    assert!(
        rewritten.contains("::dep_crate::reexported_score(items, cap)"),
        "missing pub use re-export delegation:\n{rewritten}"
    );
    assert!(
        !rewritten.contains("::dep_crate::hidden")
            && rewritten.contains("pub fn local_hidden_mix")
            && rewritten.contains("sum ^ 0x55aa"),
        "hidden_mix must NOT be delegated:\n{rewritten}"
    );

    // Explicit `cargo check --all-targets` passes cleanly.
    let check = run_cargo(&app_dir, &target_dir, &["check", "--all-targets"]);
    assert!(
        check.status.success(),
        "cargo check failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&check),
        stderr(&check)
    );

    // Dependency crate must be byte-for-byte untouched.
    let dep_after = snapshot_tree(&dep_dir);
    assert_eq!(
        dep_before, dep_after,
        "dependency crate was mutated by --delegate-deps!"
    );
}

// ============================================================================
// Test 2: Upgrade B1 — `#![no_std]` cross-crate extraction
// ============================================================================

#[test]
fn upgrade_b1_nostd_cross_crate_rewrites_core_paths_and_rejects_std_only() {
    let root = TempRoot::new("upgrade-b1");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");
    let ws = root.0.join("ws");

    write_file(
        &ws.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/core-nostd\", \"crates/a\", \"crates/b\"]\n",
    );
    write_file(
        &ws.join("crates/core-nostd/Cargo.toml"),
        "[package]\nname = \"core-nostd\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n",
    );
    write_file(
        &ws.join("crates/core-nostd/src/lib.rs"),
        "#![no_std]\n\npub const BASE_MAGIC: u64 = 0x517c_c1b7;\n",
    );

    for (crate_name, fn_suffix, path_suffix) in [("a", "alpha", "alpha"), ("b", "beta", "beta")] {
        write_file(
            &ws.join(format!("crates/{crate_name}/Cargo.toml")),
            &format!(
                "[package]\nname = \"{crate_name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\ncore-nostd = {{ path = \"../core-nostd\" }}\n"
            ),
        );
        write_file(
            &ws.join(format!("crates/{crate_name}/src/lib.rs")),
            "pub mod order;\npub mod paths;\n",
        );
        write_file(
            &ws.join(format!("crates/{crate_name}/src/order.rs")),
            &format!(
                r#"use std::cmp::Ordering;

pub fn rank_delta_{fn_suffix}(lhs: u64, rhs: u64, slack: u64) -> Ordering {{
    let adj_lhs = lhs.wrapping_add(slack);
    let adj_rhs = rhs.wrapping_add(slack);
    match adj_lhs.cmp(&adj_rhs) {{
        std::cmp::Ordering::Less => Ordering::Less,
        std::cmp::Ordering::Greater => Ordering::Greater,
        std::cmp::Ordering::Equal => lhs.cmp(&rhs),
    }}
}}
"#
            ),
        );
        write_file(
            &ws.join(format!("crates/{crate_name}/src/paths.rs")),
            &format!(
                r#"use std::path::PathBuf;

pub fn normalize_rel_{path_suffix}(base: &str, leaf: &str, suffix: &str) -> PathBuf {{
    let mut buf = PathBuf::from(base);
    if !leaf.is_empty() {{
        buf.push(leaf);
    }}
    if !suffix.is_empty() {{
        buf.set_extension(suffix);
    }}
    buf
}}
"#
            ),
        );
    }

    let output = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--cross-crate",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "15",
            ws.to_str().unwrap(),
        ],
    );
    assert!(
        output.status.success(),
        "vein failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&output),
        stderr(&output)
    );

    let json: Value = serde_json::from_str(&stdout(&output)).expect("valid JSON output");
    let actions = json["plan"]["actions"].as_array().expect("actions array");
    let outcomes = json["outcomes"].as_array().expect("outcomes array");
    let manuals = json["plan"]["manual_plans"]
        .as_array()
        .expect("manual_plans array");

    assert_eq!(
        actions.len(),
        1,
        "expected exactly 1 core-only cross-crate extraction; actions={actions:#?}\nmanuals={manuals:#?}"
    );
    assert_eq!(actions[0]["kind"].as_str(), Some("cross-crate-extract"));
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0]["status"].as_str(), Some("applied"));
    assert_eq!(outcomes[0]["verified"].as_bool(), Some(true));

    // The `PathBuf` function must be rejected cleanly into Tier 2.
    assert!(
        manuals.iter().any(|m| {
            m["left"]["symbol"]
                .as_str()
                .is_some_and(|s| s.starts_with("normalize_rel_"))
                || m["right"]["symbol"]
                    .as_str()
                    .is_some_and(|s| s.starts_with("normalize_rel_"))
        }),
        "expected PathBuf duplicate to remain a Tier 2 manual plan; manuals={manuals:#?}"
    );

    // Check extracted `#![no_std]` shared module uses `core::cmp::Ordering` (not `std::`).
    let shared_mod = fs::read_to_string(ws.join("crates/core-nostd/src/vein_shared.rs"))
        .expect("core-nostd/src/vein_shared.rs created");
    assert!(
        shared_mod.contains("core::cmp::Ordering"),
        "expected std:: -> core:: rewrite in vein_shared.rs:\n{shared_mod}"
    );
    assert!(
        !shared_mod.contains("std::"),
        "vein_shared.rs inside #![no_std] crate must not contain `std::`:\n{shared_mod}"
    );
    assert!(
        !shared_mod.contains("PathBuf"),
        "PathBuf must not be extracted into #![no_std] crate:\n{shared_mod}"
    );

    let a_src = fs::read_to_string(ws.join("crates/a/src/order.rs")).unwrap();
    let b_src = fs::read_to_string(ws.join("crates/b/src/order.rs")).unwrap();
    assert!(
        a_src.contains("core_nostd::vein_shared::"),
        "crates/a/src/order.rs must delegate to core_nostd::vein_shared:\n{a_src}"
    );
    assert!(
        b_src.contains("core_nostd::vein_shared::"),
        "crates/b/src/order.rs must delegate to core_nostd::vein_shared:\n{b_src}"
    );

    // Explicit `cargo check --all-targets` across the whole workspace must pass.
    let check = run_cargo(&ws, &target_dir, &["check", "--all-targets"]);
    assert!(
        check.status.success(),
        "workspace cargo check failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&check),
        stderr(&check)
    );
}

// ============================================================================
// Test 3: Upgrade B2 — Cross-file & Cross-crate `--parameterize --semantic`
// ============================================================================

#[test]
fn upgrade_b2_cross_file_and_cross_crate_parameterize_compile_cleanly() {
    let root = TempRoot::new("upgrade-b2");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    // --- Part A: Cross-file same-crate `--extract-to src/vein_shared.rs --parameterize --semantic` ---
    let single_crate = root.0.join("hex-crate");
    write_file(
        &single_crate.join("Cargo.toml"),
        "[package]\nname = \"hex-crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n",
    );
    write_file(
        &single_crate.join("src/lib.rs"),
        "pub mod alpha;\npub mod beta;\n",
    );
    write_file(
        &single_crate.join("src/alpha.rs"),
        r#"pub fn is_hex64(s: &str) -> bool {
    let len: usize = s.len();
    if len != 64 {
        return false;
    }
    let mut digits = 0usize;
    for b in s.bytes() {
        if !b.is_ascii_hexdigit() {
            return false;
        }
        digits += 1;
    }
    digits == 64
}
"#,
    );
    write_file(
        &single_crate.join("src/beta.rs"),
        r#"pub fn is_hex40(raw: &str) -> bool {
    let n: usize = raw.len();
    if n != 40 {
        return false;
    }
    let mut count = 0usize;
    for ch in raw.bytes() {
        if !ch.is_ascii_hexdigit() {
            return false;
        }
        count += 1;
    }
    count == 40
}
"#,
    );

    let out_a = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--extract-to",
            "src/vein_shared.rs",
            "--parameterize",
            "--semantic",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "15",
            single_crate.to_str().unwrap(),
        ],
    );
    assert!(
        out_a.status.success(),
        "cross-file --parameterize failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&out_a),
        stderr(&out_a)
    );
    let json_a: Value = serde_json::from_str(&stdout(&out_a)).expect("valid JSON");
    let actions_a = json_a["plan"]["actions"].as_array().unwrap();
    let outcomes_a = json_a["outcomes"].as_array().unwrap();
    assert_eq!(actions_a.len(), 1, "actions={actions_a:#?}");
    assert_eq!(
        actions_a[0]["kind"].as_str(),
        Some("parameterized-delegate")
    );
    assert_eq!(outcomes_a[0]["status"].as_str(), Some("applied"));
    assert_eq!(outcomes_a[0]["verified"].as_bool(), Some(true));

    let shared_a = fs::read_to_string(single_crate.join("src/vein_shared.rs"))
        .expect("src/vein_shared.rs created");
    assert!(
        shared_a.contains("pub(crate) fn "),
        "expected pub(crate) parameterized helper:\n{shared_a}"
    );
    let alpha_a = fs::read_to_string(single_crate.join("src/alpha.rs")).unwrap();
    let beta_a = fs::read_to_string(single_crate.join("src/beta.rs")).unwrap();
    assert!(
        alpha_a.contains("crate::vein_shared::") && alpha_a.contains("64"),
        "alpha must delegate with literal 64:\n{alpha_a}"
    );
    assert!(
        beta_a.contains("crate::vein_shared::") && beta_a.contains("40"),
        "beta must delegate with literal 40:\n{beta_a}"
    );

    let check_a = run_cargo(&single_crate, &target_dir, &["check", "--all-targets"]);
    assert!(
        check_a.status.success(),
        "cross-file cargo check failed:\n{}",
        stderr(&check_a)
    );

    // --- Part B: Cross-crate `--cross-crate --parameterize --semantic` ---
    let ws = root.0.join("param-ws");
    write_file(
        &ws.join("Cargo.toml"),
        "[workspace]\nresolver = \"2\"\nmembers = [\"crates/shared\", \"crates/alpha\", \"crates/beta\"]\n",
    );
    write_file(
        &ws.join("crates/shared/Cargo.toml"),
        "[package]\nname = \"shared\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n",
    );
    write_file(
        &ws.join("crates/shared/src/lib.rs"),
        "pub const SEED: usize = 1;\n",
    );
    write_file(
        &ws.join("crates/alpha/Cargo.toml"),
        "[package]\nname = \"alpha\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nshared = { path = \"../shared\" }\n",
    );
    write_file(
        &ws.join("crates/alpha/src/lib.rs"),
        r#"pub fn is_hex64(s: &str) -> bool {
    let len: usize = s.len();
    if len != 64 {
        return false;
    }
    let mut digits = 0usize;
    for b in s.bytes() {
        if !b.is_ascii_hexdigit() {
            return false;
        }
        digits += 1;
    }
    digits == 64
}
"#,
    );
    write_file(
        &ws.join("crates/beta/Cargo.toml"),
        "[package]\nname = \"beta\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\nshared = { path = \"../shared\" }\n",
    );
    write_file(
        &ws.join("crates/beta/src/lib.rs"),
        r#"pub fn is_hex40(raw: &str) -> bool {
    let n: usize = raw.len();
    if n != 40 {
        return false;
    }
    let mut count = 0usize;
    for ch in raw.bytes() {
        if !ch.is_ascii_hexdigit() {
            return false;
        }
        count += 1;
    }
    count == 40
}
"#,
    );

    let out_b = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--cross-crate",
            "--parameterize",
            "--semantic",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "15",
            ws.to_str().unwrap(),
        ],
    );
    assert!(
        out_b.status.success(),
        "cross-crate --parameterize failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&out_b),
        stderr(&out_b)
    );
    let json_b: Value = serde_json::from_str(&stdout(&out_b)).expect("valid JSON");
    let actions_b = json_b["plan"]["actions"].as_array().unwrap();
    let outcomes_b = json_b["outcomes"].as_array().unwrap();
    assert_eq!(actions_b.len(), 1, "actions={actions_b:#?}");
    assert_eq!(actions_b[0]["kind"].as_str(), Some("cross-crate-extract"));
    assert_eq!(outcomes_b[0]["status"].as_str(), Some("applied"));
    assert_eq!(outcomes_b[0]["verified"].as_bool(), Some(true));

    let shared_b = fs::read_to_string(ws.join("crates/shared/src/vein_shared.rs"))
        .expect("crates/shared/src/vein_shared.rs created");
    assert!(
        shared_b.contains("pub fn ") && shared_b.contains("usize"),
        "expected pub parameterized helper in shared crate:\n{shared_b}"
    );
    let alpha_b = fs::read_to_string(ws.join("crates/alpha/src/lib.rs")).unwrap();
    let beta_b = fs::read_to_string(ws.join("crates/beta/src/lib.rs")).unwrap();
    assert!(
        alpha_b.contains("shared::vein_shared::") && alpha_b.contains("64"),
        "alpha must delegate to shared::vein_shared with 64:\n{alpha_b}"
    );
    assert!(
        beta_b.contains("shared::vein_shared::") && beta_b.contains("40"),
        "beta must delegate to shared::vein_shared with 40:\n{beta_b}"
    );

    let check_b = run_cargo(&ws, &target_dir, &["check", "--all-targets"]);
    assert!(
        check_b.status.success(),
        "cross-crate cargo check failed:\n{}",
        stderr(&check_b)
    );
}

// ============================================================================
// Test 4: Upgrade C — `--emit-extract-dag <DIR>` + `cargo test` + `lattice import --check`
// ============================================================================

#[test]
fn upgrade_c_emit_extract_dag_synthesizes_compilable_lib_and_valid_lattice_ncl() {
    let root = TempRoot::new("upgrade-c");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let repo_a = root.0.join("repo-a");
    let repo_b = root.0.join("repo-b");
    let dag_dir = root.0.join("extract-dag");

    for (dir, pkg_name, fn_a, fn_b) in [
        (&repo_a, "repo-a", "digest_packet_a", "score_header_a"),
        (&repo_b, "repo-b", "digest_packet_b", "score_header_b"),
    ] {
        write_file(
            &dir.join("Cargo.toml"),
            &format!(
                "[package]\nname = \"{pkg_name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n"
            ),
        );
        write_file(
            &dir.join("src/lib.rs"),
            &format!(
                r#"#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PacketHeader {{
    pub version: u16,
    pub flags: u16,
    pub sequence: u64,
    pub payload_len: u32,
}}

pub fn {fn_a}(bytes: &[u8], seed: u64) -> Result<u64, String> {{
    if bytes.is_empty() {{
        return Err("empty packet".to_owned());
    }}
    let mut acc = seed ^ 0x9e37_79b9_7f4a_7c15;
    for (idx, b) in bytes.iter().enumerate() {{
        let lane = (*b as u64).wrapping_mul(31).wrapping_add(idx as u64);
        acc = acc.rotate_left(7) ^ lane;
        if acc.is_multiple_of(11) {{
            acc = acc.wrapping_add(17);
        }}
    }}
    Ok(acc)
}}

pub fn {fn_b}(header: &PacketHeader, limit: u64) -> u64 {{
    let base = (header.version as u64)
        .wrapping_mul(131)
        .wrapping_add(header.flags as u64)
        .wrapping_add(header.sequence)
        .wrapping_add(header.payload_len as u64);
    if limit == 0 {{
        base
    }} else {{
        base % limit
    }}
}}
"#
            ),
        );
    }

    let output = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--plan-shared-libs",
            "--emit-extract-dag",
            dag_dir.to_str().unwrap(),
            "--offline",
            "--min-tokens",
            "20",
            repo_a.to_str().unwrap(),
            repo_b.to_str().unwrap(),
        ],
    );
    assert!(
        output.status.success(),
        "vein --emit-extract-dag failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&output),
        stderr(&output)
    );

    let plan_ncl = dag_dir.join("extract-plan.ncl");
    let manifest_path = dag_dir.join("manifest.json");
    assert!(plan_ncl.is_file(), "extract-plan.ncl must be emitted");
    assert!(manifest_path.is_file(), "manifest.json must be emitted");

    let manifest: Value =
        serde_json::from_str(&fs::read_to_string(&manifest_path).unwrap()).expect("valid manifest");
    let bundles = manifest["bundles"].as_array().expect("bundles array");
    assert!(
        !bundles.is_empty(),
        "expected at least 1 synthesized bundle in manifest.json: {manifest:#?}"
    );
    let slug = bundles[0]["slug"].as_str().expect("bundle slug");
    let lib_dir = dag_dir.join("libs").join(slug);
    assert!(
        lib_dir.join("Cargo.toml").is_file(),
        "missing synthesized libs/{slug}/Cargo.toml"
    );
    assert!(
        lib_dir.join("src/lib.rs").is_file(),
        "missing synthesized libs/{slug}/src/lib.rs"
    );
    let lib_rs = fs::read_to_string(lib_dir.join("src/lib.rs")).unwrap();
    assert!(
        lib_rs.contains("pub struct PacketHeader"),
        "expected co-extracted PacketHeader struct in libs/{slug}/src/lib.rs:\n{lib_rs}"
    );
    assert!(
        lib_rs.contains("pub fn digest_packet_"),
        "expected extracted digest_packet fn in libs/{slug}/src/lib.rs:\n{lib_rs}"
    );

    // Per-consumer edits.json + changes.diff for both repo-a and repo-b.
    for repo in ["repo-a", "repo-b"] {
        let consumer_dir = dag_dir.join("consumers").join(slug).join(repo);
        assert!(
            consumer_dir.join("edits.json").is_file(),
            "missing consumers/{slug}/{repo}/edits.json"
        );
        assert!(
            consumer_dir.join("changes.diff").is_file(),
            "missing consumers/{slug}/{repo}/changes.diff"
        );
        let edits: Value =
            serde_json::from_str(&fs::read_to_string(consumer_dir.join("edits.json")).unwrap())
                .expect("valid edits.json");
        assert!(
            edits.as_array().is_some_and(|a| !a.is_empty()),
            "expected non-empty edits.json for {repo}: {edits:#?}"
        );
    }

    // Run real `cargo test --all-targets` on the synthesized shared library crate.
    let lib_target_dir = root.0.join("synth-lib-target");
    let lib_test = run_cargo(&lib_dir, &lib_target_dir, &["test", "--all-targets"]);
    assert!(
        lib_test.status.success(),
        "cargo test on synthesized libs/{slug} failed:\nstdout:\n{}\nstderr:\n{}",
        stdout(&lib_test),
        stderr(&lib_test)
    );

    // If `lattice` is available on PATH, run real `lattice import --check` on `extract-plan.ncl`.
    let lattice_available = Command::new("lattice")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if lattice_available {
        let check = Command::new("lattice")
            .args(["import", "--check", plan_ncl.to_str().unwrap()])
            .output()
            .unwrap();
        let out_str = stdout(&check);
        let err_str = stderr(&check);
        assert!(
            check.status.success(),
            "lattice import --check failed:\nstdout:\n{out_str}\nstderr:\n{err_str}"
        );
        let combined = format!("{out_str}\n{err_str}");
        assert!(
            combined.contains("\"valid\": true")
                || combined.contains("\"valid\":true")
                || combined.contains("valid: true"),
            "expected `valid: true` from lattice import --check:\n{combined}"
        );
    }

    // Also verify `--emit-extract-dag` works standalone (without `--plan-shared-libs`)
    // and keeps default `--json` output schema (`schema_version = 2`, no extra top-level keys)
    // completely unchanged.
    let standalone_dag = root.0.join("standalone-dag");
    let json_out = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--emit-extract-dag",
            standalone_dag.to_str().unwrap(),
            "--max-extract-bundles",
            "1",
            "--json",
            "--offline",
            "--min-tokens",
            "20",
            repo_a.to_str().unwrap(),
            repo_b.to_str().unwrap(),
        ],
    );
    assert!(
        json_out.status.success(),
        "standalone --emit-extract-dag --json failed:\n{}",
        stderr(&json_out)
    );
    let report_json: Value = serde_json::from_str(&stdout(&json_out)).expect("valid JSON");
    assert_eq!(report_json["schema_version"].as_u64(), Some(2));
    assert!(
        report_json.get("shared_lib_bundles").is_none(),
        "default --json schema must stay unchanged when --plan-shared-libs is not passed"
    );
    assert!(standalone_dag.join("extract-plan.ncl").is_file());
    assert!(standalone_dag.join("manifest.json").is_file());
    let standalone_manifest: Value =
        serde_json::from_str(&fs::read_to_string(standalone_dag.join("manifest.json")).unwrap())
            .unwrap();
    assert_eq!(standalone_manifest["bundles"].as_array().unwrap().len(), 1);
}
