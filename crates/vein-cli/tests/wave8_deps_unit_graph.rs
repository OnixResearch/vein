//! End-to-end Wave 8 integration tests:
//! - `--deps direct` / `--deps transitive` / `--offline` / `--include-private-deps` / `--dep-scope`
//! - Read-only dependency protection under `--extract --apply` (including `--dep-scope all --include-same-repo`)
//! - `--extract --cross-crate --create-shared-crate --apply --verify` (pure `std` and shared local path dep)
//! - `--plan-shared-libs --json` / human rendering and unit-graph `--emit-cairn` proposals
//! - `--clear-cache` clearing both the main cache file and `vein/deps/` directory.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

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
            "vein-wave8-{label}-{}-{nanos}-{seq}",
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

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// Distinct, non-trivial functions with >= 30 tokens each so they exceed `--min-tokens 20`
/// and never collide with each other.
const PUB_DIGEST_FN: &str = r#"
pub fn shared_digest(input: &[u8], salt: u64) -> Result<u64, String> {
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
"#;

const PRIVATE_HELPER_FN: &str = r#"
fn private_mix_helper(values: &[i64], bias: i64) -> i64 {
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
"#;

const DEP_ONLY_FN: &str = r#"
pub fn dep_only_checksum(chunks: &[u32], seed: u32) -> u32 {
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
"#;

const TRANSITIVE_LEAF_FN: &str = r#"
pub fn leaf_score_window(samples: &[u64], limit: u64) -> Result<u64, String> {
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
"#;

const PURE_STD_DUP_A: &str = r#"
pub fn verify_frame_alpha(payload: &[u8], tag: &str) -> Result<usize, String> {
    if tag.is_empty() {
        return Err("missing tag".to_owned());
    }
    let mut acc = tag.len().wrapping_mul(17);
    for (i, byte) in payload.iter().enumerate() {
        acc = acc.wrapping_add((*byte as usize).wrapping_mul(31) ^ i);
        if acc.is_multiple_of(5) {
            acc = acc.wrapping_add(9);
        }
    }
    Ok(acc)
}
"#;

const PURE_STD_DUP_B: &str = r#"
pub fn verify_frame_beta(bytes: &[u8], label: &str) -> Result<usize, String> {
    if label.is_empty() {
        return Err("missing tag".to_owned());
    }
    let mut total = label.len().wrapping_mul(17);
    for (idx, val) in bytes.iter().enumerate() {
        total = total.wrapping_add((*val as usize).wrapping_mul(31) ^ idx);
        if total.is_multiple_of(5) {
            total = total.wrapping_add(9);
        }
    }
    Ok(total)
}
"#;

const EXT_DEP_DUP_A: &str = r#"
pub fn score_batch_alpha(values: &[u64], seed: u64) -> Result<u64, String> {
    if values.is_empty() {
        return Err("empty batch".to_owned());
    }
    let mut acc = ext_math::mix_lane(seed, 7);
    for (i, v) in values.iter().enumerate() {
        let step = ext_math::mix_lane(*v, i as u64);
        acc = acc.wrapping_add(step ^ 0x1337);
    }
    Ok(acc)
}
"#;

const EXT_DEP_DUP_B: &str = r#"
pub fn score_batch_beta(items: &[u64], init: u64) -> Result<u64, String> {
    if items.is_empty() {
        return Err("empty batch".to_owned());
    }
    let mut total = ext_math::mix_lane(init, 7);
    for (idx, item) in items.iter().enumerate() {
        let lane = ext_math::mix_lane(*item, idx as u64);
        total = total.wrapping_add(lane ^ 0x1337);
    }
    Ok(total)
}
"#;

const DISTINCT_CROSS_REPO_A: &str = r#"
pub fn classify_status_alpha(code: u16, retryable: bool, attempts: u8) -> &'static str {
    match code {
        200..=299 => "ok",
        400 | 404 | 422 => "client-permanent",
        408 | 429 if retryable && attempts < 5 => "client-retry",
        500..=599 if retryable && attempts < 3 => "server-retry",
        500..=599 => "server-fatal",
        _ => "unknown",
    }
}
"#;

const DISTINCT_CROSS_REPO_B: &str = r#"
pub fn classify_status_beta(http_code: u16, can_retry: bool, tries: u8) -> &'static str {
    match http_code {
        200..=299 => "ok",
        400 | 404 | 422 => "client-permanent",
        408 | 429 if can_retry && tries < 5 => "client-retry",
        500..=599 if can_retry && tries < 3 => "server-retry",
        500..=599 => "server-fatal",
        _ => "unknown",
    }
}
"#;

fn create_lib_crate(dir: &Path, name: &str, extra_deps: &str, lib_rs: &str) {
    write_file(
        &dir.join("Cargo.toml"),
        &format!(
            "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[dependencies]\n{extra_deps}"
        ),
    );
    write_file(&dir.join("src/lib.rs"), lib_rs);
}

#[test]
fn deps_direct_detects_pub_reuse_filters_private_and_suppresses_dep_vs_dep() {
    let root = TempRoot::new("direct");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let dep_a = root.0.join("dep-a");
    let dep_b = root.0.join("dep-b");
    let app = root.0.join("app");

    create_lib_crate(
        &dep_a,
        "dep-a",
        "",
        &format!(
            "{PUB_DIGEST_FN}\n{PRIVATE_HELPER_FN}\n{DEP_ONLY_FN}\npub fn call_priv(v: &[i64]) -> i64 {{ private_mix_helper(v, 1) }}\n"
        ),
    );
    create_lib_crate(&dep_b, "dep-b", "", DEP_ONLY_FN);
    create_lib_crate(
        &app,
        "app",
        &format!(
            "dep-a = {{ path = \"{}\" }}\ndep-b = {{ path = \"{}\" }}\n",
            dep_a.display(),
            dep_b.display()
        ),
        &format!(
            "{PUB_DIGEST_FN}\n{PRIVATE_HELPER_FN}\npub fn use_priv(v: &[i64]) -> i64 {{ private_mix_helper(v, 2) }}\n"
        ),
    );

    let app_arg = app.to_str().unwrap();

    // 1. Default `--deps direct --offline`: detects `shared_digest` (`dependency-reuse`),
    // suppresses private `private_mix_helper`, and suppresses `dep-a <-> dep-b` (`dep_only_checksum`).
    let out = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--json",
            "--min-tokens",
            "20",
            app_arg,
        ],
    );
    assert!(out.status.success(), "stderr: {}", stderr(&out));
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    // Existing `--json` schema stays stable when `--plan-shared-libs` is NOT passed.
    assert!(json.get("shared_lib_bundles").is_none());

    let matches = json["matches"].as_array().unwrap();
    let symbols: Vec<(&str, &str)> = matches
        .iter()
        .map(|m| {
            (
                m["left"]["symbol"].as_str().unwrap(),
                m["right"]["symbol"].as_str().unwrap(),
            )
        })
        .collect();
    assert!(
        symbols.contains(&("shared_digest", "shared_digest")),
        "expected pub dep match in {symbols:?}"
    );
    assert!(
        !symbols
            .iter()
            .any(|(l, r)| *l == "private_mix_helper" || *r == "private_mix_helper"),
        "private dep helper must be suppressed by default: {symbols:?}"
    );
    assert!(
        !symbols
            .iter()
            .any(|(l, r)| *l == "dep_only_checksum" || *r == "dep_only_checksum"),
        "dep <-> dep noise must be suppressed by default: {symbols:?}"
    );

    let clusters = json["clusters"].as_array().unwrap();
    let reuse_cluster = clusters
        .iter()
        .find(|c| c["category"].as_str() == Some("dependency-reuse"))
        .expect("expected dependency-reuse cluster");
    assert_eq!(reuse_cluster["members"][0]["repo"].as_str(), Some("app"));
    assert_eq!(
        reuse_cluster["members"][1]["repo"].as_str(),
        Some("dep:cargo:dep-a@0.1.0")
    );

    // 2. With `--include-private-deps`: `private_mix_helper` IS now detected.
    let with_priv = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--include-private-deps",
            "--json",
            "--min-tokens",
            "20",
            app_arg,
        ],
    );
    assert!(with_priv.status.success(), "stderr: {}", stderr(&with_priv));
    let priv_json: serde_json::Value = serde_json::from_slice(&with_priv.stdout).unwrap();
    let priv_symbols: Vec<&str> = priv_json["matches"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["left"]["symbol"].as_str().unwrap())
        .collect();
    assert!(
        priv_symbols.contains(&"private_mix_helper"),
        "expected private_mix_helper with --include-private-deps: {priv_symbols:?}"
    );

    // 3. With `--dep-scope all`: `dep-a <-> dep-b` (`dep_only_checksum`) IS now included.
    let scope_all = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--dep-scope",
            "all",
            "--offline",
            "--json",
            "--min-tokens",
            "20",
            app_arg,
        ],
    );
    assert!(scope_all.status.success(), "stderr: {}", stderr(&scope_all));
    let all_json: serde_json::Value = serde_json::from_slice(&scope_all.stdout).unwrap();
    let all_symbols: Vec<&str> = all_json["matches"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["left"]["symbol"].as_str().unwrap())
        .collect();
    assert!(
        all_symbols.contains(&"dep_only_checksum"),
        "expected dep_only_checksum with --dep-scope all: {all_symbols:?}"
    );
}

#[test]
fn deps_transitive_deduplicates_across_two_repos_and_uses_dep_cache() {
    let root = TempRoot::new("transitive");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let leaf = root.0.join("leaf-dep");
    let mid = root.0.join("mid-dep");
    let repo_one = root.0.join("repo-one");
    let repo_two = root.0.join("repo-two");

    create_lib_crate(&leaf, "leaf-dep", "", TRANSITIVE_LEAF_FN);
    create_lib_crate(
        &mid,
        "mid-dep",
        &format!("leaf-dep = {{ path = \"{}\" }}\n", leaf.display()),
        "pub fn mid_pass(x: u64) -> u64 { x + 1 }\n",
    );
    create_lib_crate(
        &repo_one,
        "repo-one",
        &format!("mid-dep = {{ path = \"{}\" }}\n", mid.display()),
        TRANSITIVE_LEAF_FN,
    );
    create_lib_crate(
        &repo_two,
        "repo-two",
        &format!("mid-dep = {{ path = \"{}\" }}\n", mid.display()),
        "pub fn repo_two_only(x: u64) -> u64 { x * 2 }\n",
    );

    let r1 = repo_one.to_str().unwrap();
    let r2 = repo_two.to_str().unwrap();

    // Cold run with `--deps transitive --offline --cache-stats`.
    let cold = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "transitive",
            "--offline",
            "--json",
            "--cache-stats",
            "--min-tokens",
            "20",
            r1,
            r2,
        ],
    );
    assert!(cold.status.success(), "stderr: {}", stderr(&cold));
    assert!(
        stderr(&cold).contains("vein: dependency cache:"),
        "expected dependency cache stats: {}",
        stderr(&cold)
    );

    let json: serde_json::Value = serde_json::from_slice(&cold.stdout).unwrap();
    // 4 files total: repo-one, repo-two, mid-dep (once), leaf-dep (once).
    assert_eq!(json["files_indexed"].as_u64(), Some(4), "{json}");

    let matches = json["matches"].as_array().unwrap();
    assert_eq!(
        matches.len(),
        1,
        "expected exactly 1 transitive match: {json}"
    );
    assert_eq!(matches[0]["left"]["repo"].as_str(), Some("repo-one"));
    assert_eq!(
        matches[0]["right"]["repo"].as_str(),
        Some("dep:cargo:leaf-dep@0.1.0")
    );
    assert_eq!(
        matches[0]["right"]["role"].as_str(),
        Some("transitive-dependency")
    );

    let clusters = json["clusters"].as_array().unwrap();
    assert_eq!(clusters.len(), 1);
    assert_eq!(clusters[0]["category"].as_str(), Some("dependency-reuse"));
    assert_eq!(clusters[0]["member_count"].as_u64(), Some(2));

    // Warm run must hit DepCache and produce byte-for-byte identical JSON.
    let warm = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "transitive",
            "--offline",
            "--json",
            "--cache-stats",
            "--min-tokens",
            "20",
            r1,
            r2,
        ],
    );
    assert!(warm.status.success(), "stderr: {}", stderr(&warm));
    assert_eq!(cold.stdout, warm.stdout);
    assert!(
        stderr(&warm).contains("vein: dependency cache: 2 entries, 2 hits, 0 misses"),
        "expected warm dependency cache hits: {}",
        stderr(&warm)
    );
}

#[test]
fn extract_apply_with_deps_never_mutates_dependency_crate_and_emits_replace_with_dep() {
    let root = TempRoot::new("readonly-dep");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let dep = root.0.join("dep-lib");
    let app = root.0.join("app");

    // Put BOTH a duplicated pub fn (shared with `app`) AND an internal same-file clone inside
    // `dep-lib` so `--dep-scope all --include-same-repo` ALSO tests the P0 dep-self-edit guard!
    let dep_src = format!("{PUB_DIGEST_FN}\n{PURE_STD_DUP_A}\n{PURE_STD_DUP_B}\n");
    create_lib_crate(&dep, "dep-lib", "", &dep_src);
    create_lib_crate(
        &app,
        "app",
        &format!("dep-lib = {{ path = \"{}\" }}\n", dep.display()),
        PUB_DIGEST_FN,
    );

    let dep_lib_rs = dep.join("src/lib.rs");
    let dep_cargo_toml = dep.join("Cargo.toml");
    let dep_src_before = fs::read(&dep_lib_rs).unwrap();
    let dep_toml_before = fs::read(&dep_cargo_toml).unwrap();

    let out = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--apply",
            "--deps",
            "direct",
            "--dep-scope",
            "all",
            "--include-same-repo",
            "--offline",
            "--json",
            "--min-tokens",
            "20",
            app.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "stderr: {}", stderr(&out));

    // Byte-for-byte immutability of the dependency crate.
    assert_eq!(fs::read(&dep_lib_rs).unwrap(), dep_src_before);
    assert_eq!(fs::read(&dep_cargo_toml).unwrap(), dep_toml_before);

    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let actions = json["plan"]["actions"].as_array().unwrap();
    assert!(
        actions.is_empty(),
        "no Tier 1 actions should touch read-only dep: {actions:?}"
    );

    let manual_plans = json["plan"]["manual_plans"].as_array().unwrap();
    let replace_plan = manual_plans
        .iter()
        .find(|p| p["reason"]["reason"].as_str() == Some("replace-with-dependency"))
        .expect("expected ReplaceWithDependency manual plan");
    assert_eq!(replace_plan["reason"]["package"].as_str(), Some("dep-lib"));
    assert_eq!(replace_plan["reason"]["version"].as_str(), Some("0.1.0"));
    assert_eq!(
        replace_plan["reason"]["symbol"].as_str(),
        Some("shared_digest")
    );
    assert_eq!(
        replace_plan["reason"]["already_direct_dep"].as_bool(),
        Some(true)
    );

    // Human dry-run renders `REPLACE-WITH-DEP` and dependency details cleanly.
    let human = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--deps",
            "direct",
            "--offline",
            "--min-tokens",
            "20",
            app.to_str().unwrap(),
        ],
    );
    assert!(human.status.success(), "stderr: {}", stderr(&human));
    let human_out = stdout(&human);
    assert!(human_out.contains("REPLACE-WITH-DEP"), "{human_out}");
    assert!(
        human_out
            .contains("dependency: `dep-lib@0.1.0` symbol `shared_digest` (already direct dep)"),
        "{human_out}"
    );
}

#[test]
fn create_shared_crate_scaffolds_pure_std_workspace_and_passes_cargo_check() {
    let root = TempRoot::new("create-std");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");
    let ws = root.0.join("ws-std");

    write_file(
        &ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/cli-a\", \"crates/cli-b\"]\nresolver = \"2\"\n",
    );
    write_file(
        &ws.join("crates/cli-a/Cargo.toml"),
        "[package]\nname = \"cli-a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"cli-a\"\npath = \"src/main.rs\"\n",
    );
    write_file(
        &ws.join("crates/cli-a/src/main.rs"),
        &format!("{PURE_STD_DUP_A}\nfn main() {{ let _ = verify_frame_alpha(b\"hi\", \"a\"); }}\n"),
    );
    write_file(
        &ws.join("crates/cli-b/Cargo.toml"),
        "[package]\nname = \"cli-b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"cli-b\"\npath = \"src/main.rs\"\n",
    );
    write_file(
        &ws.join("crates/cli-b/src/main.rs"),
        &format!("{PURE_STD_DUP_B}\nfn main() {{ let _ = verify_frame_beta(b\"hi\", \"b\"); }}\n"),
    );

    let out = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--allow-additive",
            "--cross-crate",
            "--create-shared-crate",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "20",
            ws.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "stderr: {}", stderr(&out));
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let actions = json["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{json}");
    assert_eq!(
        actions[0]["kind"].as_str(),
        Some("new-shared-crate-extract")
    );

    let outcomes = json["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0]["status"].as_str(), Some("applied"));
    assert_eq!(outcomes[0]["verified"].as_bool(), Some(true));

    // Verify scaffolded crate files & workspace/consumer wiring.
    let shared_dir = ws.join("crates/ws-std-shared");
    assert!(shared_dir.join("Cargo.toml").is_file());
    assert!(shared_dir.join("src/lib.rs").is_file());
    assert!(shared_dir.join("src/vein_shared.rs").is_file());

    let root_toml = fs::read_to_string(ws.join("Cargo.toml")).unwrap();
    assert!(root_toml.contains("crates/ws-std-shared"), "{root_toml}");

    let cli_a_toml = fs::read_to_string(ws.join("crates/cli-a/Cargo.toml")).unwrap();
    let cli_b_toml = fs::read_to_string(ws.join("crates/cli-b/Cargo.toml")).unwrap();
    assert!(cli_a_toml.contains("ws-std-shared"), "{cli_a_toml}");
    assert!(cli_b_toml.contains("ws-std-shared"), "{cli_b_toml}");

    let cli_a_main = fs::read_to_string(ws.join("crates/cli-a/src/main.rs")).unwrap();
    let cli_b_main = fs::read_to_string(ws.join("crates/cli-b/src/main.rs")).unwrap();
    assert!(
        cli_a_main.contains("::ws_std_shared::vein_shared::"),
        "{cli_a_main}"
    );
    assert!(
        cli_b_main.contains("::ws_std_shared::vein_shared::"),
        "{cli_b_main}"
    );
}

#[test]
fn create_shared_crate_with_shared_local_path_dep_passes_cargo_check() {
    let root = TempRoot::new("create-ext-dep");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");
    let ws = root.0.join("ws-ext");

    // Place the shared local path dependency under `vendor/ext-math` (skipped by `walk.rs`
    // so it is treated as an external path dependency rather than a writable workspace crate,
    // while staying inside the repo root for safe relative path computation).
    create_lib_crate(
        &ws.join("vendor/ext-math"),
        "ext-math",
        "",
        "pub fn mix_lane(v: u64, lane: u64) -> u64 { v.wrapping_mul(31).wrapping_add(lane) }\n",
    );

    write_file(
        &ws.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/svc-a\", \"crates/svc-b\"]\nresolver = \"2\"\n",
    );
    write_file(
        &ws.join("crates/svc-a/Cargo.toml"),
        "[package]\nname = \"svc-a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"svc-a\"\npath = \"src/main.rs\"\n\n[dependencies]\next-math = { path = \"../../vendor/ext-math\" }\n",
    );
    write_file(
        &ws.join("crates/svc-a/src/main.rs"),
        &format!("{EXT_DEP_DUP_A}\nfn main() {{ let _ = score_batch_alpha(&[1, 2, 3], 9); }}\n"),
    );
    write_file(
        &ws.join("crates/svc-b/Cargo.toml"),
        "[package]\nname = \"svc-b\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"svc-b\"\npath = \"src/main.rs\"\n\n[dependencies]\next-math = { path = \"../../vendor/ext-math\" }\n",
    );
    write_file(
        &ws.join("crates/svc-b/src/main.rs"),
        &format!("{EXT_DEP_DUP_B}\nfn main() {{ let _ = score_batch_beta(&[4, 5, 6], 9); }}\n"),
    );

    let out = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--extract",
            "--allow-additive",
            "--cross-crate",
            "--create-shared-crate",
            "--apply",
            "--verify",
            "--json",
            "--min-tokens",
            "20",
            ws.to_str().unwrap(),
        ],
    );
    assert!(out.status.success(), "stderr: {}", stderr(&out));
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let actions = json["plan"]["actions"].as_array().unwrap();
    assert_eq!(actions.len(), 1, "{json}");
    assert_eq!(
        actions[0]["kind"].as_str(),
        Some("new-shared-crate-extract")
    );

    let outcomes = json["outcomes"].as_array().unwrap();
    assert_eq!(outcomes.len(), 1);
    assert_eq!(outcomes[0]["status"].as_str(), Some("applied"));
    assert_eq!(outcomes[0]["verified"].as_bool(), Some(true));

    let shared_toml = fs::read_to_string(ws.join("crates/ws-ext-shared/Cargo.toml")).unwrap();
    assert!(
        shared_toml.contains("ext-math") && shared_toml.contains("../../vendor/ext-math"),
        "expected external path dep in synthesized shared crate manifest:\n{shared_toml}"
    );
}

#[test]
fn plan_shared_libs_json_human_and_unit_graph_cairn_exclude_readonly_deps() {
    let root = TempRoot::new("bundles-cairn");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let common_dep = root.0.join("common-dep");
    let repo_alpha = root.0.join("repo-alpha");
    let repo_beta = root.0.join("repo-beta");
    let cairn_dir = root.0.join("cairn-out");

    // `common-dep` is a read-only direct path dep used by `repo-alpha`, exposing `shared_digest`.
    // `repo-alpha` duplicates `shared_digest` (yielding a `ReuseExistingDependency` bundle),
    // AND `repo-alpha` + `repo-beta` both duplicate `classify_status_*` (structurally distinct
    // from `shared_digest`, yielding a `SynthesizeNewSharedLib` bundle across unrelated repos).
    create_lib_crate(&common_dep, "common-dep", "", PUB_DIGEST_FN);
    create_lib_crate(
        &repo_alpha,
        "repo-alpha",
        &format!("common-dep = {{ path = \"{}\" }}\n", common_dep.display()),
        &format!("{PUB_DIGEST_FN}\n{DISTINCT_CROSS_REPO_A}\n"),
    );
    create_lib_crate(&repo_beta, "repo-beta", "", DISTINCT_CROSS_REPO_B);

    let ra = repo_alpha.to_str().unwrap();
    let rb = repo_beta.to_str().unwrap();
    let cairn_arg = cairn_dir.to_str().unwrap();

    let run1 = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--plan-shared-libs",
            "--emit-cairn",
            cairn_arg,
            "--json",
            "--min-tokens",
            "20",
            ra,
            rb,
        ],
    );
    assert!(run1.status.success(), "stderr: {}", stderr(&run1));
    let json1: serde_json::Value = serde_json::from_slice(&run1.stdout).unwrap();
    let bundles = json1["shared_lib_bundles"]
        .as_array()
        .expect("expected shared_lib_bundles array in JSON");
    assert!(
        bundles.len() >= 2,
        "expected reuse-dep + new-shared-lib bundles, got {bundles:?}"
    );

    let has_reuse = bundles.iter().any(|b| {
        b["placement"]["recommendation"].as_str() == Some("reuse-existing-dependency")
            && b["placement"]["dep"]["unit"].as_str() == Some("common-dep")
    });
    assert!(
        has_reuse,
        "expected reuse-existing-dependency bundle: {bundles:?}"
    );

    let has_synth = bundles.iter().any(|b| {
        b["placement"]["recommendation"].as_str() == Some("synthesize-new-shared-lib")
            && b["consumers"].as_array().is_some_and(|c| c.len() == 2)
    });
    assert!(
        has_synth,
        "expected synthesize-new-shared-lib bundle for repo-alpha + repo-beta: {bundles:?}"
    );

    // Determinism: second run produces byte-for-byte identical JSON.
    let run2 = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--plan-shared-libs",
            "--json",
            "--min-tokens",
            "20",
            ra,
            rb,
        ],
    );
    assert!(run2.status.success(), "stderr: {}", stderr(&run2));
    assert_eq!(run1.stdout, run2.stdout);

    // Human rendering prints the shared-library bundle plans cleanly.
    let human = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--plan-shared-libs",
            "--min-tokens",
            "20",
            ra,
            rb,
        ],
    );
    assert!(human.status.success(), "stderr: {}", stderr(&human));
    let human_out = stdout(&human);
    assert!(
        human_out.contains("=== SHARED-LIBRARY BUNDLE PLANS ==="),
        "{human_out}"
    );
    assert!(human_out.contains("REUSE-DEP"), "{human_out}");
    assert!(human_out.contains("NEW-SHARED-LIB"), "{human_out}");

    // Inspect emitted Cairn proposals: must be non-empty and NEVER ask to edit read-only dep files!
    let mut proposal_dirs: Vec<PathBuf> = fs::read_dir(&cairn_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    proposal_dirs.sort();
    assert!(
        proposal_dirs.len() >= 2,
        "expected >= 2 Cairn proposals, got {proposal_dirs:?}"
    );
    for dir in &proposal_dirs {
        let proposal_md = fs::read_to_string(dir.join("proposal.md")).unwrap();
        let tasks_md = fs::read_to_string(dir.join("tasks.md")).unwrap();
        // Editable `**Repos**` / `**Files**` and `[parallel] Replace` tasks must NEVER name
        // `dep:cargo:common-dep@0.1.0`.
        for line in proposal_md.lines() {
            if line.starts_with("- **Repos**:") || line.starts_with("- **Files**:") {
                assert!(
                    !line.contains("dep:cargo:"),
                    "read-only dep leaked into editable Cairn Impact line: {line}"
                );
            }
        }
        for line in tasks_md.lines() {
            if line.contains("[parallel] Replace") {
                assert!(
                    !line.contains("dep:cargo:"),
                    "read-only dep leaked into editable Cairn Replace task: {line}"
                );
            }
        }
    }
}

#[test]
fn clear_cache_removes_both_main_cache_and_dep_cache_dir_entries() {
    let root = TempRoot::new("clear-cache");
    let cache_home = root.0.join("xdg-cache");
    let target_dir = root.0.join("cargo-target");

    let dep = root.0.join("dep-clear");
    let app = root.0.join("app-clear");
    create_lib_crate(&dep, "dep-clear", "", PUB_DIGEST_FN);
    create_lib_crate(
        &app,
        "app-clear",
        &format!("dep-clear = {{ path = \"{}\" }}\n", dep.display()),
        PUB_DIGEST_FN,
    );

    // Populate both main cache (`extract-cache-v2.bin`) and `vein/deps/*.bin`.
    let populate = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "direct",
            "--offline",
            "--min-tokens",
            "20",
            app.to_str().unwrap(),
        ],
    );
    assert!(populate.status.success(), "stderr: {}", stderr(&populate));

    let main_cache = cache_home.join("vein/extract-cache-v2.bin");
    let deps_dir = cache_home.join("vein/deps");
    assert!(main_cache.is_file(), "expected main cache file");
    let dep_files_before: Vec<_> = fs::read_dir(&deps_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert!(
        !dep_files_before.is_empty(),
        "expected per-package dep cache files under {}",
        deps_dir.display()
    );

    // `--clear-cache --no-cache` clears BOTH main cache and every file under `vein/deps/`.
    let cleared = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--clear-cache",
            "--no-cache",
            "--min-tokens",
            "20",
            app.to_str().unwrap(),
        ],
    );
    assert!(cleared.status.success(), "stderr: {}", stderr(&cleared));
    assert!(!main_cache.exists(), "main cache file should be removed");
    let dep_files_after: Vec<_> = fs::read_dir(&deps_dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert!(
        dep_files_after.is_empty(),
        "vein/deps/ should be emptied by --clear-cache, found {dep_files_after:?}"
    );
}

#[test]
fn deps_owned_and_extract_nickel_never_mutate_discovered_external_deps() {
    let root = TempRoot::new("owned-and-nickel-ro");
    let cache_home = root.0.join("cache");
    let target_dir = root.0.join("target");

    let ext_dep = root.0.join("ext-lib");
    let app = root.0.join("app-only");

    // Put duplicated Rust AND duplicated Nickel files inside the external local path dep.
    let ncl_body = "\
let shared_policy = {
  max_retries = 5,
  backoff_ms = 250,
  timeout_secs = 30,
  jitter_pct = 15,
  strict_mode = true,
  tags = [\"alpha\", \"beta\", \"gamma\", \"delta\"],
} in
{ policy = shared_policy }
";
    create_lib_crate(
        &ext_dep,
        "ext-lib",
        "",
        &format!(
            "{PUB_DIGEST_FN}\n{}\n",
            PUB_DIGEST_FN.replace("pub fn shared_digest", "pub fn shared_digest_copy")
        ),
    );
    write_file(&ext_dep.join("policies/a.ncl"), ncl_body);
    write_file(&ext_dep.join("policies/b.ncl"), ncl_body);

    create_lib_crate(
        &app,
        "app-only",
        &format!("ext-lib = {{ path = \"{}\" }}\n", ext_dep.display()),
        PUB_DIGEST_FN,
    );
    write_file(&app.join("policies/app_a.ncl"), ncl_body);
    write_file(&app.join("policies/app_b.ncl"), ncl_body);

    let ext_rs_before = fs::read_to_string(ext_dep.join("src/lib.rs")).unwrap();
    let ext_ncl_a_before = fs::read_to_string(ext_dep.join("policies/a.ncl")).unwrap();
    let ext_ncl_b_before = fs::read_to_string(ext_dep.join("policies/b.ncl")).unwrap();

    // (1) `--deps owned --extract --apply --include-same-repo ./app` must NOT mutate `ext-lib`.
    let out_rust = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "owned",
            "--offline",
            "--include-same-repo",
            "--extract",
            "--apply",
            "--json",
            "--min-tokens",
            "20",
            app.to_str().unwrap(),
        ],
    );
    assert!(out_rust.status.success(), "stderr: {}", stderr(&out_rust));
    assert_eq!(
        fs::read_to_string(ext_dep.join("src/lib.rs")).unwrap(),
        ext_rs_before,
        "external local path dep discovered via --deps owned must stay byte-for-byte untouched"
    );

    // (2) `--deps owned --extract-nickel policies/shared.ncl --apply --include-same-repo ./app`
    // may extract inside `app-only`, but MUST NOT touch `ext-lib` or create `ext-lib/policies/shared.ncl`.
    let out_ncl = run_vein(
        &cache_home,
        &target_dir,
        &[
            "--deps",
            "owned",
            "--offline",
            "--include-same-repo",
            "--extract-nickel",
            "policies/shared.ncl",
            "--apply",
            "--json",
            "--min-tokens",
            "10",
            app.to_str().unwrap(),
        ],
    );
    assert!(out_ncl.status.success(), "stderr: {}", stderr(&out_ncl));
    assert_eq!(
        fs::read_to_string(ext_dep.join("policies/a.ncl")).unwrap(),
        ext_ncl_a_before,
        "--extract-nickel must never edit read-only dep .ncl files"
    );
    assert_eq!(
        fs::read_to_string(ext_dep.join("policies/b.ncl")).unwrap(),
        ext_ncl_b_before,
        "--extract-nickel must never edit read-only dep .ncl files"
    );
    assert!(
        !ext_dep.join("policies/shared.ncl").exists(),
        "--extract-nickel must never create shared.ncl inside a read-only dep"
    );
    assert!(
        app.join("policies/shared.ncl").is_file(),
        "writable first-party repo should still get its extracted shared.ncl"
    );
}
