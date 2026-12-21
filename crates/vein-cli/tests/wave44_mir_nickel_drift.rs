//! Wave 44 Pillar #2 E2E tests:
//! - Cache-backed fast `--build-fleet-index` (bit-for-bit identical warm cache output & cache hits)
//! - MIR-enriched `FleetLeafIndex` via `--mir-manifest` + `vein guard` surfacing `mir_hash`
//! - Nickel-vs-Nickel contract drift via `--find-nickel-drift --fail-on-weaker-drift --json`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("vein-wave44-{label}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn create_leaf_repo(root: &Path, name: &str, mod_count: usize) -> PathBuf {
    let repo = root.join(name);
    fs::create_dir_all(repo.join("src")).expect("create src dir");
    fs::write(
        repo.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .expect("write Cargo.toml");

    let mut lib_rs = String::from(
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    );
    for idx in 0..mod_count {
        lib_rs.push_str(&format!("pub mod m{idx};\n"));
        let mod_src = format!(
            r#"pub fn check_digest_{idx}(s: &str) -> bool {{
    s.len() == {} && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}}
"#,
            32 + (idx % 32)
        );
        fs::write(repo.join(format!("src/m{idx}.rs")), mod_src).expect("write module");
    }
    fs::write(repo.join("src/lib.rs"), lib_rs).expect("write lib.rs");
    repo
}

#[test]
fn build_fleet_index_warm_cache_is_bit_for_bit_identical_and_hits_cache() {
    let tmp = TempDir::new("fleet-cache");
    let cache_home = tmp.path().join("xdg-cache");
    fs::create_dir_all(&cache_home).expect("create cache dir");

    let repo_a = create_leaf_repo(tmp.path(), "leaf-alpha", 12);
    let repo_b = create_leaf_repo(tmp.path(), "leaf-beta", 12);
    let out_cold = tmp.path().join("fleet-cold.json");
    let out_warm = tmp.path().join("fleet-warm.json");
    let out_nocache = tmp.path().join("fleet-nocache.json");

    let t_cold = Instant::now();
    let cold = Command::new(vein_bin())
        .env("XDG_CACHE_HOME", &cache_home)
        .args(["--build-fleet-index"])
        .arg(&out_cold)
        .arg("--cache-stats")
        .arg(&repo_a)
        .arg(&repo_b)
        .output()
        .expect("run cold build-fleet-index");
    let _cold_elapsed = t_cold.elapsed();
    assert!(
        cold.status.success(),
        "cold build failed: {}",
        String::from_utf8_lossy(&cold.stderr)
    );
    let cold_stderr = String::from_utf8_lossy(&cold.stderr);
    assert!(
        cold_stderr.contains("fleet-index cache:") && cold_stderr.contains("0 hits"),
        "expected cold cache stats with 0 hits, got: {cold_stderr}"
    );

    let t_warm = Instant::now();
    let warm = Command::new(vein_bin())
        .env("XDG_CACHE_HOME", &cache_home)
        .args(["--build-fleet-index"])
        .arg(&out_warm)
        .arg("--cache-stats")
        .arg(&repo_a)
        .arg(&repo_b)
        .output()
        .expect("run warm build-fleet-index");
    let _warm_elapsed = t_warm.elapsed();
    assert!(
        warm.status.success(),
        "warm build failed: {}",
        String::from_utf8_lossy(&warm.stderr)
    );
    let warm_stderr = String::from_utf8_lossy(&warm.stderr);
    assert!(
        warm_stderr.contains("fleet-index cache:") && warm_stderr.contains("0 misses"),
        "expected warm cache stats with 0 misses, got: {warm_stderr}"
    );

    let nocache = Command::new(vein_bin())
        .env("XDG_CACHE_HOME", &cache_home)
        .args(["--build-fleet-index"])
        .arg(&out_nocache)
        .arg("--no-cache")
        .arg(&repo_a)
        .arg(&repo_b)
        .output()
        .expect("run --no-cache build-fleet-index");
    assert!(
        nocache.status.success(),
        "no-cache build failed: {}",
        String::from_utf8_lossy(&nocache.stderr)
    );

    let cold_bytes = fs::read(&out_cold).expect("read cold index");
    let warm_bytes = fs::read(&out_warm).expect("read warm index");
    let nocache_bytes = fs::read(&out_nocache).expect("read nocache index");
    assert_eq!(
        cold_bytes, warm_bytes,
        "warm cache build must be bit-for-bit identical to cold build"
    );
    assert_eq!(
        cold_bytes, nocache_bytes,
        "--no-cache build must be bit-for-bit identical to cached build"
    );
}

#[test]
fn build_fleet_index_mir_manifest_populates_mir_fields_and_guard_surfaces_mir_hash() {
    let tmp = TempDir::new("mir-manifest");
    let cache_home = tmp.path().join("xdg-cache");
    fs::create_dir_all(&cache_home).expect("create cache dir");

    let leaf_repo = create_leaf_repo(tmp.path(), "content-identity-core", 0);
    let manifest_path = tmp.path().join("vein-mir.json");
    fs::write(
        &manifest_path,
        r#"{
  "schema_version": 1,
  "functions": [
    {
      "repo": "content-identity-core",
      "crate_name": "content_identity_core",
      "symbol": "content_identity_core::is_blake3_hex",
      "path": "src/lib.rs",
      "line": 1,
      "param_types": ["&str"],
      "return_type": "bool",
      "is_pure": true,
      "has_mut_ref": false,
      "normalized_mir_ops": [
        "_1 = len(_0)",
        "_2 = Eq(_1, 64)",
        "return _2"
      ]
    }
  ]
}"#,
    )
    .expect("write MIR manifest");

    let index_path = tmp.path().join("fleet.json");
    let build = Command::new(vein_bin())
        .env("XDG_CACHE_HOME", &cache_home)
        .args(["--build-fleet-index"])
        .arg(&index_path)
        .args(["--mir-manifest"])
        .arg(&manifest_path)
        .arg(&leaf_repo)
        .output()
        .expect("run build-fleet-index --mir-manifest");
    assert!(
        build.status.success(),
        "build-fleet-index --mir-manifest failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let index_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&index_path).expect("read fleet.json"))
            .expect("parse fleet.json");
    let entries = index_json["entries"].as_array().expect("entries array");
    assert_eq!(entries.len(), 1);
    let mir_hash = entries[0]["mir_hash"]
        .as_str()
        .expect("mir_hash must be populated");
    assert_eq!(mir_hash.len(), 64);
    let mir_summary = entries[0]["mir_summary"]
        .as_str()
        .expect("mir_summary must be populated");
    assert!(mir_summary.contains("(&str) -> bool"));

    // Verify `vein guard` surfaces `mir_hash` on a consumer duplicate of the MIR-enriched entry.
    let consumer = tmp.path().join("consumer-app");
    fs::create_dir_all(consumer.join("src")).expect("create consumer src");
    fs::write(
        consumer.join("Cargo.toml"),
        "[package]\nname = \"consumer-app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write consumer Cargo.toml");
    let consumer_lib = consumer.join("src/lib.rs");
    fs::write(
        &consumer_lib,
        r#"pub fn local_is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    )
    .expect("write consumer lib.rs");

    let guard = Command::new(vein_bin())
        .args(["guard"])
        .arg(&consumer_lib)
        .args(["--repo"])
        .arg(&consumer)
        .args(["--fleet-index"])
        .arg(&index_path)
        .arg("--json")
        .output()
        .expect("run vein guard");
    assert!(
        guard.status.success(),
        "vein guard failed: {}",
        String::from_utf8_lossy(&guard.stderr)
    );
    let guard_json: serde_json::Value =
        serde_json::from_slice(&guard.stdout).expect("parse guard json");
    let findings = guard_json["findings"].as_array().expect("findings array");
    assert!(
        findings
            .iter()
            .any(|f| f["mir_hash"].as_str() == Some(mir_hash)),
        "expected vein guard to surface mir_hash={mir_hash}, got: {guard_json}"
    );
}

#[test]
fn find_nickel_drift_catches_weaker_contracts_with_witness_and_gates_on_fail_flag() {
    let tmp = TempDir::new("nickel-drift");
    let repo_a = tmp.path().join("repo-a");
    let repo_b = tmp.path().join("repo-b");
    fs::create_dir_all(&repo_a).expect("create repo-a");
    fs::create_dir_all(&repo_b).expect("create repo-b");

    fs::write(
        repo_a.join("contracts.ncl"),
        r#"{
  Blake3Hex = std.contract.from_predicate (std.string.is_match "^[0-9a-f]{64}$"),
  StableId = std.contract.from_predicate (std.string.is_match "^[a-z][a-z0-9_-]{1,63}$"),
}
"#,
    )
    .expect("write repo-a contracts");
    fs::write(
        repo_b.join("contracts.ncl"),
        r#"{
  Sha256Hex = std.contract.from_predicate (std.string.is_match "^[0-9a-fA-F]{64}$"),
  StableId = std.contract.from_predicate (std.string.is_match "^[a-z0-9_-]+$"),
}
"#,
    )
    .expect("write repo-b contracts");

    let drifted = Command::new(vein_bin())
        .args(["--find-nickel-drift", "--fail-on-weaker-drift", "--json"])
        .arg(&repo_a)
        .arg(&repo_b)
        .output()
        .expect("run --find-nickel-drift");
    assert!(
        !drifted.status.success(),
        "expected non-zero exit with --fail-on-weaker-drift, stdout={}",
        String::from_utf8_lossy(&drifted.stdout)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&drifted.stdout).expect("parse nickel drift json");
    assert_eq!(report["mode"].as_str(), Some("find-nickel-drift"));
    assert_eq!(report["strictly_weaker_count"].as_u64(), Some(2));
    let findings = report["findings"].as_array().expect("findings array");
    assert!(
        findings.iter().any(|f| {
            f["relation"].as_str() == Some("strictly-weaker")
                && f["drift_symbol"].as_str() == Some("Sha256Hex")
                && f["witness"].as_str() == Some(&"A".repeat(64))
        }),
        "expected 64-byte uppercase hex witness, got: {report}"
    );
    assert!(
        findings.iter().any(|f| {
            f["relation"].as_str() == Some("strictly-weaker")
                && f["drift_symbol"].as_str() == Some("StableId")
                && f["witness"].as_str() == Some("0")
        }),
        "expected StableId witness \"0\", got: {report}"
    );

    // Align repo-b with repo-a and verify exit 0 with zero drift.
    fs::write(
        repo_b.join("contracts.ncl"),
        r#"{
  Sha256Hex = std.contract.from_predicate (std.string.is_match "^[0-9a-f]{64}$"),
  StableId = std.contract.from_predicate (std.string.is_match "^[a-z][a-z0-9_-]{1,63}$"),
}
"#,
    )
    .expect("align repo-b contracts");

    let aligned = Command::new(vein_bin())
        .args(["--find-nickel-drift", "--fail-on-weaker-drift", "--json"])
        .arg(&repo_a)
        .arg(&repo_b)
        .output()
        .expect("run aligned --find-nickel-drift");
    assert!(
        aligned.status.success(),
        "expected exit 0 when aligned, stderr={}",
        String::from_utf8_lossy(&aligned.stderr)
    );
    let aligned_report: serde_json::Value =
        serde_json::from_slice(&aligned.stdout).expect("parse aligned json");
    assert_eq!(aligned_report["strictly_weaker_count"].as_u64(), Some(0));
    assert_eq!(aligned_report["equivalent_count"].as_u64(), Some(2));
    assert!(
        aligned_report["findings"]
            .as_array()
            .is_some_and(Vec::is_empty)
    );
}
