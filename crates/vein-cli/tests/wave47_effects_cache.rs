//! Wave 47 Pillar #4 + #3 Consumer E2E integration tests:
//!
//! 1. `vein guard` catches direct and 2-hop transitive `std::fs::read` leaks inside an
//!    auto-detected `foo-core/src/lib.rs` pure scope (via both intra-file callees and
//!    `FleetLeafIndex` external callees), emitting exact transitive witness chains and
//!    Onix replacement hints, while honoring `--pure-scope` for custom scopes.
//! 2. `vein guard` and `vein mcp` (`vein_preflight` + `vein_find_similar`) surface
//!    `effect_mask`, `effect_names`, and Valence `valence.verification-cache.v1`
//!    provenance badges (`✓ Lean 4 proved · ✓ FCIS pure`) for matching canonical BLAKE3 hashes.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "vein-wave47-effects-cache-{label}-{}-{id}",
            std::process::id()
        ));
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

fn run_vein(args: &[&str]) -> Output {
    Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .env_remove("KAMACITE_DOMAIN_TYPES_RECEIPT")
        .env_remove("MNEME_PLAYBOOK_PATH")
        .args(args)
        .output()
        .expect("execute vein binary")
}

fn create_crate(root: &Path, name: &str, lib_rs: &str) -> PathBuf {
    let dir = root.join(name);
    fs::create_dir_all(dir.join("src")).expect("create src dir");
    fs::write(
        dir.join("Cargo.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    )
    .expect("write Cargo.toml");
    fs::write(dir.join("src/lib.rs"), lib_rs).expect("write src/lib.rs");
    dir
}

fn build_wave47_fleet_index(root: &Path) -> PathBuf {
    let pure_leaf = create_crate(
        root,
        "content-identity-core",
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    );
    let impure_leaf = create_crate(
        root,
        "io-leaf",
        r#"pub fn load_manifest_bytes(path: &str) -> Vec<u8> {
    let raw = read_disk(path);
    if raw.is_empty() { Vec::new() } else { raw }
}

fn read_disk(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_default()
}
"#,
    );
    let index_path = root.join("fleet-index.json");
    let out = run_vein(&[
        "--build-fleet-index",
        index_path.to_str().expect("utf8"),
        "--json",
        pure_leaf.to_str().expect("utf8"),
        impure_leaf.to_str().expect("utf8"),
    ]);
    assert!(
        out.status.success(),
        "vein --build-fleet-index failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    index_path
}

#[test]
fn guard_catches_two_hop_intra_file_and_fleet_transitive_fs_leaks_in_core_scope() {
    let tmp = TempDir::new("transitive-leaks");
    let index_path = build_wave47_fleet_index(tmp.path());

    // Verify FleetLeafIndex carries populated effect_mask and effect_witness.
    let index_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&index_path).expect("read index")).expect("parse index");
    let entries = index_json["entries"].as_array().expect("entries array");
    let io_entry = entries
        .iter()
        .find(|e| e["fn_name"] == "load_manifest_bytes")
        .expect("io_leaf::load_manifest_bytes entry");
    assert_ne!(
        io_entry["effect_mask"].as_u64().unwrap_or(0),
        0,
        "{io_entry:#}"
    );
    assert_eq!(
        io_entry["effect_witness"].as_str(),
        Some("io_leaf::load_manifest_bytes -> read_disk -> std::fs::read"),
        "{io_entry:#}"
    );

    let core_src = r#"use io_leaf::load_manifest_bytes;

pub fn pure_sum(xs: &[u64]) -> u64 {
    let mut acc = 0u64;
    for x in xs {
        acc = acc.wrapping_add(*x);
    }
    acc
}

pub fn parse_header_local(path: &str) -> Vec<u8> {
    load_default_local(path)
}

fn load_default_local(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_default()
}

pub fn parse_header_fleet(path: &str) -> Vec<u8> {
    call_fleet_loader(path)
}

fn call_fleet_loader(path: &str) -> Vec<u8> {
    load_manifest_bytes(path)
}
"#;
    let core_crate = create_crate(tmp.path(), "foo-core", core_src);
    let core_file = core_crate.join("src/lib.rs");

    let out = run_vein(&[
        "guard",
        core_file.to_str().expect("utf8"),
        "--repo",
        core_crate.to_str().expect("utf8"),
        "--fleet-index",
        index_path.to_str().expect("utf8"),
        "--fail-on-effect-leaks",
        "--json",
    ]);
    assert!(
        !out.status.success(),
        "expected --fail-on-effect-leaks to exit non-zero:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse guard json");
    assert!(
        report["effect_leak_count"].as_u64().unwrap_or(0) >= 4,
        "{report:#}"
    );
    let findings = report["findings"].as_array().expect("findings array");

    // 1. Pure helper must NOT be flagged.
    assert!(
        !findings.iter().any(|f| f["symbol"] == "pure_sum"),
        "pure_sum must not emit effect-leak: {report:#}"
    );

    // 2. Intra-file 2-hop transitive leak: parse_header_local -> load_default_local -> std::fs::read
    let local_leak = findings
        .iter()
        .find(|f| f["kind"] == "effect-leak" && f["symbol"] == "parse_header_local")
        .expect("parse_header_local effect-leak finding");
    assert_eq!(
        local_leak["effect_witness_chain"].as_str(),
        Some("parse_header_local -> load_default_local -> std::fs::read"),
        "{local_leak:#}"
    );
    assert!(
        local_leak["effect_names"]
            .as_array()
            .expect("effect_names")
            .iter()
            .any(|v| v == "FS"),
        "{local_leak:#}"
    );
    assert!(
        local_leak["onix_replacement_hint"]
            .as_str()
            .is_some_and(|h| h.contains("choregraph")),
        "{local_leak:#}"
    );

    // 3. FleetLeafIndex 2-hop transitive leak:
    //    parse_header_fleet -> call_fleet_loader -> io_leaf::load_manifest_bytes -> read_disk -> std::fs::read
    let fleet_leak = findings
        .iter()
        .find(|f| f["kind"] == "effect-leak" && f["symbol"] == "parse_header_fleet")
        .expect("parse_header_fleet effect-leak finding");
    assert_eq!(
        fleet_leak["effect_witness_chain"].as_str(),
        Some(
            "parse_header_fleet -> call_fleet_loader -> io_leaf::load_manifest_bytes -> read_disk -> std::fs::read"
        ),
        "{fleet_leak:#}"
    );
    assert!(
        fleet_leak["onix_replacement_hint"]
            .as_str()
            .is_some_and(|h| h.contains("choregraph")),
        "{fleet_leak:#}"
    );

    // 4. Non-core scope (`foo-cli/src/lib.rs`) is clean by default, and guarded when `--pure-scope` is supplied.
    let cli_crate = create_crate(tmp.path(), "foo-cli", core_src);
    let cli_file = cli_crate.join("src/lib.rs");
    let non_core = run_vein(&[
        "guard",
        cli_file.to_str().expect("utf8"),
        "--repo",
        cli_crate.to_str().expect("utf8"),
        "--fleet-index",
        index_path.to_str().expect("utf8"),
        "--fail-on-effect-leaks",
        "--json",
    ]);
    assert!(
        non_core.status.success(),
        "non-core scope should not emit effect-leak by default:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&non_core.stdout),
        String::from_utf8_lossy(&non_core.stderr),
    );
    let non_core_json: serde_json::Value =
        serde_json::from_slice(&non_core.stdout).expect("parse non-core json");
    assert_eq!(non_core_json["effect_leak_count"], 0, "{non_core_json:#}");

    let scoped = run_vein(&[
        "guard",
        cli_file.to_str().expect("utf8"),
        "--repo",
        cli_crate.to_str().expect("utf8"),
        "--fleet-index",
        index_path.to_str().expect("utf8"),
        "--pure-scope",
        "foo-cli/src/**",
        "--fail-on-effect-leaks",
        "--json",
    ]);
    assert!(
        !scoped.status.success(),
        "explicit --pure-scope must catch effect leaks:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&scoped.stdout),
        String::from_utf8_lossy(&scoped.stderr),
    );
    let scoped_json: serde_json::Value =
        serde_json::from_slice(&scoped.stdout).expect("parse scoped json");
    assert!(
        scoped_json["effect_leak_count"].as_u64().unwrap_or(0) >= 4,
        "{scoped_json:#}"
    );
}

#[test]
fn guard_and_mcp_surface_valence_proof_badges_and_effect_metadata() {
    let tmp = TempDir::new("valence-badges");
    let index_path = build_wave47_fleet_index(tmp.path());

    let index_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&index_path).expect("read index")).expect("parse index");
    let b3_entry = index_json["entries"]
        .as_array()
        .expect("entries")
        .iter()
        .find(|e| e["fn_name"] == "is_blake3_hex")
        .expect("is_blake3_hex entry");
    let canonical_hash = b3_entry["ast_hash"].as_str().expect("ast_hash").to_owned();

    let valence_cache_path = tmp.path().join("valence-proof-cache.json");
    let valence_json = serde_json::json!({
        "schema": "valence.verification-cache.v1",
        "entries": {
            "receipt-lean": {
                "canonical_fn_blake3": canonical_hash,
                "verdict": "Verified",
                "provenance_badge": "✓ Lean 4 proved",
                "observed_repos": ["content-identity-core", "vein"]
            },
            "receipt-fcis": {
                "canonical_fn_blake3": canonical_hash,
                "verdict": "Verified",
                "provenance_badge": "✓ FCIS pure",
                "observed_repos": ["content-identity-core"]
            }
        }
    });
    fs::write(
        &valence_cache_path,
        serde_json::to_vec_pretty(&valence_json).expect("encode valence cache"),
    )
    .expect("write valence cache");

    // 1. `vein guard` annotates duplicate-primitive with Valence provenance badges (JSON & human).
    let consumer = create_crate(
        tmp.path(),
        "consumer-service",
        r#"pub fn check_digest(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    );
    let consumer_file = consumer.join("src/lib.rs");

    let guard_json_out = run_vein(&[
        "guard",
        consumer_file.to_str().expect("utf8"),
        "--repo",
        consumer.to_str().expect("utf8"),
        "--fleet-index",
        index_path.to_str().expect("utf8"),
        "--valence-cache",
        valence_cache_path.to_str().expect("utf8"),
        "--json",
    ]);
    assert!(
        guard_json_out.status.success(),
        "vein guard json failed:\nstderr={}",
        String::from_utf8_lossy(&guard_json_out.stderr)
    );
    let guard_report: serde_json::Value =
        serde_json::from_slice(&guard_json_out.stdout).expect("parse guard json");
    let dup = guard_report["findings"]
        .as_array()
        .expect("findings")
        .iter()
        .find(|f| f["kind"] == "duplicate-primitive")
        .expect("duplicate-primitive finding");
    assert_eq!(
        dup["provenance_badges"]["badges"],
        serde_json::json!(["✓ Lean 4 proved", "✓ FCIS pure"]),
        "{dup:#}"
    );
    assert_eq!(dup["provenance_badges"]["verified_count"], 2, "{dup:#}");
    assert_eq!(dup["provenance_badges"]["repo_count"], 2, "{dup:#}");
    assert!(
        dup["provenance_badges"]["summary_line"]
            .as_str()
            .is_some_and(|s| s.contains("✓ Lean 4 proved · ✓ FCIS pure")),
        "{dup:#}"
    );

    let guard_human_out = run_vein(&[
        "guard",
        consumer_file.to_str().expect("utf8"),
        "--repo",
        consumer.to_str().expect("utf8"),
        "--fleet-index",
        index_path.to_str().expect("utf8"),
        "--valence-cache",
        valence_cache_path.to_str().expect("utf8"),
    ]);
    assert!(guard_human_out.status.success());
    let human_stdout = String::from_utf8_lossy(&guard_human_out.stdout);
    assert!(
        human_stdout.contains("✓ Lean 4 proved · ✓ FCIS pure"),
        "expected human output to include Valence badge summary:\n{human_stdout}"
    );

    // 2. `vein mcp --valence-cache <PATH> --pure-scope <SCOPE>` surfaces effect_mask,
    //    effect_names, and valence_provenance on both `vein_preflight` and `vein_find_similar`.
    let mut child = Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args([
            "mcp",
            "--valence-cache",
            valence_cache_path.to_str().expect("utf8"),
            "--pure-scope",
            "crates/kernel/src/**",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn vein mcp");

    let req_init = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {}
    });
    let req_preflight_pure = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "tools/call",
        "params": {
            "name": "vein_preflight",
            "arguments": {
                "query": "blake3 hex",
                "fleet_index_path": index_path.to_str().expect("utf8")
            }
        }
    });
    let req_preflight_impure = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "tools/call",
        "params": {
            "name": "vein_preflight",
            "arguments": {
                "query": "load manifest bytes",
                "fleet_index_path": index_path.to_str().expect("utf8")
            }
        }
    });
    let req_similar = serde_json::json!({
        "jsonrpc": "2.0",
        "id": 4,
        "method": "tools/call",
        "params": {
            "name": "vein_find_similar",
            "arguments": {
                "snippet": "pub fn check_digest(hex: &str) -> bool { hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) }",
                "fleet_index": index_path.to_str().expect("utf8"),
                "min_tokens": 8
            }
        }
    });

    {
        let stdin = child.stdin.as_mut().expect("mcp stdin");
        for req in [
            &req_init,
            &req_preflight_pure,
            &req_preflight_impure,
            &req_similar,
        ] {
            writeln!(stdin, "{req}").expect("write mcp request");
        }
    }
    let output = child.wait_with_output().expect("wait on vein mcp");
    assert!(
        output.status.success(),
        "vein mcp failed:\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<serde_json::Value> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse rpc line"))
        .collect();
    assert_eq!(lines.len(), 4, "expected 4 RPC responses:\n{stdout}");

    // Parse tool result payloads.
    let parse_tool_payload = |resp: &serde_json::Value| -> serde_json::Value {
        assert_eq!(resp["result"]["isError"], false, "{resp:#}");
        let text = resp["result"]["content"][0]["text"]
            .as_str()
            .expect("tool content text");
        serde_json::from_str(text).expect("parse tool JSON")
    };

    let preflight_pure = parse_tool_payload(&lines[1]);
    let prim_b3 = &preflight_pure["fleet_primitives"][0];
    assert_eq!(prim_b3["fn_name"], "is_blake3_hex", "{preflight_pure:#}");
    assert_eq!(prim_b3["effect_mask"], 0, "{prim_b3:#}");
    assert_eq!(
        prim_b3["effect_names"],
        serde_json::json!([]),
        "{prim_b3:#}"
    );
    assert_eq!(
        prim_b3["valence_provenance"]["badges"],
        serde_json::json!(["✓ Lean 4 proved", "✓ FCIS pure"]),
        "{prim_b3:#}"
    );
    assert!(
        prim_b3["valence_provenance"]["summary_line"]
            .as_str()
            .is_some_and(|s| s.contains("✓ Lean 4 proved · ✓ FCIS pure")),
        "{prim_b3:#}"
    );

    let preflight_impure = parse_tool_payload(&lines[2]);
    let prim_io = &preflight_impure["fleet_primitives"][0];
    assert_eq!(
        prim_io["fn_name"], "load_manifest_bytes",
        "{preflight_impure:#}"
    );
    assert_ne!(
        prim_io["effect_mask"].as_u64().unwrap_or(0),
        0,
        "{prim_io:#}"
    );
    assert!(
        prim_io["effect_names"]
            .as_array()
            .expect("effect_names")
            .iter()
            .any(|v| v == "FS"),
        "{prim_io:#}"
    );
    assert!(
        prim_io["effect_witness"]
            .as_str()
            .is_some_and(|w| w.contains("std::fs::read")),
        "{prim_io:#}"
    );

    let similar = parse_tool_payload(&lines[3]);
    let sim_res = &similar["results"][0];
    assert_eq!(sim_res["effect_mask"], 0, "{sim_res:#}");
    assert_eq!(
        sim_res["effect_names"],
        serde_json::json!([]),
        "{sim_res:#}"
    );
    assert_eq!(
        sim_res["valence_provenance"]["badges"],
        serde_json::json!(["✓ Lean 4 proved", "✓ FCIS pure"]),
        "{sim_res:#}"
    );
    assert!(
        sim_res["valence_provenance"]["summary_line"]
            .as_str()
            .is_some_and(|s| s.contains("✓ Lean 4 proved · ✓ FCIS pure")),
        "{sim_res:#}"
    );
}

#[test]
fn guard_shell_source_scopes_anchored_and_rejects_symlinked_dylint_toml() {
    let tmp = TempDir::new("shell-scopes-security");
    let leaky_src = r#"pub fn read_disk(p: &str) -> Vec<u8> {
    std::fs::read(p).unwrap_or_default()
}
"#;
    // Place repo under a host ancestor named `host-shell-dir` so an unanchored or
    // raw-path check would falsely exempt `crates/foo-core/src/lib.rs`.
    let repo_root = tmp.path().join("host-shell-dir").join("my-repo");
    fs::create_dir_all(repo_root.join("crates/foo-core/src")).expect("create core src");
    fs::write(
        repo_root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/foo-core\"]\n",
    )
    .expect("write workspace Cargo.toml");
    fs::write(
        repo_root.join("crates/foo-core/Cargo.toml"),
        "[package]\nname = \"foo-core\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    )
    .expect("write member Cargo.toml");
    let core_file = repo_root.join("crates/foo-core/src/lib.rs");
    fs::write(&core_file, leaky_src).expect("write core lib.rs");

    // 1. Ancestor dir name (`host-shell-dir`) and unanchored suffix (`src/lib.rs`) MUST NOT exempt.
    fs::write(
        repo_root.join("dylint.toml"),
        "[octet]\nshell_source_scopes = [\"host-shell-dir\", \"src/lib.rs\", \"my-repo/crates/foo-core/src/lib.rs\"]\n",
    )
    .expect("write dylint.toml");
    let out = run_vein(&[
        "guard",
        core_file.to_str().expect("utf8"),
        "--repo",
        repo_root.to_str().expect("utf8"),
        "--fail-on-effect-leaks",
        "--json",
    ]);
    assert!(
        !out.status.success(),
        "ancestor/suffix/repo-qualified shell_source_scopes must NOT exempt pure core:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse json");
    assert!(
        report["effect_leak_count"].as_u64().unwrap_or(0) >= 1,
        "{report:#}"
    );

    // 2. Exact anchored repo-relative path DOES exempt when dylint.toml is a regular file.
    fs::write(
        repo_root.join("dylint.toml"),
        "[octet]\nshell_source_scopes = [\"crates/foo-core/src/lib.rs\"]\n",
    )
    .expect("write regular dylint.toml");
    let exempt_out = run_vein(&[
        "guard",
        core_file.to_str().expect("utf8"),
        "--repo",
        repo_root.to_str().expect("utf8"),
        "--fail-on-effect-leaks",
        "--json",
    ]);
    assert!(
        exempt_out.status.success(),
        "anchored repo-relative shell_source_scopes must exempt declared adapter:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&exempt_out.stdout),
        String::from_utf8_lossy(&exempt_out.stderr),
    );

    // 3. Symlinked dylint.toml MUST be rejected fail-closed (effect-leak still fires!).
    #[cfg(unix)]
    {
        let external_dylint = tmp.path().join("external-dylint.toml");
        fs::write(
            &external_dylint,
            "[octet]\nshell_source_scopes = [\"crates/foo-core/src/lib.rs\"]\n",
        )
        .expect("write external dylint.toml");
        fs::remove_file(repo_root.join("dylint.toml")).expect("remove regular dylint.toml");
        std::os::unix::fs::symlink(&external_dylint, repo_root.join("dylint.toml"))
            .expect("symlink dylint.toml");
        let symlink_out = run_vein(&[
            "guard",
            core_file.to_str().expect("utf8"),
            "--repo",
            repo_root.to_str().expect("utf8"),
            "--fail-on-effect-leaks",
            "--json",
        ]);
        assert!(
            !symlink_out.status.success(),
            "symlinked dylint.toml must be rejected fail-closed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&symlink_out.stdout),
            String::from_utf8_lossy(&symlink_out.stderr),
        );
        let sym_report: serde_json::Value =
            serde_json::from_slice(&symlink_out.stdout).expect("parse symlink json");
        assert!(
            sym_report["effect_leak_count"].as_u64().unwrap_or(0) >= 1,
            "{sym_report:#}"
        );
    }
}
