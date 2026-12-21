//! Wave 49 Gap #2 E2E integration tests:
//!
//! 1. Resident `<2ms` Unix-socket `vein daemon` (`ping` -> `guard` via `--daemon-socket` with
//!    `--stdin` catching duplicate fleet primitive + Valence badge + transitive `[effect-leak]`
//!    -> hot-reload on `(mtime, len)` change -> graceful fallback when socket missing ->
//!    clean `shutdown` removing socket file).
//! 2. `vein --lang noble` (and `--lang all`) detecting alpha-equivalent duplicate `.nssa`
//!    Noble SSA kernels (`mem_fill`-style with `@pre`, `//` comments, `%reg` renaming,
//!    `buf.u8`, `buf.store.u8`, `i64.add`, `for`, `if`, `yield`, `ret`, `const`) across
//!    two repositories, plus `vein guard` duplicate detection on `.nssa` files.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("vein-wave49-{label}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn write(&self, rel: &str, body: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, body).expect("write fixture file");
        full
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Ensures a spawned daemon child is killed if a test panics before sending `shutdown`.
struct ChildGuard(Option<Child>);

impl ChildGuard {
    fn take(&mut self) -> Option<Child> {
        self.0.take()
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn vein_bin() -> &'static str {
    env!("CARGO_BIN_EXE_vein")
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args(args)
        .output()
        .expect("execute vein binary")
}

fn run_vein_with_stdin(args: &[&str], stdin_src: &str) -> Output {
    let mut child = Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn vein binary");
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_src.as_bytes())
            .expect("write stdin source");
    }
    child.wait_with_output().expect("wait for vein binary")
}

#[cfg(unix)]
fn send_unix_rpc(sock: &Path, req: &serde_json::Value) -> Result<serde_json::Value, String> {
    use std::os::unix::net::UnixStream;

    let mut stream = UnixStream::connect(sock).map_err(|e| format!("connect: {e}"))?;
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
    let mut line = serde_json::to_vec(req).map_err(|e| e.to_string())?;
    line.push(b'\n');
    stream
        .write_all(&line)
        .and_then(|()| stream.flush())
        .map_err(|e| format!("write: {e}"))?;
    let mut reader = BufReader::new(stream);
    let mut resp_line = String::new();
    reader
        .read_line(&mut resp_line)
        .map_err(|e| format!("read: {e}"))?;
    serde_json::from_str(&resp_line).map_err(|e| format!("parse `{resp_line}`: {e}"))
}

#[cfg(unix)]
fn wait_for_daemon_ready(sock: &Path) -> serde_json::Value {
    let deadline = Instant::now() + Duration::from_secs(5);
    let ping = serde_json::json!({"op": "ping"});
    loop {
        if let Ok(resp) = send_unix_rpc(sock, &ping) {
            return resp;
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for vein daemon socket {}",
            sock.display()
        );
        thread::sleep(Duration::from_millis(10));
    }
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

#[cfg(unix)]
#[test]
fn daemon_unix_socket_ping_guard_hot_reload_fallback_and_shutdown() {
    let tmp = TempDir::new("daemon");

    // 1. Build a FleetLeafIndex with one pure validated primitive and one impure IO leaf.
    let pure_leaf = create_crate(
        tmp.path(),
        "content-identity-core",
        r#"pub fn is_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}
"#,
    );
    let impure_leaf = create_crate(
        tmp.path(),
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
    let index_path = tmp.path().join("fleet-index.json");
    let build_out = run_vein(&[
        "--build-fleet-index",
        index_path.to_str().expect("utf8"),
        "--json",
        pure_leaf.to_str().expect("utf8"),
        impure_leaf.to_str().expect("utf8"),
    ]);
    assert!(
        build_out.status.success(),
        "build-fleet-index failed:\nstderr={}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    let index_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&index_path).expect("read index")).expect("parse index");
    let entries = index_json["entries"].as_array().expect("entries");
    let expected_fleet_entries = entries.len();
    let b3_hash = entries
        .iter()
        .find(|e| e["fn_name"] == "is_blake3_hex")
        .expect("is_blake3_hex entry")["ast_hash"]
        .as_str()
        .expect("ast_hash")
        .to_owned();

    // 2. Write Valence proof cache and drift probe cache.
    let valence_path = tmp.path().join("valence-proof-cache.json");
    let valence_v1 = serde_json::json!({
        "schema": "valence.verification-cache.v1",
        "entries": {
            "receipt-lean": {
                "canonical_fn_blake3": b3_hash,
                "verdict": "Verified",
                "provenance_badge": "✓ Lean 4 proved",
                "observed_repos": ["content-identity-core"]
            }
        }
    });
    fs::write(
        &valence_path,
        serde_json::to_vec_pretty(&valence_v1).expect("encode valence v1"),
    )
    .expect("write valence v1");

    let drift_probes_path = tmp.path().join("drift-probes-v1.json");
    let drift_probes_json = serde_json::json!({
        "deadbeef01": {
            "equiv_ok": false,
            "left_implies_right": true,
            "right_implies_left": false,
            "counterexample": "b = 65 ('A')"
        }
    });
    fs::write(
        &drift_probes_path,
        serde_json::to_vec_pretty(&drift_probes_json).expect("encode drift probes"),
    )
    .expect("write drift probes");

    // 3. Start `vein daemon` on a temp Unix socket.
    let sock_path = tmp.path().join("vein-guard.sock");
    let child = Command::new(vein_bin())
        .env_remove("VEIN_FLEET_INDEX")
        .env_remove("VEIN_VALENCE_CACHE")
        .args([
            "daemon",
            "--socket",
            sock_path.to_str().expect("utf8"),
            "--fleet-index",
            index_path.to_str().expect("utf8"),
            "--valence-cache",
            valence_path.to_str().expect("utf8"),
            "--drift-probes",
            drift_probes_path.to_str().expect("utf8"),
            "--pure-scope",
            "custom-pure/src/**",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn vein daemon");
    let mut daemon = ChildGuard(Some(child));

    // 4. `ping` verifies schema + hot entry counts.
    let ping = wait_for_daemon_ready(&sock_path);
    assert_eq!(ping["ok"], true, "{ping:#}");
    assert_eq!(ping["schema"], "vein.daemon.rpc.v1", "{ping:#}");
    assert_eq!(ping["fleet_entries"], expected_fleet_entries, "{ping:#}");
    assert_eq!(ping["valence_entries"], 1, "{ping:#}");
    assert_eq!(ping["drift_probe_entries"], 1, "{ping:#}");

    // 5. Direct Unix-socket `guard` request runs from hot RAM in <10ms and catches both
    //    `duplicate-primitive` (with Valence badge) and transitive `effect-leak`!
    let proposed_src = r#"use io_leaf::load_manifest_bytes;

pub fn check_digest(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn parse_header_fleet(path: &str) -> Vec<u8> {
    call_fleet_loader(path)
}

fn call_fleet_loader(path: &str) -> Vec<u8> {
    load_manifest_bytes(path)
}
"#;
    let logical_core_file = tmp.path().join("custom-pure/src/lib.rs");

    // Warm up one call, then measure direct Unix-socket RTT to verify <10ms latency.
    let direct_req = serde_json::json!({
        "op": "guard",
        "path": logical_core_file.to_str().expect("utf8"),
        "source": proposed_src,
    });
    let _warm = send_unix_rpc(&sock_path, &direct_req).expect("warm guard rpc");
    let t0 = Instant::now();
    let direct_resp = send_unix_rpc(&sock_path, &direct_req).expect("measured guard rpc");
    let rtt = t0.elapsed();
    assert!(
        rtt < Duration::from_millis(10),
        "expected hot daemon Unix-socket guard RTT < 10ms, got {rtt:?}"
    );
    assert_eq!(direct_resp["mode"], "guard", "{direct_resp:#}");
    assert_eq!(direct_resp["duplicate_count"], 1, "{direct_resp:#}");
    assert!(
        direct_resp["effect_leak_count"].as_u64().unwrap_or(0) >= 2,
        "{direct_resp:#}"
    );

    // 6. CLI `vein guard --daemon-socket <SOCK> --stdin` forwards through the daemon and
    //    enforces `--fail-on-duplicates` + `--fail-on-effect-leaks`!
    let cli_out = run_vein_with_stdin(
        &[
            "guard",
            logical_core_file.to_str().expect("utf8"),
            "--daemon-socket",
            sock_path.to_str().expect("utf8"),
            "--stdin",
            "--fail-on-duplicates",
            "--fail-on-effect-leaks",
            "--json",
        ],
        proposed_src,
    );
    assert!(
        !cli_out.status.success(),
        "expected guard --daemon-socket to exit non-zero on duplicate + effect-leak:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cli_out.stdout),
        String::from_utf8_lossy(&cli_out.stderr),
    );
    let cli_report: serde_json::Value =
        serde_json::from_slice(&cli_out.stdout).expect("parse cli daemon guard json");
    let findings = cli_report["findings"].as_array().expect("findings array");

    let dup = findings
        .iter()
        .find(|f| f["kind"] == "duplicate-primitive" && f["symbol"] == "check_digest")
        .expect("duplicate-primitive finding");
    assert_eq!(
        dup["canonical_import"], "use content_identity_core::is_blake3_hex",
        "{dup:#}"
    );
    assert!(
        dup["provenance_badges"]["summary_line"]
            .as_str()
            .is_some_and(|s| s.contains("✓ Lean 4 proved")),
        "{dup:#}"
    );

    let leak = findings
        .iter()
        .find(|f| f["kind"] == "effect-leak" && f["symbol"] == "parse_header_fleet")
        .expect("transitive effect-leak finding");
    assert_eq!(
        leak["effect_witness_chain"].as_str(),
        Some(
            "parse_header_fleet -> call_fleet_loader -> io_leaf::load_manifest_bytes -> read_disk -> std::fs::read"
        ),
        "{leak:#}"
    );

    // 7. Hot-reload check: updating `valence-proof-cache.json` on disk changes `(mtime, len)`
    //    and the daemon reloads it automatically on the next request without restarting!
    let valence_v2 = serde_json::json!({
        "schema": "valence.verification-cache.v1",
        "entries": {
            "receipt-lean": {
                "canonical_fn_blake3": b3_hash,
                "verdict": "Verified",
                "provenance_badge": "✓ Lean 4 proved",
                "observed_repos": ["content-identity-core"]
            },
            "receipt-fcis": {
                "canonical_fn_blake3": b3_hash,
                "verdict": "Verified",
                "provenance_badge": "✓ FCIS pure",
                "observed_repos": ["content-identity-core", "vein"]
            }
        }
    });
    fs::write(
        &valence_path,
        serde_json::to_vec_pretty(&valence_v2).expect("encode valence v2"),
    )
    .expect("write valence v2");
    let ping_after = send_unix_rpc(&sock_path, &serde_json::json!({"op": "ping"})).expect("ping2");
    assert_eq!(ping_after["valence_entries"], 2, "{ping_after:#}");

    // 8. Graceful fallback when `--daemon-socket` points to a missing socket: falls back to
    //    normal local in-process `vein guard` with zero breakage!
    let missing_sock = tmp.path().join("does-not-exist.sock");
    let fallback_out = run_vein_with_stdin(
        &[
            "guard",
            logical_core_file.to_str().expect("utf8"),
            "--daemon-socket",
            missing_sock.to_str().expect("utf8"),
            "--fleet-index",
            index_path.to_str().expect("utf8"),
            "--pure-scope",
            "custom-pure/src/**",
            "--stdin",
            "--json",
        ],
        proposed_src,
    );
    assert!(
        fallback_out.status.success(),
        "missing socket must gracefully fall back to local guard:\nstderr={}",
        String::from_utf8_lossy(&fallback_out.stderr)
    );
    let fb_report: serde_json::Value =
        serde_json::from_slice(&fallback_out.stdout).expect("parse fallback json");
    assert_eq!(fb_report["duplicate_count"], 1, "{fb_report:#}");
    assert!(
        fb_report["effect_leak_count"].as_u64().unwrap_or(0) >= 2,
        "{fb_report:#}"
    );

    // 9. Clean `shutdown` exits with status 0 and removes the socket file.
    let bye = send_unix_rpc(&sock_path, &serde_json::json!({"op": "shutdown"})).expect("shutdown");
    assert_eq!(bye["ok"], true, "{bye:#}");
    assert_eq!(bye["status"], "shutting_down", "{bye:#}");

    let status = daemon
        .take()
        .expect("daemon child")
        .wait()
        .expect("wait on daemon");
    assert!(status.success(), "daemon should exit cleanly on shutdown");
    assert!(
        !sock_path.exists(),
        "daemon must clean up Unix socket on shutdown"
    );
}

#[test]
fn lang_noble_detects_alpha_equivalent_nssa_kernels_across_repos() {
    let tmp = TempDir::new("noble-e2e");

    tmp.write(
        "repo-alpha/kernels/mem_fill.nssa",
        r#"// Alpha repository pilot mem_fill kernel
@pre writable_slice %dst %len
@pre arg_bound %len 0 4096
fn mem_fill(%dst: buf.u8, %val: u8, %len: i64) -> i64 {
  %0: i64 = const 0
  %1: i64 = const 1
  for %i in %0..%len {
    buf.store.u8 %dst, %i, %val
  }
  %out: i64 = i64.add %len, %1
  if %out {
    yield %out
  }
  ret %out
}
"#,
    );
    tmp.write(
        "repo-beta/kernels/fill_buf.nssa",
        r#"// Beta repository duplicate with completely renamed SSA registers
@pre writable_slice %buffer %count
@pre arg_bound %count 0 4096
fn fill_buf(%buffer: buf.u8, %byte: u8, %count: i64) -> i64 {
  %zero: i64 = const 0
  %one: i64 = const 1
  for %cursor in %zero..%count {
    buf.store.u8 %buffer, %cursor, %byte
  }
  %res: i64 = i64.add %count, %one
  if %res {
    yield %res
  }
  ret %res
}
"#,
    );

    let repo_a = tmp.path().join("repo-alpha");
    let repo_b = tmp.path().join("repo-beta");

    // 1. `--lang noble` detects exact alpha-equivalent match across both repos.
    let out = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--min-tokens",
        "4",
        "--json",
        repo_a.to_str().expect("utf8"),
        repo_b.to_str().expect("utf8"),
    ]);
    assert!(
        out.status.success(),
        "vein --lang noble failed:\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse --lang noble json");
    let matches = report["matches"]
        .as_array()
        .or_else(|| report["report"]["matches"].as_array())
        .expect("matches array");
    assert!(
        matches.iter().any(|m| {
            ((m["left"]["symbol"] == "mem_fill" && m["right"]["symbol"] == "fill_buf")
                || (m["left"]["symbol"] == "fill_buf" && m["right"]["symbol"] == "mem_fill"))
                && m["exact_ast_match"] == "exact-normalized-ast"
        }),
        "expected exact Noble match mem_fill <-> fill_buf, got: {matches:#?}"
    );

    // 2. `--lang all` also picks up `.nssa` files automatically.
    let all_out = run_vein(&[
        "--no-cache",
        "--lang",
        "all",
        "--min-tokens",
        "4",
        "--json",
        repo_a.to_str().expect("utf8"),
        repo_b.to_str().expect("utf8"),
    ]);
    assert!(
        all_out.status.success(),
        "vein --lang all failed:\nstderr={}",
        String::from_utf8_lossy(&all_out.stderr)
    );
    let all_report: serde_json::Value =
        serde_json::from_slice(&all_out.stdout).expect("parse --lang all json");
    let all_matches = all_report["matches"]
        .as_array()
        .or_else(|| all_report["report"]["matches"].as_array())
        .expect("matches array");
    assert!(
        all_matches.iter().any(|m| {
            (m["left"]["symbol"] == "mem_fill" && m["right"]["symbol"] == "fill_buf")
                || (m["left"]["symbol"] == "fill_buf" && m["right"]["symbol"] == "mem_fill")
        }),
        "expected --lang all to include Noble match, got: {all_matches:#?}"
    );

    // 3. `vein guard` also flags duplicate `.nssa` kernels against a Noble FleetLeafIndex!
    let idx_path = tmp.path().join("noble-fleet.json");
    let idx_out = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--build-fleet-index",
        idx_path.to_str().expect("utf8"),
        repo_a.to_str().expect("utf8"),
    ]);
    assert!(
        idx_out.status.success(),
        "noble --build-fleet-index failed:\nstderr={}",
        String::from_utf8_lossy(&idx_out.stderr)
    );
    let guard_out = run_vein(&[
        "guard",
        repo_b.join("kernels/fill_buf.nssa").to_str().expect("utf8"),
        "--repo",
        repo_b.to_str().expect("utf8"),
        "--fleet-index",
        idx_path.to_str().expect("utf8"),
        "--fail-on-duplicates",
        "--json",
    ]);
    assert!(
        !guard_out.status.success(),
        "expected vein guard on duplicate .nssa kernel to fail closed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&guard_out.stdout),
        String::from_utf8_lossy(&guard_out.stderr),
    );
    let guard_json: serde_json::Value =
        serde_json::from_slice(&guard_out.stdout).expect("parse guard json");
    assert!(
        guard_json["duplicate_count"].as_u64().unwrap_or(0) >= 1,
        "{guard_json:#}"
    );
}
