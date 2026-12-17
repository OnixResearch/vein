//! Wave-40 E2E tests for `--verify-triple-kernel` (Lean 4.35, `#print axioms` 3-axiom
//! allowlist, `leanexport`, `nanoda_bin` strict 8 MiB stack, `con-ron --verified --jobs=1`,
//! and `leanchecker-paranoid --fresh --from-export --verbose`, zero stray `.olean`s, positive
//! and negative controls) and the `nssa`, `c`, and `go` language frontends (`--lang nssa,c,go`,
//! `--blocks`, `--check-schema-drift`, and `--build-fleet-index`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vein-wave40-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn write(&self, rel: &str, contents: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(&p, contents).expect("write fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn vein(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(args)
        .output()
        .expect("run vein binary")
}

fn has_triple_kernel_tools() -> bool {
    let path_var = std::env::var("PATH").unwrap_or_default();
    ["lean", "leanexport", "nanoda_bin", "con-ron", "leanchecker-paranoid"]
        .iter()
        .all(|tool| {
            std::env::split_paths(&path_var).any(|dir| {
                let p = dir.join(tool);
                p.is_file()
            })
        })
}

fn count_oleans(dir: &Path) -> usize {
    fn walk(d: &Path, acc: &mut usize) {
        let Ok(rd) = fs::read_dir(d) else { return };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                walk(&p, acc);
            } else if p.extension().and_then(|e| e.to_str()) == Some("olean") {
                *acc += 1;
            }
        }
    }
    let mut n = 0;
    walk(dir, &mut n);
    n
}

#[test]
fn verify_triple_kernel_accepts_clean_theorem_and_leaves_zero_oleans() {
    if !has_triple_kernel_tools() {
        eprintln!("skipping live triple-kernel test: toolchain not on PATH");
        return;
    }
    let dir = TempDir::new("tk-ok");
    let lean_file = dir.write(
        "CleanCert.lean",
        "\
namespace Noble.Test
theorem add_zero_eq (n : Nat) : n + 0 = n := Nat.add_zero n
theorem mul_one_eq (n : Nat) : n * 1 = n := Nat.mul_one n
end Noble.Test
",
    );
    let out = vein(&[
        "--verify-triple-kernel",
        "--json",
        lean_file.to_str().expect("utf8 path"),
    ]);
    assert!(
        out.status.success(),
        "expected triple-kernel PASS:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("valid JSON output");
    assert_eq!(json["mode"], "verify-triple-kernel");
    assert_eq!(json["report"]["modules_checked"], 1);
    assert_eq!(json["report"]["modules_passed"], 1);
    assert_eq!(json["report"]["modules_failed"], 0);
    assert_eq!(json["report"]["nanoda_stack_size_bytes"], 8_388_608);
    let m = &json["report"]["modules"][0];
    assert_eq!(m["passed"], true);
    assert_eq!(m["leanchecker_paranoid_passed"], true);
    assert!(m["nanoda_declarations_checked"].as_u64().unwrap_or(0) > 0);
    assert!(m["con_ron_declarations_checked"].as_u64().unwrap_or(0) > 0);
    // Zero stray `.olean` files left behind in the repository directory!
    assert_eq!(count_oleans(&dir.0), 0);
}

#[test]
fn verify_triple_kernel_rejects_sorry_and_native_decide_and_bv_decide_fail_closed() {
    if !has_triple_kernel_tools() {
        eprintln!("skipping live triple-kernel negative controls: toolchain not on PATH");
        return;
    }

    // 1. Negative control: `sorry`
    let sorry_dir = TempDir::new("tk-sorry");
    let sorry_file = sorry_dir.write(
        "SorryCert.lean",
        "theorem bad_sorry : 1 = 2 := by sorry\n",
    );
    let out = vein(&[
        "--verify-triple-kernel",
        "--json",
        sorry_file.to_str().expect("utf8"),
    ]);
    assert!(
        !out.status.success(),
        "sorry MUST be rejected fail-closed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(count_oleans(&sorry_dir.0), 0);

    // 2. Negative control: `native_decide`
    let nd_dir = TempDir::new("tk-native-decide");
    let nd_file = nd_dir.write(
        "NativeDecideCert.lean",
        "theorem bad_nd : (1 + 1 == 2) = true := by native_decide\n",
    );
    let out = vein(&[
        "--verify-triple-kernel",
        "--json",
        nd_file.to_str().expect("utf8"),
    ]);
    assert!(
        !out.status.success(),
        "native_decide MUST be rejected fail-closed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("unpermitted Lean axiom") || stderr.contains("native_decide"),
        "expected unpermitted axiom diagnostic, got: {stderr}"
    );
    assert_eq!(count_oleans(&nd_dir.0), 0);

    // 3. Negative control: SAT-backed `bv_decide` (introduces native `._native.bv_decide.*` / `Lean.ofReduceBool` axiom)
    let bv_dir = TempDir::new("tk-bv-decide");
    let bv_file = bv_dir.write(
        "BvDecideCert.lean",
        "import Std.Tactic.BVDecide\ntheorem bad_bv (x y : BitVec 8) : (x &&& y) + (x ||| y) = x + y := by bv_decide\n",
    );
    let out = vein(&[
        "--verify-triple-kernel",
        "--json",
        bv_file.to_str().expect("utf8"),
    ]);
    assert!(
        !out.status.success(),
        "bv_decide MUST be rejected fail-closed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let bv_stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        bv_stderr.contains("unpermitted Lean axiom") && bv_stderr.contains("bv_decide"),
        "expected unpermitted bv_decide axiom diagnostic, got: {bv_stderr}"
    );
    assert_eq!(count_oleans(&bv_dir.0), 0);

    // 4. Negative control: custom `axiom`
    let ax_dir = TempDir::new("tk-axiom");
    let ax_file = ax_dir.write(
        "CustomAxiomCert.lean",
        "axiom sneaky_oracle : False\ntheorem bad_ax : False := sneaky_oracle\n",
    );
    let out = vein(&[
        "--verify-triple-kernel",
        "--json",
        ax_file.to_str().expect("utf8"),
    ]);
    assert!(
        !out.status.success(),
        "custom axiom MUST be rejected fail-closed"
    );
    assert_eq!(count_oleans(&ax_dir.0), 0);
}

#[test]
fn nssa_c_go_frontends_scan_blocks_schema_drift_and_fleet_index() {
    let dir = TempDir::new("langs-e2e");

    // 1. NSSA pair with identical `SwImportId` hash under different human aliases + `@inv` loop
    dir.write(
        "repo-a/kernels/a.nssa",
        r#"
@type Port = u64 where 1 <= self && self <= 65535
@struct PacketHdr {
  src_port: Port,
  dst_port: Port,
  payload_len: u64
}
@pre writable_const 0 64
fn fill_a(buf.u8 %dst, %n: i64) -> i64 {
  %zero = const 0
  @inv %i <= %n
  @decreases %n - %i
  for %i in 0..%n {
    buf.store.u8 %dst, %i, %zero
  }
  %res = call_sw @alias_one#abc12345(%dst, %n)
  ret %res
}
"#,
    );
    dir.write(
        "repo-b/kernels/b.nssa",
        r#"
@pre writable_const 0 64
fn fill_b(buf.u8 %out_buf, %count: i64) -> i64 {
  %c0 = const 0
  @inv %k <= %count
  @decreases %count - %k
  for %k in 0..%count {
    buf.store.u8 %out_buf, %k, %c0
  }
  %val = call_sw @completely_different_alias#abc12345(%out_buf, %count)
  ret %val
}
"#,
    );

    // 2. C + Go + Rust + TS + Python aligned schema `PacketHdr` + C & Go duplicate functions
    dir.write(
        "repo-a/include/pkt.h",
        r#"
typedef struct {
    uint64_t src_port;
    uint64_t dst_port;
    uint64_t payload_len;
} PacketHdr;

static inline uint32_t c_sum_a(const uint8_t *buf, size_t len) {
    uint32_t acc = 0;
    for (size_t i = 0; i < len; ++i) {
        acc += buf[i];
    }
    return acc;
}
"#,
    );
    dir.write(
        "repo-b/include/pkt_b.h",
        r#"
static inline uint32_t c_sum_b(const uint8_t *data, size_t n) {
    uint32_t total = 0;
    for (size_t k = 0; k < n; ++k) {
        total += data[k];
    }
    return total;
}
"#,
    );
    dir.write(
        "repo-a/sdk/pkt.go",
        r#"
package sdk

type PacketHdr struct {
	SrcPort    uint64 `json:"src_port"`
	DstPort    uint64 `json:"dst_port"`
	PayloadLen uint64 `json:"payload_len"`
}

func GoSumA(vals []uint32, scale uint32) uint32 {
	total := uint32(0)
	for _, v := range vals {
		total += v * scale
	}
	return total
}
"#,
    );
    dir.write(
        "repo-b/sdk/pkt_b.go",
        r#"
package sdk

func GoSumB(items []uint32, factor uint32) uint32 {
	acc := uint32(0)
	for _, x := range items {
		acc += x * factor
	}
	return acc
}
"#,
    );
    dir.write(
        "repo-a/src/lib.rs",
        r#"
pub struct PacketHdr {
    pub src_port: u64,
    pub dst_port: u64,
    pub payload_len: u64,
}
"#,
    );
    dir.write(
        "repo-a/web/pkt.ts",
        r#"
export interface PacketHdr {
  readonly srcPort: number;
  readonly dstPort: number;
  readonly payloadLen: number;
}
"#,
    );
    dir.write(
        "repo-a/py/pkt.py",
        r#"
from dataclasses import dataclass

@dataclass(frozen=True)
class PacketHdr:
    src_port: int
    dst_port: int
    payload_len: int
"#,
    );

    let repo_a = dir.0.join("repo-a");
    let repo_b = dir.0.join("repo-b");

    // A. Scan `--lang nssa,c,go --blocks --json`
    let scan_out = vein(&[
        "--no-cache",
        "--lang",
        "nssa,c,go",
        "--blocks",
        "--min-tokens",
        "4",
        "--json",
        repo_a.to_str().expect("utf8"),
        repo_b.to_str().expect("utf8"),
    ]);
    assert!(
        scan_out.status.success(),
        "nssa,c,go scan failed: {}",
        String::from_utf8_lossy(&scan_out.stderr)
    );
    let scan_json: serde_json::Value =
        serde_json::from_slice(&scan_out.stdout).expect("valid scan json");
    let matches = scan_json["matches"]
        .as_array()
        .or_else(|| scan_json["report"]["matches"].as_array())
        .expect("matches");
    assert!(
        matches
            .iter()
            .any(|m| m["left"]["symbol"] == "fill_a" && m["right"]["symbol"] == "fill_b"),
        "expected NSSA fill_a <-> fill_b match, got: {matches:?}"
    );
    assert!(
        matches
            .iter()
            .any(|m| m["left"]["symbol"] == "c_sum_a" && m["right"]["symbol"] == "c_sum_b"),
        "expected C c_sum_a <-> c_sum_b match"
    );
    assert!(
        matches
            .iter()
            .any(|m| m["left"]["symbol"] == "GoSumA" && m["right"]["symbol"] == "GoSumB"),
        "expected Go GoSumA <-> GoSumB match"
    );

    // B. `--check-schema-drift --fail-on-schema-drift` aligns 6 languages (Rust, NSSA, C, TS, Go, Python)!
    let drift_out = vein(&[
        "--no-cache",
        "--check-schema-drift",
        "--fail-on-schema-drift",
        "--json",
        repo_a.to_str().expect("utf8"),
    ]);
    assert!(
        drift_out.status.success(),
        "aligned 6-language schema drift should pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&drift_out.stdout),
        String::from_utf8_lossy(&drift_out.stderr)
    );
    let drift_json: serde_json::Value =
        serde_json::from_slice(&drift_out.stdout).expect("valid drift json");
    assert_eq!(drift_json["report"]["drifted_groups"], 0);
    assert_eq!(drift_json["report"]["aligned_groups"], 1);
    let group_langs = drift_json["report"]["groups"][0]["languages"]
        .as_array()
        .expect("languages array");
    assert_eq!(
        group_langs.len(),
        6,
        "expected all 6 languages aligned: {group_langs:?}"
    );

    // C. `--lang nssa,c,go --build-fleet-index` indexes functions, `@inv` templates, and struct shapes!
    let idx_path = dir.0.join("fleet-nssa-c-go.json");
    let idx_out = vein(&[
        "--no-cache",
        "--lang",
        "nssa,c,go",
        "--build-fleet-index",
        idx_path.to_str().expect("utf8"),
        repo_a.to_str().expect("utf8"),
    ]);
    assert!(
        idx_out.status.success(),
        "build-fleet-index failed: {}",
        String::from_utf8_lossy(&idx_out.stderr)
    );
    let idx_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&idx_path).expect("read fleet index"))
            .expect("valid fleet index json");
    let entries = idx_json["entries"].as_array().expect("entries");
    assert!(
        entries.iter().any(|e| e["fn_name"] == "fill_a"),
        "expected NSSA fn fill_a in fleet index"
    );
    assert!(
        entries
            .iter()
            .any(|e| e["fn_name"].as_str().is_some_and(|s| s.contains("#inv@"))),
        "expected NSSA @inv template block in fleet index: {entries:?}"
    );
    assert!(
        entries.iter().any(|e| e["fn_name"] == "c_sum_a"),
        "expected C fn c_sum_a in fleet index"
    );
    assert!(
        entries.iter().any(|e| e["fn_name"] == "GoSumA"),
        "expected Go exported fn GoSumA in fleet index"
    );

    // D. Mutate Go struct to drop a field -> fail-closed schema drift!
    dir.write(
        "repo-a/sdk/pkt.go",
        "package sdk\ntype PacketHdr struct {\n\tSrcPort uint64 `json:\"src_port\"`\n\tDstPort uint64 `json:\"dst_port\"`\n}\n",
    );
    let fail_drift = vein(&[
        "--no-cache",
        "--check-schema-drift",
        "--fail-on-schema-drift",
        "--json",
        repo_a.to_str().expect("utf8"),
    ]);
    assert!(
        !fail_drift.status.success(),
        "drifted Go struct MUST fail closed under --fail-on-schema-drift"
    );
}
