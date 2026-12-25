//! End-to-end CLI integration tests for:
//! 1. Nested same-file span suppression (rejecting parent-vs-nested-child self-containment
//!    while detecting disjoint same-file and cross-file clones).
//! 2. `--emit-store-promotions` emitting deterministic `vein-store-promotions/v1` JSON
//!    manifests over multi-file `.nssa` fixtures.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::store_promotions::{
    StorePromotionManifest, RECOMMENDED_ACTION_PROMOTE_STORE_NODE, STORE_PROMOTIONS_SCHEMA_V1,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempRoot(PathBuf);

impl TempRoot {
    fn new(label: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vein-w50-{label}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, content).expect("write fixture file");
}

fn run_vein(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(args)
        .output()
        .expect("spawn vein binary")
}

#[test]
fn cli_emit_store_promotions_on_multifile_nssa_suppresses_nested_spans_and_ranks_disjoint_blocks() {
    let root = TempRoot::new("nssa-promotions");
    let kernels = root.0.join("kernels");

    // Kernel 1: contains a deeply nested same-file `if { if { for { ... } } }` (which used to
    // trigger L4-L20 <-> L5-L19 false positives) PLUS a shared disjoint block shared with Kernel 2.
    write_file(
        &kernels.join("os/suspend_like.nssa"),
        r#"@pre writable_slice %dst %len
fn suspend_exec(%dst: buf.u8, %src: buf.u8, %len: i64, %a: i64, %b: i64) -> i64 {
  %c0: i64 = const 0
  %c1: i64 = const 1
  if %a {
    if %b {
      for %i in %c0..%len {
        %v: u8 = buf.load.u8 %src, %i
        %k: u8 = u8.xor %v, 91
        %m: u8 = u8.add %k, 19
        %n: u8 = u8.xor %m, 42
        %p: u8 = u8.add %n, 3
        buf.store.u8 %dst, %i, %p
      }
    }
  }
  %res: i64 = i64.add %len, %c1
  ret %res
}
"#,
    );

    // Kernel 2: shares the exact inner loop logic with Kernel 1 in a different file, plus two
    // disjoint copies of a smaller checksum block inside the same file.
    write_file(
        &kernels.join("os/resume_like.nssa"),
        r#"@pre writable_slice %out %cnt
fn resume_exec(%out: buf.u8, %inp: buf.u8, %cnt: i64, %flag: i64, %mode: i64) -> i64 {
  %zero: i64 = const 0
  %two: i64 = const 2
  %seed: i64 = i64.mul %cnt, %two
  if %flag {
    for %j in %zero..%cnt {
      %b0: u8 = buf.load.u8 %inp, %j
      %b1: u8 = u8.xor %b0, 91
      %b2: u8 = u8.add %b1, 19
      %b3: u8 = u8.xor %b2, 42
      %b4: u8 = u8.add %b3, 3
      buf.store.u8 %out, %j, %b4
    }
  }
  if %mode {
    %x0: i64 = i64.add %seed, 11
    %x1: i64 = i64.xor %x0, 29
    %x2: i64 = i64.mul %x1, 7
    %x3: i64 = i64.add %x2, %cnt
    yield %x3
  }
  %mid: i64 = i64.sub %seed, %cnt
  if %mid {
    %y0: i64 = i64.add %seed, 11
    %y1: i64 = i64.xor %y0, 29
    %y2: i64 = i64.mul %y1, 7
    %y3: i64 = i64.add %y2, %cnt
    yield %y3
  }
  ret %mid
}
"#,
    );

    let kernels_str = kernels.to_str().expect("utf8 path");
    let out1 = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--blocks",
        "--min-tokens",
        "12",
        "--emit-store-promotions",
        kernels_str,
    ]);
    assert!(
        out1.status.success(),
        "vein failed: stderr={}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let stdout1 = String::from_utf8_lossy(&out1.stdout);
    let manifest: StorePromotionManifest =
        serde_json::from_str(&stdout1).expect("valid vein-store-promotions/v1 JSON");

    assert_eq!(manifest.schema, STORE_PROMOTIONS_SCHEMA_V1);
    assert_eq!(manifest.language_summary.get("nssa"), Some(&2));
    assert_eq!(manifest.candidate_count, manifest.candidates.len());
    assert!(
        manifest.candidate_count >= 2,
        "expected both cross-file loop block and disjoint same-file if block candidates: {manifest:#?}"
    );

    // Every candidate must have copies >= 2, positive removable bytes, and zero same-file overlaps.
    for cand in &manifest.candidates {
        assert!(cand.copies >= 2);
        assert!(cand.distinct_files >= 1);
        assert!(cand.est_removable_lines > 0);
        assert!(cand.est_removable_non_ws_bytes > 0);
        assert!(cand.roi > 0.0);
        assert_eq!(
            cand.recommended_action,
            RECOMMENDED_ACTION_PROMOTE_STORE_NODE
        );
        assert_eq!(cand.representative, cand.members[0]);
        for (i, a) in cand.members.iter().enumerate() {
            for b in &cand.members[i + 1..] {
                assert!(
                    !(a.path == b.path && a.start_line <= b.end_line && b.start_line <= a.end_line),
                    "overlapping same-file members leaked into manifest: {a:?} vs {b:?}"
                );
            }
        }
    }

    // Must include the cross-file candidate spanning both suspend_like.nssa and resume_like.nssa.
    assert!(
        manifest
            .candidates
            .iter()
            .any(|c| c.distinct_files == 2 && c.copies == 2),
        "expected cross-file disjoint block candidate in {manifest:#?}"
    );

    // Must also include the disjoint same-file candidate in resume_like.nssa.
    assert!(
        manifest.candidates.iter().any(|c| {
            c.distinct_files == 1
                && c.copies == 2
                && c.members
                    .iter()
                    .all(|m| m.path.ends_with("os/resume_like.nssa"))
        }),
        "expected disjoint same-file candidate in resume_like.nssa: {manifest:#?}"
    );

    // Ranking must be non-increasing by est_removable_non_ws_bytes (tie-broken by roi).
    for win in manifest.candidates.windows(2) {
        assert!(
            win[0].est_removable_non_ws_bytes >= win[1].est_removable_non_ws_bytes,
            "candidates not sorted by est_removable_non_ws_bytes desc: {win:?}"
        );
    }

    // Repeat invocation must produce byte-for-byte identical JSON.
    let out2 = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--blocks",
        "--min-tokens",
        "12",
        "--emit-store-promotions",
        kernels_str,
    ]);
    assert!(out2.status.success());
    assert_eq!(out1.stdout, out2.stdout);
}

#[test]
fn cli_nested_same_file_seams_are_suppressed_by_default_and_re_enabled_via_config() {
    let root = TempRoot::new("nested-config");
    let kernels = root.0.join("kernels");
    write_file(
        &kernels.join("nested_only.nssa"),
        r#"@pre writable_slice %dst %len
fn nested_only(%dst: buf.u8, %src: buf.u8, %len: i64, %a: i64) -> i64 {
  %c0: i64 = const 0
  if %a {
    if %a {
      for %i in %c0..%len {
        %v: u8 = buf.load.u8 %src, %i
        %k: u8 = u8.xor %v, 17
        %m: u8 = u8.add %k, 5
        %n: u8 = u8.xor %m, 33
        buf.store.u8 %dst, %i, %n
      }
    }
  }
  ret %len
}
"#,
    );

    let kernels_str = kernels.to_str().expect("utf8 path");
    let default_out = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--blocks",
        "--min-tokens",
        "10",
        "--json",
        kernels_str,
    ]);
    assert!(
        default_out.status.success(),
        "{}",
        String::from_utf8_lossy(&default_out.stderr)
    );
    let default_report: vein_core::index::AnalysisReport =
        serde_json::from_slice(&default_out.stdout).expect("parse report");
    assert!(
        default_report.matches.is_empty() && default_report.clusters.is_empty(),
        "nested same-file blocks must produce zero seams by default: {default_report:#?}"
    );

    let cfg_path = root.0.join(".vein.toml");
    write_file(
        &cfg_path,
        "[ratchet]\nallow_nested_same_file_seams = true\n",
    );
    let opt_in_out = run_vein(&[
        "--no-cache",
        "--lang",
        "noble",
        "--blocks",
        "--min-tokens",
        "10",
        "--config",
        cfg_path.to_str().expect("utf8 cfg path"),
        "--json",
        kernels_str,
    ]);
    assert!(
        opt_in_out.status.success(),
        "{}",
        String::from_utf8_lossy(&opt_in_out.stderr)
    );
    let opt_in_report: vein_core::index::AnalysisReport =
        serde_json::from_slice(&opt_in_out.stdout).expect("parse opt-in report");
    assert!(
        !opt_in_report.matches.is_empty(),
        "explicit allow_nested_same_file_seams = true should allow nested matches"
    );
}
