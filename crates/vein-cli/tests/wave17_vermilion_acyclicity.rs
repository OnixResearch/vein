//! Wave 17 Verus + Vermilion Lean 4 Kernel Verification integration tests for
//! `verification/acyclicity_proofs.rs`.
//!
//! 1. Audits `verification/acyclicity_proofs.rs` for soundness hygiene (zero `assume(`,
//!    `admit()`, `sorry`, or `external_body`) and confirms `vein_core::Analyzer` extracts
//!    Verus `spec fn`, `exec fn`, `proof fn`, and `#spec`/`#body` split units cleanly.
//! 2. Confirms `vein --lang rust,lean` scans `verification/` alongside `proofs/` with zero
//!    parse errors and `vein --lang rust,lean --build-fleet-index` succeeds cleanly across
//!    the repository root (indexing `proofs/VeinAcyclicity.lean` alongside Rust crates).
//! 3. When `$HOME/git/vermilion/scripts/vrml` is installed, runs real
//!    `vrml init` + `vrml run verification acyclicity_proofs.rs` inside an isolated RAII
//!    scratch directory (keeping the repository root free of `.vermilion/` and
//!    `lakefile.lean`), asserts exit status 0, and verifies zero `sorry` appears in any
//!    generated or synced Lean proof twin.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vein_core::index::AnalysisConfig;
use vein_core::{Analyzer, UnitKind};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w17-vermilion-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonicalize workspace root")
}

fn acyclicity_proofs_path() -> PathBuf {
    repo_root().join("verification/acyclicity_proofs.rs")
}

fn find_vrml_script() -> Option<PathBuf> {
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join("git/vermilion/scripts/vrml"))
        .filter(|p| p.is_file())
}

/// Strip `//` line comments so soundness token audits inspect active code & specs.
fn strip_line_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let code = match line.find("//") {
            Some(idx) => &line[..idx],
            None => line,
        };
        out.push_str(code);
        out.push('\n');
    }
    out
}

fn contains_word_token(text: &str, needle: &str) -> bool {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == needle)
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|entry| entry.path()))
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_lean_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            out.push(path);
        }
    }
}

fn build_vrml_path_env() -> OsString {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        dirs.push(PathBuf::from(home).join(".elan/bin"));
    }
    if let Some(existing) = env::var_os("PATH") {
        dirs.extend(env::split_paths(&existing));
    }
    env::join_paths(dirs).expect("join PATH entries")
}

fn build_vrml_ld_library_path() -> Option<OsString> {
    let nix_ld = env::var_os("NIX_LD_LIBRARY_PATH").filter(|v| !v.is_empty());
    let existing = env::var_os("LD_LIBRARY_PATH").filter(|v| !v.is_empty());
    match (existing, nix_ld) {
        (Some(cur), Some(nix)) => {
            let mut entries: Vec<PathBuf> = env::split_paths(&cur).collect();
            entries.extend(env::split_paths(&nix));
            Some(env::join_paths(entries).expect("join LD_LIBRARY_PATH"))
        }
        (None, Some(nix)) => Some(nix),
        (Some(cur), None) => Some(cur),
        (None, None) => None,
    }
}

#[test]
fn acyclicity_proofs_source_is_sound_and_extracts_verus_spec_and_body_units() {
    let proof_path = acyclicity_proofs_path();
    assert!(
        proof_path.is_file(),
        "missing Verus proof file at {}",
        proof_path.display()
    );
    let src = fs::read_to_string(&proof_path).expect("read verification/acyclicity_proofs.rs");
    let code_only = strip_line_comments(&src);

    for forbidden in ["assume(", "admit(", "external_body"] {
        assert!(
            !code_only.contains(forbidden),
            "forbidden Verus escape hatch `{forbidden}` found in {}",
            proof_path.display()
        );
    }
    assert!(
        !contains_word_token(&code_only, "sorry"),
        "forbidden `sorry` token found in {}",
        proof_path.display()
    );

    let cfg = AnalysisConfig {
        min_fn_tokens: 4,
        ..Default::default()
    };
    let analyzer = Analyzer::new(cfg.clone());
    let extracted = analyzer
        .extract_source(&src)
        .expect("vein_core::Analyzer must parse verification/acyclicity_proofs.rs cleanly");

    let fn_symbols: Vec<&str> = extracted
        .units
        .iter()
        .filter(|u| u.kind == UnitKind::Function)
        .map(|u| u.symbol_name.as_str())
        .collect();
    let block_symbols: Vec<&str> = extracted
        .units
        .iter()
        .filter(|u| u.kind == UnitKind::Block)
        .map(|u| u.symbol_name.as_str())
        .collect();

    for required_fn in [
        "reaches_in_steps",
        "would_create_cycle_spec",
        "can_reach_exec",
        "would_create_cycle_exec",
        "delegation_is_acyclic_exec",
        "import_dag_addition_is_acyclic_spec",
        "import_dag_addition_is_acyclic_exec",
        "unit_potential_spec",
        "unit_potential",
        "lemma_extraction_decreases_potential",
    ] {
        assert!(
            fn_symbols.contains(&required_fn),
            "expected Verus function unit `{required_fn}` in extracted units: {fn_symbols:?}"
        );
    }

    let spec_blocks: Vec<&&str> = block_symbols
        .iter()
        .filter(|s| s.ends_with("#spec"))
        .collect();
    let body_blocks: Vec<&&str> = block_symbols
        .iter()
        .filter(|s| s.ends_with("#body"))
        .collect();
    assert!(
        spec_blocks.len() >= 8,
        "expected >= 8 Verus `#spec` units, got {}: {spec_blocks:?}",
        spec_blocks.len()
    );
    assert!(
        body_blocks.len() >= 8,
        "expected >= 8 Verus `#body` units, got {}: {body_blocks:?}",
        body_blocks.len()
    );
    assert!(
        block_symbols.contains(&"can_reach_exec#spec")
            && block_symbols.contains(&"can_reach_exec#body"),
        "expected `can_reach_exec#spec` and `can_reach_exec#body` in {block_symbols:?}"
    );

    let mut ingest_analyzer = Analyzer::new(cfg);
    ingest_analyzer.ingest_source("vein", "verification/acyclicity_proofs.rs", &src);
    let report = ingest_analyzer.finish();
    assert_eq!(report.files_indexed, 1);
    assert_eq!(report.files_skipped_parse_error, 0);
    assert!(report.units_indexed >= 20);
}

#[test]
fn vein_cli_indexes_verus_acyclicity_proofs_alongside_lean_acyclicity() {
    let root = repo_root();
    let verification_dir = root.join("verification");
    let proofs_dir = root.join("proofs");
    assert!(verification_dir.join("acyclicity_proofs.rs").is_file());
    assert!(proofs_dir.join("VeinAcyclicity.lean").is_file());

    // 1. Multi-language scan of `verification/` + `proofs/` parses every file with zero errors.
    let scan_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(["--json", "--no-cache", "--lang", "rust,lean"])
        .arg(&verification_dir)
        .arg(&proofs_dir)
        .output()
        .expect("run vein --lang rust,lean on verification/ and proofs/");
    assert!(
        scan_out.status.success(),
        "vein scan failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&scan_out.stdout),
        String::from_utf8_lossy(&scan_out.stderr)
    );
    let scan_json: Value = serde_json::from_slice(&scan_out.stdout).expect("valid scan JSON");
    assert_eq!(scan_json["files_skipped_parse_error"].as_u64(), Some(0));
    assert!(
        scan_json["files_indexed"].as_u64().unwrap_or(0) >= 2,
        "expected >= 2 indexed files across verification/ and proofs/: {scan_json}"
    );
    assert!(
        scan_json["units_indexed"].as_u64().unwrap_or(0) >= 50,
        "expected >= 50 indexed units across Verus + Lean proofs: {scan_json}"
    );

    // 2. `vein --lang rust,lean --build-fleet-index` succeeds cleanly across the repo root.
    let scratch = ScratchDir::new("fleet-index");
    let out_idx = scratch.0.join("vein-rust-lean-fleet.json");
    let build_out = Command::new(env!("CARGO_BIN_EXE_vein"))
        .args(["--json", "--lang", "rust,lean", "--build-fleet-index"])
        .arg(&out_idx)
        .arg(&root)
        .output()
        .expect("run vein --lang rust,lean --build-fleet-index");
    assert!(
        build_out.status.success(),
        "vein --build-fleet-index failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    let build_summary: Value =
        serde_json::from_slice(&build_out.stdout).expect("valid build-fleet-index JSON");
    assert_eq!(build_summary["mode"].as_str(), Some("build-fleet-index"));
    assert!(out_idx.is_file(), "expected {}", out_idx.display());

    let idx_raw = fs::read_to_string(&out_idx).expect("read built fleet index JSON");
    assert!(
        idx_raw.contains("proofs/VeinAcyclicity.lean"),
        "expected proofs/VeinAcyclicity.lean entries in fleet index"
    );
    assert!(
        idx_raw.contains("vein_core"),
        "expected vein_core Rust entries in fleet index"
    );
}

#[test]
fn vermilion_kernel_verifies_acyclicity_proofs_with_zero_sorry() {
    let root = repo_root();
    assert!(
        !root.join(".vermilion").exists(),
        "repo root must remain clean (no .vermilion/)"
    );
    assert!(
        !root.join("lakefile.lean").exists(),
        "repo root must remain clean (no lakefile.lean)"
    );

    let Some(vrml_bin) = find_vrml_script() else {
        // Vermilion is optional on machines without `$HOME/git/vermilion/scripts/vrml`.
        return;
    };

    let scratch = ScratchDir::new("vrml-run");
    let path_env = build_vrml_path_env();
    let ld_env = build_vrml_ld_library_path();

    let mut init_cmd = Command::new(&vrml_bin);
    init_cmd.arg("init").arg(&scratch.0).env("PATH", &path_env);
    if let Some(ref ld) = ld_env {
        init_cmd.env("LD_LIBRARY_PATH", ld);
    }
    let init_out = init_cmd.output().expect("run vrml init in scratch dir");
    assert!(
        init_out.status.success(),
        "vrml init failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        init_out.status,
        String::from_utf8_lossy(&init_out.stdout),
        String::from_utf8_lossy(&init_out.stderr)
    );

    let scratch_verif = scratch.0.join("verification");
    fs::create_dir_all(&scratch_verif).expect("create scratch verification dir");
    fs::copy(
        acyclicity_proofs_path(),
        scratch_verif.join("acyclicity_proofs.rs"),
    )
    .expect("copy verification/acyclicity_proofs.rs into scratch project");

    let mut run_cmd = Command::new(&vrml_bin);
    run_cmd
        .current_dir(&scratch.0)
        .args(["run", "verification", "acyclicity_proofs.rs"])
        .env("PATH", &path_env);
    if let Some(ref ld) = ld_env {
        run_cmd.env("LD_LIBRARY_PATH", ld);
    }
    let run_out = run_cmd
        .output()
        .expect("run vrml run verification acyclicity_proofs.rs");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "vrml run failed (status={}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run_out.status
    );

    let combined = format!("{stdout}\n{stderr}");
    assert!(
        combined.contains("0 sorry"),
        "expected `0 sorry` summary from vrml run:\n{combined}"
    );

    let mut lean_files = Vec::new();
    collect_lean_files(&scratch_verif.join("proofs"), &mut lean_files);
    collect_lean_files(&scratch_verif.join("generated"), &mut lean_files);
    assert!(
        !lean_files.is_empty(),
        "expected generated/synced Lean proof twins under {}",
        scratch_verif.display()
    );
    for lean_file in &lean_files {
        let body = fs::read_to_string(lean_file)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_file.display()));
        assert!(
            !contains_word_token(&body, "sorry"),
            "forbidden `sorry` found in Lean proof artifact {}",
            lean_file.display()
        );
    }
}
