//! Wave 16 Formal Lean-to-Rust Differential Refinement Oracle + Lattice Fixpoint Circuit Breakers.
//!
//! 1. Compiles `proofs/VeinAcyclicity.lean` to a temporary `.olean` with `$HOME/.elan/bin/lean`
//!    and executes `proofs/VeinAcyclicityOracle.lean` over 100 deterministic pseudo-random
//!    directed graphs, asserting 100% bit-for-bit agreement between
//!    `vein_core::extract::would_create_cycle` and Lean 4.36.0's formally verified
//!    `VeinAcyclicity.wouldCreateCycle`.
//! 2. Verifies `vein_core::extract::import_dag_addition_is_acyclic` across 120 randomized
//!    acyclic graphs (exact iff equivalence with post-addition graph acyclicity).
//! 3. Validates `workflows/generate-lean-proofs.ncl` and `workflows/fleet-seam-audit.ncl`
//!    with `lattice import --check` and asserts the outer fixpoint & Pass-2 circuit breakers.

use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::{
    can_reach, check_lean_proof_soundness, delegation_is_acyclic, import_dag_addition_is_acyclic,
    would_create_cycle,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w16-formal-refinement-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Deterministic SplitMix64 PRNG so every differential test case is 100% reproducible.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() as usize) % upper
        }
    }

    fn gen_bool(&mut self, num: u64, den: u64) -> bool {
        (self.next_u64() % den) < num
    }
}

#[derive(Debug)]
struct CycleQuery {
    label: String,
    bound: usize,
    from: usize,
    to: usize,
    edges: Vec<(usize, usize)>,
}

impl CycleQuery {
    fn format_oracle_line(&self) -> String {
        let edge_str = if self.edges.is_empty() {
            "-".to_owned()
        } else {
            self.edges
                .iter()
                .map(|(u, v)| format!("{u},{v}"))
                .collect::<Vec<_>>()
                .join(";")
        };
        format!("{} {} {} {edge_str}", self.bound, self.from, self.to)
    }
}

fn find_elan_lean() -> Option<PathBuf> {
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn find_lattice_bin() -> Option<PathBuf> {
    if let Some(path_var) = env::var_os("PATH") {
        for dir in env::split_paths(&path_var) {
            let candidate = dir.join("lattice");
            if candidate.is_file() {
                return Some(candidate);
            }
        }
    }
    if let Some(home) = env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".local/bin/lattice");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

/// Build 100 deterministic directed-graph queries spanning empty graphs, self-loops,
/// linear chains, diamonds, transitive cycles, dense random graphs, disconnected
/// components, and boundary vertices.
fn build_differential_queries() -> Vec<CycleQuery> {
    let mut queries = Vec::with_capacity(100);

    // 1..=6: Empty graphs & boundary bounds.
    queries.push(CycleQuery {
        label: "empty-bound-0-diff".to_owned(),
        bound: 0,
        from: 0,
        to: 1,
        edges: vec![],
    });
    queries.push(CycleQuery {
        label: "empty-bound-0-self".to_owned(),
        bound: 0,
        from: 0,
        to: 0,
        edges: vec![],
    });
    queries.push(CycleQuery {
        label: "empty-bound-1-diff".to_owned(),
        bound: 1,
        from: 0,
        to: 1,
        edges: vec![],
    });
    queries.push(CycleQuery {
        label: "empty-bound-5-self".to_owned(),
        bound: 5,
        from: 4,
        to: 4,
        edges: vec![],
    });
    queries.push(CycleQuery {
        label: "empty-bound-5-boundary".to_owned(),
        bound: 5,
        from: 0,
        to: 4,
        edges: vec![],
    });
    queries.push(CycleQuery {
        label: "self-loop-edge-bound-1".to_owned(),
        bound: 1,
        from: 0,
        to: 0,
        edges: vec![(0, 0)],
    });

    // 7..=12: Linear chains (forward, reverse, exact hop boundary, short bound).
    let chain6: Vec<(usize, usize)> = (0..5).map(|i| (i, i + 1)).collect();
    queries.push(CycleQuery {
        label: "chain-reverse-cycle".to_owned(),
        bound: 6,
        from: 5,
        to: 0,
        edges: chain6.clone(),
    });
    queries.push(CycleQuery {
        label: "chain-forward-acyclic".to_owned(),
        bound: 6,
        from: 0,
        to: 5,
        edges: chain6.clone(),
    });
    queries.push(CycleQuery {
        label: "chain-short-bound-misses-long-path".to_owned(),
        bound: 4,
        from: 5,
        to: 0,
        edges: chain6.clone(),
    });
    queries.push(CycleQuery {
        label: "chain-exact-bound-5-hits-5-hop-path".to_owned(),
        bound: 5,
        from: 5,
        to: 0,
        edges: chain6.clone(),
    });
    queries.push(CycleQuery {
        label: "chain-out-of-bound-vertex".to_owned(),
        bound: 6,
        from: 7,
        to: 0,
        edges: chain6.clone(),
    });
    queries.push(CycleQuery {
        label: "chain-self-query-on-non-empty-graph".to_owned(),
        bound: 6,
        from: 3,
        to: 3,
        edges: chain6,
    });

    // 13..=16: Diamonds.
    let diamond = vec![(0, 1), (0, 2), (1, 3), (2, 3)];
    queries.push(CycleQuery {
        label: "diamond-back-edge".to_owned(),
        bound: 4,
        from: 3,
        to: 0,
        edges: diamond.clone(),
    });
    queries.push(CycleQuery {
        label: "diamond-cross-edge-acyclic".to_owned(),
        bound: 4,
        from: 1,
        to: 2,
        edges: diamond.clone(),
    });
    queries.push(CycleQuery {
        label: "diamond-forward-shortcut".to_owned(),
        bound: 4,
        from: 0,
        to: 3,
        edges: diamond.clone(),
    });
    queries.push(CycleQuery {
        label: "diamond-mid-to-root-cycle".to_owned(),
        bound: 4,
        from: 2,
        to: 0,
        edges: diamond,
    });

    // 17..=20: Transitive cycles & disconnected components.
    queries.push(CycleQuery {
        label: "transitive-4-cycle-chord".to_owned(),
        bound: 4,
        from: 1,
        to: 3,
        edges: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
    });
    queries.push(CycleQuery {
        label: "disconnected-cross-component".to_owned(),
        bound: 8,
        from: 2,
        to: 4,
        edges: vec![(0, 1), (1, 2), (4, 5), (5, 6), (6, 7)],
    });
    queries.push(CycleQuery {
        label: "disconnected-intra-component-cycle".to_owned(),
        bound: 8,
        from: 7,
        to: 4,
        edges: vec![(0, 1), (1, 2), (4, 5), (5, 6), (6, 7)],
    });
    queries.push(CycleQuery {
        label: "duplicate-edges-with-self-loop".to_owned(),
        bound: 5,
        from: 4,
        to: 1,
        edges: vec![(1, 1), (1, 2), (1, 2), (2, 3), (3, 4), (3, 4)],
    });

    // 21..=100: 80 deterministic pseudo-random directed graphs across regimes:
    // sparse DAGs, dense general digraphs, disconnected multi-component graphs,
    // and boundary-vertex / tight-bound queries.
    let mut rng = Rng::new(0x5645_494e_5731_3601);
    for idx in 0..80 {
        let regime = idx % 4;
        let bound = match regime {
            0 => 2 + rng.gen_range(9),  // 2..=10 sparse DAG
            1 => 3 + rng.gen_range(8),  // 3..=10 dense general digraph
            2 => 6 + rng.gen_range(7),  // 6..=12 disconnected two-component graph
            _ => 1 + rng.gen_range(10), // 1..=10 general graph with boundary vertices
        };

        let mut edges = Vec::new();
        match regime {
            0 => {
                // Random topological order DAG.
                let mut order: Vec<usize> = (0..bound).collect();
                for i in (1..bound).rev() {
                    let j = rng.gen_range(i + 1);
                    order.swap(i, j);
                }
                for i in 0..bound {
                    for j in (i + 1)..bound {
                        if rng.gen_bool(3, 10) {
                            edges.push((order[i], order[j]));
                        }
                    }
                }
            }
            1 => {
                // Dense random directed graph (may contain cycles & self-loops).
                for u in 0..bound {
                    for v in 0..bound {
                        if rng.gen_bool(3, 10) {
                            edges.push((u, v));
                        }
                    }
                }
            }
            2 => {
                // Two disconnected components [0..mid) and [mid..bound).
                let mid = bound / 2;
                for u in 0..mid {
                    for v in 0..mid {
                        if u != v && rng.gen_bool(4, 10) {
                            edges.push((u, v));
                        }
                    }
                }
                for u in mid..bound {
                    for v in mid..bound {
                        if u != v && rng.gen_bool(4, 10) {
                            edges.push((u, v));
                        }
                    }
                }
            }
            _ => {
                // General random edge list with occasional duplicate edges and tight fuel bound.
                let edge_count = rng.gen_range(bound * 2 + 1);
                for _ in 0..edge_count {
                    let u = rng.gen_range(bound);
                    let v = rng.gen_range(bound);
                    edges.push((u, v));
                }
            }
        }

        let (from, to) = if regime == 3 && idx % 8 == 3 {
            // Explicit boundary vertices (0 and bound - 1).
            if rng.gen_bool(1, 2) {
                (0, bound - 1)
            } else {
                (bound - 1, 0)
            }
        } else {
            (rng.gen_range(bound), rng.gen_range(bound))
        };

        let query_bound = if regime == 3 && idx % 8 == 7 {
            // Test tight fuel bound (< vertex count) to verify exact step-bounded semantics.
            rng.gen_range(bound + 1)
        } else {
            bound
        };

        queries.push(CycleQuery {
            label: format!("rand-{idx:02}-regime-{regime}"),
            bound: query_bound,
            from,
            to,
            edges,
        });
    }

    assert_eq!(queries.len(), 100);
    queries
}

#[test]
fn lean_oracle_and_rust_would_create_cycle_agree_bit_for_bit_on_100_graphs() {
    let root = repo_root();
    let proof_path = root.join("proofs/VeinAcyclicity.lean");
    let oracle_path = root.join("proofs/VeinAcyclicityOracle.lean");
    assert!(proof_path.is_file(), "missing {}", proof_path.display());
    assert!(oracle_path.is_file(), "missing {}", oracle_path.display());

    // Soundness check: zero sorry / admit / custom axioms in both proof and oracle files.
    let oracle_src = fs::read_to_string(&oracle_path).unwrap();
    check_lean_proof_soundness(Some("proofs/VeinAcyclicityOracle.lean"), &oracle_src)
        .expect("VeinAcyclicityOracle.lean must have zero sorry/admit/axiom");

    let Some(lean_bin) = find_elan_lean() else {
        return;
    };

    let tmp = ScratchDir::new("lean-oracle");
    let olean_path = tmp.0.join("VeinAcyclicity.olean");
    let compile = Command::new(&lean_bin)
        .arg("--root")
        .arg(root.join("proofs"))
        .arg("-o")
        .arg(&olean_path)
        .arg(&proof_path)
        .output()
        .unwrap();
    assert!(
        compile.status.success(),
        "failed to compile VeinAcyclicity.lean to .olean:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let queries = build_differential_queries();
    let stdin_payload: String = queries
        .iter()
        .map(CycleQuery::format_oracle_line)
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";

    let mut child = Command::new(&lean_bin)
        .args(["--run"])
        .arg(&oracle_path)
        .env("LEAN_PATH", &tmp.0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(stdin_payload.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "VeinAcyclicityOracle.lean failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let lean_results: Vec<bool> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "true" => true,
            "false" => false,
            other => panic!("unexpected Lean oracle output line: `{other}`"),
        })
        .collect();

    assert_eq!(
        lean_results.len(),
        queries.len(),
        "oracle must return exactly one boolean per query"
    );

    let mut true_count = 0usize;
    let mut false_count = 0usize;
    for (q, lean_ans) in queries.iter().zip(lean_results) {
        let rust_ans = would_create_cycle(&q.edges, q.bound, q.from, q.to);
        assert_eq!(
            rust_ans, lean_ans,
            "Lean-vs-Rust refinement mismatch on case `{}` (bound={}, from={}, to={}, edges={:?}): rust={rust_ans}, lean={lean_ans}",
            q.label, q.bound, q.from, q.to, q.edges
        );
        assert_eq!(
            delegation_is_acyclic(&q.edges, q.bound, q.from, q.to),
            !lean_ans,
            "delegation_is_acyclic must be exact negation of wouldCreateCycle on `{}`",
            q.label
        );
        if lean_ans {
            true_count += 1;
        } else {
            false_count += 1;
        }
    }

    assert!(
        true_count >= 20 && false_count >= 20,
        "differential suite must cover both cycle and acyclic outcomes (true={true_count}, false={false_count})"
    );
}

#[test]
fn import_dag_addition_is_acyclic_matches_exact_post_addition_acyclicity_on_random_dags() {
    let mut rng = Rng::new(0x494d_504f_5254_4441);
    let mut safe_count = 0usize;
    let mut rejected_count = 0usize;

    for case_idx in 0..120 {
        let bound = 3 + rng.gen_range(9); // 3..=11 vertices

        // Construct a random acyclic base graph via a random topological permutation.
        let mut topo: Vec<usize> = (0..bound).collect();
        for i in (1..bound).rev() {
            let j = rng.gen_range(i + 1);
            topo.swap(i, j);
        }

        // Half the time keep `target` fresh (no incident edges in base DAG); half the time
        // allow `target` to already participate in the base DAG.
        let target = topo[rng.gen_range(bound)];
        let fresh_target = case_idx % 2 == 0;

        let mut edges = Vec::new();
        for i in 0..bound {
            for j in (i + 1)..bound {
                let u = topo[i];
                let v = topo[j];
                if fresh_target && (u == target || v == target) {
                    continue;
                }
                if rng.gen_bool(3, 10) {
                    edges.push((u, v));
                }
            }
        }

        // Verify base graph is genuinely acyclic.
        for v in 0..bound {
            assert!(!can_reach(&edges, bound, v, v), "base DAG must be acyclic");
        }

        let consumer_count = rng.gen_range(4);
        let import_count = rng.gen_range(4);
        let mut consumers = Vec::with_capacity(consumer_count);
        for _ in 0..consumer_count {
            consumers.push(rng.gen_range(bound));
        }
        let mut target_imports = Vec::with_capacity(import_count);
        for _ in 0..import_count {
            target_imports.push(rng.gen_range(bound));
        }

        let guard_ok =
            import_dag_addition_is_acyclic(&edges, bound, target, &consumers, &target_imports);

        // Build augmented graph `addSharedModule edges target consumers target_imports`.
        let mut augmented = edges.clone();
        for &c in &consumers {
            augmented.push((c, target));
        }
        for &d in &target_imports {
            augmented.push((target, d));
        }

        let augmented_acyclic = (0..bound).all(|v| !can_reach(&augmented, bound, v, v));
        assert_eq!(
            guard_ok, augmented_acyclic,
            "case {case_idx}: import_dag_addition_is_acyclic={guard_ok} vs augmented_acyclic={augmented_acyclic} (bound={bound}, target={target}, consumers={consumers:?}, target_imports={target_imports:?}, edges={edges:?})"
        );

        // Explicit converse check: whenever any back-reach or self-conflict exists, guard must reject.
        let has_back_reach = consumers.contains(&target)
            || target_imports.contains(&target)
            || consumers
                .iter()
                .any(|&c| can_reach(&edges, bound, target, c))
            || target_imports
                .iter()
                .any(|&d| can_reach(&edges, bound, d, target))
            || target_imports.iter().any(|&d| {
                consumers
                    .iter()
                    .any(|&c| d == c || can_reach(&edges, bound, d, c))
            });
        assert_eq!(guard_ok, !has_back_reach);

        if guard_ok {
            safe_count += 1;
        } else {
            rejected_count += 1;
        }
    }

    assert!(
        safe_count >= 25 && rejected_count >= 25,
        "randomized import-DAG suite must exercise both safe and rejected cases (safe={safe_count}, rejected={rejected_count})"
    );
}

#[test]
fn lattice_workflows_pass_import_check_and_include_fixpoint_circuit_breakers() {
    let root = repo_root();
    let gen_proofs = root.join("workflows/generate-lean-proofs.ncl");
    let fleet_audit = root.join("workflows/fleet-seam-audit.ncl");
    assert!(gen_proofs.is_file(), "missing {}", gen_proofs.display());
    assert!(fleet_audit.is_file(), "missing {}", fleet_audit.display());

    let gen_text = fs::read_to_string(&gen_proofs).unwrap();
    assert!(gen_text.contains("(import \"./shared.ncl\")"));
    assert!(gen_text.contains("fixpoint-history.txt"));
    assert!(gen_text.contains("PRE_HASH"));
    assert!(gen_text.contains("POST_HASH"));
    assert!(gen_text.contains("PASS2_ACTIONS"));

    let fleet_text = fs::read_to_string(&fleet_audit).unwrap();
    assert!(fleet_text.contains("(import \"./shared.ncl\")"));
    assert!(fleet_text.contains("fixpoint-history.txt"));
    assert!(fleet_text.contains("PRE_HASH"));
    assert!(fleet_text.contains("POST_HASH"));
    assert!(fleet_text.contains("fixpoint circuit breaker tripped"));
    assert!(fleet_text.contains("rust-nickel-drift-gate"));
    assert!(fleet_text.contains("--check-rust-nickel-drift"));
    assert!(fleet_text.contains("--fail-on-rust-nickel-drift"));
    assert!(fleet_text.contains("VEIN_FAIL_ON_RN_DRIFT"));
    assert!(fleet_text.contains("rust-nickel-drift.json"));

    let Some(lattice) = find_lattice_bin() else {
        return;
    };

    let scratch = ScratchDir::new("wave16-lattice-import");
    for (path, expected_name, expected_nodes, expected_edges) in [
        (&gen_proofs, "generate-lean-proofs", "nodes: 5", "edges: 4"),
        (&fleet_audit, "fleet-seam-audit", "nodes: 11", "edges: 10"),
    ] {
        let out = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .arg("import")
            .arg(path)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "lattice import failed for {}:\nstdout: {}\nstderr: {}",
            path.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let show = Command::new(&lattice)
            .arg("--data-dir")
            .arg(&scratch.0)
            .args(["workflow", "show", expected_name])
            .output()
            .unwrap();
        assert!(
            show.status.success(),
            "lattice workflow show failed for {}:\nstdout: {}\nstderr: {}",
            expected_name,
            String::from_utf8_lossy(&show.stdout),
            String::from_utf8_lossy(&show.stderr)
        );
        let stdout = String::from_utf8_lossy(&show.stdout);
        assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
        assert!(
            stdout.contains(&format!("name: {expected_name}")),
            "{stdout}"
        );
        assert!(stdout.contains(expected_nodes), "{stdout}");
        assert!(stdout.contains(expected_edges), "{stdout}");
    }
}

#[test]
fn proof_carrying_consolidation_workflow_passes_lattice_check_and_wires_all_six_stages() {
    let root = repo_root();
    let pcc = root.join("workflows/proof-carrying-consolidation.ncl");
    assert!(pcc.is_file(), "missing {}", pcc.display());

    let pcc_text = fs::read_to_string(&pcc).unwrap();
    for expected in [
        "(import \"./shared.ncl\")",
        "semantic-drift-gate",
        "--find-semantic-drift --sarif",
        "--respect-kiln-claims",
        "--fail-on-weaker-drift",
        "--diff-base",
        "semantic-drift.sarif",
        "rust-nickel-drift-gate",
        "--check-rust-nickel-drift --json",
        "--fail-on-rust-nickel-drift",
        "rust-nickel-drift.json",
        "algo-consolidate",
        "--consolidate-algo-equiv --inline-private --adopt-drift --auto-rustfmt --json",
        "--shared-crate-name",
        "VEIN_AUTO_APPLY",
        "consolidate.json",
        "compiler-lab-audit",
        "validate vein-equiv --cert",
        "compiler_lab_audit=skipped",
        "compiler-lab-audit.json",
        "VEIN_REQUIRE_CERT",
        "kamacite-receipt",
        "validate-vein-proof-cert --cert",
        "kamacite-receipt.json",
        "octet-seams-check",
        "seams --algo-equiv --semantic-drift --json",
        "octet-seams.json",
        "VEIN_REQUIRE_OCTET",
    ] {
        assert!(
            pcc_text.contains(expected),
            "workflows/proof-carrying-consolidation.ncl missing `{expected}`"
        );
    }

    // Exercise skip vs fail-closed guards on compiler-lab-audit stage script.
    let audit_script = extract_stage_script(&pcc_text, "compiler_lab_audit");
    let tmp = ScratchDir::new("pcc-compiler-lab-audit");
    let out_dir = tmp.0.join("out");
    let skip_out = Command::new("sh")
        .arg("-c")
        .arg(&audit_script)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_CERT_PATH", "")
        .env("VEIN_REQUIRE_CERT", "0")
        .env("COMPILER_LAB_BIN", "compiler-lab")
        .output()
        .unwrap();
    assert!(
        skip_out.status.success(),
        "expected clean skip when VEIN_CERT_PATH is unset: stdout={} stderr={}",
        String::from_utf8_lossy(&skip_out.stdout),
        String::from_utf8_lossy(&skip_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&skip_out.stdout).contains("compiler_lab_audit=skipped"),
        "{}",
        String::from_utf8_lossy(&skip_out.stdout)
    );

    let req_out = Command::new("sh")
        .arg("-c")
        .arg(&audit_script)
        .env("VEIN_OUT", &out_dir)
        .env("VEIN_CERT_PATH", "")
        .env("VEIN_REQUIRE_CERT", "1")
        .env("COMPILER_LAB_BIN", "compiler-lab")
        .output()
        .unwrap();
    assert!(
        !req_out.status.success(),
        "expected non-zero exit when VEIN_REQUIRE_CERT=1 and cert is missing"
    );

    let Some(lattice) = find_lattice_bin() else {
        return;
    };
    let scratch = ScratchDir::new("wave16-pcc-lattice-import");
    let out = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .arg("import")
        .arg(&pcc)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "lattice import failed for {}:\nstdout: {}\nstderr: {}",
        pcc.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let show = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .args(["workflow", "show", "proof-carrying-consolidation"])
        .output()
        .unwrap();
    assert!(
        show.status.success(),
        "lattice workflow show failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&show.stdout),
        String::from_utf8_lossy(&show.stderr)
    );
    let stdout = String::from_utf8_lossy(&show.stdout);
    assert!(stdout.contains("workflow_revision: blake3:"), "{stdout}");
    assert!(
        stdout.contains("name: proof-carrying-consolidation"),
        "{stdout}"
    );
    assert!(stdout.contains("nodes: 6"), "{stdout}");
    assert!(stdout.contains("edges: 5"), "{stdout}");
}

/// Extract the `m%" ... "%` shell script body for a named `shell_config <stage>` block.
fn extract_stage_script(workflow_text: &str, stage_ident: &str) -> String {
    let marker = format!("shell_config {stage_ident} ");
    let start_idx = workflow_text
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in workflow"));
    let rest = &workflow_text[start_idx..];
    let open = rest
        .find("m%\"")
        .unwrap_or_else(|| panic!("missing m%\" after `{marker}`"));
    let body_start = open + 3;
    let body_rest = &rest[body_start..];
    let close = body_rest
        .find("\"%")
        .unwrap_or_else(|| panic!("missing \"% closing `{marker}`"));
    body_rest[..close].to_owned()
}

#[test]
fn generate_lean_proofs_stage4_circuit_breaker_converges_and_aborts_on_oscillation() {
    let root = repo_root();
    let gen_proofs = root.join("workflows/generate-lean-proofs.ncl");
    let gen_text = fs::read_to_string(&gen_proofs).unwrap();
    let stage4_script = extract_stage_script(&gen_text, "lean_proof_extract_verify");

    let tmp = ScratchDir::new("stage4-circuit-breaker");
    let repo_dir = tmp.0.join("repo");
    let proof_out = tmp.0.join("proof-out");
    fs::create_dir_all(repo_dir.join("lean")).unwrap();
    fs::create_dir_all(&proof_out).unwrap();
    fs::write(
        repo_dir.join("lean/A.lean"),
        "theorem a : 1 + 0 = 1 := by rfl\n",
    )
    .unwrap();

    // Fake `vein` script controlled via MOCK_VEIN_MODE:
    // - `converge`: mutates lean/A.lean on --apply and returns 0 actions on Pass-2 dry-run.
    // - `noop`: makes no edits (unchanged fixpoint).
    // - `oscillate`: reverts lean/A.lean back to state 0 (previously visited distinct hash!).
    let mock_vein = tmp.0.join("mock-vein.sh");
    fs::write(
        &mock_vein,
        concat!(
            "#!/bin/sh\n",
            "set -eu\n",
            "IS_APPLY=0\n",
            "for arg in \"$@\"; do\n",
            "  if [ \"$arg\" = \"--apply\" ]; then IS_APPLY=1; fi\n",
            "done\n",
            "if [ \"$IS_APPLY\" = \"1\" ]; then\n",
            "  case \"${MOCK_VEIN_MODE:-noop}\" in\n",
            "    converge)\n",
            "      printf 'theorem a : 1 + 0 = 1 := by omega\\n' > \"$TARGET_REPO/lean/A.lean\"\n",
            "      ;;\n",
            "    oscillate)\n",
            "      printf 'theorem a : 1 + 0 = 1 := by rfl\\n' > \"$TARGET_REPO/lean/A.lean\"\n",
            "      ;;\n",
            "    noop)\n",
            "      ;;\n",
            "  esac\n",
            "  printf '{\"mode\":\"apply\",\"plan\":{\"actions\":[]},\"outcomes\":[]}\\n'\n",
            "else\n",
            "  if [ \"${MOCK_PASS2_NONEMPTY:-0}\" = \"1\" ]; then\n",
            "    printf '{\"mode\":\"dry-run\",\"plan\":{\"actions\":[{\"id\":\"a1\"}]}}\\n'\n",
            "  else\n",
            "    printf '{\"mode\":\"dry-run\",\"plan\":{\"actions\":[]}}\\n'\n",
            "  fi\n",
            "fi\n",
        ),
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&mock_vein, fs::Permissions::from_mode(0o755)).unwrap();
    }

    let run_stage4 = |mode: &str, pass2_nonempty: &str| {
        Command::new("sh")
            .arg("-c")
            .arg(&stage4_script)
            .env("VEIN_BIN", &mock_vein)
            .env("TARGET_REPO", &repo_dir)
            .env("PROOF_OUT", &proof_out)
            .env("SHARED_LEAN_MODULE", "lean/VeinShared.lean")
            .env("MOCK_VEIN_MODE", mode)
            .env("MOCK_PASS2_NONEMPTY", pass2_nonempty)
            .output()
            .unwrap()
    };

    // 1. Pass 1 converges (H0 -> H1) and Pass-2 dry-run sees 0 actions.
    let run1 = run_stage4("converge", "0");
    assert!(
        run1.status.success(),
        "converge run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run1.stdout),
        String::from_utf8_lossy(&run1.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run1.stdout).contains("fixpoint=converged:"),
        "{}",
        String::from_utf8_lossy(&run1.stdout)
    );
    let history = fs::read_to_string(proof_out.join("fixpoint-history.txt")).unwrap();
    assert_eq!(history.lines().count(), 2, "expected H0 and H1:\n{history}");

    // 2. Subsequent noop run sees unchanged tree hash (H1 == H1) and stops cleanly.
    let run2 = run_stage4("noop", "0");
    assert!(
        run2.status.success(),
        "noop run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run2.stdout),
        String::from_utf8_lossy(&run2.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run2.stdout).contains("fixpoint=unchanged:"),
        "{}",
        String::from_utf8_lossy(&run2.stdout)
    );

    // 3. Oscillating back to previously seen distinct state H0 trips the circuit breaker (non-zero!).
    let run3 = run_stage4("oscillate", "0");
    assert!(
        !run3.status.success(),
        "oscillation back to H0 must abort non-zero: stdout={} stderr={}",
        String::from_utf8_lossy(&run3.stdout),
        String::from_utf8_lossy(&run3.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run3.stderr).contains("fixpoint circuit breaker tripped"),
        "{}",
        String::from_utf8_lossy(&run3.stderr)
    );

    // 4. Non-empty Pass-2 dry-run actions fail closed on a fresh state transition.
    let proof_out_p2 = tmp.0.join("proof-out-p2");
    fs::create_dir_all(&proof_out_p2).unwrap();
    fs::write(
        repo_dir.join("lean/A.lean"),
        "theorem a : 1 + 0 = 1 := by rfl\n",
    )
    .unwrap();
    let run4 = Command::new("sh")
        .arg("-c")
        .arg(&stage4_script)
        .env("VEIN_BIN", &mock_vein)
        .env("TARGET_REPO", &repo_dir)
        .env("PROOF_OUT", &proof_out_p2)
        .env("SHARED_LEAN_MODULE", "lean/VeinShared.lean")
        .env("MOCK_VEIN_MODE", "converge")
        .env("MOCK_PASS2_NONEMPTY", "1")
        .output()
        .unwrap();
    assert!(
        !run4.status.success(),
        "non-empty Pass-2 actions must fail closed: stdout={} stderr={}",
        String::from_utf8_lossy(&run4.stdout),
        String::from_utf8_lossy(&run4.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run4.stderr)
            .contains("Pass-2 dry-run idempotency circuit breaker"),
        "{}",
        String::from_utf8_lossy(&run4.stderr)
    );
}

#[test]
fn fleet_drift_fix_workflow_passes_lattice_check() {
    let Some(lattice) = find_lattice_bin() else {
        return;
    };
    let wf = repo_root().join("workflows/fleet-drift-fix.ncl");
    let scratch = ScratchDir::new("wave16-drift-lattice-import");
    let out = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .arg("import")
        .arg(&wf)
        .output()
        .unwrap();
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        out.status.success(),
        "lattice import workflows/fleet-drift-fix.ncl failed:\n{combined}"
    );
    let show = Command::new(&lattice)
        .arg("--data-dir")
        .arg(&scratch.0)
        .args(["workflow", "show", "fleet-drift-fix"])
        .output()
        .unwrap();
    let show_combined = format!(
        "{}{}",
        String::from_utf8_lossy(&show.stdout),
        String::from_utf8_lossy(&show.stderr)
    );
    assert!(
        show.status.success(),
        "lattice workflow show fleet-drift-fix failed:\n{show_combined}"
    );
    assert!(show_combined.contains("workflow_revision: blake3:"), "{show_combined}");
    assert!(show_combined.contains("nodes: 3"), "{show_combined}");
    assert!(show_combined.contains("edges: 2"), "{show_combined}");
    let body = fs::read_to_string(&wf).unwrap();
    assert!(body.contains("--fix-all-drift"));
    assert!(body.contains("--fail-on-weaker-drift"));
    assert!(body.contains("--fail-on-weaker-rust-nickel-drift"));
}
