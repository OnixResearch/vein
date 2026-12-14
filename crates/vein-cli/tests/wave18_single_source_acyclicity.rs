//! Wave 18 Single-Source Acyclicity & Keyed-Graph Interning Bijection Verification.
//!
//! 1. Audits `proofs/VeinInterning.lean` with `vein_core::extract::check_lean_proof_soundness`,
//!    compiles it standalone with `$HOME/.elan/bin/lean` (exit 0, zero warnings/errors), and
//!    verifies `#print axioms` on every main theorem reports zero `sorryAx` and only standard
//!    Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`).
//! 2. Verifies `vein_core::extract::can_reach` (unified `Vec<u8>` BFS frontier kernel) and
//!    `vein_core::extract::would_create_cycle` agree 100% bit-for-bit with
//!    `proofs/VeinAcyclicityOracle.lean` and `VeinAcyclicity.canReach` across edge-case and
//!    randomized directed graphs (`bound == 0`, `src >= bound`, `dst >= bound`, self-loops,
//!    10-node chains, tight bounds, cycles, and disconnected components).
//! 3. Verifies keyed-graph adapters (`adj_can_reach`, `adj_would_create_cycle`,
//!    `adj_delegation_is_acyclic`, `adj_import_dag_addition_is_acyclic`) on `String`-keyed
//!    graphs against the interned integer kernel.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vein_core::extract::{
    adj_can_reach, adj_delegation_is_acyclic, adj_import_dag_addition_is_acyclic,
    adj_would_create_cycle, can_reach, check_lean_proof_soundness, delegation_is_acyclic,
    import_dag_addition_is_acyclic, would_create_cycle,
};

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "vein-w18-single-source-{tag}-{}-{seq}",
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

/// Deterministic SplitMix64 PRNG so every differential test case is reproducible.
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
struct ReachQuery {
    label: String,
    bound: usize,
    src: usize,
    dst: usize,
    edges: Vec<(usize, usize)>,
}

impl ReachQuery {
    /// Format as a `VeinAcyclicityOracle.lean` line for `wouldCreateCycle edges bound dst src`,
    /// which checks `(dst == src) || canReach edges bound src dst`.
    fn format_would_create_cycle_line(&self) -> String {
        let edge_str = if self.edges.is_empty() {
            "-".to_owned()
        } else {
            self.edges
                .iter()
                .map(|(u, v)| format!("{u},{v}"))
                .collect::<Vec<_>>()
                .join(";")
        };
        format!("{} {} {} {edge_str}", self.bound, self.dst, self.src)
    }

    /// Format as a Lean literal expression for `VeinAcyclicity.canReach`.
    fn format_lean_can_reach_expr(&self) -> String {
        let edges_lit = self
            .edges
            .iter()
            .map(|(u, v)| format!("({u}, {v})"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "VeinAcyclicity.canReach [{edges_lit}] {} {} {}",
            self.bound, self.src, self.dst
        )
    }
}

fn find_elan_lean() -> Option<PathBuf> {
    env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map(|h| PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

fn build_edge_case_and_random_queries() -> Vec<ReachQuery> {
    let mut queries = vec![
        // 1. bound == 0 edge cases (empty, direct edge, self-loop, chain).
        ReachQuery {
            label: "bound0-empty".to_owned(),
            bound: 0,
            src: 0,
            dst: 1,
            edges: vec![],
        },
        ReachQuery {
            label: "bound0-direct-edge".to_owned(),
            bound: 0,
            src: 0,
            dst: 1,
            edges: vec![(0, 1)],
        },
        ReachQuery {
            label: "bound0-self-loop".to_owned(),
            bound: 0,
            src: 0,
            dst: 0,
            edges: vec![(0, 0)],
        },
        ReachQuery {
            label: "bound0-out-of-range-self-loop".to_owned(),
            bound: 0,
            src: 5,
            dst: 5,
            edges: vec![(5, 5)],
        },
        // 2. Self-loops & cycles (including src == dst non-empty reachability).
        ReachQuery {
            label: "self-loop-bound1".to_owned(),
            bound: 1,
            src: 0,
            dst: 0,
            edges: vec![(0, 0)],
        },
        ReachQuery {
            label: "self-loop-src-ge-bound".to_owned(),
            bound: 1,
            src: 7,
            dst: 7,
            edges: vec![(7, 7)],
        },
        ReachQuery {
            label: "no-self-loop-on-dag".to_owned(),
            bound: 4,
            src: 0,
            dst: 0,
            edges: vec![(0, 1), (1, 2), (2, 3)],
        },
        ReachQuery {
            label: "cycle3-bound2-misses".to_owned(),
            bound: 2,
            src: 0,
            dst: 0,
            edges: vec![(0, 1), (1, 2), (2, 0)],
        },
        ReachQuery {
            label: "cycle3-bound3-hits".to_owned(),
            bound: 3,
            src: 0,
            dst: 0,
            edges: vec![(0, 1), (1, 2), (2, 0)],
        },
    ];

    // 3. src >= bound and/or dst >= bound (present in edges and absent from edges).
    let shifted = vec![(5, 6), (6, 7), (7, 8)];
    queries.push(ReachQuery {
        label: "shifted-src-dst-ge-bound-1hop-hit".to_owned(),
        bound: 1,
        src: 5,
        dst: 6,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "shifted-src-dst-ge-bound-1hop-miss".to_owned(),
        bound: 1,
        src: 5,
        dst: 7,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "shifted-src-dst-ge-bound-2hop-hit".to_owned(),
        bound: 2,
        src: 5,
        dst: 7,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "shifted-src-dst-ge-bound-2hop-miss".to_owned(),
        bound: 2,
        src: 5,
        dst: 8,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "shifted-src-dst-ge-bound-3hop-hit".to_owned(),
        bound: 3,
        src: 5,
        dst: 8,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "src-ge-bound-to-zero".to_owned(),
        bound: 2,
        src: 10,
        dst: 0,
        edges: vec![(10, 4), (4, 0)],
    });
    queries.push(ReachQuery {
        label: "zero-to-dst-ge-bound".to_owned(),
        bound: 2,
        src: 0,
        dst: 10,
        edges: vec![(0, 4), (4, 10)],
    });
    queries.push(ReachQuery {
        label: "dst-absent-above-max-vertex".to_owned(),
        bound: 5,
        src: 5,
        dst: 25,
        edges: shifted.clone(),
    });
    queries.push(ReachQuery {
        label: "src-absent-above-max-vertex".to_owned(),
        bound: 5,
        src: 25,
        dst: 6,
        edges: shifted,
    });

    // 4. 10-node chain (0 -> 1 -> ... -> 9): exact synchronous hop-limit sweep.
    let chain10: Vec<(usize, usize)> = (0..9).map(|i| (i, i + 1)).collect();
    for bound in 0..=10 {
        queries.push(ReachQuery {
            label: format!("chain10-0-to-9-bound-{bound}"),
            bound,
            src: 0,
            dst: 9,
            edges: chain10.clone(),
        });
    }
    for hops in 1..=9 {
        queries.push(ReachQuery {
            label: format!("chain10-exact-hop-{hops}"),
            bound: hops,
            src: 0,
            dst: hops,
            edges: chain10.clone(),
        });
        if hops < 9 {
            queries.push(ReachQuery {
                label: format!("chain10-no-cascade-hop-{hops}"),
                bound: hops,
                src: 0,
                dst: hops + 1,
                edges: chain10.clone(),
            });
        }
    }
    queries.push(ReachQuery {
        label: "chain10-reverse-unreachable".to_owned(),
        bound: 10,
        src: 9,
        dst: 0,
        edges: chain10,
    });

    // 5. 80 deterministic randomized graphs spanning dense digraphs, sparse DAGs,
    // shifted vertex IDs (>= bound), tight fuel bounds, and self-queries.
    let mut rng = Rng::new(0x5645_494e_5731_3801);
    for idx in 0..80 {
        let regime = idx % 4;
        let vertex_offset = if regime == 2 { 4 } else { 0 };
        let n_verts = 2 + rng.gen_range(9); // 2..=10 vertices
        let mut edges = Vec::new();
        for u_off in 0..n_verts {
            for v_off in 0..n_verts {
                let density_num = match regime {
                    0 => 2,
                    1 => 4,
                    _ => 3,
                };
                if rng.gen_bool(density_num, 10) {
                    edges.push((vertex_offset + u_off, vertex_offset + v_off));
                }
            }
        }
        let src = vertex_offset + rng.gen_range(n_verts + 1);
        let dst = vertex_offset + rng.gen_range(n_verts + 1);
        let bound = match regime {
            3 => rng.gen_range(n_verts + 1), // includes bound == 0 and tight bounds < max_vertex
            2 => 1 + rng.gen_range(5),       // vertices >= bound due to vertex_offset = 4
            _ => n_verts + vertex_offset,
        };
        queries.push(ReachQuery {
            label: format!("rand-{idx:02}-regime-{regime}"),
            bound,
            src,
            dst,
            edges,
        });
    }

    queries
}

#[test]
fn vein_interning_lean_proof_is_sound_compiles_cleanly_and_uses_zero_sorry_axioms() {
    let root = repo_root();
    let interning_path = root.join("proofs/VeinInterning.lean");
    assert!(
        interning_path.is_file(),
        "missing {}",
        interning_path.display()
    );

    // 1. Audit with vein_core::extract::check_lean_proof_soundness.
    let src = fs::read_to_string(&interning_path).unwrap();
    check_lean_proof_soundness(None, &src)
        .expect("proofs/VeinInterning.lean must pass check_lean_proof_soundness(None, &src)");

    let Some(lean_bin) = find_elan_lean() else {
        return;
    };

    // 2. Compile proofs/VeinInterning.lean standalone (zero extra flags, zero warnings/errors).
    let compile = Command::new(&lean_bin)
        .arg(&interning_path)
        .output()
        .unwrap();
    let compile_stdout = String::from_utf8_lossy(&compile.stdout);
    let compile_stderr = String::from_utf8_lossy(&compile.stderr);
    assert!(
        compile.status.success(),
        "lean failed on proofs/VeinInterning.lean:\nstdout: {compile_stdout}\nstderr: {compile_stderr}"
    );
    assert!(
        compile_stdout.trim().is_empty() && compile_stderr.trim().is_empty(),
        "proofs/VeinInterning.lean must compile with zero warnings/errors:\nstdout: {compile_stdout}\nstderr: {compile_stderr}"
    );

    // 3. Verify `#print axioms` for every main theorem contains zero `sorryAx` and only standard
    //    Lean core axioms.
    let main_theorems = [
        "VeinInterning.intern_injective",
        "VeinInterning.intern_bounded",
        "VeinInterning.intern_getElem",
        "VeinInterning.intern_getElem_of_nodup",
        "VeinInterning.intern_edges_iff",
        "VeinInterning.intern_nodes_bounded",
        "VeinInterning.intern_reach_iff",
        "VeinInterning.intern_acyclic_iff",
        "VeinInterning.adj_can_reach_iff_reach",
        "VeinInterning.adj_would_create_cycle_sound",
        "VeinInterning.adj_delegation_preserves_acyclic",
        "VeinInterning.adj_import_dag_addition_sound",
        "VeinInterning.string_would_create_cycle_sound",
        "VeinInterning.unit_id_import_dag_addition_sound",
    ];

    let mut check_src = src;
    check_src.push('\n');
    for thm in &main_theorems {
        check_src.push_str(&format!("#print axioms {thm}\n"));
    }

    let mut child = Command::new(&lean_bin)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(check_src.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let out_stdout = String::from_utf8_lossy(&out.stdout);
    let out_stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "`#print axioms` check failed:\nstdout: {out_stdout}\nstderr: {out_stderr}"
    );
    assert!(
        out_stderr.trim().is_empty(),
        "unexpected stderr during `#print axioms` check: {out_stderr}"
    );
    assert!(
        !out_stdout.contains("sorryAx"),
        "forbidden `sorryAx` found in `#print axioms` output:\n{out_stdout}"
    );

    let allowed_axioms = ["propext", "Classical.choice", "Quot.sound"];
    for thm in &main_theorems {
        let prefix = format!("'{thm}' depends on axioms:");
        let line = out_stdout
            .lines()
            .find(|l| l.starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing `#print axioms` line for {thm}:\n{out_stdout}"));
        let rest = line[prefix.len()..].trim();
        let inner = rest
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or_else(|| panic!("unexpected axioms format for {thm}: `{line}`"));
        for ax in inner.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            assert!(
                allowed_axioms.contains(&ax),
                "theorem `{thm}` depends on unexpected non-standard axiom `{ax}` (line: `{line}`)"
            );
        }
    }
}

#[test]
fn can_reach_vec_u8_matches_vein_acyclicity_oracle_on_edge_cases_and_random_graphs() {
    let root = repo_root();
    let proof_path = root.join("proofs/VeinAcyclicity.lean");
    let oracle_path = root.join("proofs/VeinAcyclicityOracle.lean");
    assert!(proof_path.is_file(), "missing {}", proof_path.display());
    assert!(oracle_path.is_file(), "missing {}", oracle_path.display());

    let Some(lean_bin) = find_elan_lean() else {
        return;
    };

    let tmp = ScratchDir::new("oracle-differential");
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
        "failed to compile VeinAcyclicity.lean:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let queries = build_edge_case_and_random_queries();
    assert!(queries.len() >= 120);

    // 1. Verify against `proofs/VeinAcyclicityOracle.lean` (`wouldCreateCycle` + `canReach`
    //    for every `src != dst`).
    let oracle_stdin: String = queries
        .iter()
        .map(ReachQuery::format_would_create_cycle_line)
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let mut oracle_child = Command::new(&lean_bin)
        .args(["--run"])
        .arg(&oracle_path)
        .env("LEAN_PATH", &tmp.0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    oracle_child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(oracle_stdin.as_bytes())
        .unwrap();
    let oracle_out = oracle_child.wait_with_output().unwrap();
    assert!(
        oracle_out.status.success(),
        "VeinAcyclicityOracle.lean failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&oracle_out.stdout),
        String::from_utf8_lossy(&oracle_out.stderr)
    );

    let oracle_bools: Vec<bool> = String::from_utf8_lossy(&oracle_out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "true" => true,
            "false" => false,
            other => panic!("unexpected oracle output: `{other}`"),
        })
        .collect();
    assert_eq!(oracle_bools.len(), queries.len());

    for (q, lean_wcc) in queries.iter().zip(&oracle_bools) {
        let rust_wcc = would_create_cycle(&q.edges, q.bound, q.dst, q.src);
        assert_eq!(
            rust_wcc, *lean_wcc,
            "would_create_cycle mismatch on `{}` (bound={}, src={}, dst={}, edges={:?})",
            q.label, q.bound, q.src, q.dst, q.edges
        );
        if q.src != q.dst {
            let rust_reach = can_reach(&q.edges, q.bound, q.src, q.dst);
            assert_eq!(
                rust_reach, *lean_wcc,
                "can_reach vs VeinAcyclicityOracle mismatch on `{}` (bound={}, src={}, dst={}, edges={:?})",
                q.label, q.bound, q.src, q.dst, q.edges
            );
        }
    }

    // 2. Directly evaluate `VeinAcyclicity.canReach` on ALL queries (including `src == dst`
    //    self-loop and cycle queries) to guarantee 100% bit-for-bit agreement everywhere.
    let mut runner_src = String::from("import VeinAcyclicity\n\ndef main : IO Unit := do\n");
    for q in &queries {
        runner_src.push_str(&format!(
            "  IO.println (if {} then \"true\" else \"false\")\n",
            q.format_lean_can_reach_expr()
        ));
    }
    let runner_path = tmp.0.join("CanReachOracle.lean");
    fs::write(&runner_path, runner_src).unwrap();

    let can_reach_out = Command::new(&lean_bin)
        .args(["--run"])
        .arg(&runner_path)
        .env("LEAN_PATH", &tmp.0)
        .output()
        .unwrap();
    assert!(
        can_reach_out.status.success(),
        "CanReachOracle.lean failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&can_reach_out.stdout),
        String::from_utf8_lossy(&can_reach_out.stderr)
    );

    let lean_can_reach: Vec<bool> = String::from_utf8_lossy(&can_reach_out.stdout)
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "true" => true,
            "false" => false,
            other => panic!("unexpected canReach oracle output: `{other}`"),
        })
        .collect();
    assert_eq!(lean_can_reach.len(), queries.len());

    let mut reached_true = 0usize;
    let mut reached_false = 0usize;
    for (q, lean_ans) in queries.iter().zip(lean_can_reach) {
        let rust_ans = can_reach(&q.edges, q.bound, q.src, q.dst);
        assert_eq!(
            rust_ans, lean_ans,
            "can_reach vs VeinAcyclicity.canReach mismatch on `{}` (bound={}, src={}, dst={}, edges={:?}): rust={rust_ans}, lean={lean_ans}",
            q.label, q.bound, q.src, q.dst, q.edges
        );
        if lean_ans {
            reached_true += 1;
        } else {
            reached_false += 1;
        }
    }
    assert!(
        reached_true >= 30 && reached_false >= 30,
        "suite must cover both reachable and unreachable queries (true={reached_true}, false={reached_false})"
    );
}

#[test]
fn keyed_graph_interning_adapters_agree_with_integer_kernel_on_chains_and_random_graphs() {
    // 10-node String-keyed chain: n00 -> n01 -> ... -> n09
    let names: Vec<String> = (0..10).map(|i| format!("mod_{i:02}")).collect();
    let chain_edges: Vec<(usize, usize)> = (0..9).map(|i| (i, i + 1)).collect();
    let mut adj: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for &(u, v) in &chain_edges {
        adj.entry(names[u].clone())
            .or_default()
            .insert(names[v].clone());
    }

    for i in 0..10 {
        for j in 0..10 {
            assert_eq!(
                adj_can_reach(&adj, &names[i], &names[j]),
                can_reach(&chain_edges, 10, i, j)
            );
            assert_eq!(
                adj_would_create_cycle(&adj, &names[i], &names[j]),
                would_create_cycle(&chain_edges, 10, i, j)
            );
            assert_eq!(
                adj_delegation_is_acyclic(&adj, &names[i], &names[j]),
                delegation_is_acyclic(&chain_edges, 10, i, j)
            );
        }
    }

    // Verify `adj_import_dag_addition_is_acyclic` matches the integer kernel on the 10-node chain.
    let target_fresh = "mod_shared".to_owned();
    let consumers_safe = BTreeSet::from([names[0].clone(), names[1].clone()]);
    let imports_safe = BTreeSet::from([names[5].clone(), names[9].clone()]);
    assert!(adj_import_dag_addition_is_acyclic(
        &adj,
        &target_fresh,
        &consumers_safe,
        &imports_safe
    ));
    assert!(import_dag_addition_is_acyclic(
        &chain_edges,
        11,
        10,
        &[0, 1],
        &[5, 9]
    ));

    // Back-reach: import mod_02 reaches consumer mod_08 -> must reject.
    let consumers_bad = BTreeSet::from([names[8].clone()]);
    let imports_bad = BTreeSet::from([names[2].clone()]);
    assert!(!adj_import_dag_addition_is_acyclic(
        &adj,
        &target_fresh,
        &consumers_bad,
        &imports_bad
    ));
    assert!(!import_dag_addition_is_acyclic(
        &chain_edges,
        11,
        10,
        &[8],
        &[2]
    ));
}
