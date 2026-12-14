# AGENTS.md — OnixResearch/vein

Cross-repo structural similarity (Rust, Nix, Nickel, Python, TypeScript, Lean) and
earned-abstraction seam finder with verified Rust auto-extraction.

## Cross-Repo Rising-Tide Mandate

- **Never work around upstream bugs locally — fix them upstream:** Whenever an experiment, workflow, or integration uncovers a bug, missing primitive, performance bottleneck, or ergonomic gap in any of our repositories (`OnixResearch/*`, `onixcomputer/*`, `brittonr/*` — including `lattice`, `kiln`, `mneme`, `cairn`, `vein`, `octet`, `noble-lang`, `onix-core`, `OnixOS`, `rsi-lab`, and all `*-lab` repos), spawn a dedicated swarm worker (with a narrow Kiln claim) to fix it upstream in that repository with regression tests and merge to `main`, then immediately update the consuming repository and verify end-to-end.
- **No silent local workarounds:** Do not leave permanent monkey-patches or copy-pasted fallbacks in one repo for defects that belong in another owned repo; every improvement compounds across the entire ecosystem (*rising tides raise all ships*).

## Lattice-First Orchestration Mandate

- **Orchestrate multi-step & multi-lab workflows in Lattice (`*.ncl`), not Python or Bash glue:** Whenever a workflow chains two or more stages, invokes multiple `OnixResearch/*-lab` or fleet binaries, fans out parallel checks/arms, or branches on pass/fail/promotion gates, author and run it as a typed **Lattice Nickel DAG (`*.ncl`)** via `lattice` (calling compiled Rust CLIs directly from Lattice nodes, using native `Condition`, `Merge(All)`, and `Merge(First)` edges) rather than writing sequential Python or Bash orchestrator scripts.
- **Keep leaf helpers thin and atomic:** Python or shell scripts are strictly for single-node atomic compute/adapters (e.g., thin JSON formatting, GPU worker kernels, or single-stage unit logic), never for multi-stage pipeline orchestration, ad-hoc retry loops, or stringing together multiple lab tools.
- **Fix Lattice upstream when orchestration hits a gap:** If a workflow cannot be expressed cleanly in Lattice (e.g., missing node policy, timeout/resume behavior, or conditional merge edge case), apply the **Cross-Repo Rising-Tide Mandate** — fix it upstream in `OnixResearch/lattice` with regression tests and merge to `main` instead of falling back to Python/Bash orchestration.

## Architecture (functional core, imperative shell)

- **`crates/vein-core`**: pure, zero-I/O library (importable by `OnixResearch/octet`).
  Parses Rust with `syn` and Nix/Nickel/Python/TypeScript/Lean with total hand-written
  frontends, alpha-normalizes, shingles + BLAKE3-hashes AST units, scores
  Jaccard/containment matches, plans extractions (Rust, plus duplicated top-level Nickel
  `let` bindings via `extract/nickel.rs`), and emits SARIF, ratchet,
  Cairn, and Mneme output. It never touches `std::fs`, `std::net`, `std::env`,
  `std::process`, or `std::time`; every input arrives as `&str`/`syn::File` and every
  output is a value.
- **`crates/vein-cli`** (`vein` binary): thin adapter that walks repos, reads files,
  calls `vein-core`, writes edits, runs verification commands, and renders output.
- **`workflows/fleet-seam-audit.ncl`**: typed Lattice DAG (scan + SARIF -> ratchet gate ->
  Cairn proposals -> Mneme command); validate with `lattice import --check`.

## Module layout

```
crates/vein-core/src/
  lib.rs            Analyzer (ingest_source[_for_language] / ingest_syn_file / extract_source / finish)
  normalize.rs      scope-aware syn -> normalized token units + type decls + shapes
  macro_ast.rs      shared AST parser for allowed macros (vec!, matches!, format! family)
  types.rs          structural type-shape fingerprinting (structs, enums, traits, serde, aliases)
  scope.rs          lexical scope & item-path context shared by normalize.rs and blocks.rs
  semantic.rs       SemanticOracle: type aliases, inherent/prelude-safe methods, literal typing
  algo_equiv.rs     bounded e-graph algorithmic equivalence engine (`AlgoExpr` + canonical IR/hash)
  semantic_drift.rs same-signature non-equivalent Rust drift discovery & `bv_decide` witness parser
  nickel_rust_equiv.rs cross-language Rust <-> Nickel equivalence/drift Lean 4 probes & tightening plans
  lang/
    mod.rs          SourceLanguage, per-language dispatch, shared lexer/unit-extraction support
    lean.rs         Lean 4 frontend (statement/proof split, section `variable` telescope,
                    sub-proof `--blocks`, `structure`+`inductive` schemas, diff lexer)
    lean_elab.rs    pure elaborated `Lean.Expr` JSON ingestion bridge & dumper metaprogram
    nix_nickel.rs   Nix & Nickel frontend
    python.rs       indentation-aware Python frontend
    typescript.rs   TypeScript/TSX frontend
    verus.rs        Verus `verus! { ... }` macro-body frontend (`#spec`/`#body` split,
                    `spec fn`/`proof fn`/`exec fn`, structs/enums & spec-fn schemas)
  blocks.rs         sub-function AST block hashing & redundant inner-block filtering
  diff_explain.rs   deterministic LCS line/token divergence explainer for near-clones
  intern.rs         content-addressed 64-bit shingling + MinHash/LSH band keys
  index.rs          two-tier exact + LSH scoring, AnalysisConfig/AnalysisReport (schema v2)
  cluster.rs        bounded-density SeamCluster communities, SeamCategory ROI weighting,
                    and language-scoped StructuralTypeCluster
  workspace.rs      pure Cargo workspace crate-DAG & shared-crate placement resolver
  config.rs         pure `.vein.toml` config parser, overrides, and report allowlisting
  ratchet.rs        BaselineSnapshot & CI regression ratchet diffing
  sarif.rs          SARIF 2.1.0 report renderer
  cairn.rs          `.cairn/changes/` proposal & task generator
  mneme.rs          Mneme workspace-command v1 & v2 lifecycle emission
  octet_api.rs      public zero-I/O seam-lint entry point for OnixResearch/octet
  extract/
    mod.rs          public extraction types + policies + re-exports + planner tests
    equivalence.rs  scope-aware strict alpha-equivalence (shadowing-correct)
    resolve.rs      per-file import & item resolution environment
    anti_unify.rs   literal/inferred-type/closure anti-unification & lifetime/borrow guards
    methods.rs      same-impl method UFCS delegation, nested-mod & private call-site inlining
    cross_struct.rs cross-struct field helpers & shared traits with default methods
    block_extract.rs sub-function block dataflow & private-helper extraction
    cluster_plan.rs cluster-first shared-helper extraction
    cross_crate.rs  workspace-aware cross-crate extraction into a shared crate
    edits.rs        apply_file_edits, BOM-safe span->byte helpers, canonical single-leaf `use`s
    planner.rs      plan_extractions, canonical root selection, policy dispatch, delegation calls
    diff.rs         render_unified_diff
    lean.rs         Lean 4 shared-module extractor (`--extract-lean`) + proof tactic-macro plans
    lean_proof.rs   direct Lean 4 equivalence proof synthesizer for pure Rust functions (0 `sorry`/axiom)
    algo_consolidate.rs proof-carrying algorithmic consolidation planner & Lean-gated `FileEdit` builder
    kani_proof.rs   Kani differential equivalence & panic-freedom harness + `compiler-lab` manifest builder
    mir_bridge.rs   Charon LLBC / rustc MIR JSON ingestion & MIR-level algorithmic equivalence finder
    nickel.rs       Nickel lexer + `let`-chain scoping; duplicated top-level bindings ->
                    one shared `.ncl` record module (`--extract-nickel`), Tier 2 otherwise
    vermilion_proof.rs Verus + Vermilion equivalence proof harness synthesizer for pure Rust fns
crates/vein-cli/src/
  main.rs           orchestration + `vein mcp` dispatch
  cli.rs            clap parser -> resolved CliArgs (ExtractMode, VerifyMode, OutputFormat,
                    FeatureRequests, `--lang` set, `--extract-lean`, `--verify-lake`,
                    `--verify-vermilion`, `--lean-elab-json`, `--emit-lean-dumper`, ...)
  git_diff.rs       PR-diff line-range resolver (`--diff-base <REV>`) for diff-scoped findings
  walk.rs           ignore::WalkBuilder walk (.gitignore, hidden, symlinks, skips) + rayon reads;
                    (SourceFile, SourceLanguage) pairs for `--lang` and `Cargo.toml` manifests
  cache.rs          content-addressed FileExtraction cache keyed by settings + language
                    (compact binary, atomic save)
  runner.rs         apply with optimistic batch verify (`cargo`, `lake`, auto) + bisection rollback
  render.rs         human / JSON / SARIF / ratchet / Cairn / Mneme output (Result-returning)
  mcp.rs            read-only JSON-RPC 2.0 stdio MCP server (`vein mcp`, multi-language)
crates/vein-core/tests/  proptest invariants (proptest_invariants.rs)
crates/vein-cli/tests/   end-to-end binary tests (extract, apply_safety, cache_workspace, same_repo,
                         wave3, wave4_6, wave7 `--extract-nickel`, wave13_lean, wave23_rust_nickel_lean)
workflows/               Lattice Nickel workflows (fleet-seam-audit.ncl, verify-vermilion-core.ncl,
                         proof-carrying-consolidation.ncl)
```

## Commands

Use a private target dir so parallel agents do not contend on Cargo's build lock:

```bash
export CARGO_TARGET_DIR=$HOME/.cache/vein-target-<your-slug>
cargo test --all-targets
cargo clippy --all-targets -- -D warnings
cargo fmt --check            # format only files you own; legacy files are not yet fmt-clean
nix flake check              # builds the `vein` package with Cargo.lock
cargo run -p vein-cli -- --extract .   # dry-run extraction against this repo
cargo run -p vein-cli -- --extract-nickel workflows/shared.ncl .   # dry-run Nickel extraction
cargo run -p vein-cli -- --extract-lean lean/Shared.lean .         # dry-run Lean extraction
lattice import --check workflows/fleet-seam-audit.ncl   # validate the Lattice DAG
```

## Invariants

- `unsafe_code = "forbid"` workspace-wide; clippy `all` must pass with `-D warnings`.
- No `#[allow(clippy::...)]`: fix the code (e.g. context structs instead of
  `too_many_arguments`).
- No `.unwrap()` / `.expect()` outside `#[cfg(test)]`; propagate `Result<_, String>`
  with context.
- `vein-core` stays zero-I/O; put filesystem, process, clock, and env access in `vein-cli`.
- Deterministic output: sort paths and matches, use `BTreeMap`/`BTreeSet` where order
  is observable, ingest files in sorted order even when read in parallel.
- Auto-extraction must never emit broken code silently: when a rewrite cannot be proven
  safe, emit a `ManualExtractionPlan` with a descriptive `detail` instead.
- Keep the `--json` schemas stable (`mode`/`report`/`plan`/`outcomes`, outcome
  `id`/`summary`/`status`/`verified`|`error`); integration tests assert on them.
- Do not edit `Cargo.toml`/`Cargo.lock` without coordinating; dependencies are shared
  across concurrent workers.
