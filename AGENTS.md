# AGENTS.md — OnixResearch/vein

Cross-repo Rust structural similarity and earned-abstraction seam finder.

## Cross-Repo Rising-Tide Mandate

- **Never work around upstream bugs locally — fix them upstream:** Whenever an experiment, workflow, or integration uncovers a bug, missing primitive, performance bottleneck, or ergonomic gap in any of our repositories (`OnixResearch/*`, `onixcomputer/*`, `brittonr/*` — including `lattice`, `kiln`, `mneme`, `cairn`, `vein`, `octet`, `noble-lang`, `onix-core`, `OnixOS`, `rsi-lab`, and all `*-lab` repos), spawn a dedicated swarm worker (with a narrow Kiln claim) to fix it upstream in that repository with regression tests and merge to `main`, then immediately update the consuming repository and verify end-to-end.
- **No silent local workarounds:** Do not leave permanent monkey-patches or copy-pasted fallbacks in one repo for defects that belong in another owned repo; every improvement compounds across the entire ecosystem (*rising tides raise all ships*).

## Lattice-First Orchestration Mandate

- **Orchestrate multi-step & multi-lab workflows in Lattice (`*.ncl`), not Python or Bash glue:** Whenever a workflow chains two or more stages, invokes multiple `OnixResearch/*-lab` or fleet binaries, fans out parallel checks/arms, or branches on pass/fail/promotion gates, author and run it as a typed **Lattice Nickel DAG (`*.ncl`)** via `lattice` (calling compiled Rust CLIs directly from Lattice nodes, using native `Condition`, `Merge(All)`, and `Merge(First)` edges) rather than writing sequential Python or Bash orchestrator scripts.
- **Keep leaf helpers thin and atomic:** Python or shell scripts are strictly for single-node atomic compute/adapters (e.g., thin JSON formatting, GPU worker kernels, or single-stage unit logic), never for multi-stage pipeline orchestration, ad-hoc retry loops, or stringing together multiple lab tools.
- **Fix Lattice upstream when orchestration hits a gap:** If a workflow cannot be expressed cleanly in Lattice (e.g., missing node policy, timeout/resume behavior, or conditional merge edge case), apply the **Cross-Repo Rising-Tide Mandate** — fix it upstream in `OnixResearch/lattice` with regression tests and merge to `main` instead of falling back to Python/Bash orchestration.

## Architecture (functional core, imperative shell)

- **`crates/vein-core`**: pure, zero-I/O library (importable by `OnixResearch/octet`).
  Parses Rust with `syn`, alpha-normalizes, shingles + BLAKE3-hashes AST units, scores
  Jaccard/containment matches, plans extractions, and emits Mneme commands. It never
  touches `std::fs`, `std::net`, `std::env`, `std::process`, or `std::time`; every input
  arrives as `&str`/`syn::File` and every output is a value.
- **`crates/vein-cli`** (`vein` binary): thin adapter that walks repos, reads files,
  calls `vein-core`, writes edits, runs verification commands, and renders output.

## Module layout

```
crates/vein-core/src/
  lib.rs            Analyzer (ingest_source / ingest_syn_file / extract_source / finish)
  normalize.rs      scope-aware syn -> normalized token units + type decls + shapes
  macro_ast.rs      shared AST parser for allowed macros (vec!, matches!, format! family)
  types.rs          structural type-shape fingerprinting (structs, enums, traits, serde)
  blocks.rs         sub-function AST block hashing & redundant inner-block filtering
  diff_explain.rs   deterministic LCS line/token divergence explainer for near-clones
  intern.rs         content-addressed 64-bit shingling + MinHash/LSH band keys
  index.rs          two-tier exact + LSH scoring, AnalysisConfig/AnalysisReport (schema v2)
  cluster.rs        DisjointSet, ROI-ranked SeamCluster, StructuralTypeCluster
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
    anti_unify.rs   syntactic literal anti-unification & lifetime/borrow safety guards
    methods.rs      same-impl method UFCS delegation, nested-mod & private call-site inlining
    edits.rs        apply_file_edits, BOM-safe span->byte helpers, canonical single-leaf `use`s
    planner.rs      plan_extractions, canonical root selection, delegation calls
    diff.rs         render_unified_diff
crates/vein-cli/src/
  main.rs           orchestration + `vein mcp` dispatch
  cli.rs            clap parser -> resolved CliArgs (ExtractMode, VerifyMode, OutputFormat, ...)
  walk.rs           ignore::WalkBuilder walk (.gitignore, hidden, symlinks, skips) + rayon reads;
                    `.rs` sources and `Cargo.toml` manifests
  cache.rs          content-addressed FileExtraction cache (JSON Lines, atomic save)
  runner.rs         apply with optimistic batch verify + bisection rollback
  render.rs         human / JSON / SARIF / ratchet / Cairn / Mneme output (Result-returning)
  mcp.rs            read-only JSON-RPC 2.0 stdio MCP server (`vein mcp`)
crates/vein-core/tests/  proptest invariants (proptest_invariants.rs)
crates/vein-cli/tests/   end-to-end binary tests (extract, apply_safety, cache_workspace, same_repo, wave3)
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
