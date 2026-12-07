# AGENTS.md — vein

Cross-repo Rust structural similarity and earned-abstraction seam finder.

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
  lib.rs            Analyzer (ingest_source / ingest_syn_file / finish)
  normalize.rs      syn -> normalized token units + type decls
  index.rs          shingling, scoring, AnalysisConfig/AnalysisReport
  mneme.rs          Mneme workspace-command emission
  workspace.rs      Cargo manifest crate-DAG: file ownership, cycles, shared-crate advice
  extract/
    mod.rs          public extraction types + re-exports + planner tests
    equivalence.rs  scope-aware strict alpha-equivalence (shadowing-correct)
    edits.rs        apply_file_edits, span->byte helpers, fn slicing, needed `use`s
    planner.rs      plan_extractions, canonical root selection, delegation calls
    diff.rs         render_unified_diff
crates/vein-cli/src/
  main.rs           orchestration only
  cli.rs            clap parser -> resolved CliArgs (ExtractMode, VerifyMode, ...)
  walk.rs           ignore::WalkBuilder walk (.gitignore, hidden, symlinks, skips) + rayon reads;
                    `.rs` sources and `Cargo.toml` manifests
  cache.rs          content-addressed FileExtraction cache (JSON Lines, atomic save)
  runner.rs         apply with optimistic batch verify + bisection rollback
  render.rs         human / JSON / Mneme output (Result-returning, no panics)
crates/vein-cli/tests/   end-to-end binary tests (extract.rs, same_repo.rs)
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
