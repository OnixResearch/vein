# vein

Cross-repo structural similarity and earned-abstraction seam finder — split into a pure, zero-I/O core library (`vein-core`) that `OnixResearch/octet` can import directly and a thin CLI (`vein-cli`).

## Architecture

- **`crates/vein-core`**: Zero filesystem/network/env I/O. Parses Rust via `syn` (or accepts already-parsed `&syn::File` from `octet` via `Analyzer::ingest_syn_file`) and Nix, Nickel, Python, and TypeScript via total hand-written frontends (`Analyzer::ingest_source_for_language`). Alpha-normalizes locals and literals, hashes 5-gram AST shingles with **BLAKE3**, scores Jaccard & Containment at function/method, sub-function block, and file granularity (exact tier + MinHash/LSH tier), clusters seams by ROI, fingerprints structural type shapes, plans verified extractions, and renders SARIF, ratchet baselines, Cairn proposals, and Mneme `mneme.workspace-command` records.
- **`crates/vein-cli`**: Thin `.gitignore`-aware walker, incremental extraction cache, apply/verify/rollback runner, renderers, and a read-only MCP server (`vein mcp`).
- **`workflows/fleet-seam-audit.ncl`**: typed Lattice DAG chaining a fleet scan, ratchet gate, Cairn proposals, and Mneme emission.

## Importing in `octet`

```toml
[dependencies]
vein-core = { path = "../vein/crates/vein-core" }
```

```rust
use vein_core::{Analyzer, index::AnalysisConfig};

let mut analyzer = Analyzer::new(AnalysisConfig::default());
analyzer.ingest_syn_file("cairn", "tools/check-license-boundary.rs", &parsed_file, line_count);
let report = analyzer.finish();
```

`vein_core::octet_api` exposes the same analysis as a zero-I/O seam-lint entry point.

## CLI Usage

```bash
# Single repository (auto-enables intra-repo seam matching)
vein /path/to/repo

# Multiple repositories (defaults to cross-repo seams only)
vein /path/to/repo1 /path/to/repo2 ...
vein --include-same-repo /path/to/repo1 /path/to/repo2    # both intra- and cross-repo
vein --cross-repo-only --json --min-jaccard 0.35 /path/to/repo1 /path/to/repo2

# Languages: rust (default), nix, nickel, python, ts — comma-separated, repeatable, or `all`
vein --lang all /path/to/repo
vein --lang py,ts /path/to/repo

# Sub-function block clones and diverging-hunk diagnostics for near clones
vein --blocks --explain-diffs /path/to/repo

# Tuning: thresholds, tests, excludes, threads, repository config file
vein --min-tokens 30 --max-matches 100 --include-tests --exclude 'generated/**' --jobs 8 /path/to/repo
vein --config .vein.toml /path/to/repo
```

### Extraction (`--extract`, alias `--fix`)

Dry-run by default: prints unified diffs for automatic actions plus Tier 2 manual plans
(with a suggested signature and a descriptive reason) for anything not provably safe.
`--apply` writes the edits; `--verify` runs `cargo check --all-targets` per batch and
rolls back failures (bisecting to keep the good edits); `--verify-cmd CMD` uses a custom
command instead.

```bash
vein --extract /path/to/repo
vein --extract --apply --verify /path/to/repo
vein --extract --extract-to src/vein_shared.rs --apply --verify /path/to/repo
vein --fix --apply --verify-cmd "cargo test" /path/to/repo
```

| Flag | Effect |
| --- | --- |
| `--extract-to REL_PATH` | Cross-file same-crate clones move into this crate-relative module. |
| `--parameterize [--max-params N]` | Anti-unify literal-divergent same-file clones into one helper taking the differing literals (default `N = 4`). |
| `--semantic` | With `--parameterize`: type unsuffixed numeric literals fixed by local context (typed `let`s, operators and same-type primitive methods such as `acc.wrapping_mul(31)` on a known type, ranges, assignments, primitive returns) so they can be lifted too. Type aliases and inherent/prelude-only method calls are always resolved conservatively. |
| `--parameterize-closures` | `--parameterize`, plus lift differing operators/method calls (e.g. `.wrapping_add` vs `.wrapping_sub`) into generic `F: Fn(..)` closure parameters. |
| `--extract-methods` | Delegate duplicate methods inside one inherent `impl` block. |
| `--extract-traits` | `--extract-methods`, plus same-module method clones on different structs: one method becomes a shared field helper, several become a shared trait with default methods. |
| `--extract-blocks` | Extract identical inner blocks (loops, matches, ifs) of same-file functions into one private helper taking the captured locals; implies `--blocks`. |
| `--inline-private` | Redirect calls to a private single-file duplicate and delete it. |
| `--inline-cross-file` | `--inline-private`, plus inline private duplicates delegated to a cross-file helper. |
| `--cross-crate` | Extract exact clones spanning two workspace crates into the recommended shared crate and wire the path dependency. |

`--extract` is Rust-only: with `--lang`, clones in other languages are reported and receive
a Tier 2 plan, but their files are never rewritten by it (see `--extract-nickel` below).

### Nickel contract extraction (`--extract-nickel REL_PATH`)

Lifts top-level `let <Name> = <Rhs> in` bindings that are token-identical (ignoring
whitespace and `#` comments) in two or more `.ncl` files of one repository into ONE shared
Nickel record module at the repository-relative `REL_PATH`, and rewrites each copy to
`let <Name> = (import "<relative path>").<Name> in`. It implies `--lang nickel` and
dry-run unless `--apply`, and plans Nickel only unless `--extract`/`--extract-to` is also
given. `--min-tokens N` sets the minimum `Rhs` size (default 8).

```bash
vein --extract-nickel workflows/shared_contracts.ncl /path/to/repo
vein --extract-nickel workflows/shared_contracts.ncl --apply \
  --verify-cmd 'nickel typecheck workflows/a.ncl && nickel typecheck workflows/b.ncl' /path/to/repo
```

A binding is only rewritten when it provably means the same thing inside the shared module:
every identifier its `Rhs` shares with a `let` of the consumer file must name an earlier
top-level binding extracted into the same shared record (so `Node` referencing `Port` moves
together with `Port`), no other identifier may be captured by a shared field, and the `Rhs`
contains no `import`, string interpolation, or self-reference. Anything else becomes a
Tier 2 manual plan naming the blocker. The target is created fresh; an existing target is
only reused for bindings it already exports identically. Re-running is idempotent. All
edits of one repository form one action, applied and rolled back together by the same
verified runner. `--verify` (which runs `cargo check`) is refused for repositories without
a `Cargo.toml`; verify Nickel with `--verify-cmd` instead (`nickel typecheck ...`,
`lattice import --check ...`, or `kamacite verify-nickel-equivalence ...`).

### CI, planning, and memory outputs

```bash
# SARIF 2.1.0 for code-scanning dashboards
vein --sarif --blocks --lang all /path/to/repo > vein.sarif

# Clone ratchet: record a baseline, then fail (non-zero exit) on regressions
vein --save-baseline baseline.json /path/to/repo
vein --json --baseline baseline.json /path/to/repo

# Ready-to-claim `.cairn/changes/` proposals for the top-ROI clusters
vein --emit-cairn .cairn/changes --max-cairn-proposals 5 /path/to/repo

# Mneme workspace command (code units + proposed `similar_structure` edges)
vein --emit-mneme vein-cmd.json --base-rev <REV_HEX> --scope project:onix-engineering /path/to/repo1 /path/to/repo2
```

`.vein.toml` (`--config`) sets `exclude`, thresholds (`min_fn_tokens`, `min_block_tokens`,
`min_jaccard`, ...), `include_tests`, `include_same_repo`, an `[allowlist]` of hashes or
symbols, and `[ratchet]` limits. Explicit CLI flags win over the file.

### Cache

Extractions are cached by `(settings, language, file BLAKE3)` in
`$XDG_CACHE_HOME/vein/extract-cache-v2.bin` and invalidated when the `vein` binary
changes. `--no-cache`, `--clear-cache`, and `--cache-stats` control it.

### MCP server

`vein mcp` serves read-only JSON-RPC 2.0 over stdio with four tools: `vein_find_similar`,
`vein_scan_summary`, `vein_recommend_crate`, and `vein_index_stats`, backed by an
incremental per-session index.

## Fleet audit workflow (Lattice)

`workflows/fleet-seam-audit.ncl` is a typed Lattice Nickel DAG of four chained shell nodes,
all scanning with `--blocks --lang all`:

1. `scan-and-sarif` — `vein --sarif` → `$VEIN_OUT/vein.sarif`
2. `ratchet-gate` — `vein --json --baseline $VEIN_BASELINE` (records the baseline on the first run); a regression fails the run and stops later nodes
3. `emit-cairn` — `vein --emit-cairn $VEIN_OUT/cairn --max-cairn-proposals 5`
4. `emit-mneme` — `vein --emit-mneme $VEIN_OUT/mneme-command.json --base-rev $VEIN_BASE_REV`

```bash
lattice import --check workflows/fleet-seam-audit.ncl
lattice import workflows/fleet-seam-audit.ncl
lattice run fleet-seam-audit --allow-local-effects \
  --env VEIN_REPOS="$HOME/git/OnixResearch/vein $HOME/git/OnixResearch/kiln" \
  --env VEIN_OUT=target/vein-audit --env VEIN_BASE_REV="$(git rev-parse HEAD)"
```

Defaults: `VEIN_BIN=vein`, `VEIN_REPOS=.`, `VEIN_OUT=target/vein-audit`,
`VEIN_BASELINE=target/vein-audit/baseline.json`, `VEIN_IDEMPOTENCY_KEY=vein-fleet-seam-audit`.

## License

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
