# vein

Cross-repo Rust structural similarity and earned-abstraction seam finder — split into a pure, zero-I/O core library (`vein-core`) that `OnixResearch/octet` can import directly and a thin CLI (`vein-cli`).

## Architecture

- **`crates/vein-core`**: Zero filesystem/network/env I/O. Parses Rust via `syn` (or accepts already-parsed `&syn::File` from `octet` via `Analyzer::ingest_syn_file`), alpha-normalizes local variable identifiers (`$v0`, `$v1`, ...) and literals, hashes 5-gram AST shingles with **BLAKE3**, computes cross-repo Jaccard & Containment similarity at both function/method and file granularity, identifies repeated domain types across repos, and optionally emits Mneme `mneme.workspace-command` v1 records (`code_unit` + strictly `proposed` `similar_structure` edges).
- **`crates/vein-cli`**: Thin directory walker and CLI (`vein`) for scanning single repositories or local repo fleets.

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

## CLI Usage

```bash
# Single repository (auto-enables intra-repo seam matching)
vein /path/to/repo

# Multiple repositories (defaults to cross-repo seams only)
vein /path/to/repo1 /path/to/repo2 ...

# Include both intra-repo and cross-repo seams across multiple repositories
vein --include-same-repo /path/to/repo1 /path/to/repo2

# Explicit cross-repo-only mode, JSON output, or Mneme workspace command emission
vein --cross-repo-only --json --min-jaccard 0.35 /path/to/repo1 /path/to/repo2
vein --emit-mneme vein-cmd.json --base-rev <REV_HEX> --scope project:onix-engineering /path/to/repo1 /path/to/repo2

# Layered extraction / auto-fix (dry-run unified diff + manual plans by default)
vein --extract /path/to/repo          # alias: --fix
vein --extract --apply --verify /path/to/repo

# Cross-file same-crate extraction into a shared module (with cargo check rollback)
vein --extract --extract-to src/vein_shared.rs --apply --verify /path/to/repo

# Custom verification command when applying edits
vein --fix --apply --verify-cmd "cargo test" /path/to/repo
```
