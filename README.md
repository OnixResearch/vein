# vein

Cross-repo Rust structural similarity and earned-abstraction seam finder — split into a pure, zero-I/O core library (`vein-core`) that `OnixResearch/octet` can import directly and a thin CLI (`vein-cli`).

## Architecture

- **`crates/vein-core`**: Zero filesystem/network/env I/O. Parses Rust via `syn` (or accepts already-parsed `&syn::File` from `octet` via `Analyzer::ingest_syn_file`), alpha-normalizes local variable identifiers (`$v0`, `$v1`, ...) and literals, hashes 5-gram AST shingles with **BLAKE3**, computes cross-repo Jaccard & Containment similarity at both function/method and file granularity, identifies repeated domain types across repos, and optionally emits Mneme `mneme.workspace-command` v1 records (`code_unit` + strictly `proposed` `similar_structure` edges).
- **`crates/vein-cli`**: Thin directory walker and CLI (`seams`) for scanning local repo fleets.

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
vein /path/to/repo1 /path/to/repo2 ...
vein --json --min-jaccard 0.35 /path/to/repo1 /path/to/repo2
vein --emit-mneme vein-cmd.json --base-rev <REV_HEX> --scope project:onix-engineering /path/to/repo1 /path/to/repo2
```
