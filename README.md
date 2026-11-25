# seams

Cross-repo Rust structural similarity and earned-abstraction seam finder — split into a pure, zero-I/O core library (`seams-core`) that `OnixResearch/octet` can import directly and a thin CLI (`seams-cli`).

## Architecture

- **`crates/seams-core`**: Zero filesystem/network/env I/O. Parses Rust via `syn` (or accepts already-parsed `&syn::File` from `octet` via `Analyzer::ingest_syn_file`), alpha-normalizes local variable identifiers (`$v0`, `$v1`, ...) and literals, hashes 5-gram AST shingles with **BLAKE3**, computes cross-repo Jaccard & Containment similarity at both function/method and file granularity, identifies repeated domain types across repos, and optionally emits Mneme `mneme.workspace-command` v1 records (`code_unit` + strictly `proposed` `similar_structure` edges).
- **`crates/seams-cli`**: Thin directory walker and CLI (`seams`) for scanning local repo fleets.

## Importing in `octet`

```toml
[dependencies]
seams-core = { path = "../seams/crates/seams-core" }
```

```rust
use seams_core::{Analyzer, index::AnalysisConfig};

let mut analyzer = Analyzer::new(AnalysisConfig::default());
analyzer.ingest_syn_file("cairn", "tools/check-license-boundary.rs", &parsed_file, line_count);
let report = analyzer.finish();
```

## CLI Usage

```bash
seams /path/to/repo1 /path/to/repo2 ...
seams --json --min-jaccard 0.35 /path/to/repo1 /path/to/repo2
seams --emit-mneme seams-cmd.json --base-rev <REV_HEX> --scope project:onix-engineering /path/to/repo1 /path/to/repo2
```
