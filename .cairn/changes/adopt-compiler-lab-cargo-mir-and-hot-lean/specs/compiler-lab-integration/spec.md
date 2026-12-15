# Spec: Compiler-Lab MIR & Hot Lean Integration

## Requirements
- `vein` MUST extract and analyze monomorphized MIR from real multi-module Cargo workspace crates (with `use crate::...` and external dependencies), not only standalone `.rs` files.
- When `compiler-lab serve` is available, `vein` and `vein mcp` MUST reuse the hot Lean 4 worker pool while enforcing identical strict 3-axiom soundness checks.
- Tier 2 Kani escalation MUST fail closed if any panic-freedom or equivalence assertion fails.
