# Self-Dogfood CI Verification DAG for OnixResearch/vein:
#   clippy -> test-core -> test-cli-lean -> self-scan
#
# Validate:  lattice import --check workflows/vein-self-dogfood.ncl
# Import:    lattice import workflows/vein-self-dogfood.ncl
# Run:       lattice run vein-self-dogfood --allow-local-effects \
#              --env VEIN_REPO="$HOME/git/OnixResearch/vein" \
#              --env VEIN_OUT=target/vein-self-dogfood
#
# Each node prints a concise status line on stdout, feeding the next node's stdin to
# order the DAG. A failing lint, test, or self-scan stops all downstream nodes.
let Workflow = (import "./shared.ncl").Workflow in
let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in

let dogfood_env = [
  { key = "VEIN_REPO", value = "." },
  { key = "VEIN_OUT", value = "target/vein-self-dogfood" },
  { key = "CARGO_BUILD_RUSTC_WRAPPER", value = "" },
  { key = "RUSTC_WRAPPER", value = "" },
] in

let shell_config = (import "./shared.ncl").shell_config_with dogfood_env true in

let clippy = 1 in
let test_core = 2 in
let test_cli_lean = 3 in
let self_scan = 4 in
(
  {
    meta = {
      name = "vein-self-dogfood",
      description = "Self-dogfood CI pipeline for OnixResearch/vein: strict clippy gate, vein-core unit/property tests, vein-cli + real Lean 4 kernel integration tests, and JSON structural self-scan.",
      created = "2026-12-15T00:00:00Z",
      modified = "2026-12-15T00:00:00Z",
    },
    nodes = [
      shell_node clippy "clippy",
      shell_node test_core "test-core",
      shell_node test_cli_lean "test-cli-lean",
      shell_node self_scan "self-scan",
    ],
    edges = [
      chain clippy test_core,
      chain test_core test_cli_lean,
      chain test_cli_lean self_scan,
    ],
    configs = [
      # 1. Workspace-wide clippy gate with warnings denied.
      shell_config clippy 1800 m%"
        set -eu
        cd "${VEIN_REPO:-.}"
        cargo clippy --all-targets -- -D warnings
        printf 'clippy=ok\n'
      "%,
      # 2. Pure-core unit and property test suite.
      shell_config test_core 1800 m%"
        set -eu
        cd "${VEIN_REPO:-.}"
        cargo test -p vein-core --all-targets
        printf 'test_core=ok\n'
      "%,
      # 3. CLI + real Lean 4 integration test suite (skipping optional Vermilion kernel test).
      shell_config test_cli_lean 3600 m%"
        set -eu
        cd "${VEIN_REPO:-.}"
        cargo test -p vein-cli --all-targets -- --skip vermilion_kernel_verifies_acyclicity_proofs_with_zero_sorry
        printf 'test_cli_lean=ok\n'
      "%,
      # 4. Self-dogfood structural scan against the vein repository itself.
      shell_config self_scan 1800 m%"
        set -eu
        cd "${VEIN_REPO:-.}"
        mkdir -p "${VEIN_OUT:-target/vein-self-dogfood}"
        cargo run -p vein-cli -- --no-cache --include-same-repo --json . > "${VEIN_OUT:-target/vein-self-dogfood}/self-scan.json"
        printf 'self_scan=%s/self-scan.json\n' "${VEIN_OUT:-target/vein-self-dogfood}"
      "%,
    ],
  }
) | Workflow
