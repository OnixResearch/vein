# One-Shot Fleet-Wide Proof-Carrying Drift Remediation DAG:
#   fleet-fix-all-drift -> fleet-verify-tests -> fleet-drift-gate
#
# Validate:  lattice import --check workflows/fleet-drift-fix.ncl
# Import:    lattice import workflows/fleet-drift-fix.ncl
# Run:       lattice run fleet-drift-fix --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/valence $HOME/git/OnixResearch/octet" \
#              --env VEIN_OUT=target/vein-fleet-fix \
#              --env VEIN_AUTO_APPLY=1
#
# Each stage runs across every space-separated repository in `$VEIN_REPOS`:
# 1. `fleet-fix-all-drift`: runs `vein --fix-all-drift [--apply] --emit-lean-certs ...`
#    (Stage 1 Lean-verified Rust drift repairs -> Stage 2 Lean-verified Nickel tightening ->
#    Stage 3 `RustNickelEquivCerts.lean` + optional `compiler-lab` strict 3-axiom audit).
# 2. `fleet-verify-tests`: runs `cargo check --lib` (and optional `nickel typecheck`) per repo.
# 3. `fleet-drift-gate`: runs `vein --find-semantic-drift --fail-on-weaker-drift` and
#    `vein --check-rust-nickel-drift --fail-on-weaker-rust-nickel-drift` to prove convergence.
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in

let fleet_fix_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "NICKEL_BIN", value = "nickel" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_OUT", value = "target/vein-fleet-fix" },
  { key = "VEIN_AUTO_APPLY", value = "0" },
  { key = "VEIN_RESPECT_KILN_CLAIMS", value = "1" },
  { key = "VEIN_VERIFY_COMPILER_LAB", value = "1" },
  { key = "VEIN_FAIL_ON_DRIFT", value = "1" },
  { key = "VEIN_FAIL_ON_RN_DRIFT", value = "0" },
] in

let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in
let shell_config = (import "./shared.ncl").shell_config_with fleet_fix_env true in

let fleet_fix_all_drift = 1 in
let fleet_verify_tests = 2 in
let fleet_drift_gate = 3 in
(
  {
    meta = {
      name = "fleet-drift-fix",
      description = "One-shot fleet-wide proof-carrying drift remediation: chains Lean-verified Rust semantic-drift repair, unblocked Nickel contract tightening, compiler-lab strict 3-axiom certification, per-repo Cargo/Nickel verification, and post-fix drift convergence gates across all VEIN_REPOS.",
      created = "2026-12-14T00:00:00Z",
      modified = "2026-12-14T00:00:00Z",
    },
    nodes = [
      shell_node fleet_fix_all_drift "fleet-fix-all-drift",
      shell_node fleet_verify_tests "fleet-verify-tests",
      shell_node fleet_drift_gate "fleet-drift-gate",
    ],
    edges = [
      chain fleet_fix_all_drift fleet_verify_tests,
      chain fleet_verify_tests fleet_drift_gate,
    ],
    configs = [
      # 1. One-shot proof-carrying Rust + Nickel drift fixpoint per repository.
      shell_config fleet_fix_all_drift 3600 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'fleet-fix-all-drift: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        FIXED=0
        for REPO_DIR in "$@"; do
          REPO_NAME="$(basename "$(cd "$REPO_DIR" && pwd)")"
          CERT_OUT="$VEIN_OUT/$REPO_NAME-RustNickelEquivCerts.lean"
          EXTRA=""
          if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
            EXTRA="$EXTRA --respect-kiln-claims"
          fi
          if [ "${VEIN_AUTO_APPLY:-0}" = "1" ]; then
            EXTRA="$EXTRA --apply"
          fi
          if [ "${VEIN_VERIFY_COMPILER_LAB:-1}" = "1" ]; then
            EXTRA="$EXTRA --emit-lean-certs $CERT_OUT --verify-compiler-lab"
          fi
          "$VEIN_BIN" --fix-all-drift --json $EXTRA "$REPO_DIR" > "$VEIN_OUT/$REPO_NAME-fix-all.json"
          FIXED=$((FIXED + 1))
        done
        printf 'fleet_fix_all_drift=ok:%d\n' "$FIXED"
      "%,
      # 2. Verify each repository's Cargo build and Nickel policy contracts.
      shell_config fleet_verify_tests 3600 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'fleet-verify-tests: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        CHECKED=0
        for REPO_DIR in "$@"; do
          if [ -f "$REPO_DIR/Cargo.toml" ]; then
            (cd "$REPO_DIR" && CARGO_BUILD_RUSTC_WRAPPER="" RUSTC_WRAPPER="" cargo check --lib)
          fi
          if command -v "${NICKEL_BIN:-nickel}" >/dev/null 2>&1 && [ -f "$REPO_DIR/cairn-policy/contracts.ncl" ]; then
            "${NICKEL_BIN:-nickel}" typecheck "$REPO_DIR/cairn-policy/contracts.ncl"
          fi
          CHECKED=$((CHECKED + 1))
        done
        printf 'fleet_verify_tests=ok:%d\n' "$CHECKED"
      "%,
      # 3. Post-fix convergence gate: fail closed if high-confidence weaker drift remains.
      shell_config fleet_drift_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'fleet-drift-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        for REPO_DIR in "$@"; do
          REPO_NAME="$(basename "$(cd "$REPO_DIR" && pwd)")"
          SD_FLAGS="--find-semantic-drift --json"
          RN_FLAGS="--check-rust-nickel-drift --json"
          if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
            SD_FLAGS="$SD_FLAGS --respect-kiln-claims"
            RN_FLAGS="$RN_FLAGS --respect-kiln-claims"
          fi
          if [ "${VEIN_FAIL_ON_DRIFT:-1}" = "1" ]; then
            SD_FLAGS="$SD_FLAGS --fail-on-weaker-drift"
          fi
          if [ "${VEIN_FAIL_ON_RN_DRIFT:-0}" = "1" ]; then
            RN_FLAGS="$RN_FLAGS --fail-on-weaker-rust-nickel-drift"
          fi
          "$VEIN_BIN" $SD_FLAGS "$REPO_DIR" > "$VEIN_OUT/$REPO_NAME-post-sd.json"
          "$VEIN_BIN" $RN_FLAGS "$REPO_DIR" > "$VEIN_OUT/$REPO_NAME-post-rn.json"
        done
        printf 'fleet_drift_gate=ok\n'
      "%,
    ],
  } | Workflow
)
