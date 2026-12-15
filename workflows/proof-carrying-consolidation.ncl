# Proof-Carrying Consolidation Closed-Loop Pipeline DAG (4-Repo Verification Loop):
#   semantic-drift-gate -> rust-nickel-drift-gate -> algo-consolidate
#     -> compiler-lab-audit -> kamacite-receipt -> octet-seams-check
#
# Validate:  lattice import --check workflows/proof-carrying-consolidation.ncl
# Import:    lattice import workflows/proof-carrying-consolidation.ncl
# Run:       lattice run proof-carrying-consolidation --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/vein" \
#              --env VEIN_OUT=target/vein-pcc \
#              --env VEIN_BASE_REV="$(git rev-parse HEAD~1)"
#
# Each node writes its JSON/SARIF artifact under $VEIN_OUT and prints a concise status
# line on stdout, feeding the next node's stdin to order the DAG. Dry-run by default
# (`VEIN_AUTO_APPLY=0`); set `VEIN_AUTO_APPLY=1` to write verified consolidation edits.
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# - VEIN_REPOS: space-separated list of repository directories to scan/consolidate.
# - VEIN_OUT: artifact output directory for SARIF, JSON reports, and receipts.
# - VEIN_BASE_REV: optional git base revision for PR-scoped `--diff-base` filtering.
# - VEIN_RESPECT_KILN_CLAIMS: set to "1" (default) to pass `--respect-kiln-claims`.
# - VEIN_FAIL_ON_DRIFT: set to "1" (default) to fail on high-confidence weaker semantic drift.
# - VEIN_FAIL_ON_RN_DRIFT: set to "1" to fail on Rust <-> Nickel policy drift (default "0").
# - VEIN_SHARED_CRATE: optional shared crate name for `--shared-crate-name`.
# - VEIN_AUTO_APPLY: set to "1" to pass `--apply` to `algo-consolidate` (default "0", dry-run).
# - VEIN_CERT_PATH: path to emitted `EquivCerts.lean` for independent `compiler-lab` and
#   `kamacite` verification; when empty or absent, audit/receipt stages skip cleanly unless
#   `VEIN_REQUIRE_CERT=1`.
# - VEIN_REQUIRE_CERT: set to "1" to fail closed when cert or verifier binaries are missing.
# - OCTET_BIN: binary (or `"cargo octet"`) for seam linting (default `"cargo-octet"`).
# - VEIN_REQUIRE_OCTET: set to "1" to fail closed when `$OCTET_BIN` is unavailable.
let pipeline_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "COMPILER_LAB_BIN", value = "compiler-lab" },
  { key = "KAMACITE_BIN", value = "kamacite-validate" },
  { key = "OCTET_BIN", value = "cargo-octet" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_OUT", value = "target/vein-pcc" },
  { key = "VEIN_BASE_REV", value = "" },
  { key = "VEIN_RESPECT_KILN_CLAIMS", value = "1" },
  { key = "VEIN_FAIL_ON_DRIFT", value = "1" },
  { key = "VEIN_FAIL_ON_RN_DRIFT", value = "0" },
  { key = "VEIN_SHARED_CRATE", value = "" },
  { key = "VEIN_AUTO_APPLY", value = "0" },
  { key = "VEIN_CERT_PATH", value = "" },
  { key = "VEIN_REQUIRE_CERT", value = "0" },
  { key = "VEIN_REQUIRE_OCTET", value = "0" },
] in

let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in
let shell_config = (import "./shared.ncl").shell_config_with pipeline_env true in

let semantic_drift_gate = 1 in
let rust_nickel_drift_gate = 2 in
let algo_consolidate = 3 in
let compiler_lab_audit = 4 in
let kamacite_receipt = 5 in
let octet_seams_check = 6 in
(
  {
    meta = {
      name = "proof-carrying-consolidation",
      description = "Four-repository closed-loop proof-carrying consolidation pipeline: Lean 4 semantic-drift SARIF gate, cross-language Rust <-> Nickel contract drift gate, proof-carrying algorithmic consolidation (dry-run by default), independent compiler-lab 3-axiom pure-kernel Lean audit, Kamacite Preserves/Valence proof-certificate receipt emission, and cargo-octet seams verification.",
      created = "2026-12-14T00:00:00Z",
      modified = "2026-12-14T00:00:00Z",
    },
    nodes = [
      shell_node semantic_drift_gate "semantic-drift-gate",
      shell_node rust_nickel_drift_gate "rust-nickel-drift-gate",
      shell_node algo_consolidate "algo-consolidate",
      shell_node compiler_lab_audit "compiler-lab-audit",
      shell_node kamacite_receipt "kamacite-receipt",
      shell_node octet_seams_check "octet-seams-check",
    ],
    edges = [
      chain semantic_drift_gate rust_nickel_drift_gate,
      chain rust_nickel_drift_gate algo_consolidate,
      chain algo_consolidate compiler_lab_audit,
      chain compiler_lab_audit kamacite_receipt,
      chain kamacite_receipt octet_seams_check,
    ],
    configs = [
      # 1. Lean 4 semantic-drift SARIF gate with optional Kiln-claim exclusion and PR diff-base.
      shell_config semantic_drift_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'semantic-drift-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_BASE_REV:-}" ]; then
          set -- --diff-base "$VEIN_BASE_REV" "$@"
        fi
        if [ "${VEIN_FAIL_ON_DRIFT:-1}" = "1" ]; then
          set -- --fail-on-weaker-drift "$@"
        fi
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          set -- --respect-kiln-claims "$@"
        fi
        "$VEIN_BIN" --find-semantic-drift --sarif "$@" > "$VEIN_OUT/semantic-drift.sarif"
        printf 'semantic_drift_sarif=%s\n' "$VEIN_OUT/semantic-drift.sarif"
      "%,
      # 2. Cross-language Rust <-> Nickel contract drift gate verified in Lean 4.
      shell_config rust_nickel_drift_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'rust-nickel-drift-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_BASE_REV:-}" ]; then
          set -- --diff-base "$VEIN_BASE_REV" "$@"
        fi
        if [ "${VEIN_FAIL_ON_RN_DRIFT:-0}" = "1" ]; then
          set -- --fail-on-rust-nickel-drift "$@"
        fi
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          set -- --respect-kiln-claims "$@"
        fi
        "$VEIN_BIN" --check-rust-nickel-drift --json --emit-lean-certs "$VEIN_OUT/RustNickelEquivCerts.lean" "$@" > "$VEIN_OUT/rust-nickel-drift.json"
        printf 'rust_nickel_drift=%s\n' "$VEIN_OUT/rust-nickel-drift.json"
      "%,
      # 3. Proof-carrying algorithmic consolidation (dry-run by default; --apply only when VEIN_AUTO_APPLY=1).
      shell_config algo_consolidate 3600 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'algo-consolidate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_SHARED_CRATE:-}" ]; then
          set -- --shared-crate-name "$VEIN_SHARED_CRATE" "$@"
        fi
        if [ "${VEIN_AUTO_APPLY:-0}" = "1" ]; then
          set -- --apply "$@"
        fi
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          set -- --respect-kiln-claims "$@"
        fi
        "$VEIN_BIN" --consolidate-algo-equiv --inline-private --adopt-drift --auto-rustfmt --json "$@" > "$VEIN_OUT/consolidate.json"
        printf 'consolidate=%s\n' "$VEIN_OUT/consolidate.json"
      "%,
      # 4. Independent strict 3-axiom pure-kernel Lean audit via compiler-lab.
      shell_config compiler_lab_audit 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        RN_CERT_PATH="$VEIN_OUT/RustNickelEquivCerts.lean"
        AUDITED=0
        if [ -n "${VEIN_CERT_PATH:-}" ] && [ -f "$VEIN_CERT_PATH" ]; then
          if command -v "$COMPILER_LAB_BIN" >/dev/null 2>&1 || [ -x "$COMPILER_LAB_BIN" ]; then
            "$COMPILER_LAB_BIN" validate vein-equiv --cert "$VEIN_CERT_PATH" --out "$VEIN_OUT/compiler-lab-audit-work" --json > "$VEIN_OUT/compiler-lab-audit.json"
            printf 'compiler_lab_audit=%s\n' "$VEIN_OUT/compiler-lab-audit.json"
            AUDITED=1
          elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
            printf 'compiler-lab-audit: %s not found on PATH (VEIN_REQUIRE_CERT=1)\n' "$COMPILER_LAB_BIN" >&2
            exit 1
          fi
        elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ] && [ ! -f "$RN_CERT_PATH" ]; then
          printf 'compiler-lab-audit: VEIN_CERT_PATH is unset or missing (VEIN_REQUIRE_CERT=1)\n' >&2
          exit 1
        fi
        if [ -f "$RN_CERT_PATH" ]; then
          if command -v "$COMPILER_LAB_BIN" >/dev/null 2>&1 || [ -x "$COMPILER_LAB_BIN" ]; then
            "$COMPILER_LAB_BIN" validate vein-equiv --cert "$RN_CERT_PATH" --out "$VEIN_OUT/compiler-lab-rn-audit-work" --json > "$VEIN_OUT/compiler-lab-rn-audit.json"
            printf 'compiler_lab_rn_audit=%s\n' "$VEIN_OUT/compiler-lab-rn-audit.json"
            AUDITED=1
          elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
            printf 'compiler-lab-audit: %s not found on PATH (VEIN_REQUIRE_CERT=1)\n' "$COMPILER_LAB_BIN" >&2
            exit 1
          fi
        fi
        if [ "$AUDITED" = "0" ]; then
          printf 'compiler_lab_audit=skipped\n'
        fi
      "%,
      # 5. Kamacite Preserves/Valence proof-certificate receipt emission (chaining compiler-lab audit).
      shell_config kamacite_receipt 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_CERT_PATH:-}" ] && [ -f "$VEIN_CERT_PATH" ] && { command -v "$KAMACITE_BIN" >/dev/null 2>&1 || [ -x "$KAMACITE_BIN" ]; }; then
          set -- validate-vein-proof-cert --cert "$VEIN_CERT_PATH" --summary "$VEIN_OUT/consolidate.json" --out "$VEIN_OUT/kamacite-receipt.json"
          if [ -f "$VEIN_OUT/compiler-lab-audit.json" ]; then
            set -- "$@" --compiler-lab-audit "$VEIN_OUT/compiler-lab-audit.json"
          fi
          "$KAMACITE_BIN" "$@"
          printf 'kamacite_receipt=%s\n' "$VEIN_OUT/kamacite-receipt.json"
        elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
          printf 'kamacite-receipt: VEIN_CERT_PATH or %s unavailable (VEIN_REQUIRE_CERT=1)\n' "$KAMACITE_BIN" >&2
          exit 1
        else
          printf 'kamacite_receipt=skipped\n'
        fi
      "%,
      # 6. Octet seams check (--algo-equiv --semantic-drift --json).
      shell_config octet_seams_check 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        OCTET_SPEC="${OCTET_BIN:-cargo-octet}"
        OCTET_CMD="${OCTET_SPEC%% *}"
        OCTET_AVAIL=0
        if [ "$OCTET_SPEC" = "cargo octet" ]; then
          if command -v cargo >/dev/null 2>&1 && command -v cargo-octet >/dev/null 2>&1; then
            OCTET_AVAIL=1
          fi
        elif command -v "$OCTET_CMD" >/dev/null 2>&1 || [ -x "$OCTET_CMD" ]; then
          OCTET_AVAIL=1
        fi
        if [ "$OCTET_AVAIL" = "1" ]; then
          set -- $OCTET_SPEC
          "$@" seams --algo-equiv --semantic-drift --json > "$VEIN_OUT/octet-seams.json"
          printf 'octet_seams=%s\n' "$VEIN_OUT/octet-seams.json"
        elif [ "${VEIN_REQUIRE_OCTET:-0}" = "1" ]; then
          printf 'octet-seams-check: %s not found on PATH (VEIN_REQUIRE_OCTET=1)\n' "$OCTET_SPEC" >&2
          exit 1
        else
          printf 'octet_seams=skipped\n'
        fi
      "%,
    ],
  }
) | Workflow
