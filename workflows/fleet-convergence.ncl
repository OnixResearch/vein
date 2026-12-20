# Fleet Convergence Kamacite-Backbone Pipeline DAG (6-Stage Closed Loop):
#   vein-drift-fix -> vein-consolidate -> compiler-lab-batch-audit
#     -> kamacite-evidence-chain -> octet-pr-gate -> mneme-publish
#
# Validate:  lattice import --check workflows/fleet-convergence.ncl
# Import:    lattice import workflows/fleet-convergence.ncl
# Run:       lattice run fleet-convergence --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/vein" \
#              --env VEIN_OUT=target/vein-fleet-convergence \
#              --env VEIN_BASE_REV="$(git rev-parse HEAD~1)"
#
# Each node writes its JSON artifact under $VEIN_OUT and prints a concise status line on
# stdout, feeding the next node's stdin to order the DAG. Dry-run by default
# (`VEIN_AUTO_APPLY=0`); set `VEIN_AUTO_APPLY=1` to write Lean-verified drift fixes and
# consolidation edits.
let Workflow = (import "./shared.ncl").Workflow in
let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# - VEIN_REPOS: space-separated list of repository directories to converge.
# - VEIN_OUT: artifact output directory for JSON reports, Lean certs, and Kamacite receipts.
# - VEIN_BASE_REV: optional git base revision for PR-scoped `--diff-base` filtering.
# - VEIN_RESPECT_KILN_CLAIMS: set to "1" (default) to pass `--respect-kiln-claims`.
# - VEIN_SHARED_CRATE: optional shared crate name for `--shared-crate-name`.
# - VEIN_AUTO_APPLY: set to "1" to pass `--apply` to drift-fix and consolidate (default "0").
# - VEIN_CERT_PATH: optional path to consolidation `EquivCerts.lean`; batched together with
#   `$VEIN_OUT/RustNickelEquivCerts.lean` (when present) in `compiler-lab-batch-audit`.
# - VEIN_REQUIRE_CERT: set to "1" to fail closed when certs or verifier binaries are missing.
# - OCTET_BIN: binary (or `"cargo octet"`) for PR seam gating (default `"cargo octet"`).
# - VEIN_REQUIRE_OCTET: set to "1" to fail closed when `$OCTET_BIN` is unavailable.
# - MNEME_BIN: binary for committing epistemic workspace commands (default `"mneme"`).
# - MNEME_VAULT: optional Mneme workspace root; when non-empty and `$MNEME_BIN` is executable,
#   `mneme-publish` commits `$VEIN_OUT/mneme-epistemic.json` via `mneme workspace commit`.
# - MNEME_USE_MINER: set to "1" (default) to emit via `--emit-mneme-miner "$VEIN_OUT/mneme-miner.json"`
#   and commit via `mneme miner run`; set to "0" for legacy `--emit-mneme` + `mneme workspace commit`.
# - MNEME_SCOPE: Mneme scope (`CLASS:LOCAL`, default `"project:onix-engineering"`).
# - MNEME_BASE_REV: optional base revision hex for `--base-rev`.
# - MNEME_IDEMPOTENCY_KEY: idempotency key for `--idempotency-key`.
let convergence_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "COMPILER_LAB_BIN", value = "compiler-lab" },
  { key = "KAMACITE_BIN", value = "kamacite-validate" },
  { key = "OCTET_BIN", value = "cargo octet" },
  { key = "MNEME_BIN", value = "mneme" },
  { key = "MNEME_VAULT", value = "" },
  { key = "MNEME_USE_MINER", value = "1" },
  { key = "MNEME_SCOPE", value = "project:onix-engineering" },
  { key = "MNEME_BASE_REV", value = "" },
  { key = "MNEME_IDEMPOTENCY_KEY", value = "vein-fleet-convergence" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_OUT", value = "target/vein-fleet-convergence" },
  { key = "VEIN_BASE_REV", value = "" },
  { key = "VEIN_RESPECT_KILN_CLAIMS", value = "1" },
  { key = "VEIN_SHARED_CRATE", value = "" },
  { key = "VEIN_AUTO_APPLY", value = "0" },
  { key = "VEIN_CERT_PATH", value = "" },
  { key = "VEIN_REQUIRE_CERT", value = "0" },
  { key = "VEIN_REQUIRE_OCTET", value = "0" },
] in

let shell_config = (import "./shared.ncl").shell_config_with convergence_env true in

let vein_drift_fix = 1 in
let vein_consolidate = 2 in
let compiler_lab_batch_audit = 3 in
let kamacite_evidence_chain = 4 in
let octet_pr_gate = 5 in
let mneme_publish = 6 in
(
  {
    meta = {
      name = "fleet-convergence",
      description = "End-to-end Kamacite-backbone fleet convergence DAG: unified Lean 4 drift repair (`vein --fix-all-drift`), proof-carrying algorithmic consolidation (`vein --consolidate-algo-equiv`), single-process multi-cert `compiler-lab` 3-axiom pure-kernel batch audit, cryptographically chained Kamacite Preserves/Valence receipt emission (`--compiler-lab-audit`), `cargo octet seams` PR gate, and epistemic Mneme workspace-command publication (`mneme workspace commit`).",
      created = "2026-12-15T00:00:00Z",
      modified = "2026-12-15T00:00:00Z",
    },
    nodes = [
      shell_node vein_drift_fix "vein-drift-fix",
      shell_node vein_consolidate "vein-consolidate",
      shell_node compiler_lab_batch_audit "compiler-lab-batch-audit",
      shell_node kamacite_evidence_chain "kamacite-evidence-chain",
      shell_node octet_pr_gate "octet-pr-gate",
      shell_node mneme_publish "mneme-publish",
    ],
    edges = [
      chain vein_drift_fix vein_consolidate,
      chain vein_consolidate compiler_lab_batch_audit,
      chain compiler_lab_batch_audit kamacite_evidence_chain,
      chain kamacite_evidence_chain octet_pr_gate,
      chain octet_pr_gate mneme_publish,
    ],
    configs = [
      # 1. Unified one-shot proof-carrying drift fixpoint (Rust semantic drift + Nickel contracts).
      shell_config vein_drift_fix 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'vein-drift-fix: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_BASE_REV:-}" ]; then
          set -- --diff-base "$VEIN_BASE_REV" "$@"
        fi
        if [ "${VEIN_AUTO_APPLY:-0}" = "1" ]; then
          set -- --apply "$@"
        fi
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          set -- --respect-kiln-claims "$@"
        fi
        "$VEIN_BIN" --fix-all-drift --json --emit-lean-certs "$VEIN_OUT/RustNickelEquivCerts.lean" "$@" > "$VEIN_OUT/drift-fix.json"
        printf 'vein_drift_fix=%s\n' "$VEIN_OUT/drift-fix.json"
      "%,
      # 2. Proof-carrying algorithmic consolidation (dry-run by default; --apply only when VEIN_AUTO_APPLY=1).
      shell_config vein_consolidate 3600 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'vein-consolidate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_BASE_REV:-}" ]; then
          set -- --diff-base "$VEIN_BASE_REV" "$@"
        fi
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
        printf 'vein_consolidate=%s\n' "$VEIN_OUT/consolidate.json"
      "%,
      # 3. Single-process multi-certificate 3-axiom pure-kernel Lean audit via compiler-lab.
      shell_config compiler_lab_batch_audit 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        RN_CERT_PATH="$VEIN_OUT/RustNickelEquivCerts.lean"
        set --
        if [ -n "${VEIN_CERT_PATH:-}" ] && [ -f "$VEIN_CERT_PATH" ]; then
          set -- "$@" --cert "$VEIN_CERT_PATH"
        fi
        if [ -f "$RN_CERT_PATH" ] && [ "$RN_CERT_PATH" != "${VEIN_CERT_PATH:-}" ]; then
          set -- "$@" --cert "$RN_CERT_PATH"
        fi
        if [ "$#" -gt 0 ]; then
          if command -v "$COMPILER_LAB_BIN" >/dev/null 2>&1 || [ -x "$COMPILER_LAB_BIN" ]; then
            "$COMPILER_LAB_BIN" validate vein-equiv "$@" --out "$VEIN_OUT/compiler-lab-batch-work" --json > "$VEIN_OUT/compiler-lab-audit.json"
            printf 'compiler_lab_batch_audit=%s\n' "$VEIN_OUT/compiler-lab-audit.json"
          elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
            printf 'compiler-lab-batch-audit: %s not found on PATH (VEIN_REQUIRE_CERT=1)\n' "$COMPILER_LAB_BIN" >&2
            exit 1
          else
            printf 'compiler_lab_batch_audit=skipped\n'
          fi
        elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
          printf 'compiler-lab-batch-audit: no Lean certificate found (VEIN_REQUIRE_CERT=1)\n' >&2
          exit 1
        else
          printf 'compiler_lab_batch_audit=skipped\n'
        fi
      "%,
      # 4. Kamacite Preserves/Valence evidence chain cryptographically binding the compiler-lab audit.
      shell_config kamacite_evidence_chain 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        PRIMARY_CERT=""
        if [ -n "${VEIN_CERT_PATH:-}" ] && [ -f "$VEIN_CERT_PATH" ]; then
          PRIMARY_CERT="$VEIN_CERT_PATH"
        elif [ -f "$VEIN_OUT/RustNickelEquivCerts.lean" ]; then
          PRIMARY_CERT="$VEIN_OUT/RustNickelEquivCerts.lean"
        fi
        if [ -n "$PRIMARY_CERT" ] && { command -v "$KAMACITE_BIN" >/dev/null 2>&1 || [ -x "$KAMACITE_BIN" ]; }; then
          set -- validate-vein-proof-cert --cert "$PRIMARY_CERT" --summary "$VEIN_OUT/consolidate.json" --out "$VEIN_OUT/kamacite-evidence.json"
          if [ -f "$VEIN_OUT/compiler-lab-audit.json" ]; then
            set -- "$@" --compiler-lab-audit "$VEIN_OUT/compiler-lab-audit.json"
          fi
          "$KAMACITE_BIN" "$@"
          printf 'kamacite_evidence_chain=%s\n' "$VEIN_OUT/kamacite-evidence.json"
        elif [ "${VEIN_REQUIRE_CERT:-0}" = "1" ]; then
          printf 'kamacite-evidence-chain: cert or %s unavailable (VEIN_REQUIRE_CERT=1)\n' "$KAMACITE_BIN" >&2
          exit 1
        else
          printf 'kamacite_evidence_chain=skipped\n'
        fi
      "%,
      # 5. Octet PR seam gate (`cargo octet seams --diff-base ...`).
      shell_config octet_pr_gate 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        OCTET_SPEC="${OCTET_BIN:-cargo octet}"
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
          set -- $OCTET_SPEC seams --algo-equiv --semantic-drift --json
          if [ -n "${VEIN_BASE_REV:-}" ]; then
            set -- "$@" --diff-base "$VEIN_BASE_REV"
          fi
          "$@" > "$VEIN_OUT/octet-pr-gate.json"
          printf 'octet_pr_gate=%s\n' "$VEIN_OUT/octet-pr-gate.json"
        elif [ "${VEIN_REQUIRE_OCTET:-0}" = "1" ]; then
          printf 'octet-pr-gate: %s not found on PATH (VEIN_REQUIRE_OCTET=1)\n' "$OCTET_SPEC" >&2
          exit 1
        else
          printf 'octet_pr_gate=skipped\n'
        fi
      "%,
      # 6. Emit epistemic Mneme workspace-command JSON with Kamacite & compiler-lab provenance
      #    and commit it into $MNEME_VAULT when configured.
      shell_config mneme_publish 1800 m%"
        set -eu
        set -f
        mkdir -p "$VEIN_OUT"
        if [ ! -f "$VEIN_OUT/consolidate.json" ] && [ ! -f "$VEIN_OUT/drift-fix.json" ] && [ ! -f "$VEIN_OUT/kamacite-evidence.json" ] && [ ! -f "$VEIN_OUT/compiler-lab-audit.json" ]; then
          printf 'mneme_publish=skipped\n'
          exit 0
        fi
        hash_file() {
          if [ ! -f "$1" ]; then
            printf ''
          elif command -v b3sum >/dev/null 2>&1; then
            b3sum --no-names "$1"
          elif command -v sha256sum >/dev/null 2>&1; then
            sha256sum "$1" | awk '{print $1}'
          else
            printf ''
          fi
        }
        KAMACITE_RECEIPT_PATH=""
        KAMACITE_RECEIPT_BLAKE3=""
        if [ -f "$VEIN_OUT/kamacite-evidence.json" ]; then
          KAMACITE_RECEIPT_PATH="$VEIN_OUT/kamacite-evidence.json"
          KAMACITE_RECEIPT_BLAKE3="$(hash_file "$KAMACITE_RECEIPT_PATH")"
        fi
        COMPILER_LAB_AUDIT_PATH=""
        COMPILER_LAB_AUDIT_BLAKE3=""
        if [ -f "$VEIN_OUT/compiler-lab-audit.json" ]; then
          COMPILER_LAB_AUDIT_PATH="$VEIN_OUT/compiler-lab-audit.json"
          COMPILER_LAB_AUDIT_BLAKE3="$(hash_file "$COMPILER_LAB_AUDIT_PATH")"
        fi
        export VEIN_KAMACITE_RECEIPT_PATH="$KAMACITE_RECEIPT_PATH"
        export VEIN_KAMACITE_RECEIPT_BLAKE3="$KAMACITE_RECEIPT_BLAKE3"
        export VEIN_COMPILER_LAB_AUDIT_PATH="$COMPILER_LAB_AUDIT_PATH"
        export VEIN_COMPILER_LAB_AUDIT_BLAKE3="$COMPILER_LAB_AUDIT_BLAKE3"
        printf '{"kamacite_receipt_path":%s,"kamacite_receipt_blake3":%s,"compiler_lab_audit_path":%s,"compiler_lab_audit_blake3":%s}\n' \
          "\"$KAMACITE_RECEIPT_PATH\"" "\"$KAMACITE_RECEIPT_BLAKE3\"" \
          "\"$COMPILER_LAB_AUDIT_PATH\"" "\"$COMPILER_LAB_AUDIT_BLAKE3\"" \
          > "$VEIN_OUT/mneme-provenance.json"
        set -- ${VEIN_REPOS:-}
        if [ "${MNEME_USE_MINER:-0}" = "1" ]; then
          if [ "$#" -gt 0 ] && { command -v "$VEIN_BIN" >/dev/null 2>&1 || [ -x "$VEIN_BIN" ]; }; then
            if [ -n "${VEIN_BASE_REV:-}" ]; then
              set -- --diff-base "$VEIN_BASE_REV" "$@"
            fi
            if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
              set -- --respect-kiln-claims "$@"
            fi
            "$VEIN_BIN" --consolidate-algo-equiv \
              --emit-mneme-miner "$VEIN_OUT/mneme-miner.json" \
              --scope "${MNEME_SCOPE:-project:onix-engineering}" \
              --base-rev "${MNEME_BASE_REV:-}" \
              --idempotency-key "${MNEME_IDEMPOTENCY_KEY:-vein-fleet-convergence}" \
              "$@" > /dev/null
          fi
          if [ ! -f "$VEIN_OUT/mneme-miner.json" ]; then
            printf 'mneme_publish=skipped\n'
            exit 0
          fi
          if [ -n "${MNEME_VAULT:-}" ] && { command -v "$MNEME_BIN" >/dev/null 2>&1 || [ -x "$MNEME_BIN" ]; }; then
            MINER_EXEC="$VEIN_OUT/mneme-miner-exec.sh"
            cat > "$MINER_EXEC" <<'EOF_MINER'
#!/bin/sh
set -eu
req=$(cat)
base=$(printf '%s' "$req" | sed -n 's/.*"baseRevision":"\([^"]*\)".*/\1/p')
scope=$(printf '%s' "$req" | sed -n 's/.*"scope":"\([^"]*\)".*/\1/p')
since=$(printf '%s' "$req" | sed -n 's/.*"sinceCursor":"\([^"]*\)".*/\1/p')
if [ -z "$scope" ]; then scope="${MNEME_SCOPE:-project:onix-engineering}"; fi
if [ -z "$base" ]; then base="${MNEME_BASE_REV:-}"; fi
out="$VEIN_OUT/mneme-miner.json"
"$VEIN_BIN" --consolidate-algo-equiv \
  --emit-mneme-miner "$out" \
  --scope "$scope" \
  --base-rev "$base" \
  --idempotency-key "${MNEME_IDEMPOTENCY_KEY:-vein-fleet-convergence}" \
  "$@" > /dev/null
new_cursor=$(sed -n 's/.*"newCursor": *"\([^"]*\)".*/\1/p' "$out" | head -n 1)
if [ -n "$since" ] && [ "$since" = "$new_cursor" ]; then
  printf '{"format":"mneme.miner-proposal","version":1,"minerId":"vein","minerVersion":"0.1.0","baseRevision":"'"$base"'","newCursor":"'"$new_cursor"'","records":[],"sourceBlobs":[],"diagnostics":[]}\n'
else
  cat "$out"
fi
EOF_MINER
            chmod +x "$MINER_EXEC"
            export VEIN_OUT VEIN_BIN MNEME_SCOPE MNEME_BASE_REV MNEME_IDEMPOTENCY_KEY
            "$MNEME_BIN" miner run "$MNEME_VAULT" \
              --scope "${MNEME_SCOPE:-project:onix-engineering}" \
              --exec "$MINER_EXEC" \
              -- "$@" > "$VEIN_OUT/mneme-commit.json"
            printf 'mneme_publish=committed:%s\n' "$VEIN_OUT/mneme-commit.json"
          else
            printf 'mneme_publish=emitted:%s\n' "$VEIN_OUT/mneme-miner.json"
          fi
        else
          if [ "$#" -gt 0 ] && { command -v "$VEIN_BIN" >/dev/null 2>&1 || [ -x "$VEIN_BIN" ]; }; then
            if [ -n "${VEIN_BASE_REV:-}" ]; then
              set -- --diff-base "$VEIN_BASE_REV" "$@"
            fi
            if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
              set -- --respect-kiln-claims "$@"
            fi
            "$VEIN_BIN" --consolidate-algo-equiv \
              --emit-mneme "$VEIN_OUT/mneme-epistemic.json" \
              --scope "${MNEME_SCOPE:-project:onix-engineering}" \
              --base-rev "${MNEME_BASE_REV:-}" \
              --idempotency-key "${MNEME_IDEMPOTENCY_KEY:-vein-fleet-convergence}" \
              "$@" > /dev/null
          fi
          if [ ! -f "$VEIN_OUT/mneme-epistemic.json" ]; then
            printf 'mneme_publish=skipped\n'
            exit 0
          fi
          if [ -n "${MNEME_VAULT:-}" ] && { command -v "$MNEME_BIN" >/dev/null 2>&1 || [ -x "$MNEME_BIN" ]; }; then
            "$MNEME_BIN" workspace commit "$MNEME_VAULT" "$VEIN_OUT/mneme-epistemic.json" > "$VEIN_OUT/mneme-commit.json"
            printf 'mneme_publish=committed:%s\n' "$VEIN_OUT/mneme-commit.json"
          else
            printf 'mneme_publish=emitted:%s\n' "$VEIN_OUT/mneme-epistemic.json"
          fi
        fi
      "%,
    ],
  }
) | Workflow
