# Nightly Fleet Seam-Eradication Factory DAG:
#   scan-and-sarif -> refresh-fleet-index -> ratchet-gate -> tier1-auto-apply
#     -> schema-drift-audit -> arch-audit -> semantic-drift-gate
#     -> rust-nickel-drift-gate -> algo-consolidate-preview -> emit-cairn -> emit-mneme
#
# Validate:  lattice import --check workflows/fleet-seam-audit.ncl
# Import:    lattice import workflows/fleet-seam-audit.ncl
# Run:       lattice run fleet-seam-audit --allow-local-effects \
#              --env VEIN_REPOS="$HOME/git/OnixResearch/vein $HOME/git/OnixResearch/kiln" \
#              --env VEIN_LEAF_REPOS="$HOME/git/OnixResearch/vein $HOME/git/OnixResearch/kiln" \
#              --env VEIN_OUT=target/vein-audit --env VEIN_BASE_REV="$(git rev-parse HEAD)"
#
# Every audit node uses the same `--blocks --lang all` settings so the extraction cache,
# SARIF report, ratchet baseline, Cairn proposals, and Mneme command stay consistent.
# Each node writes its artifact under $VEIN_OUT and prints a concise status line on stdout,
# feeding the next node's stdin to order the DAG. A failing node (including a ratchet
# regression, which makes `vein --baseline` exit non-zero) stops every downstream node.
let Port = (import "./shared.ncl").Port in
let Node = (import "./shared.ncl").Node in
let Edge = (import "./shared.ncl").Edge in
let EnvVar = (import "./shared.ncl").EnvVar in
let SecretEnvVar = (import "./shared.ncl").SecretEnvVar in
let NodeConfig = (import "./shared.ncl").NodeConfig in
let Meta = (import "./shared.ncl").Meta in
let Workflow = (import "./shared.ncl").Workflow in

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# - VEIN_REPOS: space-separated list of repository directories to scan/audit.
# - VEIN_LEAF_REPOS: space-separated list of shared leaf repos for `--build-fleet-index`
#   (when empty, `refresh-fleet-index` skips cleanly).
# - VEIN_AUTO_APPLY: set to "1" to enable Kiln-claimed Tier 1 auto-apply with `--verify-auto`;
#   defaults to "0" (dry-run only).
# - VEIN_FAIL_ON_DRIFT: set to "1" (default) to pass `--fail-on-weaker-drift` to `semantic-drift-gate`.
# - VEIN_FAIL_ON_RN_DRIFT: set to "1" to pass `--fail-on-rust-nickel-drift` to `rust-nickel-drift-gate`
#   (defaults to "0" so nightly runs record drift without breaking on existing drift unless enabled).
# - VEIN_RESPECT_KILN_CLAIMS: set to "1" (default) to pass `--respect-kiln-claims` to drift/consolidation nodes.
let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_LEAF_REPOS", value = "" },
  { key = "VEIN_FLEET_INDEX", value = "target/vein-audit/fleet-index.json" },
  { key = "VEIN_OUT", value = "target/vein-audit" },
  { key = "VEIN_BASELINE", value = "target/vein-audit/baseline.json" },
  { key = "VEIN_AUTO_APPLY", value = "0" },
  { key = "VEIN_FAIL_ON_DRIFT", value = "1" },
  { key = "VEIN_FAIL_ON_RN_DRIFT", value = "0" },
  { key = "VEIN_RESPECT_KILN_CLAIMS", value = "1" },
  { key = "VEIN_CLAIM_OWNER", value = "OnixResearch" },
  { key = "VEIN_BASE_REV", value = "" },
  { key = "VEIN_IDEMPOTENCY_KEY", value = "vein-fleet-seam-audit" },
  { key = "VEIN_MNEME_PREV_STATE", value = "" },
] in
let scan_flags = "--blocks --lang all" in

# One shell node with stdin/stdout/stderr/exit ports; port ids are `10 * n + 0..3`.
# (Nickel record fields are recursive, so parameters never share a field's name.)
let shell_node = fun n name =>
  {
    id = n,
    label = name,
    x = (n - 1) * 240,
    y = 0,
    input_ports = [{ id = 10 * n, label = "stdin", type_tag = "string" }],
    output_ports = [
      { id = 10 * n + 1, label = "stdout", type_tag = "string" },
      { id = 10 * n + 2, label = "stderr", type_tag = "string" },
      { id = 10 * n + 3, label = "exit", type_tag = "exitcode" },
    ],
  }
in
# Pipe node `from`'s stdout into node `to`'s stdin.
let chain = (import "./shared.ncl").chain in
let shell_config = (import "./shared.ncl").shell_config_with audit_env true in

let scan_and_sarif = 1 in
let refresh_fleet_index = 2 in
let ratchet_gate = 3 in
let tier1_auto_apply = 4 in
let schema_drift_audit = 5 in
let arch_audit = 6 in
let semantic_drift_gate = 7 in
let rust_nickel_drift_gate = 8 in
let algo_consolidate_preview = 9 in
let emit_cairn = 10 in
let emit_mneme = 11 in
(
  {
    meta = {
      name = "fleet-seam-audit",
      description = "Closed-loop nightly fleet architecture factory: incremental SARIF scan, warm fleet leaf index refresh, baseline ratchet gate, gated Kiln-claimed Tier 1 auto-apply with --verify-auto, cross-language Rust/Nickel/TS schema drift audit, architectural coupling/vendor-drift audit, Lean 4 semantic-drift gate, Lean 4 Rust <-> Nickel contract drift gate, dry-run proof-carrying algorithmic consolidation preview, Tier 2 Cairn proposals, and Mneme workspace command.",
      created = "2026-12-07T00:00:00Z",
      modified = "2026-12-14T00:00:00Z",
    },
    nodes = [
      shell_node scan_and_sarif "scan-and-sarif",
      shell_node refresh_fleet_index "refresh-fleet-index",
      shell_node ratchet_gate "ratchet-gate",
      shell_node tier1_auto_apply "tier1-auto-apply",
      shell_node schema_drift_audit "schema-drift-audit",
      shell_node arch_audit "arch-audit",
      shell_node semantic_drift_gate "semantic-drift-gate",
      shell_node rust_nickel_drift_gate "rust-nickel-drift-gate",
      shell_node algo_consolidate_preview "algo-consolidate-preview",
      shell_node emit_cairn "emit-cairn",
      shell_node emit_mneme "emit-mneme",
    ],
    edges = [
      chain scan_and_sarif refresh_fleet_index,
      chain refresh_fleet_index ratchet_gate,
      chain ratchet_gate tier1_auto_apply,
      chain tier1_auto_apply schema_drift_audit,
      chain schema_drift_audit arch_audit,
      chain arch_audit semantic_drift_gate,
      chain semantic_drift_gate rust_nickel_drift_gate,
      chain rust_nickel_drift_gate algo_consolidate_preview,
      chain algo_consolidate_preview emit_cairn,
      chain emit_cairn emit_mneme,
    ],
    configs = [
      # 1. Incremental cached scan + SARIF 2.1.0 emission (extraction cache is enabled by default).
      shell_config scan_and_sarif 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'scan-and-sarif: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        "$VEIN_BIN" --sarif --cache-stats %{scan_flags} "$@" > "$VEIN_OUT/vein.sarif"
        printf 'sarif=%s\n' "$VEIN_OUT/vein.sarif"
      "%,
      # 2. Refresh the warm fleet leaf index used by `cargo-octet seams` and `vein mcp`.
      shell_config refresh_fleet_index 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_LEAF_REPOS:-}
        if [ "$#" -gt 0 ]; then
          mkdir -p "$(dirname "$VEIN_FLEET_INDEX")"
          "$VEIN_BIN" --build-fleet-index "$VEIN_FLEET_INDEX" "$@"
          printf 'fleet_index=%s\n' "$VEIN_FLEET_INDEX"
        else
          printf 'fleet_index=skipped\n'
        fi
      "%,
      # 3. Baseline ratchet gate: first run records the baseline; later runs fail on regression.
      shell_config ratchet_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'ratchet-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT" "$(dirname "$VEIN_BASELINE")"
        if [ -f "$VEIN_BASELINE" ]; then
          "$VEIN_BIN" --json --baseline "$VEIN_BASELINE" %{scan_flags} "$@" > "$VEIN_OUT/ratchet.json"
        else
          "$VEIN_BIN" --json --save-baseline "$VEIN_BASELINE" %{scan_flags} "$@" > "$VEIN_OUT/ratchet.json"
        fi
        printf 'ratchet=%s\n' "$VEIN_OUT/ratchet.json"
      "%,
      # 4. Gated Tier 1 auto-apply: dry-run by default (VEIN_AUTO_APPLY=0).
      #    When VEIN_AUTO_APPLY=1, claims each repository narrowly via `kiln-fleet claim`
      #    with graceful 409 deferral and an unconditional `kiln-fleet release` trap.
      shell_config tier1_auto_apply 3600 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'tier1-auto-apply: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ "${VEIN_AUTO_APPLY:-0}" != "1" ]; then
          "$VEIN_BIN" --json --extract --deps direct --delegate-deps "$@" > "$VEIN_OUT/tier1-dry-run.json"
          printf 'tier1=dry-run:%s\n' "$VEIN_OUT/tier1-dry-run.json"
          exit 0
        fi
        if ! command -v kiln-fleet >/dev/null 2>&1; then
          printf 'tier1-auto-apply: kiln-fleet not found on PATH; refusing unguarded apply\n' >&2
          exit 1
        fi
        resolve_repo_slug() {
          _dir="$1"
          _abs="$(cd "$_dir" && pwd)"
          _repo_name="$(basename "$_abs")"
          _url="$(git -C "$_abs" remote get-url origin 2>/dev/null || true)"
          if [ -n "$_url" ]; then
            _trimmed="${_url%/}"
            _trimmed="${_trimmed%.git}"
            case "$_trimmed" in
              *://*/*/*)
                _repo="${_trimmed##*/}"
                _before="${_trimmed%/*}"
                _owner="${_before##*/}"
                if [ -n "$_owner" ] && [ -n "$_repo" ]; then
                  printf '%s/%s\n' "$_owner" "$_repo"
                  return 0
                fi
                ;;
              *:*/*)
                _rest="${_trimmed#*:}"
                _repo="${_rest##*/}"
                _before="${_rest%/*}"
                _owner="${_before##*/}"
                if [ -n "$_owner" ] && [ -n "$_repo" ]; then
                  printf '%s/%s\n' "$_owner" "$_repo"
                  return 0
                fi
                ;;
            esac
          fi
          _parent="$(basename "$(dirname "$_abs")")"
          if [ -n "$_parent" ] && [ "$_parent" != "/" ] && [ "$_parent" != "." ] && [ "$_parent" != "git" ]; then
            printf '%s/%s\n' "$_parent" "$_repo_name"
          else
            printf '%s/%s\n' "${VEIN_CLAIM_OWNER:-OnixResearch}" "$_repo_name"
          fi
        }
        hash_stream() {
          if command -v sha256sum >/dev/null 2>&1; then
            sha256sum | awk '{print $1}'
          elif command -v b3sum >/dev/null 2>&1; then
            b3sum --no-names
          else
            shasum -a 256 | awk '{print $1}'
          fi
        }
        hash_repo_tree() {
          (
            cd "$1"
            LC_ALL=C find . \
              \( -name .git -o -name .lake -o -name target -o -name node_modules -o -name .direnv -o -name result \) -prune -o \
              -type f \( -name '*.rs' -o -name '*.ncl' -o -name '*.nix' -o -name '*.py' -o -name '*.ts' -o -name '*.tsx' -o -name '*.lean' -o -name 'Cargo.toml' \) -print \
            | LC_ALL=C sort \
            | while IFS= read -r _f; do
                printf '%s\n' "$_f"
                hash_stream < "$_f"
              done
          ) | hash_stream
        }
        HISTORY_FILE="$VEIN_OUT/fixpoint-history.txt"
        touch "$HISTORY_FILE"
        SESSION_ID="vein-nightly-$$"
        CLAIM_HELD=0
        release_claim() {
          if [ "$CLAIM_HELD" = "1" ]; then
            CLAIM_HELD=0
            kiln-fleet release --session "$SESSION_ID" --tool vein-nightly --note "tier1-auto-apply exit" >/dev/null 2>&1 || true
          fi
        }
        trap 'release_claim; exit 130' INT
        trap 'release_claim; exit 143' TERM
        trap release_claim EXIT
        APPLIED_COUNT=0
        DEFERRED_COUNT=0
        for REPO_DIR in "$@"; do
          REPO_NAME="$(basename "$(cd "$REPO_DIR" && pwd)")"
          REPO_SLUG="$(resolve_repo_slug "$REPO_DIR")"
          CLAIM_LOG="$VEIN_OUT/claim-$REPO_NAME.log"
          CLAIM_OK=0
          if [ -d "$REPO_DIR/crates" ] && [ -d "$REPO_DIR/src" ]; then
            if kiln-fleet claim --scope "$REPO_SLUG crates" --scope "$REPO_SLUG src" --tool vein-nightly --session "$SESSION_ID" --purpose "vein nightly tier1 auto-apply" --lease-minutes 30 >"$CLAIM_LOG" 2>&1; then
              CLAIM_OK=1
            fi
          elif [ -d "$REPO_DIR/crates" ]; then
            if kiln-fleet claim --scope "$REPO_SLUG crates" --tool vein-nightly --session "$SESSION_ID" --purpose "vein nightly tier1 auto-apply" --lease-minutes 30 >"$CLAIM_LOG" 2>&1; then
              CLAIM_OK=1
            fi
          elif [ -d "$REPO_DIR/src" ]; then
            if kiln-fleet claim --scope "$REPO_SLUG src" --tool vein-nightly --session "$SESSION_ID" --purpose "vein nightly tier1 auto-apply" --lease-minutes 30 >"$CLAIM_LOG" 2>&1; then
              CLAIM_OK=1
            fi
          else
            if kiln-fleet claim --scope "$REPO_SLUG ." --force-whole --reason "vein nightly tier1 auto-apply" --tool vein-nightly --session "$SESSION_ID" --purpose "vein nightly tier1 auto-apply" --lease-minutes 20 >"$CLAIM_LOG" 2>&1; then
              CLAIM_OK=1
            fi
          fi
          if [ "$CLAIM_OK" != "1" ]; then
            if grep -qiE '409|conflict|overlap|already claimed' "$CLAIM_LOG"; then
              printf 'tier1-auto-apply: deferring %s (kiln 409 conflict)\n' "$REPO_SLUG" >&2
              DEFERRED_COUNT=$((DEFERRED_COUNT + 1))
              continue
            fi
            cat "$CLAIM_LOG" >&2
            exit 1
          fi
          CLAIM_HELD=1
          PRE_HASH="$(hash_repo_tree "$REPO_DIR")"
          PRE_ENTRY="$REPO_SLUG $PRE_HASH"
          LAST_ENTRY="$(awk -v r="$REPO_SLUG" '$1 == r { last = $0 } END { if (last != "") print last }' "$HISTORY_FILE")"
          if [ "$PRE_ENTRY" != "$LAST_ENTRY" ]; then
            printf '%s\n' "$PRE_ENTRY" >> "$HISTORY_FILE"
          fi
          "$VEIN_BIN" --json --extract --apply --verify-auto --deps direct --delegate-deps "$REPO_DIR" > "$VEIN_OUT/tier1-apply-$REPO_NAME.json"
          POST_HASH="$(hash_repo_tree "$REPO_DIR")"
          POST_ENTRY="$REPO_SLUG $POST_HASH"
          if [ "$POST_HASH" != "$PRE_HASH" ]; then
            if grep -Fxq "$POST_ENTRY" "$HISTORY_FILE"; then
              printf 'tier1-auto-apply: fixpoint circuit breaker tripped for %s (oscillating tree hash %s already recorded in %s)\n' "$REPO_SLUG" "$POST_HASH" "$HISTORY_FILE" >&2
              release_claim
              exit 1
            fi
            printf '%s\n' "$POST_ENTRY" >> "$HISTORY_FILE"
          fi
          APPLIED_COUNT=$((APPLIED_COUNT + 1))
          release_claim
        done
        printf 'tier1=applied:%s deferred:%s\n' "$APPLIED_COUNT" "$DEFERRED_COUNT"
      "%,
      # 5. Cross-language schema & contract drift audit (Rust / Nickel / TypeScript).
      shell_config schema_drift_audit 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'schema-drift-audit: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        "$VEIN_BIN" --json --check-schema-drift "$@" > "$VEIN_OUT/schema-drift.json"
        printf 'schema_drift=%s\n' "$VEIN_OUT/schema-drift.json"
      "%,
      # 6. Architectural coupling audit: fat dep edges, FCIS pure-core carving, vendor drift.
      shell_config arch_audit 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'arch-audit: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        "$VEIN_BIN" --json --audit-arch --deps direct --offline "$@" > "$VEIN_OUT/arch-audit.json"
        printf 'arch_audit=%s\n' "$VEIN_OUT/arch-audit.json"
      "%,
      # 7. Lean 4 semantic-drift gate: detects strictly-weaker validation drift with concrete counterexamples.
      shell_config semantic_drift_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'semantic-drift-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        KILN_FLAG=""
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          KILN_FLAG="--respect-kiln-claims"
        fi
        FAIL_FLAG=""
        if [ "${VEIN_FAIL_ON_DRIFT:-1}" = "1" ]; then
          FAIL_FLAG="--fail-on-weaker-drift"
        fi
        "$VEIN_BIN" --json $KILN_FLAG --find-semantic-drift $FAIL_FLAG "$@" > "$VEIN_OUT/semantic-drift.json"
        printf 'semantic_drift=%s\n' "$VEIN_OUT/semantic-drift.json"
      "%,
      # 8. Lean 4 Rust <-> Nickel contract drift gate (non-failing by default unless VEIN_FAIL_ON_RN_DRIFT=1).
      shell_config rust_nickel_drift_gate 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'rust-nickel-drift-gate: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ "${VEIN_FAIL_ON_RN_DRIFT:-0}" = "1" ]; then
          set -- --fail-on-rust-nickel-drift "$@"
        fi
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          set -- --respect-kiln-claims "$@"
        fi
        "$VEIN_BIN" --json --check-rust-nickel-drift "$@" > "$VEIN_OUT/rust-nickel-drift.json"
        printf 'rust_nickel_drift=%s\n' "$VEIN_OUT/rust-nickel-drift.json"
      "%,
      # 9. Dry-run proof-carrying algorithmic consolidation preview (never mutates files).
      shell_config algo_consolidate_preview 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'algo-consolidate-preview: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        KILN_FLAG=""
        if [ "${VEIN_RESPECT_KILN_CLAIMS:-1}" = "1" ]; then
          KILN_FLAG="--respect-kiln-claims"
        fi
        "$VEIN_BIN" --json $KILN_FLAG --consolidate-algo-equiv "$@" > "$VEIN_OUT/algo-consolidate.json"
        printf 'algo_consolidate=%s\n' "$VEIN_OUT/algo-consolidate.json"
      "%,
      # 10. Emit Tier 2 Cairn proposals for remaining structural seams.
      shell_config emit_cairn 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'emit-cairn: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        "$VEIN_BIN" --emit-cairn "$VEIN_OUT/cairn" --max-cairn-proposals 5 %{scan_flags} "$@" > /dev/null
        printf 'cairn=%s\n' "$VEIN_OUT/cairn"
      "%,
      # 11. Emit Mneme workspace command JSON for fleet tracking.
      shell_config emit_mneme 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'emit-mneme: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$VEIN_OUT"
        if [ -n "${VEIN_MNEME_PREV_STATE:-}" ]; then
          set -- --mneme-prev-state "$VEIN_MNEME_PREV_STATE" "$@"
        fi
        "$VEIN_BIN" --emit-mneme "$VEIN_OUT/mneme-command.json" --base-rev "$VEIN_BASE_REV" --idempotency-key "$VEIN_IDEMPOTENCY_KEY" %{scan_flags} "$@" > /dev/null
        printf 'mneme=%s\n' "$VEIN_OUT/mneme-command.json"
      "%,
    ],
  }
) | Workflow
