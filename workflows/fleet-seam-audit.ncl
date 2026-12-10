# Nightly Fleet Seam-Eradication Factory DAG:
#   scan-and-sarif -> refresh-fleet-index -> ratchet-gate -> tier1-auto-apply -> emit-cairn -> emit-mneme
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
let Port = { id | Number, label | String, type_tag | String } in
let Node = {
  id | Number,
  label | String,
  x | Number,
  y | Number,
  input_ports | Array Port,
  output_ports | Array Port,
} in
let Edge = { source | Number, target | Number } in
let EnvVar = { key | String, value | String } in
let SecretEnvVar = {
  name | String,
  provider | String,
  key | String,
  field | Array String,
} in
let NodeConfig = {
  node_id | Number,
  kind | String,
  command | String,
  cwd | Array String,
  env | Array EnvVar,
  secret_env | Array SecretEnvVar,
  http_method | String,
  url | String,
  headers | Array EnvVar,
  body | Array String,
  file_operation | String,
  file_path | String,
  file_content | Array String,
  overwrite | Bool,
  allowed_roots | Array String,
  timeout_secs | Number,
  pipe_stdin | Bool,
} in
let Meta = {
  name | String,
  description | String,
  created | String,
  modified | String,
} in
let Workflow = {
  meta | Meta,
  nodes | Array Node,
  edges | Array Edge,
  configs | Array NodeConfig,
} in

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# - VEIN_REPOS: space-separated list of repository directories to scan/audit.
# - VEIN_LEAF_REPOS: space-separated list of shared leaf repos for `--build-fleet-index`
#   (when empty, `refresh-fleet-index` skips cleanly).
# - VEIN_AUTO_APPLY: set to "1" to enable Kiln-claimed Tier 1 auto-apply with `--verify-auto`;
#   defaults to "0" (dry-run only).
let audit_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VEIN_REPOS", value = "." },
  { key = "VEIN_LEAF_REPOS", value = "" },
  { key = "VEIN_FLEET_INDEX", value = "target/vein-audit/fleet-index.json" },
  { key = "VEIN_OUT", value = "target/vein-audit" },
  { key = "VEIN_BASELINE", value = "target/vein-audit/baseline.json" },
  { key = "VEIN_AUTO_APPLY", value = "0" },
  { key = "VEIN_CLAIM_OWNER", value = "OnixResearch" },
  { key = "VEIN_BASE_REV", value = "" },
  { key = "VEIN_IDEMPOTENCY_KEY", value = "vein-fleet-seam-audit" },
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
let chain = fun from to => { source = 10 * from + 1, target = 10 * to } in
let shell_config = fun n timeout script =>
  {
    node_id = n,
    kind = "shell",
    command = script,
    cwd = [],
    env = audit_env,
    secret_env = [],
    http_method = "",
    url = "",
    headers = [],
    body = [],
    file_operation = "",
    file_path = "",
    file_content = [],
    overwrite = false,
    allowed_roots = [],
    timeout_secs = timeout,
    pipe_stdin = true,
  }
in

let scan_and_sarif = 1 in
let refresh_fleet_index = 2 in
let ratchet_gate = 3 in
let tier1_auto_apply = 4 in
let schema_drift_audit = 5 in
let arch_audit = 6 in
let emit_cairn = 7 in
let emit_mneme = 8 in
(
  {
    meta = {
      name = "fleet-seam-audit",
      description = "Closed-loop nightly fleet architecture factory: incremental SARIF scan, warm fleet leaf index refresh, baseline ratchet gate, gated Kiln-claimed Tier 1 auto-apply with --verify-auto, cross-language Rust/Nickel/TS schema drift audit, architectural coupling/vendor-drift audit, Tier 2 Cairn proposals, and Mneme workspace command.",
      created = "2026-12-07T00:00:00Z",
      modified = "2026-12-10T00:00:00Z",
    },
    nodes = [
      shell_node scan_and_sarif "scan-and-sarif",
      shell_node refresh_fleet_index "refresh-fleet-index",
      shell_node ratchet_gate "ratchet-gate",
      shell_node tier1_auto_apply "tier1-auto-apply",
      shell_node schema_drift_audit "schema-drift-audit",
      shell_node arch_audit "arch-audit",
      shell_node emit_cairn "emit-cairn",
      shell_node emit_mneme "emit-mneme",
    ],
    edges = [
      chain scan_and_sarif refresh_fleet_index,
      chain refresh_fleet_index ratchet_gate,
      chain ratchet_gate tier1_auto_apply,
      chain tier1_auto_apply schema_drift_audit,
      chain schema_drift_audit arch_audit,
      chain arch_audit emit_cairn,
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
          "$VEIN_BIN" --json --extract --apply --verify-auto --deps direct --delegate-deps "$REPO_DIR" > "$VEIN_OUT/tier1-apply-$REPO_NAME.json"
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
      # 7. Emit Tier 2 Cairn proposals for remaining structural seams.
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
      # 6. Emit Mneme workspace command JSON for fleet tracking.
      shell_config emit_mneme 1800 m%"
        set -eu
        set -f
        set -- ${VEIN_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'emit-mneme: VEIN_REPOS is empty\n' >&2
          exit 1
        fi
        "$VEIN_BIN" --emit-mneme "$VEIN_OUT/mneme-command.json" --base-rev "$VEIN_BASE_REV" --idempotency-key "$VEIN_IDEMPOTENCY_KEY" %{scan_flags} "$@" > /dev/null
        printf 'mneme=%s\n' "$VEIN_OUT/mneme-command.json"
      "%,
    ],
  }
) | Workflow
