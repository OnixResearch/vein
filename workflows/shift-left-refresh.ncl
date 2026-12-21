# Shift-Left Guardrail Refresh Pipeline DAG (4-Stage Incremental Refresh):
#   refresh-fleet-index -> refresh-kamacite-domain-types
#     -> refresh-mneme-playbook -> verify-shift-left-artifacts
#
# Validate:  lattice import --check workflows/shift-left-refresh.ncl
# Import:    lattice import workflows/shift-left-refresh.ncl
# Run:       lattice run shift-left-refresh --allow-local-effects \
#              --env VEIN_LEAF_REPOS="$HOME/git/OnixResearch/content-identity-core" \
#              --env SHIFT_LEFT_OUT="$HOME/.local/share/vein/shift-left"
#
# Each node atomically refreshes its shift-left artifact under $SHIFT_LEFT_OUT and prints
# a concise status line on stdout, feeding the next node's stdin to order the DAG.
let Workflow = (import "./shared.ncl").Workflow in
let shell_node = (import "./shared.ncl").shell_node in
let chain = (import "./shared.ncl").chain in

# Defaults for every node; override any of them with `lattice run --env KEY=VALUE`.
# - VEIN_BIN: `vein` binary used to rebuild the IR-enriched `FleetLeafIndex`.
# - VEIN_LEAF_REPOS: space-separated list of owned leaf-crate directories to index.
# - SHIFT_LEFT_OUT: output directory for `fleet-index.json`, `kamacite-domain-types.json`,
#   `mneme-playbook.json`, and `shift-left-manifest.json`.
# - KAMACITE_BIN: Kamacite CLI binary for refreshing `kamacite.domain-types-codegen.v1` receipts.
# - KAMACITE_SPEC_DIR: optional Kamacite domain-type specification directory.
# - SHIFT_LEFT_REQUIRE_KAMACITE: set to "1" to fail closed when Kamacite or spec dir is missing.
# - MNEME_BIN: Mneme CLI binary for exporting `kiln.mneme-playbook-entry.v1` playbook summaries.
# - MNEME_VAULT: optional Mneme workspace root.
# - MNEME_SCOPE: Mneme scope (`CLASS:LOCAL`, default `"project:onix-engineering"`).
# - SHIFT_LEFT_REQUIRE_MNEME: set to "1" to fail closed when Mneme or vault is missing.
let refresh_env = [
  { key = "VEIN_BIN", value = "vein" },
  { key = "VEIN_LEAF_REPOS", value = "." },
  { key = "SHIFT_LEFT_OUT", value = "target/vein-shift-left" },
  { key = "KAMACITE_BIN", value = "kamacite-validate" },
  { key = "KAMACITE_SPEC_DIR", value = "" },
  { key = "SHIFT_LEFT_REQUIRE_KAMACITE", value = "0" },
  { key = "MNEME_BIN", value = "mneme" },
  { key = "MNEME_VAULT", value = "" },
  { key = "MNEME_SCOPE", value = "project:onix-engineering" },
  { key = "SHIFT_LEFT_REQUIRE_MNEME", value = "0" },
] in

let shell_config = (import "./shared.ncl").shell_config_with refresh_env true in

let refresh_fleet_index = 1 in
let refresh_kamacite_domain_types = 2 in
let refresh_mneme_playbook = 3 in
let verify_shift_left_artifacts = 4 in
(
  {
    meta = {
      name = "shift-left-refresh",
      description = "Incremental shift-left guardrail refresh DAG: rebuilds the IR-enriched `FleetLeafIndex` (`vein --build-fleet-index`), refreshes the Kamacite domain-types codegen receipt (`kamacite.domain-types-codegen.v1`), exports the active Mneme playbook summary (`kiln.mneme-playbook-entry.v1`), and emits a content-addressed manifest for `vein guard` and `vein_preflight`.",
      created = "2026-12-20T00:00:00Z",
      modified = "2026-12-20T00:00:00Z",
    },
    nodes = [
      shell_node refresh_fleet_index "refresh-fleet-index",
      shell_node refresh_kamacite_domain_types "refresh-kamacite-domain-types",
      shell_node refresh_mneme_playbook "refresh-mneme-playbook",
      shell_node verify_shift_left_artifacts "verify-shift-left-artifacts",
    ],
    edges = [
      chain refresh_fleet_index refresh_kamacite_domain_types,
      chain refresh_kamacite_domain_types refresh_mneme_playbook,
      chain refresh_mneme_playbook verify_shift_left_artifacts,
    ],
    configs = [
      # 1. Atomically rebuild IR-enriched `fleet-index.json` across all owned leaf crates.
      shell_config refresh_fleet_index 900 m%"
        set -eu
        set -f
        set -- ${VEIN_LEAF_REPOS:-}
        if [ "$#" -eq 0 ]; then
          printf 'refresh-fleet-index: VEIN_LEAF_REPOS is empty\n' >&2
          exit 1
        fi
        mkdir -p "$SHIFT_LEFT_OUT"
        TMP_INDEX="$SHIFT_LEFT_OUT/.fleet-index.json.tmp.$$"
        "$VEIN_BIN" --build-fleet-index "$TMP_INDEX" --json "$@" > "$SHIFT_LEFT_OUT/fleet-index-build.json"
        mv "$TMP_INDEX" "$SHIFT_LEFT_OUT/fleet-index.json"
        printf 'fleet_index=%s\n' "$SHIFT_LEFT_OUT/fleet-index.json"
      "%,
      # 2. Refresh Kamacite domain-types codegen receipt (`kamacite.domain-types-codegen.v1`).
      shell_config refresh_kamacite_domain_types 600 m%"
        set -eu
        set -f
        mkdir -p "$SHIFT_LEFT_OUT"
        if [ -n "${KAMACITE_SPEC_DIR:-}" ] && [ -d "$KAMACITE_SPEC_DIR" ] && { command -v "$KAMACITE_BIN" >/dev/null 2>&1 || [ -x "$KAMACITE_BIN" ]; }; then
          TMP_RECEIPT="$SHIFT_LEFT_OUT/.kamacite-domain-types.json.tmp.$$"
          "$KAMACITE_BIN" domain-types-codegen --spec-dir "$KAMACITE_SPEC_DIR" --receipt-out "$TMP_RECEIPT"
          mv "$TMP_RECEIPT" "$SHIFT_LEFT_OUT/kamacite-domain-types.json"
          printf 'kamacite_domain_types=%s\n' "$SHIFT_LEFT_OUT/kamacite-domain-types.json"
        elif [ "${SHIFT_LEFT_REQUIRE_KAMACITE:-0}" = "1" ]; then
          printf 'refresh-kamacite-domain-types: %s or KAMACITE_SPEC_DIR unavailable (SHIFT_LEFT_REQUIRE_KAMACITE=1)\n' "$KAMACITE_BIN" >&2
          exit 1
        else
          printf 'kamacite_domain_types=skipped\n'
        fi
      "%,
      # 3. Export active Mneme playbook pitfalls (`kiln.mneme-playbook-entry.v1`).
      shell_config refresh_mneme_playbook 600 m%"
        set -eu
        set -f
        mkdir -p "$SHIFT_LEFT_OUT"
        if [ -n "${MNEME_VAULT:-}" ] && [ -d "$MNEME_VAULT" ] && { command -v "$MNEME_BIN" >/dev/null 2>&1 || [ -x "$MNEME_BIN" ]; }; then
          TMP_PLAYBOOK="$SHIFT_LEFT_OUT/.mneme-playbook.json.tmp.$$"
          "$MNEME_BIN" --vault "$MNEME_VAULT" playbook export --scope "${MNEME_SCOPE:-project:onix-engineering}" --json > "$TMP_PLAYBOOK"
          mv "$TMP_PLAYBOOK" "$SHIFT_LEFT_OUT/mneme-playbook.json"
          printf 'mneme_playbook=%s\n' "$SHIFT_LEFT_OUT/mneme-playbook.json"
        elif [ "${SHIFT_LEFT_REQUIRE_MNEME:-0}" = "1" ]; then
          printf 'refresh-mneme-playbook: %s or MNEME_VAULT unavailable (SHIFT_LEFT_REQUIRE_MNEME=1)\n' "$MNEME_BIN" >&2
          exit 1
        else
          printf 'mneme_playbook=skipped\n'
        fi
      "%,
      # 4. Verify refreshed artifacts and emit a deterministic shift-left manifest.
      shell_config verify_shift_left_artifacts 300 m%%"
        set -eu
        set -f
        mkdir -p "$SHIFT_LEFT_OUT"
        if [ ! -s "$SHIFT_LEFT_OUT/fleet-index.json" ]; then
          printf 'verify-shift-left-artifacts: missing or empty %s/fleet-index.json\n' "$SHIFT_LEFT_OUT" >&2
          exit 1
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
        FLEET_HASH="$(hash_file "$SHIFT_LEFT_OUT/fleet-index.json")"
        KAMACITE_HASH="$(hash_file "$SHIFT_LEFT_OUT/kamacite-domain-types.json")"
        PLAYBOOK_HASH="$(hash_file "$SHIFT_LEFT_OUT/mneme-playbook.json")"
        TMP_MANIFEST="$SHIFT_LEFT_OUT/.shift-left-manifest.json.tmp.$$"
        printf '{\n  "schema_version": "vein.shift-left-manifest.v1",\n  "fleet_index": {"path": "%s", "digest": "%s"},\n  "kamacite_domain_types": {"path": "%s", "digest": "%s"},\n  "mneme_playbook": {"path": "%s", "digest": "%s"}\n}\n' \
          "$SHIFT_LEFT_OUT/fleet-index.json" "$FLEET_HASH" \
          "$SHIFT_LEFT_OUT/kamacite-domain-types.json" "$KAMACITE_HASH" \
          "$SHIFT_LEFT_OUT/mneme-playbook.json" "$PLAYBOOK_HASH" \
          > "$TMP_MANIFEST"
        mv "$TMP_MANIFEST" "$SHIFT_LEFT_OUT/shift-left-manifest.json"
        printf 'shift_left_manifest=%s\n' "$SHIFT_LEFT_OUT/shift-left-manifest.json"
      "%%,
    ],
  } | Workflow
)
