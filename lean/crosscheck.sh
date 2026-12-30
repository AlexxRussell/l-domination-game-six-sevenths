#!/usr/bin/env bash
# Optional second kernel. Run after build.sh. Exports the main theorems with leanexport and
# checks the export with nanoda, permitting only the three standard axioms.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  for h in "${ELAN_HOME:-}" "$HOME/.local/share/left-to-solve/elan"; do
    if [ -n "$h" ] && [ -x "$h/toolchains/$TOOLCHAIN/bin/lean" ]; then LEAN_BIN="$h/toolchains/$TOOLCHAIN/bin"; break; fi
  done
fi
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
export LEAN_PATH="$PWD/.build"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
leanexport AuditLDomGame -- \
  LDomGame.exact_gammaLg_XH \
  LDomGame.exact_gammaLg\'_XH \
  LDomGame.not_conjecture_6_7_connected_tree \
  LDomGame.infinite_connected_tree_19_22 \
  LDomGame.infinite_disconnected_19_22 \
  LDomGame.refutes_additive_constant \
  AuditLDomGame.audit_K2_gammaLg \
  AuditLDomGame.audit_P4_gammaLg \
  AuditLDomGame.audit_Y7_gammaLg \
  AuditLDomGame.audit_Y7_gammaLg\' \
  AuditLDomGame.audit_not_conjecture_6_7_connected_tree \
  AuditLDomGame.audit_infinite_connected_tree_19_22 \
  AuditLDomGame.audit_exact_gammaLg_XH \
  AuditLDomGame.audit_exact_gammaLg\'_XH > "$TMP/export"
cat > "$TMP/config.json" <<JSON
{ "export_file_path": "$TMP/export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["LDomGame.not_conjecture_6_7_connected_tree", "LDomGame.exact_gammaLg_XH"],
  "pp_to_stdout": true, "print_success_message": true }
JSON
nanoda_bin "$TMP/config.json"
