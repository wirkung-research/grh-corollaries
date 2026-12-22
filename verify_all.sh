#!/usr/bin/env bash
# Copyright (c) 2026 David Tom Foss / Wirkung Inc. (https://wirku.ng)
# SPDX-License-Identifier: LicenseRef-PolyForm-NC-1.0.0-NoClaude

set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-lean}"
LEAN_CHK="${LEAN_CHK:-leanchecker-paranoid}"
LEAN_EXP="${LEAN_EXP:-leanexport}"
CON_LECHE="${CON_LECHE:-con-leche}"
CON_RON="${CON_RON:-con-ron}"
Z3_BIN="${Z3_BIN:-z3}"
BWZ_BIN="${BWZ_BIN:-bitwuzla}"
BUILD_DIR="${BUILD_DIR:-/tmp/grh_corol_cleanroom_verify}"
PROOFS_ONLY=0
if [[ "${1:-}" == "--proofs-only" ]]; then
  PROOFS_ONLY=1
fi

if [[ "$LEAN" == */* ]]; then
  export PATH="$(dirname "$LEAN"):$PATH"
fi

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

rm -rf "$BUILD_DIR/lean" "$BUILD_DIR/smt2_nonvac"
mkdir -p "$BUILD_DIR/lean" "$BUILD_DIR/smt2_nonvac"
cp "$ROOT/proofs/"*.lean "$BUILD_DIR/lean/"

echo "=== [1/4] Pure Lean 4.36.0 Init-Core + leanchecker-paranoid + con-leche + con-ron + #print axioms ==="
(
  cd "$BUILD_DIR/lean"
  lean_mods=()
  for f in *.lean; do
    mod="${f%.lean}"
    lean_mods+=("$mod")
    echo "  -> $mod.lean"
    LEAN_PATH=. "$LEAN" -o "${mod}.olean" "${mod}.lean"
    LEAN_PATH=. "$LEAN_CHK" "$mod"
  done

  : > _audit_axioms.lean
  for mod in "${lean_mods[@]}"; do
    echo "import $mod" >> _audit_axioms.lean
  done
  thm_cnt=0
  for mod in "${lean_mods[@]}"; do
    ns="$(awk '/^namespace /{print $2; exit}' "${mod}.lean" || true)"
    while IFS= read -r thm; do
      [[ -z "$thm" ]] && continue
      if [[ -n "$ns" ]]; then
        echo "#print axioms ${ns}.${thm}" >> _audit_axioms.lean
      else
        echo "#print axioms ${thm}" >> _audit_axioms.lean
      fi
      thm_cnt=$((thm_cnt + 1))
    done < <(awk '/^theorem[[:space:]]+[A-Za-z0-9_]+/{print $2}' "${mod}.lean")
  done
  ax_out="$(LEAN_PATH=. "$LEAN" _audit_axioms.lean)"
  if echo "$ax_out" | grep -qE 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
    echo "FORBIDDEN_AXIOM_DETECTED:"
    echo "$ax_out" | grep -E 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'
    exit 1
  fi

  if command -v "$LEAN_EXP" >/dev/null 2>&1 && command -v "$CON_LECHE" >/dev/null 2>&1 && command -v "$CON_RON" >/dev/null 2>&1; then
    : > _GrhCorolAllBundle.lean
    for mod in "${lean_mods[@]}"; do
      echo "import $mod" >> _GrhCorolAllBundle.lean
    done
    LEAN_PATH=. "$LEAN" -o _GrhCorolAllBundle.olean _GrhCorolAllBundle.lean
    LEAN_PATH=. "$LEAN_EXP" _GrhCorolAllBundle > _GrhCorolAllBundle.ndjson
    "$CON_LECHE" _GrhCorolAllBundle.ndjson
    "$CON_RON" _GrhCorolAllBundle.ndjson
    rm -f _GrhCorolAllBundle.ndjson
  fi

  echo "LEAN436_COROL_ALL${#lean_mods[@]}_PASS | public_theorems=$thm_cnt | forbidden_axioms=0"
)

echo "=== [2/4] Standalone SMT-LIB 2.6 UNSAT Obligations (Z3 + Bitwuzla) ==="
z3_total=0
bwz_total=0
smt_files=0
for f in "$ROOT/smt2/"*.smt2; do
  base="$(basename "$f")"
  smt_files=$((smt_files + 1))
  if [[ "$base" == *_bwz.smt2 ]]; then
    out="$("$BWZ_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Bitwuzla expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    cnt="$(echo "$out" | grep -c '^unsat$')"
    bwz_total=$((bwz_total + cnt))
    echo "  -> [Bitwuzla UNSAT x$cnt] $base"
  else
    out="$("$Z3_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Z3 expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    cnt="$(echo "$out" | grep -c '^unsat$')"
    z3_total=$((z3_total + cnt))
    echo "  -> [Z3 UNSAT x$cnt] $base"
  fi
done
echo "SMT2_COROL_ALL${smt_files}_UNSAT_PASS | z3_unsat=$z3_total | bitwuzla_unsat=$bwz_total | total=$((z3_total + bwz_total))"

echo "=== [3/4] Automated SMT-LIB 2.6 Non-Vacuity SAT Audit (Premises Satisfiable) ==="
nv_total=0
for f in "$ROOT/smt2/"*.smt2; do
  base="$(basename "$f")"
  dst="$BUILD_DIR/smt2_nonvac/$base"
  awk '/^\(assert \(or$/ { skip=1; next } skip && /^\)\)$/ { skip=0; next } !skip { print }' "$f" > "$dst"
  if [[ "$base" == *_bwz.smt2 ]]; then
    nv_out="$("$BWZ_BIN" "$dst")"
  else
    nv_out="$("$Z3_BIN" "$dst")"
  fi
  echo "$nv_out" | grep -qE '^(unsat|unknown)$' && { echo "VACUOUS_PREMISE_IN_$base: $nv_out"; exit 1; }
  scnt="$(echo "$nv_out" | grep -c '^sat$')"
  nv_total=$((nv_total + scnt))
  echo "  -> [Non-Vacuity SAT x$scnt] $base"
done
echo "SMT2_COROL_NONVAC_SAT_PASS | total_sat=$nv_total"

if [[ "$PROOFS_ONLY" -eq 0 ]]; then
  echo "=== [4/4] Zero-Python SHA-256 Clean-Room Manifest & Engine-Free Audit ==="
  files_checked=0
  engine_files=0
  while IFS= read -r line; do
    [[ -z "$line" || "$line" == \#* ]] && continue
    exp="${line%%  *}"
    rel="${line#*  }"
    case "$rel" in
      src/*|*_runs/*|receipts/*|Makefile|*.py|*.c|*.h|*.S|*.o|*.so|*.olean|*.gp)
        engine_files=$((engine_files + 1))
        ;;
    esac
    act="$(sha256_file "$ROOT/$rel")"
    if [[ "$exp" != "$act" ]]; then
      echo "SHA256_MISMATCH: $rel expected=$exp actual=$act"
      exit 1
    fi
    files_checked=$((files_checked + 1))
  done < "$ROOT/MANIFEST.sha256"
  if [[ "$engine_files" -ne 0 || "$files_checked" -eq 0 ]]; then
    echo "CLEANROOM_VIOLATION: engine_files=$engine_files files_checked=$files_checked"
    exit 1
  fi
  manifest_root="$(sha256_file "$ROOT/MANIFEST.sha256")"
  echo "CATALOG_VERIFY_OK | files=$files_checked | engine_files=$engine_files | zero_python=1 | manifest_sha256=$manifest_root"
  echo "GRH_COROL_VERIFY_ALL_PASS"
fi