#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
#
# Single-source 6-kernel + Palomar Comparator verification script for
# barker-hadamard-frontier (Lean 4.35.0, zero Mathlib).

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="${REPO_ROOT}/lean"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT

cd "${LEAN_DIR}"

echo "=== [1/8] lake build (zero-Mathlib defaultTargets, 0 sorry) ==="
lake build

echo "=== [2/8] VerifyAxioms.lean audit & README parity ==="
lake env lean VerifyAxioms.lean > "${TMP_DIR}/axioms_live.txt"
cat "${TMP_DIR}/axioms_live.txt"
if grep -E 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|_native|Classical\.choice' "${TMP_DIR}/axioms_live.txt"; then
  echo "FAIL: Forbidden axiom (including Classical.choice) detected!"
  exit 1
fi
diff -u --strip-trailing-cr "${REPO_ROOT}/results/lean_axioms.txt" "${TMP_DIR}/axioms_live.txt"
python3 "${REPO_ROOT}/scripts/check_readme_axioms.py"

echo "=== [3/8] Kernels #2 & #3: leanchecker --fresh & leanchecker-paranoid --fresh ==="
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution

echo "=== [4/8] Live negative kernel rejection test (tampered proof must fail) ==="
cat > "${TMP_DIR}/TamperTest.lean" <<'EOF'
import PalomarSolution
theorem tamper_bad : (1 : Nat) = 2 := by
  exact Eq.refl 1
EOF
if lake env lean "${TMP_DIR}/TamperTest.lean" >/dev/null 2>&1; then
  echo "FAIL: Lean kernel accepted a false theorem!"
  exit 1
fi
echo "PASS: Lean kernel rejected false theorem tamper_bad."

echo "=== [5/8] Export PalomarSolution via leanexport ==="
lake env leanexport PalomarSolution > "${TMP_DIR}/PalomarSolution.export"

echo "=== [6/8] Kernels #4, #5, #6: con-leche, con-ron, nanoda_bin ==="
lake env con-leche --verified "${TMP_DIR}/PalomarSolution.export"
lake env con-ron --verified "${TMP_DIR}/PalomarSolution.export"
# Note: leanexport includes Lean's Init.Classical prelude, so nanoda_bin permits the 3 standard
# Lean axioms globally while comparator.json, VerifyAxioms.lean, and check_readme_axioms.py
# enforce strictly ["propext", "Quot.sound"] (0 Classical.choice) on all 40 project declarations.
cat > "${TMP_DIR}/nanoda_config.json" <<EOF
{
  "export_file_path": "${TMP_DIR}/PalomarSolution.export",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
lake env nanoda_bin "${TMP_DIR}/nanoda_config.json"

echo "=== [7/8] Build PalomarChallenge (statement-only comparator contract) ==="
lake build PalomarChallenge

echo "=== [8/8] lake check --paranoid & Palomar Comparator (requires Linux bwrap) ==="
if command -v bwrap >/dev/null 2>&1; then
  lake check --paranoid
  lake comparator --config comparator.json --paranoid
else
  echo "NOTE: bwrap not installed in this local environment; skipping bubblewrap comparator step (runs in Ubuntu CI)."
fi

echo "=== ALL 6 KERNELS + AXIOM PARITY PASSED ==="
