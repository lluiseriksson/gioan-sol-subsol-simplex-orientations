#!/usr/bin/env bash
set -euo pipefail

PYTHON="${PYTHON:-python3}"

echo "=== Layer 1: Zero-float exact integer/rational verification ==="
"$PYTHON" verify/verify_zero_float.py

echo "=== Layer 2: 50-digit mpmath high-precision verification ==="
"$PYTHON" verify/hp_check.py

echo "=== Layer 3: Adversarial pytest suite ==="
pytest -v -W error tests/

echo "=== Layer 4: Pure-Init Lean 4.36.0 build + axiom audit ==="
(
  cd lean
  lake build --wfail
  AUDIT_OUT="$(lake env lean AuditAxioms.lean 2>&1)"
  echo "$AUDIT_OUT"
  if echo "$AUDIT_OUT" | grep -E "sorryAx|Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler"; then
    echo "FORBIDDEN AXIOM DETECTED"
    exit 1
  fi
  if command -v leanchecker >/dev/null 2>&1; then
    lake env leanchecker --fresh SimplexOrientations
  fi
)

echo "=== Layer 5: TeX parity and SHA256SUMS integrity ==="
"$PYTHON" scripts/check_tex_parity.py
sha256sum --check SHA256SUMS

echo "ALL_FIVE_LAYERS_PASS"
