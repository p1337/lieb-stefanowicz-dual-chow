#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo/code"
python3 --version
python3 -c 'import sympy; print("SymPy", sympy.__version__)'
for check in verify.py verify_phase.py verify_field_threshold.py check_q17.py incidence_check.py positions.py check_m0.py check_interlacing.py check_transition.py check_equal_lines.py audit_block_and_roots.py audit_missing_block_scaling.py crossing.py crossing_symbolic.py verify_paving_alternative.py; do
    echo "Running $check"
    python3 "$check"
done
