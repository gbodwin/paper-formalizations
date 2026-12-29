#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 source_check.py
lake --wfail build PublicGoods
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Fidelity.olean Fidelity.lean
lake env lean -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v PublicGoods
LEAN_NUM_THREADS=2 lake env leanchecker -v Fidelity
lake env lean -DwarningAsError=true --run Closure.lean PublicGoods Fidelity
lake env lean -DwarningAsError=true --run Demo.lean | diff record/demo.txt -
