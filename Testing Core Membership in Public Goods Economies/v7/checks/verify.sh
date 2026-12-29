#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 checks/source_check.py
lake --wfail build PublicGoods
lake env lean -DwarningAsError=true --run checks/RunExact.lean
lake env lean -DwarningAsError=true --run checks/RunBatch.lean
lake env lean -DwarningAsError=true --run checks/RunLP.lean
lake env lean -DwarningAsError=true checks/Audit.lean
lake env lean -DwarningAsError=true -o checks/Fidelity.olean checks/Fidelity.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v PublicGoods
LEAN_PATH="$PWD" lake env leanchecker -v checks.Fidelity
lake env lean -DwarningAsError=true --run checks/Closure.lean PublicGoods
LEAN_PATH="$PWD" lake env lean -DwarningAsError=true --run checks/Closure.lean PublicGoods checks.Fidelity
# Optional exhaustive replay of imported libraries, including unused declarations.
if [[ "${REPLAY_ALL_IMPORTS:-0}" == 1 ]]; then
  lake env leanchecker --fresh -v PublicGoods
fi
