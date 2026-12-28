#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x ../lean-4.34.0-linux/bin/lean ]]; then
  export PATH="$(cd .. && pwd)/lean-4.34.0-linux/bin:$PATH"
  export XDG_CACHE_HOME="$(cd .. && pwd)/cache"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version | grep -F 'version 4.34.0'
if [[ ! -d .lake/packages/mathlib ]]; then
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.SimpleGraph.Walk.Counting Mathlib.Combinatorics.SimpleGraph.DeleteEdges Mathlib.Combinatorics.SimpleGraph.Metric Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Walk.Traversal Mathlib.Tactic.GCongr
fi
if [[ "${1:-}" == --quick ]]; then
  lake --wfail build
  lake env lean -DwarningAsError=true scripts/Audit.lean
else
  bash scripts/check.sh
fi
lake env lean -DwarningAsError=true scripts/Contracts.lean
python3 scripts/challenge.py
echo PASS
