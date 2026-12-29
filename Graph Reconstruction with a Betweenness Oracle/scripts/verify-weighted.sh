#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -z "${LEAN_PATH:-}" ]]; then export LEAN_PATH="$(lake env printenv LEAN_PATH)"; fi
lean --version
echo "Rechecking all 40 reviewed Lean source files and dependency pins"
sha256sum -c evidence/v3-modules.sha256
out=".lake/build/lib/lean"
extra=(WeightedMetric WeightedProgram WeightedSplit WeightedSample WeightedTree WeightedPaths ZeroWeight Observations DistanceSearch)
for name in "${extra[@]}"; do
  echo "Strict check Oracle.$name"
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/Oracle/$name.olean" "Oracle/$name.lean"
done
lean -DautoImplicit=false -DwarningAsError=true scripts/WeightedAudit.lean
for name in "${extra[@]}"; do
  leanchecker -v "Oracle.$name"
done
echo 'PASS strict compilation and fresh kernel replay for the nine new modules, recursive axiom and placeholder audit across all modules'
