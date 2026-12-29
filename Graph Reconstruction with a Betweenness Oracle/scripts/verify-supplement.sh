#!/usr/bin/env bash
# Requires an existing build of the archived original dependencies.
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -z "${LEAN_PATH:-}" ]]; then export LEAN_PATH="$(lake env printenv LEAN_PATH)"; fi
lean --version
echo 'Checking every original module, original audit and dependency pin. Only the import root changed.'
grep -v '  Oracle.lean$' evidence/original-modules.sha256 | sha256sum -c -
out=".lake/build/lib/lean"
mkdir -p "$out/Oracle"
extra=(Witness Reduction RowOracle LocalLimits CellLimit LocalRates)
for name in "${extra[@]}"; do
  echo "Strict check Oracle.$name"
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/Oracle/$name.olean" "Oracle/$name.lean"
done
lean -DautoImplicit=false -DwarningAsError=true -o "$out/Oracle.olean" Oracle.lean
lean -DautoImplicit=false -DwarningAsError=true scripts/SupplementAudit.lean
for name in "${extra[@]}"; do
  leanchecker -v "Oracle.$name"
done
echo 'PASS incremental strict compilation, recursive axiom and placeholder audit, fresh replay of all six added modules'
