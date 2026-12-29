#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/..
lean --version
lake build Oracle Oracle.Adaptive Oracle.ZeroWeight Oracle.DistanceSearch
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -DautoImplicit=false -DwarningAsError=true scripts/WeightedAudit.lean
lean -DautoImplicit=false -DwarningAsError=true scripts/Statements.lean
for f in Oracle/*.lean Oracle.lean; do
  mod="${f%.lean}"
  leanchecker -v "${mod//\//.}"
done
echo 'PASS strict build, recursive axiom and placeholder audit, fresh process per project module'
