#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p receipts
lean --version
python3 - <<'PY'
from pathlib import Path
import json,subprocess
for p in json.load(open("lake-manifest.json"))['packages']:
 d='.lake/packages/'+p['name']
 rev=subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
 assert rev==p['rev']
 subprocess.run(['git','-C',d,'diff','--exit-code','HEAD','--'],check=True)
 print(p['name'],rev)
PY
if grep -Enw 'sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|run_tac|run_cmd' SparseV1.lean SparseV1/*.lean; then exit 1; fi
lake --wfail build
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -DwarningAsError=true scripts/Audit.lean
(
time leanchecker -v --fresh SparseV1
echo 'PASS fresh kernel replay'
) &
fresh=$!
status=0
(
for f in SparseV1/*.lean; do
  name="${f%.lean}"
  leanchecker -v "${name//\//.}"
done
echo 'PASS all defining modules'
) &
permodule=$!
wait "$fresh" || status=1
wait "$permodule" || status=1
exit "$status"
