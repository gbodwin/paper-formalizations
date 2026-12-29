#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 check.py
python3 check_examples.py
lake build OpponentIndifference
export LEAN_PATH
LEAN_PATH="$(lake env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DwarningAsError=true)
audit_module() {
  lean "${strict[@]}" "$2"
  LEAN_NUM_THREADS=1 leanchecker -v "$1"
  lean --trust=0 "${strict[@]}" "$2"
  leanchecker -v --fresh "$1"
}
audit_module OpponentIndifference Audit.lean
for module in Approved Spread; do
  (
    out="$(mktemp -d "$PWD/.lake/$module.XXXXXXXX")"
    export LEAN_PATH="$out:$LEAN_PATH"
    cd corrections
    lean "${strict[@]}" -o "$out/$module.olean" "$module.lean"
    audit_module "$module" "Check$module.lean"
  )
done
echo 'PASS library and corrections'
