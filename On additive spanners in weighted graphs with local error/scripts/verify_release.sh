#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
python3 scripts/check_release.py
lake build +SourceAudit +SourceAudit.Roots
options=(-DautoImplicit=false -DwarningAsError=true)
tmp=$(mktemp -d)
lake env lean "${options[@]}" scripts/AuditAll.lean > "$tmp/declarations"
python3 scripts/check_release.py "$tmp/declarations"
lake env lean "${options[@]}" scripts/Contract.lean | diff - verification/contract.log
python3 scripts/test_support.py | diff - audit/support.log
for m in SourceAudit SourceAudit.Roots; do
  lake env leanchecker --fresh -v "$m"
done
LEAN_NUM_THREADS=2 lake env leanchecker -v SourceAudit LocalError
echo 'Verification passed.'
