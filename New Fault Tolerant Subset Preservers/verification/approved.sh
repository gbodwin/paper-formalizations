#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "$1")
test -f "$base/SubsetFT.olean"
cd "$(dirname "$0")/.."
out=$(mktemp -d)
export LEAN_PATH="$out:$base"
lean --version
if grep -En '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|ofReduceBool)\b' Local18.lean Approved.lean; then exit 1; fi
echo "Prohibited token scan PASS"
for name in Local18 Approved; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
  echo "Strict build PASS $name"
done
lean -DautoImplicit=false -DwarningAsError=true verification/ApprovedAudit.lean
sha256sum Local18.lean Approved.lean verification/ApprovedAudit.lean verification/approved.sh
