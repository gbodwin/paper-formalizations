#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
proj=$(cd "$1" && pwd)
obj=$(cd "$2" && pwd)
cd "$proj"
p="Optimal Vertex Fault Tolerant Spanners (for fixed stretch)"
measure(){ python3 "$proj/$p/checks/measure.py" "$@"; }
export LEAN_PATH="$obj:$(lake env printenv LEAN_PATH)"
cd "$here"
sha256sum Check.lean "$obj/Restriction.olean"
measure lean -DautoImplicit=false -DwarningAsError=true -o "$obj/Check.olean" Check.lean
measure leanchecker -v Check
