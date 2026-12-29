#!/usr/bin/env bash
# Run from this folder with the original checked project built at $1.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
proj=$(cd "$1" && pwd)
obj=$(mkdir -p "$2" && cd "$2" && pwd)
cd "$proj"
p="Optimal Vertex Fault Tolerant Spanners (for fixed stretch)"
measure(){ python3 "$proj/$p/checks/measure.py" "$@"; }
sha256sum -c INPUTS.sha256 >/dev/null
export LEAN_PATH="$obj:$(lake env printenv LEAN_PATH)"
cd "$here"
lean --version
sha256sum Restriction.lean
measure lean -DautoImplicit=false -DwarningAsError=true -o "$obj/Restriction.olean" Restriction.lean
sha256sum "$obj/Restriction.olean"
measure leanchecker -v Restriction
measure leanchecker --fresh -v Restriction
sha256sum "$obj/Restriction.olean"
sha256sum Restriction.lean
cd "$proj"
sha256sum -c INPUTS.sha256 >/dev/null
echo 'Project inputs rechecked'
