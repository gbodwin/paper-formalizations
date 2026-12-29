#!/usr/bin/env bash
# Argument is the built project with the original verified Lean sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "$1" && pwd)
out=$(mkdir -p "$2" && cd "$2" && pwd)
p='Optimal Vertex Fault Tolerant Spanners (for fixed stretch)'
meter="$project/$p/checks/measure.py"
cd "$project"
sha256sum -c INPUTS.sha256 > /dev/null
echo 'Input manifest checked'
lean --version
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
python3 "$meter" lean -DautoImplicit=false -DwarningAsError=true "$p/checks/Audit.lean"
cd "$here"
python3 "$meter" lean -DautoImplicit=false -DwarningAsError=true -o "$out/Review.olean" Review.lean
python3 "$meter" leanchecker -v Review
sha256sum "$out/Review.olean"
cd "$project"
sha256sum -c INPUTS.sha256 > /dev/null
echo 'Input manifest rechecked'
