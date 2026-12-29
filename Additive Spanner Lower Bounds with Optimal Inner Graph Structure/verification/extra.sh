#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd -P)"
packages="$(cd "$1" && pwd -P)"
build="$(cd "$2" && pwd -P)"
cd "$here/.."
sha256sum -c --quiet "$here/inputs.sha256"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export LEAN_PATH="$build/out:$build/overlay"
while read -r p; do LEAN_PATH="$LEAN_PATH:$packages/$p/.lake/build/lib/lean"; done < "$build/packages"
lean -j1 -DautoImplicit=false -DwarningAsError=true "$here/Independent.lean" > "$build/dependencies.log" 2>&1 || { head -30 "$build/dependencies.log"; exit 1; }
python3 "$here/trace.py" "$build" | tee "$build/trace.log"

python3 "$here/powers.py" | cmp "$here/powers.log" -
echo 'Signature, dependency and exponent checks passed.'
