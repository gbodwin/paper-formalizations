#!/usr/bin/env bash
# Invoke as lake env bash verification/check.sh from the paper directory.
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(lean --githash)" = 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435
sha256sum --check --quiet SHA256SUMS
mapfile -t modules <verification/modules.txt
test "${#modules[@]}" -eq 181
if grep -nE '\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|sorryAx|ofReduceBool)\b' *.lean Better/*.lean; then exit 1; fi
dest=$(mktemp -d)
echo "Checking sources in $dest"
mkdir "$dest/Better"
export LEAN_PATH="$dest:${LEAN_PATH:?Invoke under lake env}"
for m in "${modules[@]}"; do
  file="${m//.//}"
  echo "Compiling $m"
  lean -DautoImplicit=false -DwarningAsError=true -o "$dest/$file.olean" "$file.lean"
done
lean -DautoImplicit=false -DwarningAsError=true verification/Audit.lean
for m in "${modules[@]}"; do
  leanchecker -v "$m" | tee "$dest/$m.log"
  grep -Fxq "replaying $m" "$dest/$m.log"
done
lean -DwarningAsError=true --run verification/Replay.lean
