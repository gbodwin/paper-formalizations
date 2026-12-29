#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
lean --version | grep -F 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
mapfile -t ms < modules.list
test "${#ms[@]}" -eq 297
for m in "${ms[@]}"; do
  lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v Budget56
lean -j1 -DwarningAsError=true Audit56.lean > Recursive.log
grep -F 'Total declarations checked 6065' Recursive.log
lean -j1 -DwarningAsError=true Smoke56.lean > Evaluated.log
cmp Smoke.log Evaluated.log
python3 check56.py > Finite.log
cmp Tests.log Finite.log
