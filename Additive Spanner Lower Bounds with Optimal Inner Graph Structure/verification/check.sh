#!/usr/bin/env bash
set -euo pipefail
paper="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$paper"
sha256sum -c --quiet verification/inputs.sha256
packages="$(cd "${1:-.lake/packages}" && pwd -P)"
mkdir -p .lake
build="$(mktemp -d "$PWD/.lake/optimal-check.XXXXXXXX")"
mkdir -p "$build/out/OptimalInner"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
{
lean --version | grep -F 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
python3 "$paper/verification/pins.py" "$packages" "$build"
export LEAN_PATH="$build/out:$build/overlay"
while read -r p; do LEAN_PATH="$LEAN_PATH:$packages/$p/.lake/build/lib/lean"; done < "$build/packages"
python3 "$paper/verification/overlay.py" "$packages" "$build/overlay"
strict=(lean -j1 -DautoImplicit=false -DwarningAsError=true)
while read -r key mod; do
  [[ "$key" == import ]]
  path="${mod//.//}"
  "${strict[@]}" -o "$build/out/$path.olean" "$path.lean"
  leanchecker -v "$mod" 2>&1 | tee "$build/$mod.replay"
  grep -Fxq "replaying $mod" "$build/$mod.replay"
done < OptimalInner.lean
"${strict[@]}" -o "$build/out/OptimalInner.olean" OptimalInner.lean
"${strict[@]}" verification/AxiomAudit.lean 2>&1 | tee "$build/audit.log"
while read -r key mod; do grep -Fxq "Checked declarations from $mod" "$build/audit.log"; done < OptimalInner.lean
grep -Fq "Recursive axiom check passed" "$build/audit.log"
echo "Strict compilation, replay and recursive project audit passed"
 } 2>&1 | tee "$build/verification.log"
bash verification/extra.sh "$packages" "$build"
leanchecker -v --fresh OptimalInner 2>&1 | tee "$build/fresh.log"
grep -Fxq 'replaying OptimalInner with --fresh' "$build/fresh.log"
sha256sum -c --quiet verification/inputs.sha256
echo "All strict checks and fresh replay passed."
