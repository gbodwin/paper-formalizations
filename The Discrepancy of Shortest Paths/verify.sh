#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
root="$PWD"
test "$(lean --version | grep -c '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b')" = 1
packages="${SHARED_LEAN_PACKAGES:-$root/../.lake/packages}"
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435
out="$(mktemp -d "${TMPDIR:-/tmp}/discrepancy-v4.XXXXXXXX")"
echo "Fresh Lean outputs in $out"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 LEAN_PATH="$out"
for p in "$packages"/*; do export LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
mkdir "$out/PathDiscrepancy"
strict(){ lean -j1 -DautoImplicit=false -DwarningAsError=true "$@"; }
build(){
  echo "Strict $1"
  strict -o "$out/${1//.//}.olean" "${1//.//}.lean"
}
mapfile -t original < <(sed -n 's/^import //p' PathDiscrepancy.lean)
test "${#original[@]}" = 243
grid=(Net Rounding Spread Realize ExactGrid Direct LineTransfer RMSBoundary SharedTrial GraphBatch Specialized)
final=(HalfMass TreeMass EveryTree TraceExact SharpDirected TableBounds DiscrepancyFinal)
for m in "${original[@]}" PathDiscrepancy; do build "$m"; done
strict Audit.lean
for m in "${grid[@]}" Integrated; do build "$m"; done
strict Audit16.lean
build SampledRate
strict AuditRate.lean
for m in "${final[@]}";do build "$m"; done
strict AuditFinal.lean
build RawDiagnostic
strict AuditDiagnostic.lean
for m in "${original[@]}" "${grid[@]}" Integrated SampledRate "${final[@]}" RawDiagnostic; do
  leanchecker -v "$m"
done
sha256sum --quiet -c SHA256SUMS
echo "Strict paper replay complete."
