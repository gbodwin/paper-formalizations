#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
df -B1 .
lean --version | grep '4.34.0'
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
if [[ -n "${SHARED_LEAN_PACKAGES:-}" ]]; then
  for d in "$SHARED_LEAN_PACKAGES"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$d"; done
fi
for f in Geometry Schedule Charging Load Grid Exact Results Hitting Routes Sampling Folklore Attainment Transfer Lifted Shortcut Corollary SourcePaths Shifts Chords Projection Split Tail Copies Anchors Expansion Scaling Appendix Pad Critical Scope Fresh Intersections Spaced Family Layers Cited Weighted WeightedFamily Repair Chains ChainLoad ForwardChain Sparse Boundary Multipliers LocalRepair; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
  leanchecker -v "$f"
done
python3 signatures.py | lean -DwarningAsError=true --stdin
python3 examples.py
python3 shortcut_examples.py
python3 boundary_example.py
python3 audit.py
