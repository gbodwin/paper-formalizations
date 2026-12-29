#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --quiet -c SHA256SUMS
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b' *.lean */*.lean; then
  exit 1
fi
lake build FlowCut
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/Audit.lean
lake env leanchecker --fresh -v FlowCut
echo "FlowCut fresh replay complete"
