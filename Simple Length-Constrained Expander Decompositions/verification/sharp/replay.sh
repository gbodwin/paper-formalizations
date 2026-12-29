#!/usr/bin/env bash
# Run with the pinned Lean/Lake toolchain and matching mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/../../.."
d='Simple Length-Constrained Expander Decompositions'
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435
(cd "$d" && sha256sum -c verification/sharp/sources.sha256)
lake build LengthExpander mk_all
lake env bash -c 'cd "$1"; exec ../.lake/packages/mathlib/.lake/build/bin/mk_all --check --lib LengthExpander' _ "$d"
lake env lean "$d/verification/Audit.lean"
lake env lean "$d/verification/sharp/Check.lean"
lake env bash -c '
set -eu
for f in "$1"/LengthExpander/*.lean; do
  module=${f##*/}
  leanchecker -v "LengthExpander.${module%.lean}"
done
leanchecker --fresh -v LengthExpander
' _ "$d"
python "$d/verification/sharp/check_examples.py"
echo "All verification commands passed"
