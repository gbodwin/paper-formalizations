#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
d='Simple Length-Constrained Expander Decompositions'
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 5ed2965256430c3649e86755f9576b54eca72435
(cd "$d" && sha256sum -c verification/release/sources.sha256)
lake build LengthExpander mk_all
lake env bash -c 'cd "$1"; exec ../.lake/packages/mathlib/.lake/build/bin/mk_all --check --lib LengthExpander' _ "$d"
lake env lean "$d/verification/Audit.lean"
lake env lean "$d/verification/release/Check.lean"
lake env bash -c '
set -eu
for f in "$1"/LengthExpander/*.lean; do
  module=${f##*/}
  leanchecker -v "LengthExpander.${module%.lean}"
done
' _ "$d"
python3 "$d/verification/sharp/check_examples.py"
python3 "$d/verification/release/check_source_examples.py"
python3 "$d/verification/release/check_appendix_examples.py"
python3 "$d/verification/release/check_representation.py"
echo "All module checks passed"
