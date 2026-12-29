#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
d='Simple Length-Constrained Expander Decompositions'
(cd "$d" && sha256sum -c verification/rounded/sources.sha256)
lake build LengthExpander mk_all
lake env bash -c 'cd "$1"; exec ../.lake/packages/mathlib/.lake/build/bin/mk_all --check --lib LengthExpander' _ "$d"
lake env lean "$d/verification/Audit.lean"
lake env lean "$d/verification/rounded/Check.lean"
lake env leanchecker -v LengthExpander.RoundedCutBounds
