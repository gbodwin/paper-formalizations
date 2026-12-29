#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4
date -u
sha256sum --quiet -c SHA256SUMS
lean --version
python3 verify/check.py --deps
base=$(lake env printenv LEAN_PATH)
OUT=$(mktemp -d "$PWD/.lake/paper.XXXXXXXX")
export OUT
export LEAN_PATH="$OUT:${base//:$PWD\/.lake\/build\/lib\/lean/}"
python3 verify/build.py
python3 verify/check.py --objects
lean -DwarningAsError=true verify/Audit.lean
lean -DwarningAsError=true --run verify/Exact.lean
python3 verify/smoke.py
date -u
