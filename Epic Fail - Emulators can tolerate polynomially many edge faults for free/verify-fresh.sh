#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -s .lake/build/lib/lean/EpicFail.olean
lean --version
LEAN_NUM_THREADS=1 leanchecker --fresh -v EpicFail
echo 'PASS'
