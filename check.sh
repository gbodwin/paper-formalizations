#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
sha256sum -c --quiet SOURCES.sha256
out=$(mktemp -d "$PWD/_check.XXXXXXXX")
echo "Evidence directory $out"
mkdir -p "$out"/{objects,logs,audit}
export LEAN_PATH="$out/objects:$(lake env printenv LEAN_PATH)"
bin=$(lake env lean --print-prefix)/bin
flags=(-j1 -M6000 -DautoImplicit=false -DwarningAsError=true)
"$bin/lean" --version
while read -r name; do
    file=${name//./\/}
    mkdir -p "$(dirname "$out/objects/$file.olean")"
    echo "Compiling $name"
    "$bin/lean" "${flags[@]}" -R Proof -o "$out/objects/$file.olean" "Proof/$file.lean" 2>&1 | tee "$out/logs/$name.log"
    test ! -s "$out/logs/$name.log"
done <modules.txt
export CORRECTED_LIGHT_EFT_MODULES="$PWD/modules.txt"
export CORRECTED_LIGHT_EFT_AUDIT_OUTPUT="$out/audit"
"$bin/lean" "${flags[@]}" Audit.lean
test ! -s "$out/audit/strict-violations.txt"
python3 verify.py "$out/audit"
"$bin/lean" -j1 -M8000 -DautoImplicit=false -DwarningAsError=true Replay.lean
if [[ "${FULL_IMPORT_REPLAY:-0}" == 1 ]]; then
    "$bin/leanchecker" -v --fresh LightEFTApproved
fi
sha256sum -c --quiet SOURCES.sha256
echo "All checks passed"
