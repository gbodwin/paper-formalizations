#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
modules=$(mktemp)
trap 'rm -f "$modules"' EXIT
python3 scripts/closure.py > "$modules"
lake --wfail build
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/Replay.lean "$modules"
