#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B checks/inventory.py
python3 -B checks/examples.py | cmp - evidence/examples.log
lake build Release
opts=(-j1 -DautoImplicit=false -DwarningAsError=true)
lake env lean "${opts[@]}" checks/Weighted.lean
lake env lean "${opts[@]}" --run checks/Replay.lean
