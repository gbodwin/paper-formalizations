#!/usr/bin/env bash
set -euo pipefail
p="Optimal Vertex Fault Tolerant Spanners (for fixed stretch)"
measure() { python3 "$p/checks/measure.py" "$@"; }
lean --version
sha256sum -c INPUTS.sha256
measure lake --wfail build FixedStretch
measure lake env lean -DautoImplicit=false -DwarningAsError=true "$p/checks/Fidelity.lean"
measure lake env lean -DautoImplicit=false -DwarningAsError=true "$p/checks/Audit.lean"
measure lake env leanchecker --fresh -v FixedStretch
sha256sum -c INPUTS.sha256
