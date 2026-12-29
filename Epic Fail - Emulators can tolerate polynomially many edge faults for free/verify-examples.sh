#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -DautoImplicit=false -DwarningAsError=true examples/AuditChecks.lean
lean -DautoImplicit=false -DwarningAsError=true examples/LengthCheck.lean
actual=$(mktemp)
lean -DautoImplicit=false -DwarningAsError=true examples/Checks.lean > "$actual"
lean -DautoImplicit=false -DwarningAsError=true examples/FourCheck.lean >> "$actual"
diff -u examples/expected.txt "$actual"
cat "$actual"
echo 'PASS'
