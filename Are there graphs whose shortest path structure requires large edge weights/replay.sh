#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
src="$(cd "$(dirname "$0")" && pwd -P)"
pdf="$(realpath "${1:?Supply the exact 2308.13054v4 PDF as the first argument}")"
: "${LEAN_PATH:?Use lake env or the pinned mathlib package path}"
cd "$src"
sha256sum --quiet -c SOURCE.sha256
sha256sum --quiet -c CP5-SOURCES.sha256
lean --version | grep '4.34.0.*293d5d0c0c3f3dded4688b3ccd6a33939ac5102b'
work="$(mktemp -d)"
cp *.lean *.py check.sh *.csv "$work/"
cp -R supplement "$work/"
cd "$work"
test -z "$(find . -name '*.olean' -print -quit)"
cp "$pdf" 2308.13054v4.pdf
bash check.sh
cmp register.csv "$src/register.csv"
cmp proof-map.csv "$src/proof-map.csv"
python3 index.py
cmp locations.csv "$src/locations.csv"
python3 check-extra.py
cp supplement/*.lean .
export LEAN_PATH="$work:$LEAN_PATH"
extra=(Certificates Figure Split Models Compare Prose Systems Powers Details Selection Shapes)
for m in "${extra[@]}"; do
  echo "Checking $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -DwarningAsError=true ExtensionAudit.lean
lean -DwarningAsError=true -o Clarifications.olean Clarifications.lean
lean -DwarningAsError=true ReleaseAudit.lean
leanchecker -v "${extra[@]}" Clarifications
echo 'PASS private v4 replay'
