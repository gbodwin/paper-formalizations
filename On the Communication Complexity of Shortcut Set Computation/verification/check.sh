#!/usr/bin/env bash
# Direct strict build. No project .olean file is used from an earlier run.
set -euo pipefail
paper="$(cd "$(dirname "$0")/.." && pwd -P)"
cd "$paper/.."
case "$#" in
  0) packages="$PWD/.lake/packages" ;;
  2) [[ $1 == --packages ]] || exit 2
     packages="$(cd "$2" && pwd -P)" ;;
  *) echo "Usage: bash verification/check.sh [--packages /path/to/.lake/packages]" >&2; exit 2 ;;
esac
if [[ -d .git || -f .git ]]; then
  git rev-parse HEAD HEAD^{tree}
  git diff --quiet HEAD -- "$(basename "$paper")" lean-toolchain lake-manifest.json lakefile.toml
fi
version="$(lean --version)"
echo "$version"
[[ $version == *"version 4.34.0,"*"293d5d0c0c3f3dded4688b3ccd6a33939ac5102b"* ]]
mkdir -p .lake
build="$(mktemp -d "$PWD/.lake/shortcut-check.XXXXXXXX")"
echo "Build directory $build"
mkdir -p "$build/out/ShortcutComm"
python3 "$paper/verification/pins.py" "$packages" "$build"
export LEAN_PATH="$build/out:$build/deps"
while read -r name; do
  LEAN_PATH="$LEAN_PATH:$packages/$name/.lake/build/lib/lean"
done < "$build/packages"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
printf '%s\n' "$LEAN_PATH" > "$build/lean-path"
# Some partial caches lack exactly these transitive mathlib modules.
# Rebuild missing ones from their own pinned sources, outside the cache.
mathlib="$packages/mathlib"
for src in Mathlib/Data/Nat/NthRoot/Defs Mathlib/Analysis/SpecialFunctions/Pow/Complex Mathlib/Analysis/SpecialFunctions/Pow/Real; do
  file="$build/deps/$src.olean"
  if [[ ! -e "$mathlib/.lake/build/lib/lean/$src.olean" && ! -e "$file" ]]; then
    mkdir -p "$(dirname "$file")"
    echo "Compiling pinned dependency $src"
    lean -R "$mathlib" -o "$file" "$mathlib/$src.lean"
  fi
done
cd "$paper"
strict=(lean -DautoImplicit=false -DwarningAsError=true)
while read -r key module; do
  [[ $key == import ]]
  src="${module//.//}"
  echo "$(date -u +%FT%TZ) Building $module"
  "${strict[@]}" -o "$build/out/$src.olean" "$src.lean"
  leanchecker -v "$module" 2>&1 | tee "$build/$module.replay"
  grep -Fxq "replaying $module" "$build/$module.replay"
done < ShortcutComm.lean
"${strict[@]}" -o "$build/out/ShortcutComm.olean" ShortcutComm.lean
"${strict[@]}" verification/AxiomAudit.lean 2>&1 | tee "$build/axioms.log"
python3 - "$build" <<'PY'
import pathlib, re, sys
audit = (pathlib.Path(sys.argv[1]) / "axioms.log").read_text()
names = [s.split()[1] for s in pathlib.Path("ShortcutComm.lean").read_text().splitlines()]
actual = re.findall(r"^Checked declarations from (\S+)$", audit, re.M)
if sorted(actual) != sorted(names):
    raise SystemExit("The recursive audit does not cover the source index")
if not re.search(rf"Recursive axiom check passed for [1-9][0-9]* declarations in {len(names)} modules", audit):
    raise SystemExit("Missing recursive audit summary")
PY
echo "$(date -u +%FT%TZ) PASS strict build, kernel replay and recursive axiom audit"
