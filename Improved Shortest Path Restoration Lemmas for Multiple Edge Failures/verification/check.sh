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
build="$(mktemp -d "$PWD/.lake/restoration-check.XXXXXXXX")"
echo "Build directory $build"
mkdir -p "$build/out/Restoration"
python3 "$paper/verification/pins.py" "$packages" "$build"
export LEAN_PATH="$build/out:$build/deps"
while read -r name; do
  LEAN_PATH="$LEAN_PATH:$packages/$name/.lake/build/lib/lean"
done < "$build/packages"
export LEAN_NUM_THREADS=1
# A targeted read-only mathlib cache may omit the single Hall module.
# Build only that module into a private overlay, preserving the original pins.
if [[ ! -e "$packages/mathlib/.lake/build/lib/lean/Mathlib/Combinatorics/Hall/Finite.olean" ]]; then
  (
    cd "$packages/mathlib"
    for sub in Mathlib Mathlib/Combinatorics Mathlib/Combinatorics/Hall; do
      mkdir -p "$build/deps/$sub"
      for f in "$PWD/.lake/build/lib/lean/$sub/"*; do
        if [[ -e "$f" && "${f##*/}" != Combinatorics && "${f##*/}" != Hall ]]; then
          ln -s "$f" "$build/deps/$sub/"
        fi
      done
    done
    lean -j1 -o "$build/deps/Mathlib/Combinatorics/Hall/Finite.olean" Mathlib/Combinatorics/Hall/Finite.lean
    leanchecker -v Mathlib.Combinatorics.Hall.Finite
  )
fi
printf '%s\n' "$LEAN_PATH" > "$build/lean-path"
cd "$paper"
strict=(lean -DautoImplicit=false -DwarningAsError=true)
while read -r key module; do
  [[ $key == import ]]
  src="${module//.//}"
  echo "$(date -u +%FT%TZ) Building $module"
  "${strict[@]}" -o "$build/out/$src.olean" "$src.lean"
  leanchecker -v "$module" 2>&1 | tee "$build/$module.replay"
  grep -Fxq "replaying $module" "$build/$module.replay"
done < Restoration.lean
"${strict[@]}" -o "$build/out/Restoration.olean" Restoration.lean
"${strict[@]}" verification/AxiomAudit.lean 2>&1 | tee "$build/axioms.log"
python3 - "$build" <<'PY'
import pathlib, re, sys
audit = (pathlib.Path(sys.argv[1]) / "axioms.log").read_text()
names = [s.split()[1] for s in pathlib.Path("Restoration.lean").read_text().splitlines()]
actual = re.findall(r"^Checked declarations from (\S+)$", audit, re.M)
if sorted(actual) != sorted(names):
    raise SystemExit("The recursive audit does not cover the source index")
if not re.search(rf"Recursive axiom check passed for [1-9][0-9]* declarations in {len(names)} modules", audit):
    raise SystemExit("Missing recursive audit summary")
PY
(cd "$build" && "${strict[@]}" "$paper/verification/Inspect.lean")
python3 "$paper/verification/compare.py" "$paper" "$build"
"${strict[@]}" verification/Statements.lean
echo "PASS 22 separately stated Lean examples"
python3 "$paper/verification/distances.py"
python3 "$paper/verification/ordered.py"
python3 "$paper/verification/scope_check.py"
python3 "$paper/verification/half_arc.py"
python3 "$paper/verification/repairs.py"
echo "$(date -u +%FT%TZ) PASS strict build, kernel replay and recursive axiom audit"
