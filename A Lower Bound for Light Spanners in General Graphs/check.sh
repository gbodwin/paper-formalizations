#!/usr/bin/env bash
# From any directory, run this script with the repository dependencies
# installed at the revisions in lake-manifest.json.
set -euo pipefail
P="$(cd "$(dirname "$0")" && pwd)"
R="$(cd "$P/.." && pwd)"
cd "$R"
if [[ "${BF_DEPS_READY:-}" != 1 ]]; then
  exec lake env env BF_DEPS_READY=1 bash "$P/check.sh"
fi
[[ "$(cat lean-toolchain)" == leanprover/lean4:v4.34.0 ]]
lean --version | grep -F '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b'
python3 - <<'PY'
import json, os, subprocess
from pathlib import Path
deps={p['name']:p['rev'] for p in json.loads(Path('lake-manifest.json').read_text())['packages']}
assert deps['mathlib']=='5ed2965256430c3649e86755f9576b54eca72435'
pkg=Path(os.environ.get('BF_PACKAGES_ROOT','.lake/packages'))
for name,rev in deps.items():
    git=['git','--no-optional-locks','-C',str(pkg/name)]
    head=subprocess.check_output(git+['rev-parse','HEAD'],text=True).strip()
    if head!=rev: raise SystemExit(f"{name} revision mismatch")
    subprocess.run(git+['diff','--exit-code','--quiet','--no-ext-diff','HEAD','--'],check=True)
    print('Verified pinned dependency', name, rev)
PY
B="$(mktemp -d "${TMPDIR:-/tmp}/bf-v3-XXXXXXXX")"
trap 'rm -r -- "$B"' EXIT
export LEAN_PATH="$B:$LEAN_PATH"
export LEAN_NUM_THREADS=1
mkdir "$B"/{LightSpanners,VFTSpanners,BodwinFlics}
function check_bf_library() {
  local dir="$1" lib="$2"
  shift 2
  for module in "$@"; do
    echo "Strict build $lib.$module"
    (cd "$dir"; lean -DautoImplicit=false -DwarningAsError=true \
      -o "$B/$lib/$module.olean" "$lib/$module.lean")
  done
}
check_bf_library "$R/An Alternate Proof of Near-Optimal Light Spanners" LightSpanners \
  Basic Greedy Distance Kruskal MinimumTree Construction Girth Weight UnitCycle UnitCycleWeight
check_bf_library "$R/A Trivial Yet Optimal Solution to Vertex Fault Tolerant Spanners" VFTSpanners \
  BlockingSet Sampling FiniteBound Extremal Moore
mapfile -t modules < "$P/modules.txt"
diff -u <(printf '%s\n' "${modules[@]}" | sort) \
        <(cd "$P/BodwinFlics"; printf '%s\n' *.lean | sed 's/\.lean$//' | sort)
check_bf_library "$P" BodwinFlics "${modules[@]}"
lean -DautoImplicit=false -DwarningAsError=true "$P/Audit.lean"
# Replay exactly the modules compiled above, together with their repository dependencies.
# Limit search to the fresh output and external packages by removing the default
# prebuilt local library directory from Lake's LEAN_PATH.
export LEAN_PATH=$(printf '%s' "$LEAN_PATH" | tr ':' '\n' | grep -vFx "$R/.lake/build/lib/lean" | paste -sd:)
for ns in LightSpanners VFTSpanners BodwinFlics; do
  leanchecker -v "$ns" | tee "$B/$ns.replay"
done
python3 - "$B" <<'PY'
from pathlib import Path
import sys
root=Path(sys.argv[1])
built=sorted('.'.join(p.relative_to(root).with_suffix('').parts) for p in root.rglob('*.olean'))
replayed=sorted(line.split()[1] for p in root.glob('*.replay')
    for line in p.read_text().splitlines() if line.startswith('replaying '))
if not built or built!=replayed: raise SystemExit('Kernel replay coverage mismatch')
print('Exact kernel replay coverage:',len(built),'modules')
PY
echo "Strict build, project axiom audit and kernel replay passed."
