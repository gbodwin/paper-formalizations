#!/usr/bin/env bash
# Run from the paper directory. Supply a new output directory outside it.
set -euo pipefail
cd "$(dirname "$0")"
project=$PWD
out=$(realpath -m "${1:?provide a fresh output directory}")
test ! -e "$out"
mkdir -p "$out"
export LEAN_NUM_THREADS=1
test "$(lean --githash)" = 293d5d0c0c3f3dded4688b3ccd6a33939ac5102b
sha256sum --quiet --strict -c SHA256SUMS
mapfile -t imports < <(awk '$1=="import" && $2 ~ /^Mathlib[.]/ {print $2}' RestorableShortestPaths/*.lean supplement/*.lean | sort -u)
lake exe cache get "${imports[@]}" >"$out/cache.log" 2>&1
sha256sum --quiet --strict -c SHA256SUMS
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    got=subprocess.check_output(["git","-C",".lake/packages/"+p["name"],"rev-parse","HEAD"],text=True).strip()
    assert p["rev"]==got,p["name"]
PY
lake --no-cache --wfail --no-ansi build RestorableShortestPaths >"$out/strict.log" 2>&1
lake env leanchecker -v RestorableShortestPaths >"$out/modules.log" 2>&1
lake env leanchecker -v --fresh RestorableShortestPaths >"$out/fresh.log" 2>&1
deps=$(python3 - <<'PY'
import json,pathlib
print(':'.join(str((pathlib.Path('.lake/packages')/p['name']/'.lake/build/lib/lean').resolve()) for p in json.load(open('lake-manifest.json'))['packages']))
PY
)
export LEAN_PATH="$out:$deps:$project/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean"
strict=(lean -DwarningAsError=true -DautoImplicit=false)
while read -r m; do
  "${strict[@]}" -R "$project/supplement" -o "$out/$m.olean" "$project/supplement/$m.lean" >"$out/$m.log" 2>&1
  leanchecker -v "$m" >"$out/$m.replay" 2>&1
done < supplement/modules.txt
leanchecker -v --fresh Interface >"$out/Interface.fresh" 2>&1
cd audit
"${strict[@]}" V4Audit.lean > "$out/registry.jsonl"
python3 - "$out/registry.jsonl" <<'PY'
import sys,hashlib,json,pathlib
b=pathlib.Path(sys.argv[1]).read_bytes()
assert len(b.splitlines())==217
assert hashlib.sha256(b).hexdigest()==json.load(open("register-report.json"))["readback"]
PY
cd interface
"${strict[@]}" InterfaceAudit.lean > "$out/interface-readback.jsonl"
cmp readback.jsonl "$out/interface-readback.jsonl"
INTERFACE_GRAPH="$out/graph.jsonl" "${strict[@]}" InterfaceGraph.lean > "$out/graph.log"
python3 -B verify_interface.py "$out/graph.jsonl" "$out/interface-readback.jsonl" > "$out/interface-report.json"
cmp interface-report.json "$out/interface-report.json"
echo "Passed library, supplement, register and interface checks"
