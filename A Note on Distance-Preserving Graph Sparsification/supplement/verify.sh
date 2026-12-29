#!/usr/bin/env bash
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../.." && pwd)
cd "$root"
base=34bda2f53bb8bd31cb7fb8322bf1499dc002d459
git merge-base --is-ancestor "$base" HEAD
git diff --exit-code "$base" -- lakefile.toml lean-toolchain lake-manifest.json   "$(basename "$(dirname "$src")")/source" "$(basename "$(dirname "$src")")/SlackSparsification"
out=$(mktemp -d "${1:?provide a parent directory for the fresh build}/sampling.XXXXXXXX")
out=$(cd "$out" && pwd)
echo "$out"
exec > >(tee "$out/verification.log") 2>&1
export LEAN_NUM_THREADS=2
unset LEAN_PATH
lean --version | grep -F '293d5d0c0c3f3dded4688b3ccd6a33939ac5102b'
sha256sum "$(command -v lean)" "$(command -v leanchecker)" lake-manifest.json lean-toolchain
python3 - <<'PY'
import json,subprocess
for p in json.load(open('lake-manifest.json'))['packages']:
 cmd=['git','-C','.lake/packages/'+p['name']]
 assert subprocess.check_output(cmd+['rev-parse','HEAD'],text=True).strip()==p['rev']
 subprocess.run(cmd+['diff','--exit-code','HEAD','--'],check=True)
 print(p['name'],p['rev'])
PY
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
printf '%s\n' "$LEAN_PATH" > "$out/search-path.txt"
cd "$src"
sha256sum *.lean verify.sh ../source/extremallog.tex > "$out/sources.sha256"
cat "$out/sources.sha256"
cd "$out"
for module in Bernoulli SamplingCosts SourceRates SourceApplications; do
  echo "Strict compile $module"
  lean -j2 -DautoImplicit=false -DwarningAsError=true -R "$src" -o "$module.olean" "$src/$module.lean" >"$module.compile.log" 2>&1 || { cat "$module.compile.log"; exit 1; }
  test ! -s "$module.compile.log"
  sha256sum "$module.olean"
  leanchecker -v "$module" >"$module.replay.log" 2>&1 || { cat "$module.replay.log"; exit 1; }
  cat "$module.replay.log"
  grep -Fxq "replaying $module" "$module.replay.log"
done
lean -j2 -DautoImplicit=false -DwarningAsError=true "$src/Audit.lean" > audit.log 2>&1 || { cat audit.log; exit 1; }
cat audit.log
grep -q 'PASS:' audit.log
sha256sum actual-owner-inventory.tsv recursive-dependencies.tsv import-closure-loaded.txt
(cd "$src" && sha256sum -c "$out/sources.sha256")
echo 'PASS sampling supplement'
