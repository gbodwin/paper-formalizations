#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
sha256sum -c --quiet evidence/source.sha256
lean --version
while read -r dir rev; do
  test "$(git -C ".lake/packages/$dir" rev-parse HEAD)" = "$rev"
  git -C ".lake/packages/$dir" diff --quiet HEAD --
  echo "$dir $rev"
done < <(python3 -c 'import json; [print(p["name"],p["rev"]) for p in json.load(open("lake-manifest.json"))["packages"]]')
python3 - <<'PY'
from pathlib import Path
import re
mods=sorted(Path("Unlayered").glob("**/*.lean"))
assert mods
manifest = {line.split()[1] for line in Path('evidence/source.sha256').read_text().splitlines()}
assert manifest == {str(f) for f in mods} | {"Unlayered.lean","Audit.lean","lakefile.toml","lake-manifest.json","lean-toolchain","verify.sh"}
assert 'warningAsError = true' in Path('lakefile.toml').read_text()
assert 'autoImplicit = false' in Path('lakefile.toml').read_text()
root = Path("Unlayered.lean").read_text()
for f in mods:
    assert "import "+str(f.with_suffix("")).replace("/",".")+"\n" in root, f
for f in mods+[Path("Unlayered.lean"),Path("Audit.lean")]:
    assert not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|partial|native_decide|decide\s*\+native|implemented_by|extern|opaque)\b|set_option\s+warningAsError\s+false",f.read_text()), f
print("Placeholder and root import checks passed for",len(mods),"modules")
print("Explicit theorem declarations",sum(len(re.findall(r"^(?:private )?theorem ",f.read_text(),re.M)) for f in mods))
PY
lake build Unlayered
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v Unlayered
lake env leanchecker --fresh -v Unlayered
sha256sum -c --quiet evidence/source.sha256
echo "Kernel replay completed"
