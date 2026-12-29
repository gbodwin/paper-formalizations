"""Check module coverage, proof-source hygiene, pinned versions and package revisions."""
import json, subprocess, re, sys
from pathlib import Path
p = Path(__file__).resolve().parent
root = p
name = "OpponentIndifference"
modules = sorted((p/name).glob("*.lean"))
index = p/(name+".lean")
def ensure(ok, message):
    if not ok:
        sys.exit(message)
ensure(len(modules)==16, "Unexpected source count")
ensure(index.read_text().splitlines()==["import "+name+"."+f.stem for f in modules], "Incomplete module index")
extra = [p/"corrections"/f"{name}.lean" for name in ("Approved","Spread")]
audits = [p/"corrections"/f"Check{name}.lean" for name in ("Approved","Spread")]
sources = {f for sub in p.iterdir() if sub.name != ".lake" for f in
           (sub.rglob("*.lean") if sub.is_dir() else [sub]) if f.suffix == ".lean"}
ensure(sources=={*modules,index,p/"Audit.lean",*extra,*audits}, "Unindexed Lean file")
subprocess.run(["sha256sum","--quiet","-c","SHA256SUMS"],cwd=p,check=True)
bad = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|elab|macro|syntax|partial|opaque|sorryAx|mkSorry|exact\?|by\?)\b|set_option|#eval|#check|#print")
for path in [*modules,index,*extra]:
    for n,line in enumerate(path.read_text().splitlines(),1):
        ensure(not bad.search(line), f"Review {path.name} line {n}")
print(f"PASS  {len(modules)+1+len(extra)} proof files indexed and scanned")
toolchain=(root/"lean-toolchain").read_text().strip()
ensure(toolchain=="leanprover/lean4:v4.34.0","Pin mismatch")
version=subprocess.check_output(["lean","--version"],text=True).strip()
ensure("293d5d0c0c3f3dded4688b3ccd6a33939ac5102b" in version, "Unexpected Lean commit")
print(version)
for pkg in json.loads((root/"lake-manifest.json").read_text())["packages"]:
    d=root/".lake/packages"/pkg["name"]
    rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=d,text=True).strip()
    ensure(rev==pkg["rev"],"Dependency revision mismatch")
    if pkg["name"]=="mathlib":
        ensure(rev=="5ed2965256430c3649e86755f9576b54eca72435","Unexpected mathlib revision")
    ensure(not subprocess.check_output(["git","status","--porcelain","--untracked-files=no"],cwd=d),
           "Modified tracked dependency files")
    print(pkg["name"],rev)
