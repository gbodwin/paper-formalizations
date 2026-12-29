"""Check the pins and index, then expose read-only cached mathlib objects."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

packages, build = map(Path, sys.argv[1:])
paper = Path(__file__).resolve().parents[1]
if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.34.0":
    sys.exit("Unexpected toolchain")
lock = Path("lake-manifest.json").read_bytes()
if hashlib.sha256(lock).hexdigest() != "615d78a994009475b0e34cd0cd67325b2d863ae37e9f42d8ded7f9d575bf4b2f":
    sys.exit("Unexpected lockfile")
pins = json.loads(lock)["packages"]
import tarfile,os
if not __debug__: sys.exit("Python assertions must be enabled")
hashes={n:(r,d) for n,r,d in (row.split() for row in (paper/'verification/dependency-pins.txt').read_text().splitlines())}
assert {n:r for n,(r,_) in hashes.items()}=={p["name"]:p["rev"] for p in pins}
def archive_check(name):
 rev,d=hashes[name]
 archive=packages/(name+'.tar.gz')
 assert hashlib.sha256(archive.read_bytes()).hexdigest()==d
 pkg=packages/name; src=set()
 with tarfile.open(archive) as t:
  prefix=t.next().name
  assert prefix.endswith('-'+rev)
  for m in t:
   file=m.name[len(prefix)+1:]
   if m.isfile() and (file.endswith('.lean') or file in ['lakefile.toml','lean-toolchain','lake-manifest.json']):
    assert (pkg/file).read_bytes()==t.extractfile(m).read(),(name,file)
    if file.endswith('.lean'):src.add(file)
 live=set()
 for base,dirs,files in os.walk(pkg):
  dirs[:]=[x for x in dirs if x not in {'.git','.lake'}]
  live.update(str((Path(base)/file).relative_to(pkg)) for file in files if file.endswith('.lean'))
 assert src==live,(name,sorted(src^live)[:10])
 print(name,rev,len(src),'Lean sources matched',flush=True)
for package in pins:
    cwd = packages / package["name"]

    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=cwd, text=True).strip()

    if (cwd/".git").exists():
        head = git("rev-parse", "HEAD")
        if head != package["rev"] or git("status", "--porcelain", "--untracked-files=no"):
            sys.exit(f"{cwd} differs from its pin")
        if git("ls-files", "--others", "--exclude-standard", "--", "*.lean"):
            sys.exit(f"Unexpected untracked Lean sources in {cwd}")
    else:
        archive_check(package["name"])
        head = package["rev"]
    if package["name"] == "mathlib" and not (cwd / ".lake/build/lib/lean").is_dir():
        sys.exit(f"Missing dependency objects for {cwd}")
    print(package["name"], head)
(build / "packages").write_text("".join(p["name"] + "\n" for p in pins))

index = (paper / "OptimalInner.lean").read_text().splitlines()
if not index or not all(re.fullmatch(r"import OptimalInner\.\w+", s) for s in index):
    sys.exit("Expected an import-only index")
files = sorted((paper / "OptimalInner").rglob("*.lean"))
if sorted(index) != sorted(f"import OptimalInner.{s.stem}" for s in files):
    sys.exit("The source files and index do not agree")
seen = set()
for s in index:
    module = s.split()[1]
    source = (paper / (module.replace(".", "/") + ".lean")).read_text()
    deps = set(re.findall(r"^import (OptimalInner\.\w+)$", source, re.M))
    if deps - seen:
        sys.exit(f"Index order error in {module}")
    if re.search(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|set_option|run_elab|run_cmd|run_tac|macro|elab)\b", source):
        sys.exit(f"Unsupported proof or environment command in {module}")
    seen.add(module)
print("Checking", len(seen), "modules")
