"""Run from repository root with lake env python3 <path>/replay.py."""
import os
import pathlib
import re
import subprocess
import tempfile
from graphlib import TopologicalSorter

base = pathlib.Path(__file__).resolve().parent
paper = base.parent
lib = "VFTSpanners"
src = {lib + "." + f.stem: f for f in (paper / lib).glob("*.lean")}
src[lib] = paper / (lib + ".lean")
deps = {}
for name, path in src.items():
    content = path.read_text()
    deps[name] = re.findall(r"^import (VFTSpanners\.\w+)$", content, re.M)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", content):
        raise ValueError(f"Unsafe source marker in {path}")
if sorted(deps[lib]) != sorted(set(src) - {lib}):
    raise ValueError("Incomplete index")
order = list(TopologicalSorter(deps).static_order())
build = pathlib.Path(".lake/build/lib/lean").resolve()
paths = [str(pathlib.Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)
         if p and pathlib.Path(p).resolve() != build]
if any((pathlib.Path(p)/lib).exists() or (pathlib.Path(p)/(lib+".olean")).exists() for p in paths):
    raise ValueError("Stale project search path")
strict = ["lean", "-DwarningAsError=true", "-DautoImplicit=false"]
subprocess.run(["lean", "--version"], check=True)
with tempfile.TemporaryDirectory(dir=".lake") as tmp:
    out = pathlib.Path(tmp).resolve()
    (out / lib).mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
    for name in order:
        target = out / (name.replace(".", "/") + ".olean")
        print("Fresh strict compile", name, flush=True)
        subprocess.run(strict + ["-R", paper, "-o", target, src[name]], check=True)
    for f in ("AllDeclarationsAudit.lean", "Smoke.lean"):
        subprocess.run(strict + [base / f], check=True)
    for name in order:
        subprocess.run(["leanchecker", "-v", name], check=True)
    print("Fresh compilation, recursive audit, smoke tests and kernel replay passed for",
          len(order)-1, "proof modules and the root.")
