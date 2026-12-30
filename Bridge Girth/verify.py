"""Strict build, recursive axiom audit and independent kernel replay."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from tempfile import TemporaryDirectory
import subprocess, os, re, shutil

root = Path(__file__).resolve().parent
os.chdir(root)
proofs = {p.stem: p for p in sorted(Path("Proofs").glob("*.lean"))}
modules = {}
for name, path in proofs.items():
    source = path.read_text()
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|maxHeartbeats|maxRecDepth)\b", source):
        raise ValueError(path)
    imports = set(re.findall(r"^import (\S+)", source, re.M))
    imports.discard("Init.Grind.Ordered.Field")
    if imports - proofs.keys():
        raise ValueError((name, imports - proofs.keys()))
    modules[name] = imports

def run(*cmd):
    subprocess.run(cmd, check=True)

def verify(directory):
    build = Path(directory)
    for p in list(proofs.values()) + [Path("Audit.lean"), Path("Paper.lean"), Path("lean-toolchain")]:
        shutil.copyfile(p, build / p.name)
    os.chdir(build)
    os.environ["LEAN_PATH"] = str(build)
    lean = ("lean", "-DautoImplicit=false", "-DwarningAsError=true")
    def compile_module(name):
        print(name, flush=True)
        run(*lean, "-o", name + ".olean", name + ".lean")
    sorter = TopologicalSorter(modules)
    sorter.prepare()
    with ThreadPoolExecutor(max_workers=3) as pool:
        while sorter.is_active():
            batch = sorter.get_ready()
            list(pool.map(compile_module, batch))
            sorter.done(*batch)
    compile_module("Paper")
    run(*lean, "Audit.lean")
    run("leanchecker", "--fresh", "-v", "Paper")
    print("Fresh kernel replay passed.", flush=True)

version = subprocess.check_output(["lean","--version"], text=True)
print(version.strip(), flush=True)
if "4.34.0" not in version or "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b" not in version:
    raise RuntimeError("Use the toolchain pinned in lean-toolchain")
print("Strict build of", len(proofs), "proof modules", flush=True)
with TemporaryDirectory() as stage:
    verify(stage)

