"""Run from the pinned repository dependency environment. No network access needed."""
import argparse
import concurrent.futures as futures
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STRICT = ["lean", "-DautoImplicit=false", "-DwarningAsError=true"]
LEAN_COMMIT = "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b"


def inventory():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Checksum mismatch for {name}")
    names = (ROOT / "combined.txt").read_text().split()
    paths = {name: Path(name.replace(".", "/") + ".lean") for name in names}
    actual = {p.relative_to(ROOT / "src") for p in (ROOT / "src").rglob("*.lean")}
    if len(names) != 808 or len(paths) != 808 or set(paths.values()) != actual:
        raise RuntimeError("Unexpected source set")
    imports = {}
    for name, path in paths.items():
        deps = re.findall(r"^import\s+([\w.]+)", (ROOT / "src" / path).read_text(), re.M)
        for dep in deps:
            if dep not in paths and dep.split(".")[0] not in {
                "Mathlib", "Lean", "Std", "Batteries", "Init", "Qq", "Aesop"
            }:
                raise RuntimeError(f"Unrecognized import {dep} in {name}")
        imports[name] = [dep for dep in deps if dep in paths]
    graph = TopologicalSorter(imports)
    graph.prepare()
    print(f"Verified checksums and import graph for {len(paths)} modules", flush=True)
    return paths, graph


def dependency_env(paths, target):
    version = subprocess.check_output(["lean", "--version"], text=True)
    if LEAN_COMMIT not in version:
        raise RuntimeError(f"Unexpected compiler {version}")
    entries = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if not entries:
        raise RuntimeError("Use lake env from the pinned repository root")
    for p in entries:
        for rel in paths.values():
            if (p / rel.with_suffix(".olean")).exists():
                raise RuntimeError(f"Project object already on the search path at {p / rel}")
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [target, *entries])),
                LEAN_NUM_THREADS="1")


def verify(paths, graph, jobs, target):
    env = dependency_env(paths, target)

    def build(name):
        path = paths[name]
        dest = target / path.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([*STRICT, "-o", dest, path], cwd=ROOT / "src", env=env, check=True)
        return name

    pending = set()
    count = 0
    with futures.ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            pending.update(pool.submit(build, name) for name in graph.get_ready())
            done, pending = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
            for future in done:
                name = future.result()
                graph.done(name)
                count += 1
                print(f"{count}/{len(paths)} {name}", flush=True)
    checks = [
        (["Closure.lean"], "Project modules 808, project declarations 22094, theorem constants 12286"),
        (["--run", "Joint.lean"], "JOINT_KERNEL_PASS"),
        (["Smoke.lean"], "(true, true, true, true, true, true, true)"),
        (["SymSmoke.lean"], "(true, true, true, true, true, true)"),
    ]
    for args, marker in checks:
        output = subprocess.check_output([*STRICT, *args], cwd=ROOT, env=env, text=True)
        print(output, flush=True)
        if marker not in output:
            raise RuntimeError(f"Missing check result for {args}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--inventory", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    files, order = inventory()
    if not options.inventory:
        with tempfile.TemporaryDirectory(prefix="regularity-") as tmp:
            verify(files, order, options.jobs, Path(tmp))
