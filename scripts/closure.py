"""Emit the paper's exact dependency closure, prerequisites first."""
from pathlib import Path
import re

base = Path("Improved Online Reachability Preservers")
root = "OnlineReachabilityPreservers"
sources = {".".join(p.relative_to(base).with_suffix("").parts): p for p in base.rglob("*.lean")}
seen = set()
active = set()


def visit(name):
    if name in seen:
        return
    if name in active:
        raise ValueError("circular import of " + name)
    active.add(name)
    text = sources[name].read_text()
    pattern = r"^import (OnlineReachabilityPreservers(?:\.\w+)+)\s*$"
    for dep in re.findall(pattern, text, re.MULTILINE):
        visit(dep)
    active.remove(name)
    seen.add(name)
    print(name)


visit(root)
if set(sources) != seen:
    raise ValueError("unreferenced paper files " + repr(set(sources) - seen))
