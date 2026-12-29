"""Compare outputs of Signatures.lean before and after the extension."""
import pathlib
import re
import sys

def read(path):
    raw = pathlib.Path(path).read_text()
    return {s.split(" ",1)[0]:s.split(" ",1)[1]
            for s in re.split(r"(?m)(?=^VFTSpanners\.)",raw) if s.startswith("VFTSpanners.")}

def normalize(expr):
    # Lean's de Bruijn indices, binder forms and constant applications are retained.
    levels = {}
    def level(m):
        return levels.setdefault(m[0], "Lean.Level.param `u_" + str(len(levels)+1))
    expr = re.sub(r"Lean\.Level\.param `u_\d+",level,expr)
    return re.sub(r'("_hygCtx"\) "_hyg"\) )\d+',r'\1INDEX',expr)

old, new = map(read, sys.argv[1:3])
if not old or not new:
    raise ValueError("Empty signatures file")
print(len(old), "old named theorem types,",len(new),"in current library")
for name, expr in old.items():
    if normalize(new[name]) != normalize(expr):
        raise ValueError("Changed signature for "+name)
print("All prior named theorem types retained, ignoring generated binder and universe names.")
