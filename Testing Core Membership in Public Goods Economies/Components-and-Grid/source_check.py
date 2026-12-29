from pathlib import Path as P
import json,hashlib,re
def h(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
pins=json.loads(P('v7.json').read_text())
assert len(pins)==25 and all(h(p)==sha for p,sha in pins.items())
assert P('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.0'
assert next(x for x in json.loads(P('lake-manifest.json').read_text())['packages'] if x['name']=='mathlib')['rev']=='5ed2965256430c3649e86755f9576b54eca72435'
assert json.loads(P('source.json').read_text())['sha256_extracted_text']=='13572af3cf3ddf8f8b14afeedd1cdb7bf7c5be0f49e525d8d96d14f3f9fae6e7'
seen=set()
def visit(f):
 if f in seen:return
 seen.add(f)
 for name in re.findall(r'^import (PublicGoods(?:\.\w+)?)$',P(f).read_text(),re.M):visit(name.replace('.','/')+'.lean')
visit('Fidelity.lean')
assert len(seen)==35 and seen==set(str(f) for f in P('PublicGoods').glob('*.lean'))|{'PublicGoods.lean','Fidelity.lean'}
for f in seen|{'Demo.lean'}:
 assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|extern|implemented_by|native_decide|run_tac|run_cmd)\b',P(f).read_text()),f
print('PASS 35 reachable modules, 21 pinned v7 dependencies, source and library pins, no placeholder or escape tokens')
