from pathlib import Path
import hashlib,json,re
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
files=sorted(Path('PublicGoods').glob('*.lean'))+[Path('PublicGoods.lean')]
assert len(files)==26
mods={p.stem:p for p in files}
assert len(mods)==26
seen=set()
def walk(k):
 if k in seen:return
 seen.add(k)
 for d in re.findall(r'^import PublicGoods\.(\w+)',mods[k].read_text(),re.M):walk(d)
walk('PublicGoods')
assert set(mods)==seen
for p in files+[Path('Fidelity.lean')]:
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial|extern|implemented_by|run_tac|run_cmd)\b',p.read_text()),p
assert Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.0'
assert next(p['rev'] for p in json.loads(Path('lake-manifest.json').read_text())['packages'] if p['name']=='mathlib')=='5ed2965256430c3649e86755f9576b54eca72435'
assert json.loads(Path('source.json').read_text())['sha256_extracted_text']=='13572af3cf3ddf8f8b14afeedd1cdb7bf7c5be0f49e525d8d96d14f3f9fae6e7'
base=json.loads(Path('v7-files.json').read_text())
assert len(base)==21
for f,sha in base.items():assert h(Path(f))==sha
print('PASS 26 reachable modules, Fidelity, no placeholder or trust escape tokens, pins, 21 unmodified v7 dependencies')
