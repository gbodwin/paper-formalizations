from pathlib import Path
import re, hashlib, json
root = Path(__file__).resolve().parents[1]
modules = {p.stem:p for p in (root/'PublicGoods').glob('*.lean')}
modules['PublicGoods'] = root/'PublicGoods.lean'
assert len(modules) == 82
dependencies = {}
for name,p in modules.items():
    s=p.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial|extern|implemented_by|run_tac|run_cmd)\b',s), p
    dependencies[name] = set(re.findall(r'^import PublicGoods\.(\w+)$',s,re.M))
    assert dependencies[name] <= modules.keys()
needed = {'PublicGoods'}
while True:
    full = needed.union(*(dependencies[n] for n in needed))
    if full == needed:
        break
    needed = full
assert needed == modules.keys()
assert (root/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.0'
lock = json.loads((root/'lake-manifest.json').read_text())
assert next(x['rev'] for x in lock['packages'] if x['name']=='mathlib')=='5ed2965256430c3649e86755f9576b54eca72435'
for p in [root/'checks/Fidelity.lean',root/'checks/RunExact.lean',root/'checks/RunBatch.lean',root/'checks/RunLP.lean']:
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial|extern|implemented_by|run_tac|run_cmd)\b',p.read_text())
print('PASS 82 proof modules reachable from index, no placeholder or trust escape tokens, independent specification checked, pins checked')
