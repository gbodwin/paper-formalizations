"""Verify the source-ledger mapping and the complete project import set."""
from pathlib import Path
from hashlib import sha256
import re,json,tomllib
ledger=json.loads(Path('ORIGINS.json').read_text())
assert ledger['archives']['polynomial-vft-2007.08401v3-freeze-lean.zip']=='6be329d60eaba7ed0bdea2591fe7b91ed544f88492f0ca0d8db48e00e73d404d'
orig=ledger['file_sha256_and_origin']
for name,(sha,a) in orig.items():
    assert sha256(Path(name).read_bytes()).hexdigest()==sha,name
    assert a in ledger['archives'] or a=='weighted'
lake=tomllib.loads(Path('lakefile.toml').read_text())
lock=json.loads(Path('lake-manifest.json').read_text())
assert lake['defaultTargets']==['Release']
assert lake['require'][0]['rev']==next(p['rev'] for p in lock['packages'] if p['name']=='mathlib')=='5ed2965256430c3649e86755f9576b54eca72435'
modules={s[:-5].replace('/','.') for s in orig if s.endswith('.lean') and not s.startswith('vendor/')}
projects={m.split('.')[0] for m in modules}
assert len(modules)==177
assert projects|{'Architect','PrimeNumberTheoremAnd','Release'}=={l['name'] for l in lake['lean_lib']}
seen=set()
pending=['Release']
while pending:
    m=pending.pop()
    if m in seen:continue
    seen.add(m)
    s=Path(m.replace('.','/')+'.lean').read_text()
    assert not re.search(r'\b(?:axiom|sorry|admit|unsafe|partial|native_decide|implemented_by|extern|opaque|sorryAx|run_cmd|elab|macro|syntax|sorry_using)\b',s),m
    for opt in re.findall(r'^set_option .*',s,re.M):
        assert opt.startswith(('set_option maxHeartbeats ','set_option exponentiation.threshold ','set_option maxRecDepth ')) or (m=='VFTSpanners.Moore' and opt=='set_option backward.isDefEq.respectTransparency.types false'),m
    pending.extend(d for d in re.findall(r'^import ([\w.]+)',s,re.M) if d.split('.')[0] in projects)
assert seen==modules|{'Release'}
assert len([s for s in orig if s.startswith('vendor/') and s.endswith('.lean')])==23
for p in Path('vendor/PNT').rglob('*.lean'):
    s=p.read_text()
    if p.name=='AdditiveCombination.lean':
        assert 'axiom qc : ℚ\naxiom hqc : qc = 2*qc' in s
        s=s.replace('axiom qc : ℚ\naxiom hqc : qc = 2*qc','')
    assert not re.search(r'\b(?:axiom|sorry|sorry_using|admit|native_decide|sorryAx)\b',s)
print('PASS 177 project modules, complete umbrella, source origins, toolchain manifest and proof token audit')
print('PASS 23 vendored modules checked by digest, PNT proof scan excludes one documented tactic example')
