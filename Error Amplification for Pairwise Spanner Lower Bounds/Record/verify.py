"""Check the integrated source, historical verification evidence and combined import audit."""
from pathlib import Path as P
from collections import Counter
from graphlib import TopologicalSorter
import hashlib,json,os,re,tomllib
if not __debug__: raise RuntimeError("Use Python with assertions enabled")
os.chdir(P(__file__).resolve().parents[1])
def sha(p):return hashlib.sha256(P(p).read_bytes()).hexdigest()
def read(p):return json.loads(P(p).read_text())
def declarations(s):
    matches=re.findall(r'^CHECK (\S+) (.+)$',s,re.M)
    assert len(matches)==len(set(matches))
    assert 'sorryAx' not in s and 'error:' not in s
    return set(matches)
manifest=read('Audit/manifest.json')
assert sha('Audit/manifest.json')=='4e3e272a25e1c9df0ba1a75af8828f395cbeb57db91fbfabc8d5629b05a4364d'
mods=manifest['proof_modules']
assert len(mods)==manifest['strict_builds']==manifest['replays_from_imports']==112
for f,h in manifest['evidence_sha256'].items():assert sha(f)==h,f
assert set(tomllib.loads(P('lakefile.toml').read_text())['lean_lib'][0]['roots'])==set(mods)
assert P('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.0'
assert next(x for x in read('lake-manifest.json')['packages'] if x['name']=='mathlib')['rev']=='5ed2965256430c3649e86755f9576b54eca72435'
proofs={str(p) for p in P('.').rglob('*.lean') if p.parts[0]!='Audit' and not any(x.startswith('.') for x in p.parts)}
assert proofs=={v['source'] for v in mods.values()}
deps={}
for m,v in mods.items():
    f=v['source']
    assert f==m.replace('.','/')+'.lean' and sha(f)==v['sha256'],m
    s=P(f).read_text()
    assert re.findall(r'^import ([\w.]+)',s,re.M)==v['imports'],m
    assert all(i in mods or i.startswith('Mathlib.') for i in v['imports'])
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler|sorryAx|elab|run_cmd|macro|opaque)\b',s),m
    deps[m]=[i for i in v['imports'] if i in mods]
assert set(TopologicalSorter(deps).static_order())==set(mods)
all_names=set()
for group,count,total in [('Core',110,1643),('Fraction',1,18),('Counts',1,35)]:
    d=P('Audit')/group
    orig=read(d/'manifest.json')
    assert orig['lean']==manifest['lean']
    names={m for m,v in mods.items() if v['group']==group}
    assert len(names)==count
    hashes=orig['source_sha256']|orig['evidence'] if group=='Core' else orig['sha256']
    for path,h in hashes.items():
        actual=d/path[6:] if path.startswith('Audit/') else P(path)
        assert sha(actual)==h,path
    assert {mods[m]['source'] for m in names}==set(hashes)&proofs
    strict=(d/'strict.log').read_text()
    replay=(d/'kernel.log').read_text()
    for s in (strict,replay):
        assert Counter(re.findall(r'^PASS (.+)$',s,re.M))==Counter(names)
        assert s.count('-DautoImplicit=false -DwarningAsError=true')==count
        assert 'error:' not in s
    for m in names:
        p=m.replace('.','/')
        assert f'-o <fresh>/{p}.olean {p}.lean' in strict
    if group=='Core':
        assert set(orig['strict_fresh_build_and_replay_from_imports'])==names
        for m in names:
            assert mods[m]['imports']==orig['imports'][m]
            assert f'<fresh>/{m}Replay.lean\nPASS {m}\n' in replay
            assert all(strict.index('PASS '+x+'\n')<strict.index('PASS '+m+'\n') for x in deps[m])
        assert orig['recursive_audit_declarations']==total
    else:
        assert orig['recursive_audit']==total and orig['module'] in names
        assert 'replayFromImports `'+orig['module'] in (d/'Replay.lean').read_text()
    s=(d/('audit.log' if group=='Core' else 'axioms.log')).read_text()
    checked=declarations(s)
    assert len(checked)==total and {k for k,_ in checked}<=names and not checked & all_names
    all_names.update(checked)
combined=P('Audit/combined.log').read_text()
assert declarations(combined)==all_names and len(all_names)==manifest['recursive_declarations']==1696
assert 'Allowed [propext, Classical.choice, Quot.sound]' in combined
assert Counter({m:int(n) for m,n in re.findall(r'^MODULE (\S+) (\d+)$',combined,re.M)})==Counter(m for m,_ in all_names)
assert set(re.findall(r'^MODULE (\S+) \d+$',combined,re.M))==set(mods)
rows=read('Record/crosswalk.json')
links=[x for r in rows for x in r['links']]
assert len(rows)==manifest['ledger_entries']==60 and len(links)==manifest['ledger_links']==448
for l in links:
    assert l['file'] in proofs and l['line']>0
    assert l['declaration'] in P(l['file']).read_text().splitlines()[l['line']-1],l
a,b=read('source.json'),read('Record/index.json')
assert a['doi']=='10.1137/1.9781611974331.ch60' and a['source']==b['source']
assert read('Record/page851.json')['source_index']==b
assert read('Record/lineage.json')['source_B_sha256']==b['secondary_text_sha256']
for path in P('.').glob('*.md'):
    for dest in re.findall(r'\]\(([^)]+)\)',path.read_text()):
        assert dest.startswith('https://') or P(dest).exists(),(path,dest)
print('PASS',len(mods),'modules,',len(all_names),'declarations,',len(rows),'entries,',len(links),'anchors')
