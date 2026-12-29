"""Verify release bytes, module graph and source references. Rerun proof checks separately."""
import csv, hashlib, json, re, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
audit=root/'audit'
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify_manifest():
    known=set()
    for row in (root/'SHA256SUMS').read_text().splitlines():
        d,f=row.split('  ',1)
        p=root/f
        assert p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root)
        assert f not in known and digest(p)==d,f
        known.add(f)
    assert all(p.relative_to(root).as_posix() in known for p in root.rglob('*.lean')
        if not any(k in p.parts for k in ('.git','.lake')))
    return len(known)
def project():
    modules={}
    for top in ('LocalError','SourceAudit'):
        for f in [root/(top+'.lean'),*sorted((root/top).glob('*.lean'))]:
            name='.'.join(f.relative_to(root).with_suffix('').parts)
            text=f.read_text()
            assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|extern|partial|run_cmd|set_option|macro|elab|opaque|postulate)\b',text),name
            modules[name]=re.findall(r'^import (\S+)\s*$',text,re.M)
    reached=set()
    def visit(m):
        if m in reached:return
        reached.add(m)
        for i in modules[m]:
            if not i.startswith('Mathlib.'):visit(i)
    visit('SourceAudit')
    visit('SourceAudit.Roots')
    assert reached==set(modules),set(modules)-reached
    return modules
def parse(index):
    names={}
    summaries=[]
    for row in index.read_text().splitlines():
        if row.startswith('# '):
            summaries.append(row)
            continue
        n,m,t=row.split()
        assert n not in names and t in ('true','false'),row
        names[n]=(m,t)
    for top in ('LocalError','SourceAudit'):
        count=sum(1 for m,t in names.values() if m.split('.')[0]==top)
        ms=sum(1 for m in modules if m.split('.')[0]==top)
        assert f'# {top} {ms} modules {count} declarations passed' in summaries
    assert all(m in modules for m,t in names.values())
    assert sum(m.startswith('LocalError') for m,t in names.values())==2452
    return names
def ledger(names):
    seen=[]
    links=[]
    rows=0
    for l in (audit/'LEDGER.md').read_text().splitlines():
        if not re.match(r'^\| \d',l):continue
        parts=[t.strip() for t in l.split('|')]
        assert len(parts)==6,l
        first,last=map(int,parts[1].split('–'))
        assert first<=last and parts[2] in ['Context','Direct','Repair','Variant']
        seen.extend(range(first,last+1))
        rows+=1
        if parts[4]=='—':
            assert parts[2]=='Context'
            continue
        for d in parts[4].split(', '):
            matches=[n for n in names if n==d or n.endswith('.'+d)]
            assert len(matches)==1,(d,matches)
            links.append((parts[1],matches[0],*names[matches[0]]))
    assert seen==list(range(1305))
    print(rows,'consecutive line ranges,',len(links),'references,',len(set(x[1] for x in links)),'distinct symbols')
    return 'lines\tdeclaration\tmodule\ttheorem\n'+''.join('\t'.join(row)+'\n' for row in links)
modules=project()
with (audit/'proof-objects.tsv').open() as f:
    objects=list(csv.DictReader(f,delimiter='\t'))
assert len(objects)==len(modules)==184 and {r['module'] for r in objects}==set(modules)
for r in objects:
    p=root/(r['module'].replace('.','/')+'.lean')
    assert digest(p)==r['source_sha256'] and re.fullmatch('[a-f0-9]{64}',r['object_sha256'])
for folder,log,prefix in [('audit','individual','SourceAudit'),('verification','full-modules','LocalError')]:
    lines=(root/folder/(log+'.log')).read_text().splitlines()
    replayed=[x.split()[1] for x in lines if x.startswith('replaying ')]
    assert sorted(replayed)==sorted(n for n in modules if n.split('.')[0]==prefix)
assert (audit/'fresh.log').read_text().splitlines()==[
    'replaying SourceAudit with --fresh','Complete fresh replay passed.',
    'replaying SourceAudit.Roots with --fresh','Root purchases fresh replay passed.']
assert (audit/'axioms.log').read_text().splitlines()==[
    '# LocalError 178 modules 2452 declarations passed','# SourceAudit 6 modules 48 declarations passed']
assert len((root/'verification/contract.log').read_text().splitlines())==47
paper=json.loads((root/'docs/source-digests.json').read_text())
assert paper['stamp']=='arXiv:2103.09731v2' and paper['view_lines']==1305
assert len(paper['sections'])==19 and paper['view_sha256']=='24477400ec413f638ba167e4e562fe131490cbed5fc83dc3d08a7f6a5d9f6ab5'

if len(sys.argv)>1:
    names=parse(Path(sys.argv[1]))
    text=ledger(names)
    with (root/'verification/crosswalk.tsv').open() as f:
        old=list(csv.DictReader(f,delimiter='\t'))
    assert len(old)==270
    for r in old:assert names[r['declaration']]==(r['module'],r['theorem'])
    print(len(modules),'modules,',len(names),'declarations, all 270 predecessor references matched')
    if sys.argv[2:]==['--record']:
        (audit/'support.tsv').write_text(text)
    else:assert text==(audit/'support.tsv').read_text()
else:
    print(verify_manifest(),'SHA-256 entries and',len(modules),'proof modules verified')
