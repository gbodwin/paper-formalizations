"""Check that the source index, imports, audit, hashes, and crosswalk cover the same snapshot."""
import hashlib, re, json
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
src={p.stem:p for p in Path('SparseV1').glob('*.lean')}
src['SparseV1']=Path('SparseV1.lean')
seen=set()
def walk(n):
 if n in seen:return
 seen.add(n)
 for m in re.findall(r'^import SparseV1\.(\w+)',src[n].read_text(),re.M):
    walk(m)
walk('SparseV1')
assert seen==set(src)
table=json.load(open('docs/crosswalk.json'))
for row in table:
 p=Path(row['file'])
 assert p==src[row['module']] and sha(p)==row['sha256']
 assert row['declaration'] in p.read_text().splitlines()[int(row['line'])-1]
 assert 1<=int(row['page'])<=12
first=Path('receipts/check.log').read_text()
assert 'PASS fresh kernel replay' in first and 'PASS all defining modules' in first
for n in sorted(src):
 mod='SparseV1.'+n if n!='SparseV1' else 'SparseV1'
 assert ('replaying '+mod) in first.splitlines() or 'replaying '+mod+' with --fresh' in first.splitlines()
assert len(re.findall('^replaying SparseV1',first,re.M))==len(src)
assert 'Build completed successfully' in first
assert not re.search(r'^(error|warning|failed)',first,re.I|re.M)
assert 'Axiom audit passed: 786 declarations' in first
for lab in ['first_tradeoff','emulator_tradeoff','second_tradeoff','Original.lemma_three',
            'Original.first_printed','Original.lemma_four','Original.sampling','Original.remainder_family',
            'Original.algorithm_four','Original.emulator_size','Original.spanner_size','Original.flexible_error',
            'Rail.family','Rail.parameters','Rail.run','Rail.continuations','Rail.loss','Rail.coherent','corrected']:
 assert "'SparseV1."+lab+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in first
p=Path('.lake/build/lib/lean')
lib=[p/source.with_suffix('.olean') for source in src.values()]
assert set(p.rglob('*.olean'))==set(lib)
Path('receipts/oleans.sha256').write_text(''.join(sha(path)+'  '+str(path)+'\n' for path in sorted(lib)))
print(len(seen),'Lean files in root closure,',len(table),'crosswalk anchors,',len(lib),'kernel object hashes')
assert Path('receipts/contracts.log').read_text().strip().endswith('PASS')
assert Path('receipts/unpacked.log').read_text().strip().endswith('PASS')
matches=Path('receipts/reproducibility.log').read_text().splitlines()
assert len(matches)==len(lib) and set(matches)=={'MATCH '+str(f) for f in lib}
print('PASS')
