"""Check the accompanying review against an unmodified 124R extraction.
Usage: python3 compare.py path/to/Unlayered-124R
"""
import hashlib, re, sys
from pathlib import Path

root = Path(sys.argv[1])
here = Path(__file__).resolve().parent
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(root/'SHA256SUMS')=='5dfdde00367708147e1639aa2d84aa919a5f70309f498ce844c63db36f229522'
for row in (root/'SHA256SUMS').read_text().splitlines():
    h, name=row.split(maxsplit=1)
    assert digest(root/name)==h, name
assert digest(root/'evidence/source.sha256')=='251f36b854ba56affea8a1a41246e5adad2406d791ce6848114ae6ded293bc0c'
print('124R project and proof manifest verified.')
orig=(root/'evidence/verify.log').read_text()
def parse(log):
    result={}
    for m,n,a in re.findall(r'^(Unlayered\.\S+)  (\S+)  (\[[^\]]*\])$',log,re.M):
        assert (m,n) not in result
        axs=frozenset(re.findall(r'[\w.]+',a))
        assert axs <= {'propext','Quot.sound','Classical.choice'}
        result[(m,n)]=axs
    assert len(result)==1674
    assert 'Passed 2328 declarations including 1674 theorem declarations' in log
    return result
assert parse(orig)==parse((here/'new-audit.log').read_text())
print('All 1,674 theorem names and axiom sets in the rerun match the original audit.')
mods={'Unlayered.'+p.stem for p in (root/'Unlayered').glob('*.lean')}|{'Unlayered'}
assert len(mods)==125
for s in [orig,(here/'ordinary-replay.log').read_text()]:
    assert sorted(re.findall(r'^replaying (Unlayered(?:\.\w+)?)$',s,re.M))==sorted(mods)
    assert not re.search(r'(?mi)^(?:error:|warning:|✖|⚠)',s)
assert orig.rstrip().endswith('replaying Unlayered with --fresh\nKernel replay completed')
print('Both ordinary replay rosters match all 124 modules and the root. Original log includes completed fresh replay.')
for doc in ['notes/index.md','notes/additions.md']:
    refs=re.findall(r'\[([^\]]+)\]\(\.\./(Unlayered/\w+.lean)#L(\d+)\)',(root/doc).read_text())
    assert refs
    for label,file,num in refs:
        source=(root/file).read_text().splitlines()[int(num)-1]
        assert label.split('.')[-1] in source, (file,label,num)
    print(doc,len(refs),'source links point at the named declarations.')
rows=[r.split('\t') for r in (root/'evidence/dependencies.tsv').read_text().splitlines()]
aux='Unlayered.Stretch.ball._unsafe_rec'
assert [r[1] for r in rows if aux in r[2:]]==[aux]
assert not any(aux in p.read_text() for p in (root/'evidence').glob('closure*.txt'))
assert not any(aux in n for m,n in parse(orig))
print('The generated auxiliary filtered by Lean replay is outside all six closures and has no other project users.')
