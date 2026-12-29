"""Validate ledger keys, retained v3 statement locations and Lean anchors."""
import re,hashlib,sys
from pathlib import Path
d=Path(__file__).resolve().parents[1]
def rows():
    return [tuple(f.strip() for f in line.strip('|').split('|')) for line in
        (d/'COVERAGE.md').read_text().splitlines() if line.startswith('| ') and not line.startswith('| Item')]
def check(source=None):
    expected={f'{k} {i}' for k,n in [('Definition',4),('Theorem',15),('Lemma',5),('Claim',2),('Algorithm',2)]
                for i in range(1,n+1)}|{'Figure 1','Page 4'}
    ledger=rows()
    assert len(ledger)==len(expected) and {row[0] for row in ledger}==expected
    lean={p.name:p for p in d.rglob('*.lean')}
    hits=0
    if source:
        data=Path(source).read_bytes()
        assert hashlib.sha256(data).hexdigest()=='34429f0939c0c589c6a3a0273d3703f279a3b4915317c96c5433a23486b7350c'
        lines=data.decode().splitlines()
        assert all(l.startswith(f'L{i}@P') for i,l in enumerate(lines))
    for key,span,notes in ledger:
        if source:
            starts=[tuple(map(int,x.split('–'))) for x in span.split(', ')]
            assert all(0<=a<=b<len(lines) for a,b in starts)
            name=key if key!='Page 4' else 'The most important consequence'
            assert name in lines[starts[0][0]],(name,span)
        anchors=re.findall(r'(\w+\.lean)#(\w+)',notes)
        assert anchors or key in {'Theorem 7','Theorem 12'}
        for file,decl in anchors:
            p=lean[file]
            found=[j for j,l in enumerate(p.read_text().splitlines(),1)
                   if re.search(r'\b(?:theorem|structure|def|lemma|abbrev) '+decl+r'(?:\s|$)',l)]
            assert len(found)==1,(key,file,decl,found)
            hits+=1
            print(key,span,p.relative_to(d),decl,found[0])
    print(len(ledger),'entries,',hits,'Lean anchors verified.', 'Source locations checked.' if source else 'Pass pinned extract to check source locations.')
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else None)
