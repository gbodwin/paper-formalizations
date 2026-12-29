"""Independent all-edge shortest bypass test on the archived incidence table."""
from pathlib import Path
import hashlib

raw=Path(__file__).with_name('octagon2.edges').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='275549d269bd952e8cf18282cc9a202b8265f0d149f00be47b4cb9282b27a59c'
edges=[tuple(map(int,row.split())) for row in raw.splitlines()]
assert len(edges)==len(set(edges))==8775
adj=[[] for _ in range(4680)]
for i,j in edges:
    assert 0<=i<2925 and 0<=j<1755
    adj[i].append(2925+j)
    adj[2925+j].append(i)
assert [len(row) for row in adj]==[3]*2925+[5]*1755
def layers(root):
    seen={root}
    fringe={root}
    counts=[]
    while fringe:
        counts.append(len(fringe))
        fringe={y for x in fringe for y in adj[x]}-seen
        seen.update(fringe)
    assert len(seen)==4680
    return counts
def alternate(s,t):
    # Grow a ball of radius seven at each endpoint after removing the incidence.
    # Every remaining path has odd length. Disjoint balls exclude lengths <=13.
    def ball(x,y):
        fringe={x}
        seen={x}
        for i in range(7):
            fringe={z for u in fringe for z in adj[u]}-seen
            if i==0:fringe.discard(y)
            seen.update(fringe)
        return seen,fringe
    a,p=ball(s,t)
    b,q=ball(t,s)
    assert a.isdisjoint(b)
    assert any(v in q for u in p for v in adj[u])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for i,j in edges:alternate(i,2925+j)
    print('PASS all',len(edges),'deleted-edge distances are exactly 15')
    print('Point root',layers(0))
    print('Line root',layers(2925))
