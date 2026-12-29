"""Finite q=2 witness for the structure of the orbit reduction.
Checks the whole flag orbit and the specific local embedding. This does
not discharge a Lean hypothesis or extrapolate to a second field size.
"""
from collections import defaultdict,deque
from pathlib import Path
import sys
sys.dont_write_bytecode=True
import binary_octagon as B

def main():
    V=B.bits
    apex=V['a-4']
    basis=[V[k] for k in ('c-3','b-3','b-4','c-4')]
    def span(v):
        return tuple(sorted((v,apex,v^apex)))
    start=(span(basis[3]),apex)
    # The 0 vector is omitted in each subspace. Over GF(2) this is a
    # canonical representation of the one- and two-dimensional subspaces.
    flags={start}
    todo=[start]
    while todo:
        L,P=todo.pop()
        for g in B.gens:
            edge=(tuple(sorted(g(v) for v in L)),g(P))
            if edge not in flags:
                assert edge[1] in edge[0] and edge[0][0]^edge[0][1]==edge[0][2]
                flags.add(edge)
                todo.append(edge)
                assert len(flags)<=8775
    left=defaultdict(set)
    right=defaultdict(set)
    for d,p in flags:
        left[d].add(p)
        right[p].add(d)
    li={x:i for i,x in enumerate(sorted(left))}
    ri={x:i for i,x in enumerate(sorted(right))}
    table={tuple(map(int,row.split())) for row in Path(__file__).with_name('octagon2.edges').read_text().splitlines()}
    assert {(li[d],ri[p]) for d,p in flags}==table
    assert (len(left),len(right),len(flags))==(2925,1755,8775)
    # Use theta=id in the binary chart, and test both closure conditions.
    rays=[basis[3]]
    for x in range(2):
        for y in range(2):
            z=x^(x&y)^y
            rays.append(basis[0]^(x*basis[1])^(y*basis[2])^(z*basis[3]))
    pencil=list(map(span,rays))
    labels=[apex]+[v^(a*apex) for v in rays for a in range(2)]
    assert len(set(labels))==11 and len(set(pencil))==5
    assert right[apex]==set(pencil)
    for i,d in enumerate(pencil):
        assert left[d]=={apex,rays[i],apex^rays[i]}
        for j,p in enumerate(labels):
            assert ((d,p) in flags)==(j==0 or i==(j-1)//2)
    # One dual point root, matching the premise of flags_order.
    root=pencil[0]
    dist={root:0}
    todo=deque([root])
    while todo:
        u=todo.popleft()
        adj=left[u] if isinstance(u,tuple) else right[u]
        for v in adj:
            if v not in dist:
                dist[v]=dist[u]+1
                todo.append(v)
    assert len(dist)==4680 and max(dist.values())==8
    for u,d in dist.items():
        is_left=isinstance(u,tuple)
        assert d%2==(0 if is_left else 1)
        adj=left[u] if is_left else right[u]
        assert all(abs(dist[v]-d)==1 for v in adj)
        if 0<d<8:assert sum(dist[v]<d for v in adj)==1
    print('PASS q=2 diagonal orbit regenerates 8775 flags from one flag')
    print('PASS 5 lines, 11 points, 55 chart relations and both closure conditions')
    print('PASS rooted distance labels on 4680 vertices at the distinguished generator')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
