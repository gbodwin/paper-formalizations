"""Finite regressions for the additional unnumbered claims, without proof assumptions."""
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from functools import lru_cache

def check(n, costs):
    V=range(n)
    edges=list(combinations(V,2))
    idx={e:i for i,e in enumerate(edges)}
    def eno(u,v):return idx[tuple(sorted((u,v)))]
    def trace(path):return [eno(u,v) for u,v in zip(path,path[1:])]
    def order(path):
        seq=trace(path)
        return (sum(costs[i] for i in seq),sum(2**i for i in seq))
    @lru_cache(None)
    def paths(u,v,mask):
        if u==v:return ((v,),)
        return tuple((u,)+p for w in V if not (1<<w)&mask and costs[eno(u,w)]
                     for p in paths(w,v,mask|(1<<w)))
    D={}
    for u,v in product(V,repeat=2):
        P=paths(u,v,1<<u)
        if P:
            p=min(P,key=order)
            D[u,v]=p
            tally['ordered_ties']+=sum(order(q)[0]==order(p)[0] for q in P)>1
    for (u,v),p in D.items():
        assert p==D[v,u][::-1]
        for i,j in combinations(range(len(p)),2):assert p[i:j+1]==D[p[i],p[j]]
    for x in V:
        to_x=[trace(p) for (s,t),p in D.items() if t==x]
        assert len(set(e for seq in to_x for e in seq))==len(to_x)-1<=n-1
        tally['root_sets']+=1
    if len(D)==n*n:
        trees=[]
        for T in combinations([i for i,c in enumerate(costs) if c],n-1):
            seen={0}
            for _ in V:
                for i in T:
                    if seen.intersection(edges[i]):seen.update(edges[i])
            if len(seen)==n:trees.append(tuple(costs[i] for i in T))
        if any(max(t,default=0)<=1 for t in trees):
            best=min(map(sum,trees))
            for t in trees:
                if sum(t)==best:
                    assert max(t,default=0)<=1
                    tally['optimal_trees_under_unit_seed']+=1
    tally['graphs']+=1

tally=Counter()
for n in range(1,5):
    for costs in product(range(4),repeat=n*(n-1)//2):check(n,costs)
for bits in product((0,1),repeat=4):
    if sum(bits)<=2:
        tally['keep']+=1
        tally['hit']+=any(bits[:2])
assert Fraction(tally['hit'],tally['keep'])==Fraction(7,11)<Fraction(3,4)
# Each tuple gives the improvements after set-off in half-units, including skipped steps.
for eps in (1,2,3):
    for W in (2,4):
        for ds in product(range(5),repeat=5):
            if sum(ds)>eps*W:continue
            for peaks in ([W]*5,[W+i for i in range(5)]):
                assert sum(2*d>=eps*w for d,w in zip(ds,peaks))<=2
                tally['histories']+=1
print(dict(sorted(tally.items())))
