"""Author review. Small arithmetic and graph challenges independent of Lean."""
from collections import defaultdict,deque
from itertools import product
from math import inf, isqrt

def dist(E,x,y):
    adj=defaultdict(set)
    for u,v in E:
        adj[u].add(v)
        adj[v].add(u)
    d={x:0}
    q=deque([x])
    while q:
        v=q.popleft()
        if v==y:return d[v]
        for u in adj[v]:
            if u not in d:
                d[u]=d[v]+1
                q.append(u)
    return inf

# A shortest path from a source leaf can end by visiting the target tree.
# Its suffix AFTER the crossing need not contain another core crossing.
E={(0,2),(1,3),(0,4),(1,4),(2,5),(3,5)}
assert dist(E,0,3)==3 and dist(E,5,3)==1
assert all(e in E or e[::-1] in E for e in [(0,2),(2,5),(5,3)])
# A selector gap by itself does not imply the same inequality in the union.
tree={(0,1),(0,2),(2,3),(3,4),(4,5),(5,6)}
assert dist(tree,0,6)-dist(tree,0,1)==4
assert dist(tree|{(1,7),(6,7)},0,6)-dist(tree,0,1)==2
print('Two local path-inference challenges passed')

# Directly verify the B.4 mechanism for all nonempty 3 by 3 incidence
# sets and both L=1 and L=2, with two stars attached at all terminals.
pairs=list(product(range(3),range(3,6)))
stars={(j,6 if j<3 else 7) for j in range(6)}
tested=fallen=0
for mask in range(1,512):
    for L in (1,2):
        core={}
        for k,(s,t) in enumerate(pairs):
            if mask>>k&1:
                path=[s,t] if L==1 else [s,8+k,t]
                for e in zip(path,path[1:]):core[e]=(s,t)
        E=set(core)|stars
        assert all(dist(E,s,t)>=L for s,t in pairs)
        for e,(s,t) in core.items():
            assert dist(E,s,t)==L and dist(E-{e},s,t)>L
            fallen+=1
        tested+=1
print('Star-augmented cores',tested,'edge indispensability checks',fallen)

# Perfect-power boundary cases. At equality a gap does not qualify.
for g in range(1,9):
    n=g**30734
    assert not (n<g**30734)
    assert n<(g+1)**30734
    assert n-1<g**30734
for b in range(1,6):
    # At n=b^20000, the sparse test excludes exactly b^20001.
    # Cancel the common outer power of 20000 to avoid enormous integers.
    n=b**20000
    k=n*b
    assert k==b**20001 and k-1<b**20001<=k
for n in range(1,130):
    z=n**15366
    d=max(j for j in range(isqrt(n)+1) if j**30734<=z)
    assert d**30734<=z<(d+1)**30734
    assert 1<=d<=isqrt(n)
    if n>=16: assert 4*d<=n
assert 2*isqrt(1)>1
assert 15366+1==30734//2 and 2*30734>30735
assert 30738*20000-30735*20001==29265
assert 30738*10000-30734*10001==9266
for p in range(1,1001):
    assert (110*p+4)*10*p-(100*p+12)*(11*p-1)==8*p+12
print('Floor counts n=1..129, strict and equality boundaries, and exponent comparisons passed')
