"""Independent finite checks with a concrete endpoint-list code."""
from itertools import combinations
from math import inf
from functools import lru_cache
def subsets(S,maxsize=None):
    for j in range((len(S) if maxsize is None else min(maxsize,len(S)))+1):
        for x in combinations(sorted(S),j): yield frozenset(x)
def width(n): return max(1,(max(1,n)-1).bit_length())
def pack(n,H):
    return ''.join(format(x,'0%db'%width(n)) for e in sorted(H) for x in e)
def unpack(n,w):
    b=width(n)
    assert not len(w)%(2*b)
    return frozenset((int(w[i:i+b],2),int(w[i+b:i+2*b],2)) for i in range(0,len(w),2*b))
@lru_cache(None)
def distances(n,G,U,F):
    m=[[inf]*n for _ in range(n)]
    for x in set(range(n))-U:m[x][x]=0
    for x,y in G-F:
        if {x,y}.isdisjoint(U):m[x][y]=m[y][x]=1
    for k in range(n):
        for x in range(n):
            for y in range(n):m[x][y]=min(m[x][y],m[x][k]+m[k][y])
    return sum(m,[])
encodings=pairs=accepted=strict=omitted=queries=0
for n in range(5):
    for G in subsets(set(combinations(range(n),2))):
        assert unpack(n,pack(n,G))==G
        assert len(pack(n,G))==len(G)*2*width(n)
        encodings+=1
        for H in subsets(G):
            code=pack(n,H)
            for edge in (False,True):
                for budget in (0,1,2,7):
                    pairs+=1
                    legal=[(frozenset(),F) if edge else (F,frozenset()) for F in subsets(G if edge else range(n),budget)]
                    if not all(y<=3*x for U,F in legal for x,y in zip(distances(n,G,U,F),distances(n,H,U,F))):continue
                    accepted+=1
                    strict+=int(H!=G)
                    for U,F in legal:
                        omitted+=int(not F<=H)
                        for x,y in zip(distances(n,G,U,F),distances(n,unpack(n,code),U,F)):
                            assert x<=y<=3*x
                            queries+=1
assert strict and omitted
print('graphs',encodings,'mode-budget pairs',pairs,'spanners',accepted,'proper',strict,'queries',queries,'failure sets containing omitted edges',omitted)
codes={pack(8,H) for H in combinations(combinations(range(8),2),2)}
assert len(codes)==378 and all(len(c)==12 for c in codes)
print('two-edge graphs at n=8',len(codes),'strings up to six bits',sum(2**i for i in range(7)))
