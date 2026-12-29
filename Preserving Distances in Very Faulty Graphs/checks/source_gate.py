"""Independent small-case tests of the scope addendum, with no external inputs."""
from itertools import combinations, product, permutations
from heapq import heappush, heappop
from math import inf, isqrt

def paths(G,s,banned=None):
    # minimize (cost, hops, common edge tie weight), then retain the path
    best={}
    q=[(0,0,0,(s,))]
    while q:
        d,h,a,P=heappop(q)
        x=P[-1]
        if x in best or x==banned: continue
        best[x]=(d,P)
        for y,w,z in G[x]:
            if y not in best and y!=banned:
                heappush(q,(d+w,h+1,a+z,P+(y,)))
    return best

def arcs(G,allowed):
    return [[(v,w,z) for v,w,z in G[u] if z in allowed] for u in range(len(G))]

def labels(G,P):
    return {z for x,y in zip(P,P[1:]) for v,w,z in G[x] if v==y}

def pair_test(n,weights):
    graphs=pairs=checks=interiors=0
    ed=list(combinations(range(n),2))
    for ws in product(weights,repeat=len(ed)):
        graphs+=1
        G=[[] for _ in range(n)]
        for i,((x,y),w) in enumerate(zip(ed,ws)):
            if w!=None:
                G[x].append((y,w,1<<i))
                G[y].append((x,w,1<<i))
        base=[paths(G,i) for i in range(n)]
        for s,t in ed:
            if t not in base[s]: continue
            pairs+=1
            P=base[s][t][1]
            assert base[t][s][1]==P[::-1]
            keep=set()
            for r in [s,t]:
                for _,X in base[r].values(): keep.update(labels(G,X))
            charged=set()
            queries=[]
            for x in P[1:-1]:
                best=paths(G,s,x)
                if t not in best: continue
                val,Q=best[t]
                j=next(i for i,y in enumerate(Q) if x not in base[t][y][1])
                i=max(i for i,y in enumerate(Q[:j]) if x not in base[s][y][1])
                interior=set(Q[i+1:j])
                assert not charged.intersection(interior)
                charged.update(interior)
                interiors+=len(interior)
                keep.update(labels(G,Q[i:j+1]))
                queries.append((x,val))
            assert len(keep)<=4*n-4
            H=arcs(G,keep)
            for x,d in queries:
                assert paths(H,s,x)[t][0]==d
                checks+=1
    print('undirected',n,graphs,'graphs',pairs,'connected pairs',checks,'finite internal replacements',interiors,'interior charges')

def split_test(n):
    ed=list(permutations(range(n),2))
    cases=0
    for ws in product([None,0,1],repeat=len(ed)):
        G=[[] for i in range(n)]
        H=[[] for i in range(2*n)]
        for i,((u,v),w) in enumerate(zip(ed,ws)):
            if w!=None:
                G[u].append((v,w,1<<i))
                H[2*u+1].append((2*v,w,1<<i))
        for x in range(n):
            for i in range(n):
                H[2*i]=[(2*i+1,0,1<<(len(ed)+i))] if i!=x else []
            for s,t in permutations(set(range(n))-{x},2):
                assert paths(G,s,x).get(t,[inf])[0]==paths(H,2*s,).get(2*t+1,[inf])[0]
                cases+=1
    print('directed split',n,cases,'queries')
def bad_tape():
    # Two internally disjoint routes of lengths ell,ell+1. f=1, c=2.
    ell=2**18
    n=2*ell+1
    L=isqrt(n)
    threshold=L//2
    k=n.bit_length()*3 + n.bit_length()*3+3
    draws=(n//threshold+1)*k
    assert threshold<ell and draws<ell-1 and n<=2*n
    assert (L**2<=n<(L+1)**2)
    print('sourcewise example',n,'vertices',L,'scale',threshold,'threshold',k,'trials',draws,'unsaturated draws')
if __name__=='__main__':
    bad_tape()
    split_test(3)
    pair_test(4,[None,0,1,2])
    pair_test(5,[None,0,1])
