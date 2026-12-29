"""Bounded independent sourcewise check. Queue BFS constructs, Floyd-Warshall tests.
Use all vertices for each saturated sample, and the first vertex as source.
Exhaust all loopless directed graphs on four and undirected graphs on five vertices.
"""
from itertools import permutations, combinations, chain
from collections import deque

def build(G,n,sym):
    H=set()
    for t in range(n):
        R=set(G)
        sources={0}
        for _ in range(3): # f=2
            hop={t:None}
            queue=deque([t])
            while queue:
                y=queue.popleft()
                for x in range(n):
                    if x not in hop and (x,y) in R:
                        queue.append(x)
                        hop[x]=y
            T=set()
            for s in sources:
                while s in hop and s!=t and s not in T:
                    T.add(s)
                    s=hop[s]
            E={(x,t) for x in T if (x,t) in R}
            H.update(E)
            R={(x,y) for x,y in R-E if x!=t and y not in T}
            sources=set(range(n))
    if sym: H.update({(y,x) for x,y in H})
    assert H<=G
    return H

def row(G,n,F,sym):
    V=range(n)
    failed=set(F)
    if sym: failed.update({(y,x) for x,y in F})
    dist=[[0 if x==y else n for y in V] for x in V]
    for x,y in G-failed:
        if (x,x) not in failed and (y,y) not in failed:
            dist[x][y]=1
    for k in V:
        for i in V:
            if dist[i][k]>=n: continue
            for j in V:
                a=dist[i][k]+dist[k][j]
                if a<dist[i][j]: dist[i][j]=a
    return dist[0]

for n,sym in [(4,False),(5,True)]:
    pool=list((combinations if sym else permutations)(range(n),2))
    checks=0
    for mask in range(1<<len(pool)):
        E={xy for i,xy in enumerate(pool) if mask>>i&1}
        G=(E|{(y,x) for x,y in E}) if sym else E
        H=build(G,n,sym)
        options=sorted(E|{(x,x) for x in range(n)})
        for F in chain.from_iterable(combinations(options,k) for k in range(3)):
            assert row(H,n,F,sym)==row(G,n,F,sym)
            checks+=1
    print('Sourcewise fault scenarios verified',n,sym,checks,flush=True)
