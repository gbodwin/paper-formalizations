"""Independent Dijkstra, table and exponent checks. Run with Python 3."""
from itertools import product
from heapq import heappush, heappop
from math import inf

def shortest(n, edges, fail, directed, capture=False):
    adj = [[] for _ in range(n)]
    for (u,v),cost in edges.items():
        if (u,v) in fail:
            continue
        adj[u].append((v,cost,(u,v)))
        if not directed:
            adj[v].append((u,cost,(u,v)))
    q=[(0,0)]
    dist=[0]+[inf]*(n-1)
    tree={}
    while q:
        d,u=heappop(q)
        if d!=dist[u]:
            continue
        for v,w,e in adj[u]:
            if d+w<dist[v]:
                dist[v]=d+w
                tree[v]=e
                heappush(q,(d+w,v))
    return (dist,tree) if capture else dist

probes=omissions=instances=0
for directed,two in product(range(2),repeat=2):
    for k,radix in [(1,4),(2,3),(3,2)]:
        n=2*k+1
        def right(j):
            return (k+j+1,k+j) if directed else (k+j,k+j+1)
        positions=list(product(range(k),range(k if two else 1)))
        outputs=set()
        for word in product(range(radix),repeat=len(positions)):
            table=dict(zip(positions,word))
            edges={(i,i+1):0 for i in range(k-1)}
            if two:
                edges.update({right(j):0 for j in range(k-1)})
            for i,j in product(range(k),repeat=2):
                edges[i,k+j]=radix*(6*k-i-j)+table[i,j if two else 0]
            answers=[]
            for i,j in positions:
                F={(i,i+1)} if i+1<k else set()
                if two and j+1<k:
                    F.add(right(j))
                assert F<=edges.keys() and len(F)<=1+two
                a=shortest(n,edges,F,directed)[k]
                assert a==radix*(6*k-i-j)+table[i,j]
                answers.append(a)
                probes+=1
                if two:
                    assert shortest(n,edges,F|{(i,k+j)},directed)[k]>a
                    omissions+=1
            outputs.add(tuple(answers))
            instances+=1
        assert len(outputs)==radix**len(positions)
print(instances,'radix instances,',probes,'legal queries,',omissions,'indispensable crossings')

cases=0
for directed,n in [(False,4),(True,3)]:
    possible=list((x,y) for x,y in product(range(n),repeat=2) if x!=y and (directed or x<y))
    for vals in product([None,0,1,3],repeat=len(possible)):
        edges={e:w for e,w in zip(possible,vals) if w is not None}
        base,tree=shortest(n,edges,set(),directed,True)
        overrides={e:shortest(n,edges,{e},directed) for e in tree.values()}
        assert len(overrides)<n
        for e in possible:
            assert shortest(n,edges,{e},directed)==overrides.get(e,base)
            cases+=1
print(cases,'one-fault table queries including absent arcs')
samples=0
for r in range(1,45):
    for p in range(1,2*r+1):
        h=2*r//p
        for f in range((4*r+p-1)//p,4*r+20):
            q=f//(2*h)
            assert q and 2*h*q<=f and (2*r-p)*(h+1)<2*h*r and p*f<=8*r*q
            samples+=1
print(samples,'rational-loss budgets')
