"""Check exact values (including infinity) via an independent product graph.
All statuses on the edges of K4, plus a loop and parallel-edge family.
No assumption of shortestness or budget is needed for the base-fault test.
"""
from heapq import heappop, heappush
from itertools import combinations, product
from math import inf

def audit(edges,weights):
    V=range(4)
    checked=extra=unreachable=outside=0
    for status in product(range(3),repeat=len(edges)):
        F={i for i,t in enumerate(status) if t==2}
        if not F: continue
        active={i for i,t in enumerate(status) if t}
        graph=[[] for _ in V]
        for i in active:
            u,v=edges[i]
            graph[u].append((v,i))
            graph[v].append((u,i))
        def floyd(deleted):
            m=[[0 if i==j else inf for j in V] for i in V]
            for i in active-deleted:
                u,v=edges[i]
                m[u][v]=m[v][u]=min(weights[i],m[u][v])
            for k,i,j in product(V,repeat=3):
                m[i][j]=min(m[i][j],m[i][k]+m[k][j])
            return m
        c=floyd(F)
        g=floyd(set())
        for x,b,e in product(V,F,active):
            # Product graph states remember seeing b as first F-edge,
            # and seeing e at any time. Neither order is preselected.
            q=[(0,x,False,False)]
            dist={}
            while q:
                d,i,seen,hit=heappop(q)
                if (i,seen,hit) in dist: continue
                dist[i,seen,hit]=d
                for j,a in graph[i]:
                    if not seen and a in F and a!=b: continue
                    heappush(q,(d+weights[a],j,seen or a==b,hit or a==e))
            for y in V:
                orient=lambda a:(edges[a],edges[a][::-1])
                if b==e:
                    ans=min(c[x][u]+weights[b]+g[v][y] for u,v in orient(b))
                else:
                    ans=min(c[x][u]+weights[b]+g[v][z]+weights[e]+g[t][y]
                            for u,v in orient(b) for z,t in orient(e))
                    if e not in F:
                        outside+=1
                        before=min(c[x][z]+weights[e]+c[t][u]+weights[b]+g[v][y]
                                   for u,v in orient(b) for z,t in orient(e))
                        extra+=before<ans
                        ans=min(ans,before)
                assert ans==dist.get((y,True,True),inf),(status,x,y,b,e,ans,dist)
                checked+=1
                unreachable+=ans==inf
    assert extra and outside and unreachable
    print("PASS constrained distances",checked,"outside F",outside,
          "strict prefix improvements",extra,"unreachable",unreachable)

audit(tuple(combinations(range(4),2)),(1,)*6)
audit(tuple(combinations(range(4),2)),(0,2,7,3,0,1))
audit(((0,1),(0,1),(1,1),(1,2),(2,3),(3,0)),(0,5,1,2,0,8))

