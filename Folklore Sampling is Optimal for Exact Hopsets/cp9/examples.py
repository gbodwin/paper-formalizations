"""Independent finite checks with bit reversal and Dijkstra, without using Lean."""
from itertools import combinations, product
from heapq import heappush, heappop
from collections import Counter, defaultdict
from math import inf

def test(k,w,exhaustive=False):
    L=2**k
    rev=lambda i:int(f"{i:0{k}b}"[::-1],2)
    verts=list(product(range(L+1),range(2*w)))
    graph=defaultdict(list)
    def edge(u,v,c):
        graph[u].append((v,c))
        graph[v].append((u,c))
    for i in range(L):
        for a in range(2*w):
            for b in range(a,2*w):
                x=b-a
                edge((i,a),(i+1,b),1+2*w*w+L*x*x+(L-1-2*rev(i))*x)
    def shortest(s):
        dist={s:(0,0)}
        ways=Counter({s:1})
        queue=[(0,0,s)]
        while queue:
            c,h,u=heappop(queue)
            if (c,h)!=dist[u]: continue
            for v,m in graph[u]:
                dd=dist.get(v,(inf,inf))
                if c+m<dd[0]: ways[v]=ways[u]
                elif c+m==dd[0]: ways[v]+=ways[u]
                if (c+m,h+1)<dd:
                    dist[v]=(c+m,h+1)
                    heappush(queue,(c+m,h+1,v))
        return dist,ways
    geo={s:shortest(s) for s in verts}
    load=Counter()
    paths=[]
    for s,d in product(range(w),repeat=2):
        path=[(0,s)]
        total=0
        for i in range(L):
            v=(i+1,path[-1][1]+(d+rev(i))//L)
            total+=dict(graph[path[-1]])[v]
            path.append(v)
        u,v=path[0],path[-1]
        assert v==(L,s+d)
        assert geo[u][0][v]==(total,L) and geo[u][1][v]==1
        paths.append((u,v))
        for a,b in combinations(path,2): load[a,b]+=b[0]-a[0]
    assert max(load.values())<=5*L
    tries=0
    if exhaustive:
        for u,v in combinations(verts,2):
            edge(u,v,geo[u][0][v][0])
            rows={s:shortest(s)[0] for s in set(a for a,_ in paths)}
            assert all(rows[a][b][0]==geo[a][0][b][0] for a,b in paths)
            assert sum(rows[a][b][1] for a,b in paths)>=w*w*L-5*L
            graph[u].pop()
            graph[v].pop()
            tries+=1
    print(f"L={L} w={w} unique={len(paths)} peak_charge={max(load.values())} single_edges_tested={tries}")
for k,w in [(2,4),(3,5),(3,12),(5,3)]: test(k,w,k==2)
