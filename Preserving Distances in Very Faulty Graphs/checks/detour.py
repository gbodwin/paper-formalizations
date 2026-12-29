"""Build all four regions explicitly. Compare BFS distances and shortest
path layers. The order of groups can be any bijection. No Lean imports."""
from collections import deque
from itertools import product
from random import Random

def check(d,r,seed):
    groups=list(product(range(d,2*d),range(d),range(d*d)))
    if seed: Random(seed).shuffle(groups)
    k=r*r
    m=len(groups)*k
    width,height=3*k*d,9*k*d*d
    chain=5*m+1
    first=m+1
    second=first+chain*r*len(groups)
    grid=second+chain*r*len(groups)
    n=grid+width*height
    assert n==m+1+2*d**4*r*(5*m+1)+27*k*k*d**3
    edges=[[] for _ in range(n)]
    rev=[[] for _ in range(n)]
    def arc(a,b):
        assert 0<=a<n and 0<=b<n and a!=b and b not in edges[a]
        edges[a].append(b)
        rev[b].append(a)
    def pt(x,y):
        assert 0<=x<width and 0<=y<height
        return grid+x*height+y
    for u in range(m): arc(u,u+1)
    for q in range(first,grid,chain):
        for j in range(q,q+chain-1): arc(j,j+1)
    for x,y in product(range(width),range(height)):
        b=1
        while x+b<width and y+b*b<height:
            arc(pt(x,y),pt(x+b,y+b*b))
            b+=1
    required=[]
    for g,(a,x,y) in enumerate(groups):
        for w in range(k):
            i,j=divmod(w,r)
            z=g*k+w
            row=first+(g*r+i)*chain
            col=second+(g*r+j)*chain
            line=[pt(x+t*a,y+(w+t)*a*a) for t in range(k+1)]
            clock=2*(z+g*k)
            arc(z,row+clock)
            arc(row+4*m+k-w,line[0])
            arc(line[-1],col+k-w)
            arc(col+k+clock,z+1)
            required.append(list(zip(line,line[1:])))
    def bfs(source,adj,skip):
        dist=[-1]*n
        dist[source]=0
        queue=deque([source])
        while queue:
            u=queue.popleft()
            for v in adj[u]:
                if dist[v]<0 and (u,v) not in skip:
                    dist[v]=dist[u]+1
                    queue.append(v)
        return dist
    assert bfs(0,edges,set())[m]==m
    forced=set()
    for z,path in enumerate(required):
        cut=(z,z+1)
        ds=bfs(0,edges,{cut})
        dt=bfs(m,rev,{cut[::-1]})
        limit=ds[m]
        assert limit==m+4*m+2*k+3
        layers=[[] for _ in range(limit)]
        for u in range(n):
            if ds[u]<0 or ds[u]>=limit: continue
            for v in edges[u]:
                if (u,v)!=cut and dt[v]>=0 and ds[u]+1+dt[v]==limit:
                    layers[ds[u]].append((u,v))
        for e in path:
            assert layers[ds[e[0]]]==[e]
            assert e not in forced
            forced.add(e)
            if d<=2 and r<=2:
                after=bfs(0,edges,{cut,e})[m]
                assert after<0 or after>limit
    assert len(forced)==d**4*r**4
    print(f'd={d} r={r} order={seed} vertices={n} arcs={sum(map(len,edges))} failures={m} forced={len(forced)}',flush=True)

for trial in [(1,1,0),(1,2,0),(2,1,7),(2,2,0),(2,2,97),(2,3,29),(3,1,1)]:
    check(*trial)
