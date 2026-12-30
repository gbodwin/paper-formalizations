"""Independent finite checks of the original-family interfaces. Python 3.10+."""
from itertools import product,permutations,combinations
from heapq import heappush,heappop
from collections import defaultdict
assert __debug__

def base(p,labels,l):
    assert all(sum(z)!=a*l or len(set(z))==1 for z in product(labels,repeat=l) for a in labels)
    assert min(labels)>0 and max(labels)*l<=p
    return [[(i,(x+i*a)%p) for i in range(l+1)] for x,a in product(range(p),labels)]

def points(p,l,x,y,a,b):
    return [(i,(x+(i+1)//2*a)%p,(y+i//2*b)%p) for i in range(2*l+1)]

def distances(adj,x):
    d={x:0};ways={x:1};heap=[(0,x)]
    while heap:
        c,u=heappop(heap)
        if c!=d[u]:continue
        for v,w in adj[u].items():
            z=c+w
            if z==d.get(v):ways[v]+=ways[u]
            if v not in d or z<d[v]:
                d[v]=z;ways[v]=ways[u];heappush(heap,(z,v))
    return d,ways

def weighted():
    p=5;l=2;labels=[1,2]
    base(p,labels,l)
    inner=base(2,[1],l)
    accepted={(w[0][1],w[-1][1]):w for w in inner}
    for perm in permutations(range(2)):
        retained=[w for w in product(range(p),range(p),labels,labels)
                  if (perm[w[2]-1],perm[w[3]-1]) in accepted]
        assert len(retained)==p*p*len(inner)
        assert all(a==b for _,_,a,b in retained)
    adj=defaultdict(dict);bridges=set()
    def add(u,v,w):
        adj[u][v]=adj[v][u]=w
    def end(c,side,a):
        i=c[0]
        if i in (0,2*l):return (c,())
        return c,(l if (side==(i%2==1)) else 0,perm[a-1])
    for i,x,y in product(range(2*l+1),range(p),range(p)):
        c=i,x,y
        if 0<i<2*l:
            for w in inner:
                for u,v in zip(w,w[1:]):add((c,u),(c,v),1)
        if i<2*l:
            for a in labels:
                t=(i+1,x,(y+a)%p) if i%2 else (i+1,(x+a)%p,y)
                add(end(c,True,a),end(t,False,a),2*l-1)
                bridges.update([(c,t),(t,c)])
    def long(u,v):
        return u!=v and (v not in adj[u] if u[0]==v[0] else (u[0],v[0]) not in bridges)
    owner={}
    for q in retained:
        x,y,a,b=q
        path=points(p,l,x,y,a,b)
        start,stop=(path[0],()),(path[-1],())
        d,n=distances(adj,start)
        assert d[stop]==3*l*(2*l-1) and n[stop]==1
        seq=[start]
        for i,c in enumerate(path[1:-1],1):
            w=accepted[perm[a-1],perm[b-1]]
            seq.extend((c,v) for v in (w if i%2 else w[::-1]))
        seq.append(stop)
        assert sum(adj[u][v] for u,v in zip(seq,seq[1:]))==d[stop]
        for u,v in combinations(seq,2):
            if long(u,v):
                key=(u,v) if u[0]==v[0] else (u[0],v[0])
                assert owner.setdefault(key,q)==q
    # Every reachable pair can be realized with <=2 long hops and <=5 total steps.
    tested=0
    for x in adj:
        d,_=distances(adj,x)
        for y in d:
            if x==y or long(x,y) or y in adj[x]:continue
            tested+=1
            # Independent shortest path DAG, minimizing long and ordinary pieces.
            back,_=cache[y] if y in cache else cache.setdefault(y,distances(adj,y))
            vertices=sorted((u for u in d if d[u]+back.get(u,10**9)==d[y]),key=d.get)
            reachable={x:{(0,0)}}
            for j,u in enumerate(vertices):
                if u not in reachable:continue
                for v in vertices[j+1:]:
                    if d[v]<=d[u]:continue
                    if long(u,v):
                        mid,_=cache[u] if u in cache else cache.setdefault(u,distances(adj,u))
                        if d[u]+mid.get(v,10**9)!=d[v]:continue
                        cost=1
                    elif d[u]+adj[u].get(v,10**9)==d[v]:cost=0
                    else:continue
                    for r,s in reachable[u]:
                        if r+cost<=2 and s<5:reachable.setdefault(v,set()).add((r+cost,s+1))
            assert reachable.get(y)
    print('H2 vertices, retained queries, owner entries, short pairs checked',len(adj),len(retained),len(owner),tested)
cache={}
def directed():
    pairs=0
    for k,l,p,letters in [(2,2,5,(1,2)),(3,2,5,(1,2)),(2,3,6,(1,2)),(4,2,2,(1,))]:
        base(p,letters,l)
        owner={}
        for x in product(range(p),repeat=k):
            for a in product(letters,repeat=k):
                q=x,a
                path=[]
                for t in range(k*l+1):
                    w=tuple((x[i]+((t+k-1-i)//k)*a[i])%p for i in range(k))
                    path.append((t,w))
                    if t:
                        j=(t-1)%k
                        assert w[j]==(path[-2][1][j]+a[j])%p
                        assert all(w[i]==path[-2][1][i] for i in range(k) if i!=j)
                for u,v in combinations(path,2):
                    if v[0]-u[0]>=k:assert owner.setdefault((u,v),q)==q
                pairs+=1
    print('directed product queries',pairs)
if __name__=='__main__':
    weighted()
    directed()

def gap45():
    # Depth two, ell=3. A legal path under weight 53 has at most
    # three units of backward weight. Check this corridor using only
    # distances in the expanded graph, independent of the Lean cut proof.
    l=3
    labels=[1,2,5,6,17,18]
    p=54
    base(p,labels,l)
    base(6,[1,2],l)
    def neighbors(u):
        i,x,y,j,z=u
        if 0<i<6:
            for b in (1,2):
                if j<3:yield (i,x,y,j+1,(z+b)%6),1
                if j>0:yield (i,x,y,j-1,(z-b)%6),1
        for sign in (-1,1):
            r=i+sign
            if not 0<=r<=6:continue
            row=min(i,r)
            port=3 if row%2 else 0
            if i in (0,6):slots=range(6)
            elif j==port:slots=[z]
            else:continue
            for s in slots:
                a=labels[s]*sign
                other=(0,0) if r in (0,6) else (port,s)
                yield (r,x if row%2 else (x+a)%p,(y+a)%p if row%2 else y,*other),5
    def near(a):
        ds={a:0};heap=[(0,a)]
        while heap:
            d,u=heappop(heap)
            if ds[u]!=d:continue
            for v,w in neighbors(u):
                if d+w<ds.get(v,53):
                    ds[v]=d+w
                    heappush(heap,(d+w,v))
        return ds
    # The accepted child pair (0,3) is induced by constant label 1.
    path=points(p,l,0,0,1,6)
    src,dst=(*path[0],0,0),(*path[-1],0,0)
    left,right=near(src),near(dst)
    assert left[dst]==right[src]==45
    live={v for v in left if left[v]+right.get(v,53)<53}
    assert {v[:3] for v in live}==set(path)
    # A long hop between distinct live cells would be owned. Within
    # cells even allowing every possible jump cannot save a bridge.
    assert dst[0]-src[0]==6>(l-1)**2
    print('depth-two order, nodes within weight 52 of source, corridor size',p*p*(2+5*24),len(left),len(live))

if __name__=='__main__':
    gap45()
