"""Independent checks using only the standard library. No Lean definitions imported."""
from collections import deque
from itertools import combinations, product
from fractions import Fraction
from math import inf
from random import Random

def graph(n, edges):
    out=[set() for _ in range(n)]
    for x,y in edges:
        assert x!=y
        out[x].add(y)
        out[y].add(x)
    return out

def bfs(g,x):
    d=[inf]*len(g)
    d[x]=0
    queue=[x]
    for u in queue:
        for v in g[u]:
            if d[v]==inf:
                queue.append(v)
                d[v]=d[u]+1
    return d,queue

def ladder(q,p,full):
    # vertex ((block*q + column)*q + role), roles 0=x and 1=y
    n=q**p
    blocks=q**(p-2)
    tree=[]
    extra=[]
    strips=[]
    for b in range(blocks):
        lo=b*q*q
        if lo: tree.append((lo-q,lo))
        strips.append(tuple(lo+i*q+1 for i in range(q)))
        for i in range(q):
            x=lo+i*q
            tree.extend((x,x+t) for t in range(1,q))
            if i:
                tree.append((x-q+1,x+1))
                extra.append((x-q,x))
    # Algorithm 1 and Algorithm 2 choices
    G=graph(n,tree+extra)
    H=graph(n,tree)
    assert len(tree)==n-1 and len(bfs(H,0)[1])==n
    assert all(u+1 in H[u] and v+1 in H[u+1] and v in H[v+1] for u,v in extra)
    fresh=set(range(0,n,q))
    used=set()
    for path in strips:
        centers={y-1 for y in path}
        assert len(centers)==q and centers<=fresh and not used.intersection(path)
        assert all(set(range(x+1,x+q))<=G[x] for x in centers)
        assert all(y in G[x] for x,y in zip(path,path[1:]))
        assert len(path)-1<=q**3
        fresh-=centers
        used.update(path)
    assert not fresh
    xend=n-q
    dg=bfs(G,0)[0][xend]
    dh=bfs(H,0)[0][xend]
    assert dg==q*blocks-1 and dh-dg==2*blocks
    maxentries=0
    sources=range(n) if full else [0,1,q-1,xend,xend+1]
    for s in sources:
        dist,order=bfs(G,s)
        # Dynamic programming over every shortest path, counting entries to y-rows.
        best=[0]*n
        best[s]=int(s%q==1)
        for u in order:
            for v in G[u]:
                if dist[v]==dist[u]+1:
                    best[v]=max(best[v],best[u]+int(u%q!=1 and v%q==1))
        maxentries=max(maxentries,max(best))
        if s%q**2==1:
            assert dist[s+(q-1)*q]==q-1
    assert 2*maxentries<q**3
    print(f'ladder q={q} p={p} n={n} sources={len(sources)} max strip entries={maxentries} '
          f'dG={dg} dH={dh} excess={dh-dg} nominal={q**3}')
    return G,H

def exponents():
    for p in (7,11):
        eps=Fraction(1,p)
        mu=(1-5*eps)/6 if p==11 else (1-4*eps)/3
        delta=(1-2*eps)/3 if p==11 else (2-5*eps)/3
        assert p*mu==1 and p*delta==3 and p-2>3
    for i in range(1001):
        a=Fraction(i,1000)
        assert 2*((1-a)/2)+a==1
        for eps,p in [(a/5,11),(a/4,7)]:
            mu=(1-5*eps)/6 if p==11 else (1-4*eps)/3
            delta=(1-2*eps)/3 if p==11 else (2-5*eps)/3
            assert mu>=0 and delta==2*mu+eps
            vol=delta+mu+eps
            assert vol==2*delta-mu
            assert (2*(1-vol)==1+eps if p==11 else 1-vol==2*eps)
    print('3003 rational exponent checks including endpoints passed')

def edge(x,y): return tuple(sorted((x,y)))

def segments(g):
    paths=[]
    for s in range(len(g)):
        d,_=bfs(g,s)
        def extend(p):
            paths.append(p)
            for v in g[p[-1]]:
                if d[v]==len(p): extend(p+(v,))
        extend((s,))
    return paths

def check_repair(G,params):
    # Try arbitrary shortest walks. Buy whenever the exact exit charge permits.
    # The chosen tie rule for subsequent queries minimizes missing edges.
    n=len(G)
    paths=segments(G)
    arcs={p:tuple(map(lambda t:edge(*t),zip(p,p[1:]))) for p in paths}
    pairs={}
    for p in paths: pairs.setdefault((p[0],p[-1]),[]).append(p)
    for e,m,d in params:
        free=set(range(n))
        C=[]
        for x in range(n):
            while len(G[x]&free)>=e:
                c=set(sorted(G[x]&free)[:e]); C.append(c); free-=c
        clean=C[:]
        S=[]
        H=set()
        touched=set()
        def exits(p): return sum(x in touched and edge(x,y) not in H for x,y in zip(p,p[1:]))
        while True:
            for p in paths:
                if len(p)>d+1: continue
                new=[c for c in clean if c.intersection(p)]
                if len(new)>=m+exits(p):
                    H.update(arcs[p]); touched.update(p); S.append(set(p))
                    clean=[c for c in clean if c not in new]
                    assert len(H)<=len(touched)+len(C)-len(clean)
                    break
            else: break
        for k in range(len(S)+1):
            for group in combinations(S,k):
                core=set().union(*group)
                assert sum(bool(c & core) for c in C)>=k*m
        for ps in pairs.values():
            p=min(ps,key=lambda r:len(set(arcs[r])-H))
            direct=[s for s in S if s.intersection(p)]
            assert exits(p)<=len(direct)
            assert sum(bool(c.intersection(p)) for c in clean)<=((len(p)-1+d-1)//d+1)*m+exits(p)
    return len(params)

def triangular(q,p):
    """Use an adjacency list built from triangles, not the Lean predicates."""
    eps=Fraction(1,p)
    mu, delta=((1-5*eps)/6,(1-2*eps)/3) if p==5 else ((1-4*eps)/3,(2-5*eps)/3)
    assert mu==0 and p*delta==1 and p*eps==1
    n=q**p
    X=range(0,n,q)
    spine=list(zip(X,X[1:]))
    tree=[(x+1,y) for x,y in spine]
    strips=[]
    for x in X:
        tree.extend((x+1,x+i) for i in range(q) if i!=1)
        strips.append((x+1,x+2))
    H=graph(n,tree)
    G=graph(n,tree+spine)
    assert len(tree)==n-1 and len(bfs(H,0)[1])==n
    assert all((H[x]&H[y])=={x+1} for x,y in spine)
    remaining=set(range(n))
    dirty=set()
    old=set()
    for x,(y,z) in zip(X,strips):
        star=set(range(x,x+q))
        assert star<=remaining and star-{y}<=G[y]
        remaining-=star
        assert z in H[y] and y not in old and z not in old
        hits={y//q,z//q}
        assert len(hits-dirty)==1
        dirty.update(hits)
        old.update([y,z])
    assert not remaining and len(dirty)==len(X)
    mx=0
    for s in range(n):
        dist,order=bfs(G,s)
        assert len(order)==n
        # A unique predecessor at every step means a unique shortest walk.
        touched=[0]*n
        touched[s]=int(s in old)
        for t in order[1:]:
            u,=[w for w in G[t] if dist[w]==dist[t]-1]
            touched[t]=touched[u]+int(t in old and not (u in old and u//q==t//q))
            assert touched[t]<=2 and 2*touched[t]<q
            mx=max(mx,touched[t])
        if s==0:
            assert touched[n-q]==0 and dist[n-q]==len(X)-1
    out=bfs(H,0)[0][n-q]
    assert out==2*(len(X)-1)
    print(f'triangular p={p} q={q} n={n} ordered pairs={n*n} unique shortest paths, max strip hits={mx}, Q empty, loss={out//2}')

if __name__=='__main__':
    exponents()
    for q,p in [(5,4),(6,4),(5,5)]: triangular(q,p)
    for q,p,full in [(2,7,True),(2,11,True),(3,7,True),(4,7,False)]:
        ladder(q,p,full)
    tests=0;count=0
    rng=Random(150505630)
    params=list(product([1,2],[1,2],[1,3]))
    for n in range(1,6):
        possible=list(combinations(range(n),2))
        for a in product([0,1],repeat=len(possible)):
            tests+=check_repair(graph(n,[x for x,y in zip(possible,a) if y]),params)
            count+=1
    for n in range(6,14):
        for _ in range(12):
            G=graph(n,[(i,j) for i,j in combinations(range(n),2) if rng.random()<0.25])
            tests+=check_repair(G,params)
            count+=1
    print(f'{tests} parameter runs over {count} graphs, all labeled simple graphs of orders 1..5 plus seeded samples')
