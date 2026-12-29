"""Finite graph checks for the page 851 gate. Only Python's standard library."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, islice

def edge(x,y):
    assert x!=y
    return (min(x,y),max(x,y))

def run(r):
    assert r>=20 and r%4==0
    # The hub is vertex 0 on the left of K_{r,r}.
    core=set(product(range(r),range(r,2*r)))
    paths={e:e for e in core}
    arms=set()
    free=2*r
    L,R=[],[]
    for i in range(r*r):
        x=list(range(free,free+r//2))
        y=list(range(free+r//2,free+r))
        free+=r
        w=x[::-1]+[0]+y
        q=w[0],w[-1]
        L.append(q[0]); R.append(q[1])
        paths[q]=w
        arms.update(edge(u,v) for u,v in zip(w,w[1:]))
    E=core|arms
    M=r**3+r**2
    assert len(E)==M and len(arms)==r**3
    deg=Counter(v for e in E for v in e)
    # Each arm tip has degree one, each internal arm vertex degree two.
    # Hence the two private arms form the unique simple path between the tips.
    for p,w in paths.items():
        if p not in core:
            assert deg[p[0]]==deg[p[1]]==1
            assert all(deg[v]==2 for v in w[1:-1] if v!=0)
    extra=set(islice(((x,y) for i,x in enumerate(L) for j,y in enumerate(R) if i!=j),M//2-2*r*r))
    original=set(paths)|extra
    assert len(original)==M//2 and M//(2*len(original))==1
    records=[(p,edge(x,y)) for p,w in paths.items() for x,y in zip(w,w[1:])]
    assert len(records)==M and {e for p,e in records}==E
    loads=Counter(v for p,e in records for v in p)
    t=len(loads)
    alpha=len(records)//(2*t)
    assert t==2*r*r+2*r and set(loads.values())=={r} and alpha==r//4
    # At both ends use consecutive groups of alpha records per clone.
    seen=Counter()
    def port(v):
        j=seen[v]//alpha
        seen[v]+=1
        return free+4*v+j
    leaves={(v,free+4*v+j) for v in loads for j in range(4)}
    all_edges=E|leaves
    retained=core|{e for e in leaves if e[0]<2*r}
    complete=Counter()
    copies=Counter()
    out=Counter()
    owners=set()
    distinct_paths={}
    def lifted(E):
        return {edge(2*x+s,2*y+1-s) for x,y in E for s in range(2)}
    G,H=lifted(all_edges),lifted(retained)
    for p,e in records:
        w=[port(p[0]),*paths[p],port(p[1])]
        for s in range(2):
            walk=tuple(2*v+((s+j)%2) for j,v in enumerate(w))
            track=[edge(x,y) for x,y in zip(walk,walk[1:])]
            assert all(x in G for x in track)
            owned,=[(u,v) for u,v in track if edge(u//2,v//2)==e]
            assert owned not in owners
            owners.add(owned)
            for oriented in (walk,walk[::-1]):
                q=oriented[0],oriented[-1]
                out[q[0]]+=1
                copies[q]+=2
                assert distinct_paths.setdefault(q,oriented)==oriented
                kept=all(a in H for a in track)
                assert kept==(p in core)
                if kept: complete[q]+=2
    assert len(owners)==2*M and seen==loads
    assert set(out.values())=={alpha} and len(out)==8*t
    assert len(H)*(r+1)==len(G)
    assert sum(complete.values())*(r+1)==sum(copies.values())
    assert len(complete)==4*r*r and 5*len(complete)==len(copies)
    assert len(set(x for x in distinct_paths.values()))==len(copies)
    print(f'r={r} alpha={alpha} |H_i|/|G_i|={len(H)}/{len(G)} completed tokens={sum(complete.values())}/{sum(copies.values())} distinct={len(complete)}/{len(copies)} ({Fraction(len(complete),len(copies))})')

for r in (20,24,32):
    run(r)
