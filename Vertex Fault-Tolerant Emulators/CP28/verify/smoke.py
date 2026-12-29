"""Independent enumeration of short local histories, uniform slices and weighted scans."""
from itertools import combinations,permutations,product
from random import Random
from math import inf
def edge(x,y):
    return (min(x,y),max(x,y))
def chains(p):
    return tuple(edge(a,b) for a,b in zip(p,p[1:]))
def local(hist,b,p):
    for a,x,c in zip(p,p[1:],p[2:]):
        inc=[e for e in hist if x in e]
        if inc.index(edge(a,x))//b!=inc.index(edge(x,c))//b:return False
    return True
def paths(hist,b,k,simple):
    def visit(p,used):
        if used and p[0]!=p[-1]:yield p
        if len(p)>k:return
        x=p[-1]
        inc=[e for e in hist if x in e]
        for i,e in enumerate(inc):
            y=e[0]+e[1]-x
            if simple and y in p:continue
            if len(p)>1 and inc.index(edge(p[-2],x))//b!=i//b:continue
            yield from visit(p+(y,),used or e==hist[-1])
    for x in set().union(*hist):yield from visit((x,),False)
E=list(combinations(range(4),2))
tally=[0,0]
histories=0
for r in range(1,7):
    for h in permutations(E,r):
        histories+=1
        for b in [1,2,3]:
            for simple in [0,1]:
                walk=list(paths(h,b,4,simple))
                assert len(set(walk))==len(walk)
                reps={p for p in walk if p[0]<p[-1]}
                assert len(walk)==2*len(reps)
                assert set(walk)==reps|{p[::-1] for p in reps}
                for p in reps:
                    assert local(h,b,p) and local(h,b,p[::-1])
                    assert set(chains(p))<=set(h) and h[-1] in chains(p)
                    assert len(set(p))==len(p) or not simple
                tally[simple]+=len(reps)
print("K4 nonempty ordered histories",histories,"representatives for widths 1,2,3 up to length 4",tally)
# A second path generator reads the final graph, grouping each simple path by its last edge.
for r in range(1,7):
    for h in permutations(E,r):
        for b in [1,2,3]:
            actual={p for p in paths(h,b,3,True) if p[0]<p[-1]}
            expected={p for a in range(2,5) for p in permutations(range(4),a) if p[0]<p[-1]
               and h[-1] in chains(p) and set(chains(p))<=set(h) and local(h,b,p)}
            assert expected==actual
print("reverse quotient agrees with independent vertex enumeration")
for D in (1,2,3,4,8):
    for i in range(4):
        counts=[0]*D
        for c in product(range(D),repeat=4):
            if (sum(c[:i])%2==0 and sum(c[i+1:])%3==0):counts[c[i]]+=1
        assert min(counts)>0 and min(counts)==max(counts)
print("trial fibers uniform under invariant conditioning")
def apsp(H,weights,V):
    a={(i,j):0 if i==j else weights[edge(i,j)] if edge(i,j) in H else inf for i in V for j in V}
    for z in V:
        for i in V:
            for j in V:a[i,j]=min(a[i,j],a[i,z]+a[z,j])
    return a
rng=Random(27042)
hits=trials=runs=0
for it in range(10):
    n=7
    V=set(range(n))
    W={e:rng.randint(1,5) for e in combinations(range(n),2) if rng.randrange(5)}
    surv=[V]+[V-{x} for x in V]
    dist=[apsp(W,W,A) for A in surv]
    for simple,one,k in product(range(2),range(2),[2,3,4]):
        H=set()
        hist=[]
        for e in sorted(W,key=W.get):
            if any(set(e)<=A and apsp(H,g,A)[e]>(2*k-1)*W[e] for g,A in zip(dist,surv)):
                hist.append(e)
                H.add(e)
                for p in paths(hist,32*k*4,k,simple):
                    if one and p[0]>p[-1]:continue
                    trials+=1
                    if not rng.randrange(4**(len(p)-2)):
                        H.add(edge(p[0],p[-1]))
                        hits+=1
        for g,A in zip(dist,surv):
            a=apsp(H,g,A)
            assert all(g[e]<=a[e]<=(2*k-1)*g[e] for e in g)
        runs+=1
print("weighted scans",runs,"trial count",trials,"hits before deduplication",hits)
