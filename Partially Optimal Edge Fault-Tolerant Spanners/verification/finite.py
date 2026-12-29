"""Independent small cases, with cycles enumerated directly as vertex permutations."""
from itertools import permutations, combinations, chain
from collections import defaultdict

def powerset(xs):
    return chain.from_iterable(combinations(xs,j) for j in range(len(xs)+1))
def pairs(xs):
    return {(max(i,j),min(i,j)) for i,j in combinations(xs,2)}
vertices=range(4)
edges=list(combinations(vertices,2))
def edge(i,j):
    return edges.index(tuple(sorted((i,j))))
def trails(H,p):
    yield p
    v=p[0][-1]
    for i in H-set(p[1]):
        a,b=edges[i]
        if v in (a,b):
            yield from trails(H,(p[0]+[b if v==a else a],p[1]+[i]))
def alt(p):
    return all((a<b)==(j%2==0) for j,(a,b) in enumerate(zip(p,p[1:])))
def cycles(H,k):
    for length in range(3,min(2*k,4)+1):
        for vs in permutations(vertices,length):
            C={edge(a,b) for a,b in zip(vs,vs[1:]+vs[:1])}
            if C<=H:
                yield frozenset(C)
num=0
weak=0
for inp in powerset(range(len(edges))):
    H=set(inp)
    paths=[(v,p,pairs(p)) for x in vertices for v,p in trails(H,([x],[])) if p]
    allblocks=pairs(H)
    for k in (1,2,3):
        req=[{(max(C),i) for i in C if i!=max(C)} for C in set(cycles(H,k))]
        short=[(v,p,b) for v,p,b in paths if len(p)<=k]
        if len(H)>=k*4:
            assert any(len(p)==k and alt(p) for v,p,b in short)
            weak+=1
        for raw in powerset(allblocks):
            B=set(raw)
            if not all(B & need for need in req):
                continue
            f=max([1]+[sum(d==x for e,d in B) for x in H])
            maxima=defaultdict(set)
            counts=defaultdict(int)
            for vs,p,blocks in short:
                if blocks & B:
                    continue
                assert len(vs)==len(set(vs))
                s,t=vs[0],vs[-1]
                maxima[s,t].add(max(p))
                if alt(p):
                    if len(p)>1:
                        assert p.index(max(p))%2==1
                    counts[s,t,len(p)]+=1
            assert all(len(M)<=k*f+1 for M in maxima.values())
            assert all(v<=((k*f+1)*2*k)**(j//2) for (s,t,j),v in counts.items())
            num+=1
print('PASS',num,'strong-blocking instances on four vertices,',weak,'nonempty weak-count cases')
