"""Finite specification checks against an independent small-graph model.
Requires Python 3.10+. No Lean output is used to obtain graph distances.
"""
from itertools import combinations, product
from math import inf, isqrt
from collections import Counter
from functools import lru_cache
from json import dumps

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
checks = Counter()

def subsets(xs, f):
    for size in range(f+1):
        yield from map(frozenset, combinations(xs, size))

def residual(edges, failed):
    return tuple((u,v,w) for u,v,w in edges
                 if u not in failed and v not in failed and (u,v) not in failed)

@lru_cache(maxsize=100000)
def shortest(n, edges):
    d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for u,v,w in edges:
        d[u][v] = d[v][u] = w
    for k,row in enumerate(d):
        for a in d:
            for j in range(n):
                a[j] = min(a[j], a[k] + row[j])
    return d

def short_path(edges, u, v, limit, failed, visited):
    if u == v:
        return True
    for a,b,w in edges:
        if (a,b) in failed or w > limit or u not in (a,b):
            continue
        x = b if a == u else a
        if x in failed or x in visited:
            continue
        if short_path(edges, x, v, limit-w, failed, visited | {x}):
            return True
    return False

def all_graphs():
    for n in range(5):
        labels = list(combinations(range(n),2))
        for values in product((None,0,1,2), repeat=len(labels)):
            weighted = tuple((*e,w) for e,w in zip(labels,values) if w is not None)
            checks['weighted inputs'] += 1
            for vertex,f,k,reverse in product((True,False),(1,2),(1,2,3),(True,False)):
                s = 2*k-1
                faults = list(subsets(range(n) if vertex else [e[:2] for e in weighted],f))
                selected = []
                for u,v,w in sorted(weighted[::(-1 if reverse else 1)],key=lambda e:e[2]):
                    if any(not short_path(selected,u,v,s*w,F,{u})
                           for F in faults if u not in F and v not in F and (u,v) not in F):
                        selected.append((u,v,w))
                    else:
                        checks['skips'] += 1
                assert len(selected)**k <= 72**k * n**(k+1) * f**(k-1)
                checks['greedy runs'] += 1
                for F in faults:
                    d0 = shortest(n,residual(weighted,F))
                    d1 = shortest(n,residual(tuple(sorted(selected)),F))
                    checks['fault scenarios'] += 1
                    for i in range(n):
                        for j in range(n):
                            if i not in F and j not in F:
                                assert d0[i][j] <= d1[i][j] <= s*d0[i][j]
                                checks['surviving ordered pairs'] += 1

def blowups():
    for k,vertex,f in product((2,3,5),(True,False),range(1,10)):
        # Base cycle of length 2k+2. Check every missing edge, with all
        # other edges left in place, in both constructions.
        m = 2*k+2
        t = (f+1)//2 if vertex or k == 2 else isqrt(f)
        n = m*t
        graph = [(a,b,1) for a,b in combinations(range(n),2)
                 if b//t-a//t in (1,m-1)]
        assert len(graph) == m*t*t
        for a,b,_ in graph:
            bundle = {(x,y) for x,y,_ in graph if (x//t,y//t)==(a//t,b//t)}
            if vertex:
                F = {z for z in range(n) if z//t in (a//t,b//t)} - {a,b}
            elif k == 2:
                F = {(x,y) for x,y in bundle if x==a or y==b} - {(a,b)}
            else:
                F = bundle - {(a,b)}
            assert len(F) <= f
            # Reachability in at most 2k-1 unit-cost steps after deletion.
            remaining = residual(graph, F | {(a,b)})
            reached = {a}
            for _ in range(2*k-1):
                reached = reached.union(
                    (x for x,y,_ in remaining if y in reached),
                    (y for x,y,_ in remaining if x in reached))
            assert b not in reached
            checks['critical edges'] += 1
        checks['blowups'] += 1
    # A five-step bypass of a missing edge on the blowup of the
    # four-vertex path x-u-v-y. F removes one other row and column entry.
    host = [(a,b,1) for a,b in combinations(range(8),2) if b//2 == a//2+1]
    graph = residual(host,{(2,4),(2,5),(3,4)})
    assert shortest(8, graph)[2][4] == 5
    # Failure domains of the two K7,7 subgraphs in Appendix C.3.
    host = {(x,7+y) for x,y in product(range(7),repeat=2)}
    A = {(x,y) for x,y in host if (x+y)%7 in (0,1,3)}
    B = host - A
    assert len(A) == 21 and len(B) == 28 and not (A & B)
    for edges in (A,B):
        d = shortest(14,tuple((*e,1) for e in edges))
        assert max(map(max,d)) == 3
        for i,j in product(range(14),repeat=2):
            assert d[i][j] <= (0 if i==j else 3) <= 3*d[i][j]
            checks['common-domain answer checks'] += 1

if __name__ == '__main__':
    all_graphs()
    blowups()
    print(dumps(checks,sort_keys=True))
