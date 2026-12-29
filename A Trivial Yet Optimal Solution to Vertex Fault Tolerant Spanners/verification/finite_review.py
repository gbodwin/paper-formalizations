"""Independent finite checks against paper definitions, using only Python's standard library."""
from itertools import combinations, permutations
from functools import lru_cache
from math import comb, inf
from fractions import Fraction

assert __debug__, "Run without -O"

def subsets(seq, f):
    seq = tuple(seq)
    return [frozenset(x) for j in range(f+1) for x in combinations(seq,j)]

def cycles(vertices, edges, cap):
    """Each undirected simple cycle once, smallest vertex first."""
    adj = {v: set() for v in vertices}
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    def walk(path):
        a = path[0]
        for b in adj[path[-1]]:
            if b == a and len(path) >= 3 and path[1] < path[-1]:
                yield list(zip(path, path[1:] + [a]))
            if b > a and b not in path and len(path) < cap:
                yield from walk(path + [b])
    for v in vertices:
        yield from walk([v])

def blowups():
    checks = hits = 0
    for m in range(1,6):
        base = range(m)
        for E in subsets(combinations(base,2),comb(m,2)):
            g = min([len(c) for c in cycles(base,E,m)] + [7])-1
            for t in (1,2,3):
                vertices = [(v,i) for v in base for i in range(t)]
                edges = [(u,v) for u,v in combinations(vertices,2) if (u[0],v[0]) in E]
                assert len(edges) == t*t*len(E)
                def proj(e):
                    return frozenset(v[0] for v in e)
                pairs = {(e,d) for e,d in permutations(edges,2)
                         if set(e) & set(d) and proj(e) == proj(d)}
                assert len(pairs) == 2*(t-1)*len(edges)
                for c in cycles(vertices,edges,g):
                    C = [tuple(sorted(e)) for e in c]
                    assert any((e,d) in pairs for e,d in permutations(C,2))
                    hits += 1
                checks += 1
    assert checks == 3*sum(2**comb(m,2) for m in range(1,6)) and hits > 0
    print(f"{checks} blow-ups, {hits} short cycles blocked")

def greedy():
    vertices = tuple(range(4))
    universe = list(combinations(vertices,2))
    @lru_cache(None)
    def dist(E):
        d = [[0 if i == j else inf for j in vertices] for i in vertices]
        for (u,v),w in E:
            d[u][v] = d[v][u] = w
        for k in vertices:
            for i in vertices:
                for j in vertices:
                    d[i][j] = min(d[i][j], d[i][k] + d[k][j])
        return d
    def surviving(e,F):
        return e not in F and F.isdisjoint(e)
    def after(E,F):
        return dist(frozenset((e,w) for e,w in E if surviving(e,F)))
    runs = 0
    for size in range(7):
        for order in permutations(universe,size):
            # Every tie order, with each split into weight 0 and weight 1.
            for split in range(size+1):
                E = [(e,int(j >= split)) for j,e in enumerate(order)]
                for vertex_faults in (True,False):
                    U = vertices if vertex_faults else order
                    faults = subsets(U,1)
                    k = 3
                    H = []
                    for e,w in E:
                        a,b = e
                        eligible = set(U) - (set(e) if vertex_faults else {e})
                        queries = subsets(eligible,1)
                        assert len(queries) == 1+len(eligible)
                        if any(after(H,F)[a][b] > k*w for F in queries):
                            H.append((e,w))
                    for F in faults:
                        d,h = after(E,F),after(H,F)
                        assert all(h[i][j] <= k*d[i][j] for i,j in universe if F.isdisjoint((i,j)))
                    runs += 1
    print(f"{runs} weighted greedy runs, VFT and EFT, stretch 3, budget 1")

def arithmetic():
    count = 0
    for n in range(2,301):
        for f in range(1,n+1):
            m = max(2,n//f)
            t = max(1,f//2)
            assert m*t <= n and f*f <= 9*t*t and 2*(t-1) <= f
            if n > 4*f:
                r = (n+2*f-1)//(2*f)
                assert r == (n-1)//(2*f)+1
                p2 = Fraction(comb(n-2,r-2),comb(n,r))
                p3 = Fraction(comb(n-3,r-3),comb(n,r))
                assert 12*f*f*(p2-f*p3) >= 1
                count += 1
    print(f"{count} exact hypergeometric checks, all rounded parameters through n=300")

if __name__ == "__main__":
    arithmetic()
    greedy()
    blowups()
