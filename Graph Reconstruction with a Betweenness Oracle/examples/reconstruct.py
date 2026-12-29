"""Reference implementations. Only Oracle sees the edge set. Vertices are integers."""
from collections import deque
from itertools import combinations
from random import Random


def edge(a, b):
    return min(a, b), max(a, b)


class Oracle:
    def __init__(self, n, edges):
        self.calls = 0
        adj = [set() for _ in range(n)]
        for a, b in edges:
            adj[a].add(b)
            adj[b].add(a)
        self.rows = []
        self.geodetic = True
        for a in range(n):
            d = {a: 0}
            q = deque([a])
            while q:
                b = q.popleft()
                for c in adj[b]:
                    if c not in d:
                        d[c] = d[b] + 1
                        q.append(c)
                    elif d[c] == d[b] + 1:
                        self.geodetic = False
            self.rows.append(d)
            if len(d) != n:
                self.geodetic = False

    def __call__(self, a, m, z):
        self.calls += 1
        d = self.rows
        return z in d[a] and m in d[a] and d[a][m] + d[m][z] == d[a][z]


def layers(anc):
    remaining = set(anc)
    layer = {}
    i = 0
    while remaining:
        front = {v for v in remaining if anc[v] & remaining == {v}}
        if not front:
            raise ValueError("inconsistent ancestor data")
        for v in front:
            layer[v] = i
        remaining -= front
        i += 1
    return layer


def adjacent(ask, anc, level, u, v):
    if level[v] < level[u]:
        u, v = v, u
    if level[u] != level[v]:
        return level[v] == level[u] + 1 and u in anc[v]
    a = max(anc[u] & anc[v], key=level.get)
    b = next(x for x in anc[u] if a in anc[x] and level[x] == level[a] + 1)
    return not ask(b, a, v) and ask(b, u, v)


def star(ask, X, r):
    anc = {v: {a for a in X if ask(r, a, v)} for v in X}
    level = layers(anc)
    return {edge(u, v) for u, v in combinations(X, 2) if adjacent(ask, anc, level, u, v)}


def general(n, ask):
    out = set()
    left = set(range(n))
    while left:
        r = min(left)
        X = {v for v in left if ask(r, r, v)}
        out.update(star(ask, X, r))
        left -= X
    return out


def split(ask, X, r, D, rng, i):
    n = len(X)
    # A full row can replace a larger sample for finite instances.
    def good(v, depth):
        if depth:
            return sum(good(v, depth-1) for _ in range(3)) >= 2
        hits = sum(ask(r, v, z) for z in rng.choices(sorted(X), k=4096*D))
        return 7*4096 <= 24*hits and 12*hits <= 5*4096*D
    for v in sorted(X):
        if n > 4096*D and not good(v, i):
            continue
        L = {z for z in X if ask(r, v, z)}
        if n <= 4*D*len(L) and 2*len(L) <= n+1:
            return v, L
    raise ValueError("sampling failed or degree bound violated")


def tree(ask, X, r, D, rng, i):
    if len(X) <= 8*D:
        anc = {v: {a for a in X if ask(r, a, v)} for v in X}
        level = layers(anc)
        return {v: next(a for a in anc[v] if level[a]+1 == level[v]) for v in X-{r}}
    s, L = split(ask, X, r, D, rng, i)
    return tree(ask, L, s, D, rng, i) | tree(ask, (X-L)|{s}, r, D, rng, i)


def ancestry(parent, V):
    anc = {}
    for v in V:
        a = v
        anc[v] = {a}
        while a in parent:
            a = parent[a]
            anc[v].add(a)
    return anc


def geodetic(n, ask, D, seed=7, i=2):
    if n < 2:
        return set()
    V = set(range(n))
    anc = ancestry(tree(ask, V, 0, D, Random(seed), i), V)
    level = layers(anc)
    def partition(X):
        for s in sorted(X):
            L = {u for u in X if s in anc[u]}
            if len(X) <= 3*D*len(L) and 3*len(L) <= len(X)+2:
                return s, L
        raise ValueError("bad degree bound or inconsistent tree")
    def solve(X):
        if len(X) < 2:
            return set()
        s, L = partition(X)
        out = set()
        for v in X-L:
            Y = L
            while len(Y) > 1:
                t, yes = partition(Y)
                Y = yes if ask(s, t, v) else Y-yes
            u = next(iter(Y))
            if adjacent(ask, anc, level, u, v):
                out.add(edge(u, v))
        return out | solve(L) | solve(X-L)
    return solve(V)


def bounded(n, ask, D, seed=11, i=2, phases=None):
    from math import isqrt
    if n < 2:
        return set()
    V, A, B = set(range(n)), {0}, set(range(n))
    rng = Random(seed)
    j = phases if phases is not None else 4*n.bit_length()
    p = (isqrt(n)+1)*j
    cache = {}
    def row(v):
        if v not in cache:
            cache[v] = layers(ancestry(tree(ask, V, v, D, rng, i), V))
        return cache[v]
    for _ in range(j):
        if not B:
            break
        A.update(rng.choices(sorted(B), k=2*p))
        W = set(rng.choices(sorted(V), k=p))
        radius = {z: min(row(a)[z] for a in A) for z in W}
        B = {w for w in B if any(row(z)[w] < radius[z] for z in W)}
    near = {z: min(row(a)[z] for a in A) for z in V}
    return set().union(*(star(ask, {z for z in V if row(a)[z] < near[z]+2}, a) for a in A))


def test():
    total = unique = connected = 0
    for n in range(6):
        E = list(combinations(range(n), 2))
        for mask in range(1 << len(E)):
            edges = {e for i,e in enumerate(E) if mask >> i & 1}
            ask = Oracle(n, edges)
            assert general(n, ask) == edges and ask.calls <= 4*n*n
            total += 1
            if n and len(ask.rows[0]) == n:
                D = max(1, max(sum(v in e for e in edges) for v in range(n)))
                assert bounded(n, ask, D) == edges
                connected += 1
                if ask.geodetic:
                    assert geodetic(n, ask, D) == edges
                    unique += 1
    print("All labeled graphs through five vertices", total, "connected", connected, "geodetic", unique)
    for n in [49, 100, 151]:
        for edges, D in [({(v,v+1) for v in range(n-1)},2),
                         ({((v-1)//2,v) for v in range(1,n)},3),
                         ({(v,v+1) for v in range(n-1)}|{(0,n-1)},2)]:
            ask = Oracle(n, edges)
            if ask.geodetic:
                assert geodetic(n, ask, D) == edges
            assert bounded(n, ask, D, phases=3) == edges
    print("Recursive tests passed on paths, binary trees and cycles of sizes 49, 100, 151")
    # Force the sample route without storing a quadratic graph.
    print("Sampled row test", end=" ")
    X = set(range(8193))
    # A relabeled path with vertex 0 at depth 6000
    rank = lambda v: (v+6000) % 8193
    s, L = split(lambda r,v,z: rank(r) <= rank(v) <= rank(z), X, 2193, 2, Random(2), 1)
    assert s == 0 and len(L) == 2193
    print("passed")


if __name__ == "__main__":
    test()
