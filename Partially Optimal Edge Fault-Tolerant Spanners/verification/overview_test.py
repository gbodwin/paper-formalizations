"""Independent finite controls for the technical overview. No Lean input."""
from itertools import combinations, product
from functools import lru_cache
from math import inf

pairs = list(combinations(range(4), 2))
faults = {(m, f): [d for d in range(64) if d & ~m == 0 and d.bit_count() <= f]
          for m in range(64) for f in range(3)}

def distances(weights):
    @lru_cache(None)
    def result(mask):
        d = [[0 if x == y else inf for y in range(4)] for x in range(4)]
        for e, (x,y) in enumerate(pairs):
            if mask >> e & 1:
                d[x][y] = d[y][x] = weights[e]
        for z,x,y in product(range(4), repeat=3):
            d[x][y] = min(d[x][y], d[x][z] + d[z][y])
        return tuple(d[x][y] for x,y in pairs)
    return result

runs = comparisons = 0
for w in product((-1,0,1,3), repeat=6):
    dist = distances(w)
    edges = [e for e in range(6) if w[e] >= 0]
    G = sum(1 << e for e in edges)
    for sign, f, r in product((1,-1), range(3), (1,3,5)):
        A = B = 0
        for e in sorted(edges, key=lambda e: (w[e],sign*e)):
            if any(dist(A & ~d)[e] > r*dist(G & ~d)[e] for d in faults[G,f]):
                A |= 1 << e
            if any(dist(B & ~d)[e] > r*w[e] for d in faults[B,f]):
                B |= 1 << e
            assert A == B, (w, sign, f, r, e)
            comparisons += 1
        if w == (1,1,-1,1,-1,-1) and f == 1:
            assert A == G
        runs += 1
    dist.cache_clear()
# With a non-scan prefix, two surviving paths of lengths 2 and 6
# compete with the direct edge of length 7. The tests differ at r=1.
d = distances((7,1,3,1,3,-1))
assert d(31)[0] == 2 < d(20)[0] == 6 < 7
print('PASS', runs, 'paired scans,', comparisons, 'prefix decisions and a non-prefix control')

# Independent extremum by forbidding short simple cycles directly.
for n in range(1,7):
    edges = list(combinations(range(n),2))
    table = [0,0,0,0]
    for graph in range(1<<len(edges)):
        m = graph.bit_count()
        if all(m <= a for a in table): continue
        adj = [set() for v in range(n)]
        for i,(x,y) in enumerate(edges):
            if graph >> i & 1:
                adj[x].add(y)
                adj[y].add(x)
        girth = inf
        todo = [(v,) for v in range(n)]
        while todo:
            path = todo.pop()
            if len(path) >= girth: continue
            for y in adj[path[-1]]:
                if y == path[0] and len(path) >= 3: girth = len(path)
                if y > path[0] and y not in path: todo.append(path+(y,))
        for j,k in enumerate((1,2,3,7)):
            if girth > 2*k: table[j] = max(m,table[j])
    assert table == [n*(n-1)//2, (0,1,2,3,5,6)[n-1],n-1,n-1], (n,table)
    if n == 1:
        # At quotient one, even a single input edge must remain for S empty.
        assert all(f*f*table[3] < 1 for f in range(2,500))
print('PASS gamma at orders 1 through 6, k=1,2,3,7 and quotient-one control')

tests = 0
for k,u in product((1,3,5,7,9), (0,1,2,19,10**10)):
    for i in (0,1,2,3,5,11,100,10**6):
        for delta in (-1,0,1):
            n = max(u*u*2**(2*k)+1, i**(2*k)+delta)
            l,h = 0,n
            while h-l > 1:
                mid = (l+h)//2
                if mid**(2*k) < n: l = mid
                else: h = mid
            t = h
            assert 1 <= t <= n and (t-1)**(2*k) < n <= t**(2*k)
            assert u*t**k < n
            N,f = n*t,t*t
            assert f <= N and f**(k//2)*N**(k+1) == n**(k+1)*t**(2*k)
            if k == 7: assert N <= f**11
            tests += 1
print('PASS',tests,'integer scale and cancellation cases')
