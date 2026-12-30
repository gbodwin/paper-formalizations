"""Independent shortest-path and loss checks using only the standard library."""
from collections import deque
from itertools import product, permutations

assert __debug__


def cycle(g):
    n = 2*g+2
    side = [x%2 == 0 if g == 1 else x <= g for x in range(n)]
    for x in range(n):
        starts = [x] if g == 1 else [x, x-1]
        assert any(side[a] != side[(a+g) % n] for a in starts)
        assert g < n-g


def key(x,y):
    return tuple(sorted((x,y),key=repr))


def check(g,l,L,R):
    # An alternating product with explicitly ordered steps for the predicted path.
    # The search uses only undirected adjacency, without label information.
    M,N = l*2,l*2+1
    t = g*(2*l-1)
    P = list(product(range(M),range(N)))
    H = {}
    def put(i,p,v):
        return (i,p,v if 0 < i < 2*l else -1)
    def join(a,b):
        assert a != b and b not in H.get(a,())
        H.setdefault(a,set()).add(b)
        H.setdefault(b,set()).add(a)
    if g == 1:
        cells = {(a,b):[a,b] for a in [0,1] for b in [2,3]}
        edges = list(cells)
    else:
        cells = {(0,2):[0,1,2],(3,5):[3,4,5]}
        edges = [(j,(j+1)%6) for j in range(6)]
    for i,p,(a,b) in product(range(1,2*l),P,edges):
        join(put(i,p,a),put(i,p,b))
    routes = {}
    for i,p,c in product(range(2*l),P,(1,2)):
        v = (L if i%2 == 0 else R)[c-1]
        x,y = p
        q = (x,(y+c)%N) if i%2 else ((x+c)%M,y)
        route = [put(i,p,v)] + [('wire',i,p,c,k) for k in range(1,t)] + [put(i+1,q,v)]
        for u,w in zip(route,route[1:]):
            join(u,w)
        routes[i,p,c] = q,route
    selected = set()
    queries = []
    for start in P:
        root = put(0,start,-1)
        d,ways,parent = {root:0},{root:1},{}
        q = deque([root])
        while q:
            x = q.popleft()
            for y in H[x]:
                if y not in d:
                    d[y],ways[y],parent[y] = d[x]+1,0,x
                    q.append(y)
                if d[y] == d[x]+1:
                    ways[y] += ways[x]
        for (u,v),child in cells.items():
            p = start
            ordered,marks = [root],set()
            for i in range(2*l):
                c = 1+(R.index(v) if i%2 else L.index(u))
                p,b = routes[i,p,c]
                assert b[0] == ordered[-1]
                ordered += b[1:]
                if i+1 < 2*l:
                    seq = [put(i+1,p,a) for a in child]
                    marks.add(key(seq[0],seq[1]))
                    if i%2:
                        seq.reverse()
                    assert ordered[-1] == seq[0]
                    ordered.extend(seq[1:])
            y = ordered[-1]
            assert ways[y] == 1 and d[y] == g*(2*l+1)*(2*l-1)
            actual = [y]
            while y != root:
                y = parent[y]
                actual.append(y)
            assert actual[::-1] == ordered
            assert len(marks) == 2*l-1 and selected.isdisjoint(marks)
            edges_seen = {key(x,y) for x,y in zip(actual,actual[1:])}
            selected.update(marks)
            queries.append((edges_seen,marks))
    for edges,marks in queries:
        assert selected.intersection(edges) == marks
    return len(queries)


for g in range(1,1001):
    cycle(g)
nchecks = 0
for g,l in product((1,2),(2,3)):
    L = (0,1) if g == 1 else (0,3)
    R = (2,3) if g == 1 else (2,5)
    for a,b in product(permutations(L),permutations(R)):
        nchecks += check(g,l,a,b)

# Binary logarithms avoid materializing graphs with exponentially many vertices.
for C in range(100):
    h = 4 << C
    b = 16*h
    m = 2*b
    x,y = m*(h+3),2*m*(h+6)
    child_count,outer_count = m*h,2*m*(h+3)
    loss_child,loss_outer = 6*b,12*b
    assert x == child_count+loss_child and y == outer_count+loss_outer
    assert outer_count == 2*x and x < y < (2*b)*(4*h+6)
    p = 2*y
    q = p+2*x+2*child_count
    assert q+4*loss_outer == 2*p+loss_outer
    assert C.bit_length() <= loss_outer
print('Paths passed',nchecks,'ordered queries, 1000 cycles and 100 exact loss ratios')
