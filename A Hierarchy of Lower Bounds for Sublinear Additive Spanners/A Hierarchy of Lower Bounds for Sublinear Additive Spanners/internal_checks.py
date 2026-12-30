"""Independent finite checks for the diameter, star distances and sphere bounds."""
from collections import deque
from itertools import product
from math import isqrt
assert __debug__


def distances(adj, start):
    d = {start: 0}
    work = deque([start])
    while work:
        x = work.popleft()
        for y in adj[x]:
            if y not in d:
                d[y] = d[x] + 1
                work.append(y)
    return d


def product_graph(M, stars):
    # Two letters, two rounds. Rows 1,2,3 are copies of the 2-by-2 biclique.
    # Use half-unit ticks for stars. Wire subdivisions and star centers are private.
    side = M*M
    adj = [[] for _ in range(14*side)]
    def add(u,v,t):
        for _ in range(t-1):
            w = len(adj)
            adj.append([u])
            adj[u].append(w)
            u = w
        adj[u].append(v)
        adj[v].append(u)
    def at(i,x,y,c,a):
        if i == 0:
            return x*M+y
        if i == 4:
            return side+x*M+y
        return 2*side + 4*((i-1)*side + x*M+y) + 2*c + a-1
    for x,y in product(range(M), repeat=2):
        for i in (1,2,3):
            if stars:
                z = len(adj)
                adj.append([])
                for c,a in product(range(2),(1,2)):
                    add(z,at(i,x,y,c,a),1)
            else:
                for a,b in product((1,2), repeat=2):
                    add(at(i,x,y,0,a),at(i,x,y,1,b),1)
        for i,a in product(range(4),(1,2)):
            c = i % 2
            u,v = ((x+a)%M,y) if not c else (x,(y+a)%M)
            add(at(i,x,y,c,a),at(i+1,u,v,c,a),6 if stars else 3)
    assert len(adj) == (57 if stars else 30)*side
    assert sum(map(len,adj)) == 2*(60 if stars else 36)*side
    return adj


def modular():
    tests = 0
    for M in (5,6,7,9):
        g,s = product_graph(M,False),product_graph(M,True)
        for x,y in product(range(M), repeat=2):
            start = x*M+y
            a,b = distances(g,start),distances(s,start)
            for i,j in product((1,2),repeat=2):
                end = M*M + (x+2*i)%M*M+(y+2*j)%M
                assert a[end] == 15 and b[end] == 30
                tests += 1
        # Same-side contraction in the star.
        c = 2*M*M
        assert distances(g,c)[c+1] == 2 and distances(s,c)[c+1] == 2
    M = 68
    g = product_graph(M,False)
    far = distances(g,0)[M*M//2]
    assert M//4 <= far <= 8*(M//2) and far>15
    print(tests,'designated distances and star replacements, H2 order',len(g),'connected distance',far,'versus test length 15')


def spheres():
    # Incidence graphs of projective planes over prime fields, girth six.
    count = 0
    for p in (2,3,5,7,11):
        v = [(1,a,b) for a,b in product(range(p),repeat=2)]
        v += [(0,1,a) for a in range(p)]+[(0,0,1)]
        n = len(v)
        g = [[] for _ in range(2*n)]
        for i,x in enumerate(v):
            for j,y in enumerate(v):
                if sum(a*b for a,b in zip(x,y))%p == 0:
                    g[i].append(n+j)
                    g[n+j].append(i)
        for z in range(2*n):
            d = list(distances(g,z).values())
            assert [d.count(i) for i in range(4)] == [1,p+1,p*(p+1),p*p]
            assert all(d.count(i)>=(p-1)**i for i in range(3))
            count += 1
    print(count,'exact sphere profiles')


def losses():
    for p in range(1,100001):
        s = isqrt(p)
        assert s*s<=p<=s*s+2*s
    print('100000 floor-loss checks')


if __name__ == '__main__':
    modular()
    spheres()
    losses()
