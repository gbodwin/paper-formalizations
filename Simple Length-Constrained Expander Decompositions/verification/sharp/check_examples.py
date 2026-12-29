"""Finite cross-check of the two families, independent of Lean. Standard library only."""
from collections import deque
from fractions import Fraction as F
from itertools import product

def verify(vertices, edges, h, s, length, girth):
    adj = {v:set() for v in vertices}
    assert len(edges) == len(set(edges))
    for u,v in edges:
        assert u != v and u not in adj[v]
        adj[u].add(v)
        adj[v].add(u)
    assert min(map(len,adj.values())) > 0
    assert 2 <= s and length < h and (girth-1)*length > h*s
    # Remove each direct edge. Explore all shorter detours independently.
    for x,y in edges:
        todo = deque([(x,0)])
        seen = {x}
        while todo:
            u,d = todo.popleft()
            if d >= girth-2:
                continue
            for v in adj[u]:
                if (u,v)==(x,y) or v in seen:
                    continue
                assert v != y
                seen.add(v)
                todo.append((v,d+1))
    q = 1+1/(s-1)
    assert 2*h*((s-1)/2)*q == h*s
    assert length+h*s > h*s
    n,m = len(adj),len(edges)
    print(f"n={n} m={m} h={h} s={s} s'={(s-1)/2} "
          f"cost lower bound={m*(h-length)/(h*s)} union loss at least={q*2*m/n}")

for a in (1,2,3,7,13):
    verify(list(range(2*a)),list(product(range(a),range(a,2*a))),10,F(5,2),9,4)
for p in (2,3,5,7):
    vertices = list(product((0,1),range(p),range(p),range(p)))
    edges = [((0,x,y,z),(1,t,(x*t-y)%p,(x*x*t-z)%p))
             for x,y,z,t in product(range(p),repeat=4)]
    assert len(vertices)==2*p**3 and len(edges)==p**4
    verify(vertices,edges,20,F(13,2),19,8)
