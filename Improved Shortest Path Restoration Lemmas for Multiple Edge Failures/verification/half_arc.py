"""Check the p. 8 obstruction by BFS in the actual undirected edge sets."""
from collections import deque

def distance(edges, deleted, start, finish):
    adj = {}
    assert deleted <= edges
    for x, y in edges - deleted:
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    dist = {start: 0}
    todo = deque([start])
    while todo:
        x = todo.popleft()
        for y in adj.get(x, []):
            if y not in dist:
                dist[y] = dist[x] + 1
                todo.append(y)
    return dist[finish]

g, m, n = 5, 32, 63
blue = {(2**i, 2*m - 4*2**i) for i in range(g-2)}
yellow = {(4*2**i, 2*m - 2**i) for i in range(g-2)}
curve = {(i, i+1) for i in range(1, n)}
edges = blue | yellow | curve
for start, end, faults in [(1, n, blue | yellow),
                           (1, m, yellow | {(m, m+1)}),
                           (m, n, blue | {(m-1, m)})]:
    assert len(faults) == (6 if (start, end) == (1, n) else 4)
    assert not any((i, i+1) in faults for i in range(start, end))
    d = distance(edges, faults, start, end)
    assert d == end - start
    print((start, end), sorted(faults), "distance", d)
