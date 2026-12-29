"""Cross-check Lemma 25 against a state-space shortest walk search."""
from itertools import product, combinations
from heapq import heappush, heappop
from math import inf

vertices = range(4)
edges = tuple(combinations(vertices, 2))

def costs(source, mode, base=None, generator=None):
    # In forced mode, states record encounter of first fault and generator.
    queue = [(0, source, False, False)]
    dist = {}
    while queue:
        d, u, hit, used = heappop(queue)
        if (u, hit, used) in dist:
            continue
        dist[u, hit, used] = d
        for v, e in adj[u]:
            if mode == "clean" and e in F:
                continue
            if mode == "forced" and not hit and e in F and e != base:
                continue
            heappush(queue, (d+weight[e], v, hit or e == base, used or e == generator))
    seek = mode == "forced"
    return [dist.get((v, seek, seek), inf) for v in vertices]

checked = impossible = coincident = 0
for weight in [(1,)*6, (0,2,7,3,0,1)]:
    for state in product(range(3), repeat=6):
        F = {j for j, s in enumerate(state) if s == 2}
        if not F:
            continue
        adj = [[] for _ in vertices]
        for j, (u,v) in enumerate(edges):
            if state[j]:
                adj[u].append((v,j))
                adj[v].append((u,j))
        all_costs = [costs(u, "all") for u in vertices]
        for x in vertices:
            clean = costs(x, "clean")
            for b,e in product(F, repeat=2):
                forced = costs(x, "forced", b, e)
                for y in vertices:
                    if b == e:
                        coincident += 1
                        answer = min(clean[u] + weight[b] + all_costs[v][y]
                                     for u,v in [edges[b],edges[b][::-1]])
                    else:
                        answer = min(clean[u] + weight[b] + all_costs[v][z] + weight[e] + all_costs[t][y]
                                     for u,v in [edges[b],edges[b][::-1]]
                                     for z,t in [edges[e],edges[e][::-1]])
                    assert forced[y] == answer, (weight,state,x,y,b,e,forced[y],answer)
                    checked += 1
                    impossible += answer == inf
print("PASS four-vertex ordered distance comparisons", checked, "coincident", coincident, "unreachable", impossible)
