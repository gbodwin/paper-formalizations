"""Independent finite decoder diagnostic. Standard library only, no project imports."""
from itertools import combinations
from math import inf
from functools import lru_cache

def run(n):
    V = tuple(range(n))
    E = tuple(combinations(V, 2))
    graphs = range(1 << len(E))
    @lru_cache(None)
    def metric(g):
        D = [[0 if i == j else inf for j in V] for i in V]
        for k,(i,j) in enumerate(E):
            if (g>>k)&1:
                D[i][j] = D[j][i] = 1
        for k in V:
            for i in V:
                for j in V:
                    D[i][j] = min(D[i][j], D[i][k] + D[k][j])
        return tuple(v for row in D for v in row)
    def edges_ok(g,k,F):
        D = metric(k&~F)
        return all(D[i*n+j] <= 3 and D[j*n+i] <= 3
            for b,(i,j) in enumerate(E) if (g&~F)>>b&1)
    def ratio_ok(g,k,F):
        return all(b <= 3*a for a,b in zip(metric(g&~F),metric(k&~F)))
    def test_decoder(C,faults):
        count = 0
        for F in faults:
            legal = [g for g in C if F&~g == 0]
            if not legal:
                continue
            out = list(map(max,zip(*(metric(g&~F) for g in legal))))
            for g in legal:
                for a,b in zip(metric(g&~F),out):
                    assert a <= b <= 3*a
                    count += 1
        return count
    for f in sorted({0,1,2,len(E)}):
        faults = [F for F in graphs if F.bit_count() <= f]
        pairs = set()
        sources = 0
        for g,k in combinations(graphs, 2):
            shared = True
            for F in faults:
                for a,b in ((g,k),(k,g)):
                    if F&~a == 0:
                        assert edges_ok(a,b,F) == ratio_ok(a,b,F)
                        sources += 1
                        if F&~b == 0 and not ratio_ok(a,b,F):
                            shared = False
            if shared:
                pairs.add((g,k))
        checked = sum(test_decoder(C, faults) for C in pairs)
        triples = 0
        for C in combinations(graphs,3):
            if all(pair in pairs for pair in combinations(C,2)):
                triples += 1
                checked += test_decoder(C,faults)
        print(f'n={n} f={f} ordered_source_tests={sources} compatible_pairs={len(pairs)} compatible_triples={triples} reader_queries={checked}')
    if n==4:
        G = [sum(1<<b for b,(i,j) in enumerate(E) if j<3 or i==x) for x in range(3)]
        f1 = [F for F in graphs if F.bit_count() <= 1]
        assert all(edges_ok(a,b,F) for a in G for b in G for F in f1 if F&~a==0)
        assert test_decoder(G,f1) == 240
        F = 1 << E.index((1,3))
        assert (F&~G[0]) and not(F&~G[1])
        assert metric(G[0]&~F)[3] == 1 and metric(G[1]&~F)[3] == inf
        print('K3 plus one private leaf attachment passes for actual f=1 and fails for arbitrary labels.')
for n in range(5):
    run(n)
