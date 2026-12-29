"""Small exact checks for the correction ledger. All vertex budgets are one.
In a finite list of eligible ordered pairs the maximum mass of an integral
unit-budget demand is the maximum number of source/target-disjoint assignments.
Each partial injection extends to a permutation, so enumeration is exact.
These tests supplement the Lean proofs.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import inf

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def distances(edges):
    n = 1 + max(max(e) for e in edges)
    d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for (i, j), w in edges.items():
        assert w >= 0 and i < j
        d[i][j] = d[j][i] = Q(w)
    for k, i, j in product(range(n), repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def apply(edges, cut, scale=2):
    assert set(cut) <= set(edges) and all(x >= 0 for x in cut.values())
    return {e: Q(w) + scale * cut.get(e, 0) for e, w in edges.items()}


def stage(edges, cut):
    before = distances(edges)
    after = distances(apply(edges, cut))
    n = len(before)
    eligible = {(i, j) for i, j in product(range(n), repeat=2)
                if before[i][j] <= 1 and after[i][j] > 2}
    volume = max(sum(pair in eligible for pair in enumerate(p))
                 for p in permutations(range(n)))
    return volume, eligible


def reciprocal(e):
    return {e, e[::-1]}


def scaled_mass_for_star(root, children, both=False):
    """A.3 for a rooted star, then A.5 with alpha = 1 and one copy per vertex."""
    endpoints = list(children)
    if len(endpoints) % 2:
        endpoints.append(root)
    assert len(set(endpoints)) == len(endpoints)
    matching = set(zip(endpoints[::2], endpoints[1::2]))
    if both:
        matching |= {e[::-1] for e in matching}
    return {e: Q(1, 2) for e in matching}


xy, yz, xz, ab, cd = (0, 1), (1, 2), (0, 2), (2, 3), (4, 5)
one = {xy: 1}
assert apply({xy: 0}, one, 1)[xy] == 1
assert stage(one, one) == (2, reciprocal(xy))
assert Q(1, 4) < Q(1, 2) and apply(one, {xy: Q(1, 4)})[xy] == Q(3, 2)
assert 1 > Q(1, 2) * len(one)
print("Intro and 5.2: cost 1/4 < 1/2 on an expanding output; sparse cut cost 1 > 1/2")

edges = {xy: 1, ab: 1}
terms = []
for e in [xy, ab]:
    v, pairs = stage(edges, {e: 1})
    assert pairs == reciprocal(e) and v == 2
    terms.append((1, v))
    edges = apply(edges, {e: 1})
assert min(edges.values()) > 1
assert sum(Q(x, y) for x, y in terms) == 1
assert Q(sum(x for x, y in terms), sum(y for x, y in terms)) == Q(1, 2)
print("Sections 4 and 5: sum of ratios = 1, combined ratio = 1/2")

edges = {xy: 0, ab: 0}
first = {xy: 2, ab: Q(1, 5)}
assert stage(edges, first) == (2, reciprocal(xy))
after = apply(edges, first)
assert first[xy] + 100 * first[ab] == 22 <= 35 * 2
assert after[xy] > 1 and 100 * (2 - after[ab]) / 2 == 80 > 35 * 2
scaled = apply(edges, {e: 2 * v for e, v in first.items()})
extra = {ab: Q(13, 20)}
assert stage(scaled, extra) == (2, reciprocal(ab))
assert 100 * extra[ab] == 65 <= 35 * 2
print("5.1: unscaled maximal, scaled admits a further cut of cost 65 and volume 2")

triangle = {xy: 1, yz: 1, xz: 1}
v, pairs = stage(triangle, triangle)
assert v == 3 and {xy, yz, xz[::-1]} <= pairs
assert not reciprocal(xy) <= {xy, yz, xz[::-1]}
print("A.1: an asymmetric directed 3-cycle attains the maximum volume 3")

for both in (False, True):
    mass = sum(scaled_mass_for_star(0, [1], both).values())
    repeated = [reciprocal(xy)] * 3
    assert len({tuple(sorted(pair)) for D in repeated for pair in D}) == 1
    assert mass < Q(sum(map(len, repeated)), 4) == Q(3, 2)
    three = {xy: 1, ab: 1, cd: 1}
    v, pairs = stage(three, three)
    assert v == 6 and reciprocal(xy) <= pairs and mass < Q(v, 4)
    print(f"A.5 through A.7: both directions = {both}, mass {mass} < 3/2")

path = {xy: 1, yz: 1}
for e in (xy, yz):
    assert stage(path, {e: 1}) == (2, reciprocal(e))
    path = apply(path, {e: 1})
pairing = scaled_mass_for_star(1, [0, 2])
assert pairing == {xz: Q(1, 2)} and sum(pairing.values()) < Q(2 + 2, 4)
print("A.6 and A.7: canonical pairing on the two-edge path has mass 1/2 < 1")

two = {xy: 1, yz: 1}
mid = apply(triangle, two)
end = apply(mid, two)
assert distances(triangle)[1][2] <= 1 < distances(mid)[1][2]
assert distances(mid)[0][1] > 2 and distances(end)[1][2] > 2
assert apply(triangle, {xy: 4, yz: 4}, 1) == end
assert distances(end)[0][2] == 1
print("A.7(ii): original-only nearness permits output distance 1, not strictly above 1")
