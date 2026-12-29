"""Supplement to the evidence commit. Exhaust the unit triangle examples in A.1–A.2.
An ordered demand with budgets one is a partial injection, represented by its
support. All arithmetic on cut values and weighted shortest paths is exact.
"""
import contextlib
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import os
import runpy

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

with open(os.devnull, 'w') as silent, contextlib.redirect_stdout(silent):
    helpers = runpy.run_path(str(Path(__file__).with_name('check_source_examples.py')))
stage, apply = helpers['stage'], helpers['apply']
V = range(3)
T = dict.fromkeys(combinations(V, 2), 1)


def maximizing(before, cut):
    maximum, eligible = stage(before, cut)
    feasible = [set(D) for m in range(4) for D in combinations(eligible, m)
                if len({x for x, y in D}) == len({y for x, y in D}) == m]
    assert max(map(len, feasible)) == maximum
    return [D for D in feasible if len(D) == maximum]


demands = maximizing(T, T)
assert len(demands) == 2
for D in demands:
    assert len(D) == 3 and all((y, x) not in D for x, y in D)
    full = [((x, 'out'), (y, 'in')) for x, y in D]
    assert len({z for edge in full for z in edge}) == 6
    counts = [sum(roles[x] == 'out' and roles[y] == 'in' for x, y in D)
              for roles in product(('in', 'out'), repeat=3)]
    assert sum(counts) == 6 and max(counts) == 1
print('A.1 passed. Cost 3, two maximizing directed cycles, each mass 3. Mean retained mass 3/4.')

cuts = {e: {f: 1 if f == e else Fraction(1, 4) for f in T} for e in T}
for e, cut in cuts.items():
    assert sum(cut.values()) == Fraction(3, 2)
    assert maximizing(T, cut) == [{e, e[::-1]}]
for order in permutations(T):
    edges = T
    prefix_mass = []
    for e in order:
        prefix_mass.append(len(maximizing(edges, cuts[e])[0]))
        edges = apply(edges, cuts[e])
    assert prefix_mass == [2, 0, 0]
    # All three edges incident pairwise force singleton insertions.
    a, b, last = map(set, order)
    assert len(a & b) == 1 and a ^ b == last
print('A.2 passed. Each cost 3/2. Original metric masses 2,2,2. Prefix masses 2,0,0 in all six orders.')
