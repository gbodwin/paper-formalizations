"""Independent exact-rational checks of small finite laws, including degeneracies."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so checks remain active")
count = 0
for n in range(5):
    sets = range(1 << n)
    for r in (Q(0), Q(1, 7), Q(1, 3), Q(1, 2), Q(3, 4), Q(1)):
        mass = [r**s.bit_count() * (1-r)**(n-s.bit_count()) for s in sets]
        assert sum(mass) == 1
        mu = n*r
        assert sum(mass[s]*s.bit_count() for s in sets) == mu
        assert sum(mass[s]*s.bit_count()**2 for s in sets) == mu**2 + mu*(1-r)
        for a, b in product(sets, repeat=2):
            pa = sum(mass[s] for s in sets if a & s)
            pb = sum(mass[s] for s in sets if b & s)
            both = sum(mass[s] for s in sets if a & s and b & s)
            assert pa == 1 - (1-r)**a.bit_count()
            assert both == pa + pb - 1 + (1-r)**(a | b).bit_count()
            assert both >= pa * pb
            if a.bit_count()*r >= Q(1, 3):
                assert pa >= Q(1, 4)
                if b.bit_count()*r >= Q(1, 3):
                    assert both >= Q(1, 16)
            count += 1
print(f"PASS {count} ordered neighborhood and rate cases on 0 to 4 vertices")
