"""Verify a local boundary case with exact integer tests after generating the list.
The selected parameters illustrate §§5.2–5.5 before the final tuning.
"""
from math import cos, sin
from itertools import product
from fractions import Fraction

r = q = 500
layers = 312000
R = r*layers
assert Fraction(layers*q,128*r*r) == Fraction(39,8)
angles = [.1,.5,.501,.9]+[1+.001*i for i in range(496)]
W = [(round((r**3-1)*cos(t)),round((r**3-1)*sin(t))) for t in angles]
assert len(set(W)) == q <= r*r
for (i,(x,y)),(j,(z,w)) in product(enumerate(W),repeat=2):
    assert x>0 and y>0 and x*x+y*y <= r**6
    if i<j:
        assert y*z < x*w
    if i!=j:
        assert x*z+y*w < x*x+y*y
c = [(0,0)]+[(z-x,w-y) for (x,y),(z,w) in zip(W,W[1:])]
def add(a,d):
    return tuple(x+y for x,y in zip(a,d))
def inside(a):
    return all(1 <= x <= R for x in a)
def move(a,j,i):
    return add(a,c[i]) if i<j else a
a=(52000000,104000000)
b=(52059983,103890332)
assert all(R//3<=z<=2*R//3 for z in a+b)
for start,j in [(a,2),(b,4)]:
    u=start
    for i in (2,1):
        assert inside(add(u,c[i]))
        u=move(u,j,i)
    assert u == (37322299,151449015)
planned = [i for i in range(1,q) if move(u,2,i)!=move(u,4,i)]
actual = [i for i in planned if inside(move(u,2,i)) and inside(move(u,4,i))]
assert planned==[2,3] and actual==[2]
assert add(u,c[3])==(5385708,189327018)
assert Fraction(len(actual),q-1) < Fraction(2,q) <= Fraction(len(planned),q-1)
print("L10 local boundary case",u,"actual 1/499 < 2/500, proposed 2/499")
# Two independent checks on the Appendix A copy-distance arithmetic.
assert 2*1+(2-1)==3>2*1
for k,L in product(range(1,11),range(1,17)):
    for d,i,j in product(range(L),range(k),range(k)):
        z=k*d+j-i
        if z>0:
            mult=L//(d+1)
            assert z*mult<=L*k
print("chain offsets and joint charge checked on 160 grids")
