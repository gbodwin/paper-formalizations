"""Arithmetic review only. Compare exponents, without approximating large numbers."""
from fractions import Fraction as Q
class Scale:
    def __init__(self, *xs):
        self.x=tuple(map(Q,xs))
    def __mul__(self,y):
        return Scale(*(a+b for a,b in zip(self.x,y.x,strict=True)))
    def __truediv__(self,y):
        return self * y**(-1)
    def __pow__(self,t):
        return Scale(*(a*t for a in self.x))
    def __eq__(self,y):
        return self.x==y.x
    def __str__(self):
        return '('+', '.join(map(str,self.x))+')'
# Coordinates (m,f) for inner graph.
m,f=Scale(1,0),Scale(0,1)
nu=(m*f)**Q(1,2)
A=m**Q(3,2)*f
Ci=m
checks=[
 (m**3*f**2,A**2),
 (m**4*f**2,A**2*Ci),
 (m**3*nu,A**Q(1,2)*Ci**Q(11,4)),
 (m**3*nu**2,A*Ci**Q(5,2)),
 (f,A/Ci**Q(3,2)),
 (m**2*f,A*Ci**Q(1,2)),
 (m**3,Ci**3),
 (nu,A**Q(1,2)/Ci**Q(1,4)),
 (nu*m,A**Q(1,2)*Ci**Q(3,4))]
assert all(x==y for x,y in checks)
print('Inner count, block, distance, private-edge and repaired separation powers agree.')
# Coordinates (a,r,c) for p. 20 and first line p. 21.
a,r,c=Scale(1,0,0),Scale(0,1,0),Scale(0,0,1)
m=c**Q(1,3)
nu=r/c**3
f=nu**2/m
A=m**Q(3,2)*f
psi=nu**3/m**2
assert A==r**2/c**Q(35,6) and psi==r**3/c**Q(29,3)
N=a**3*r*m*nu**4
E=a**3*r*m**2*nu**4
assert N==a**3*r*A**2==psi*a**3*r**2/c**2
assert E==a**2*r**4/c**5*(a/r)*f==a**3*r*A**2*m
assert N==Scale(3,5,Q(-35,3)) and E==Scale(3,5,Q(-34,3))
assert E/N==m
print('Exponents in (a,r,c) for order',N,'edges',E,'density',E/N)
printed=a**3*r**5/c**Q(23,2)
print('Ratio of calculated to printed powers, order',N/printed,'density',m/c**Q(1,4))
# Keep m and c as separate formal factors for the order upper bound.
m,c,T=Scale(1,0,0),Scale(0,1,0),Scale(0,0,1)
nu=m*c**2*T
r=c**3*nu
k=m*c**4*T**3
a=r*k
assert a**3*r*m*nu**4==Scale(12,40,17)
assert 68*32**3==2228224 and 32*4096*68*32==285212672
assert 2*322056*2048==1319141376
print('For fixed budgets the order bounds have degree 17 in T and 14 in t, giving powers',Q(3,17),Q(1,14))
assert 1+3*3+2*2==14
