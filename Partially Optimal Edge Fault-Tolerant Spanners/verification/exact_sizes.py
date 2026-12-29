"""Stress integer rounding, scale transitions, padding and the geometry-free overlap."""
from math import isqrt
from random import Random
rng=Random(210211360)
def test(N,f,C):
    assert 2**29<=N and 2<=f<=N and N<=(C*f)**11
    # Direct integer square and 21st-root tests via a binary search on exponents.
    def fits(j):
        q=1<<(2*j+1)
        return q<=f and 16**2*q**21*f<=N*N
    left,right=0,f.bit_length()
    assert fits(left) and not fits(right)
    while left+1<right:
        m=(left+right)//2
        if fits(m):left=m
        else:right=m
    q=1<<(2*left+1)
    a=isqrt(f//q)
    b=q*a
    assert 1<=a and a*b<=f<=4*a*b
    S=(1+q**3)*(1+q**6)
    P,L=(q*q+1)*S,(q+1)*S
    M=P*a+L*b
    E=P*(q+1)*a*b
    loss=(4*C)**11+2**26
    assert q**11*a<=M<=16*q**11*a<=N<=loss*q**11*a
    assert E==L*(q*q+1)*a*b
    x=min(f,N//2)
    assert 6*x*(N-x)>=f*N
    H=max(E,x*(N-x))
    assert f**3*N**8<=4**3*(16*loss)**8*H**7
    if N<=f**4:assert f**3*N**8<=6**7*(x*(N-x))**7
    return (4*q>f,16**2*(4*q)**21*f>N*N,N<=f**4)
cases=set()
for j in range(1,16):
    q=2*4**j
    for f in [q-1,q,q+1,q**2-1,q**3,q**4+1]:
        for N0 in [2**29,16*isqrt(q**21*f),isqrt(256*q**21*f),f**4,f**11]:
            for N in range(N0-2,N0+3):
                for C in (1,2,4,25):
                    if 2**29<=N and 2<=f<=N and N<=(C*f)**11:cases.add((N,f,C))
for _ in range(6000):
    n=rng.randrange(30,700)
    N=rng.randrange(1<<(n-1),1<<n)
    C=rng.randrange(1,18)
    f=rng.randrange(2,N+1) if rng.randrange(2) else 2**rng.randrange((n+10)//11,(n+3)//4)
    cases.add((N,f,C))
results=[test(*case) for case in cases]
assert {r[:2] for r in results}=={(True,False),(False,True),(True,True)}
print('PASS',len(cases),'exact-size trials including both scale limits and their overlap')
print('PASS',sum(r[2] for r in results),'geometry-free quartic overlaps')
