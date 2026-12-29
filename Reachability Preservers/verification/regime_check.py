"""Independent finite arithmetic checks of the two Figure 1 regimes."""
from math import isqrt
from collections import Counter
from random import Random
counts=Counter()
def inspect(n,p,s,k):
    assert 0<s<=n and 1<=p<=s*n and n>=2
    if s**3<=n and n<=p*s:
        assert n**4*s**6<=p**9
        counts['corrected small-source implication']+=1
    if n*k**5>p*s or n*n*k**6>p**3:return
    if n*k<=2*p:
        assert n*k<=18*((p+8)//9)
        counts['dense']+=1
    else:
        u=n*k**5//p
        assert 1<=u<=s and p<=u*n
        assert n**4*u**6<=p**9
        assert (n*k)**5<=2*n**4*p*u
        counts['restricted']+=1
        if n**4*s**6>p**9:counts['needed smaller source budget']+=1

if __name__=='__main__':
    for n in range(2,39):
        for s in range(1,n+1):
            for p in range(1,s*n+1):
                inspect(n,p,s,1)
                assert isqrt(n*p*s)<=((p*s+n-1)//n)*n
                counts['capacity triples']+=1
    rng=Random(171011250)
    for _ in range(1000):
        k=rng.randrange(2,401)
        a=rng.randrange(3*k*k,50*k*k)
        n=a**3
        p=a*a*k*k
        s=a*k**3
        for i in (-1,0,1):
            for j in (-1,0,1):
                inspect(n,p+i,s+j,k)
            inspect(n,p+i,n,k)
    for t in range(2,502):
        n,p,s=t**3,t**2,t**2
        assert s<=p<=n and n<s**3 and n<n*s and n**4*s**6<n**9
        assert p*s==t*n and p**3==n*n and p**9<n**4*s**6
        for d in range(1,15):
            assert n**(2*d)*p**((d-1)*(d+1))<=n**(d*(d+1))
        for _ in range(5):
            a=rng.randrange(1,n+1)
            b=rng.randrange(1,p+1)
            assert a**20*b**15<=n**30
            counts['smaller scale tests']+=1
        counts['counterexample and boundary orders']+=1
    print(dict(counts))
