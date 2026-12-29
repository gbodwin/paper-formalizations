"""Independent integer spot checks. No assumption that the examples reach the eventual threshold."""
from math import isqrt
from random import Random
rng=Random(171003164)
A0=262144
a=64**3*A0
A=36*a
L=2**20
K=4*(L*(1+2*A))**2
def test_bill(n,h,m):
    G=n*(isqrt(n)+1)
    cap=lambda i:L*G*2**(10*i)
    def bill(x):
        # All omitted terms are zero, since A*h*m < 2**(11*i) there.
        return min(x,L*h*G)+sum(A*h*min(x,cap(i))//(2**(11*i)) for i in range(min(n+1,(A*h*m).bit_length()//11+1)))
    assert 0 < m <= n*n
    cost=bill(m)
    assert cost**2<=K*h*h*n**3
    if m<=L*h*G:
        assert cost>=m
        return 0
    i=0
    while cap(i)<m:i+=1
    u=2**i
    assert i<=n and h<=u**10 and 1024*u**10*G<=m<=cap(i)
    for z in (1,m//2,m-1,m,rng.randrange(1,m+1)):
        assert bill(m-z)+A*h*z//u**11<=cost
    return 1
count=0
for _ in range(1000):
    n=2**rng.randrange(1,601)+rng.randrange(9)
    h=rng.randrange(1,2**rng.randrange(1,90))
    count+=test_bill(n,h,rng.randrange(1,n*n+1))
assert 0<count<1000
print('1000 budgets checked including',count,'nonliteral cases with five deductions each')
for e in (650,680,700):
    h=2**e
    f=h**4
    n=2**20000+17
    s=isqrt(n)+1
    c=32*a*(f+1)
    for i in (70,85,600,800):
        u=2**i
        m=1024*u**10*n*s
        r=u**12
        B=8+s//(c*r*r)
        D=r**3*c*B
        g=1+2*r*c
        T=u**20
        assert h<=u**10 and (8*c)**3<=s and m<=n*n
        assert r.bit_length()*8*a<=u and T.bit_length()**4<=u
        assert D*n**4<=m**3 and 512*n**3*T<=m*m and u**11<=m
        for j in range(3):
            assert D//(4*64**j*A0)>=D//(8*64**j*A0)>0
            assert D%r==0
            D//=r
        assert D==c*B and 6*2*B*f*2*a<D
        w=2*m//u**11+1
        assert 3*w*u**11<=9*m
        if f<u**5:
            assert g<=T
        else:
            assert u<=h and g<=s
            Q=L*h**10*(1+2*h**12*c)
            J=c*(Q*h**20+2)
            assert m*g<=n*Q*s
            # Substitute the largest allowed upper bound for 2^J t J.
            assert Q*s*T+s<J*r*r*B
            # Test the patch charge at the minimum sufficient bit width.
            W=T.bit_length()*T+2*f*T*T
            t=W*W
            price=T.bit_length()*T+W*2*f*T*T+2*T.bit_length()*u**10*t
            assert price*u**11<=A*h*T*t
print('12 scale, transfer and path checks. 6 patch and J checks using symbolic threshold substitution.')
print('These are separate arithmetic checks. They do not instantiate an entire asymptotic oracle.')
print('Absolute squared coefficient',K)
