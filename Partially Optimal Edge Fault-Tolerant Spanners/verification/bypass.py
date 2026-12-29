"""Independent model of sibling deletion and the tight bypass length."""
from collections import deque
def distance(edges,s,t):
    adj={}
    for v,w in edges:
        adj.setdefault(v,[]).append(w)
        adj.setdefault(w,[]).append(v)
    queue=deque([(s,0)])
    visited={s}
    while queue:
        v,d=queue.popleft()
        if v==t:return d
        for u in adj.get(v,[]):
            if u not in visited:
                visited.add(u)
                queue.append((u,d+1))
    return float('inf')
count=0
for girth in (14,16,18):
    base=[(i,(i+j)%girth) for i in range(0,girth,2) for j in (-1,1)]
    for a,b in ((1,1),(1,3),(2,3),(3,4)):
        E={((u,i),(v,j)) for u,v in base for i in range(a) for j in range(b)}
        assert len(E)==girth*a*b
        for s,t in E:
            F={(x,y) for x,y in E if (x[0],y[0])==(s[0],t[0])}-{(s,t)}
            assert len(F)==a*b-1
            assert distance(E-F-{(s,t)},s,t)==girth-1
            count+=1
print('PASS',count,'copy-deletion tests on cycle blow-ups, girths 14, 16 and 18')
samples=0
for q in range(1,50):
    for f in range(q,1000):
        from math import isqrt
        a=isqrt(f//q)
        b=q*a
        N=q**11*a+q**10*b
        M=q**12*a*b
        assert a*b<=f<=4*q*a*a and N<=2*f**11 and f**3*N**8<=64*2**8*M**7
        samples+=1
print('PASS',samples,'integral rounding and exponent tests')
