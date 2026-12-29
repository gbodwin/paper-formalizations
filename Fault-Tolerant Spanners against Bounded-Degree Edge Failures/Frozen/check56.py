from pathlib import Path
from ast import literal_eval
from itertools import product, combinations
from collections import Counter
smoke=Path(__file__).with_name('Smoke.log').read_text().splitlines()
assert literal_eval(''.join(smoke[5:-1]))==[(i.bit_count(),0) for i in range(64)]
assert literal_eval(smoke[-1])==(120,0)
for line,edges in zip(smoke[:4],[[],[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,3)],list(combinations(range(4),2))]):
    k,g=literal_eval(line)
    assert sorted(k+g)==sorted(edges) and not set(k)&set(g)
assert literal_eval(smoke[4])==[list(combinations(range(4),2))]
print('Lean split smoke: 64 labelled graphs on 4 vertices and K16 (cut all), partitions and cheap branch matched')
def requests(edges,q,out=(),inc=()):
    yield tuple(zip(out,inc))
    for a,b in edges:
        if out.count(a)<q and inc.count(b)<q:
            yield from requests(edges,q,out+(a,),inc+(b,))
def short(g,a,b,r):
    if tuple(sorted((a,b))) in g: return [tuple(sorted((a,b)))]
    if r==2:
        v=3-a-b
        p=[tuple(sorted((a,v))),tuple(sorted((v,b)))]
        if all(e in g for e in p):return p
count=good=run=0
E=list(combinations(range(3),2))
for bits in product([0,1],repeat=len(E)):
    g=[e for e,b in zip(E,bits) if b]
    arcs=g+[e[::-1] for e in g]
    one=list(requests(arcs,1))
    for r,q in product((1,2),repeat=2):
        for jobs in requests(arcs,q):
            used=Counter()
            failed=[]
            for a,b in jobs:
                z=short([e for e in g if used[e]<q],a,b,r)
                if z is None: failed.append((a,b))
                else: used.update(z)
            cut=[e for e in g if used[e]>=q]
            keep=[e for e in g if e not in cut]
            assert all(short(keep,a,b,r) is None for a,b in failed)
            assert len(cut)*q<=r*(len(jobs)-len(failed))
            count+=1
            if all(r*sum(short(keep,a,b,r) is None for a,b in s)<=len(cut) for s in one):
                assert len(failed)*2<=len(jobs)
                good+=1
            run+=bool(failed)
assert run>0 and good>0
print('Saturation passes',count,'blocked cases',run,'qualifying cut checks',good)
def check(u,e,D,f):
    d=20*u*e
    n=1<<d
    L=d+1
    k=4*u*u
    h=D*u
    H=h*u**20
    k0=4*L**2
    A=8192*3*L*L*k0**2*(k0+1)**2
    B=A+2*A*4*(4*L)*(8*k0*k0*D*L)*(6*L)
    J=(3200*L+64*64*40*6*L)*11//10
    cap=max(3200*L,3*L*(B+1)*D*L**21)
    P=36+L*L+B+216*max(8*L+2,2**14,(5*2**3000)**2)+46080*B*(3*L)*cap*J
    x=1<<e
    W=f*x**10
    y=1<<(L//k)
    m=4*y
    M=8*k*k*h
    T=3*u
    assert m**k>=n and y**(3*u*u)<=n and 4*T*M<=H
    assert x>=P>=B and P>=H and P>=J
    assert 60*2*(3*L)*J*(x+1)**7*f<=W
    for w in (W,W*B*H):
        b=1<<(w//A).bit_length()
        assert n<=b**T and w<=n*n and w<=2*A*(b//2)
        rate=m*L*4*T*b
        assert n*rate<1<<(4*L)
        cost=n*(k+1)**2*rate*2*m*m*M
        assert cost==h*n*(4096*T*L*k*k*(k+1)**2*b)*y**3
        assert cost<=h*n*w*y**3
        assert 2*A*4*(4*L)*M*2*T<=B
for u,D in product([2,3,5,11],(16,32)):
    for f in (1,17):check(u,6020,D,f)
print('Activated scale checks 16 settings, 32 weight configurations, original and enlarged cut charges')

