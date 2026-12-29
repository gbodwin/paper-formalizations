"""Independent controls for the approved v1 proof. No Lean data is read."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from random import Random

# Review.md hub with five triangles and ten further leaves, all ordered halves.
# Edge labels of a triangle are (spoke, matching edge, spoke). An alternating
# order of high labels tests both possible locations for the maximum.
triangles = [(i,21+j,i+1) for j,i in enumerate(range(1,10,2))]
weights = dict(zip(range(1,26), Random(501).sample(range(25),25)))
blocks = set()
for t in triangles:
    lo,mid,hi = sorted(t,key=weights.get)
    blocks.add((hi,mid))
cycles = 0
unique_divisions = 0
for half in combinations(range(1,21),10):
    left = set(half)
    cross = [t if t[0] in left else t[::-1] for t in triangles
             if (t[0] in left) != (t[2] in left)]
    # Two opposite traversals between the new copies make a six-cycle.
    for a,b in combinations(cross,2):
        walk = a + b[::-1]
        assert len(set(walk)) == 6
        peak = max(walk,key=weights.get)
        subcycle = a if peak in a else b
        assert any((peak,e) in blocks for e in subcycle)
        cycles += 1
    unique_divisions += 1
assert unique_divisions == comb(20,10)
assert cycles == comb(5,2)*4*comb(16,8)
print('PASS',unique_divisions,'ordered equitable divisions and',cycles,'six-cycle projections')

# An actual dense graph with nontrivial repeated splits. The first 145 vertices
# form a clique and vertex zero sees all others. k=f=1 so B may be empty.
n=640
edges = list(combinations(range(145),2))+[(0,i) for i in range(145,n)]
m=len(edges)
assert 2*m>=32*n
for seed in range(12):
    rnd=Random(seed)
    endpoints=[list(e) for e in edges]
    origin=list(range(n))
    while True:
        inc=[[] for _ in origin]
        for e,(u,v) in enumerate(endpoints):
            inc[u].append(e)
            inc[v].append(e)
            assert (origin[u],origin[v])==edges[e]
        heavy=[u for u,star in enumerate(inc) if n*len(star)>=8*m]
        reached=sum(n*len(star)>=2*m for star in inc)
        assert len(origin)-n<=reached<=n
        if not heavy: break
        u=rnd.choice(heavy)
        v=len(origin)
        origin.append(origin[u])
        for e in rnd.sample(inc[u],len(inc[u])//2):
            ends=endpoints[e]
            ends[ends.index(u)]=v
    assert n+1<len(origin)<=2*n and max(map(len,inc))*len(origin)<16*m
    assert len(set(map(tuple,endpoints)))==m
print('PASS repeated dense splits,',n,'to',len(origin),'vertices,',m,'edges, 12 orders')

# Exact cleaned mean for k=1 on K129 with blocks (2,0),(2,1).
# All other edges are independent singleton contributions. Every retained
# edge is one unoriented length-one path after cleaning.
n=129
m=n*(n-1)//2
p=Fraction(4*n,m)
e0=b0=e1=Fraction(0)
for x,y,z in product((0,1),repeat=3):
    size=x+y+z
    weight=p**size*(1-p)**(3-size)
    active=z*(x+y)
    deleted=int(active>0)
    e0+=weight*(size+(m-3)*p)
    b0+=weight*active
    e1+=weight*(size-deleted+(m-3)*p)
assert e0==4*n and b0==2*p*p and e1==4*n-2*p*p+p**3
assert e1>e0-b0 and e1>=3*n and e1-n>=2*n
print('PASS repeated-deletion mean',e1,'at probability',p)

# Direct counting of unblocked alternating 2-paths in random subgraphs
# of the incidence graph of the projective plane over F5. Distinct points
# have exactly one common line, so no four-cycle and no blocks.
vectors=[(1,a,b) for a,b in product(range(5),repeat=2)] + [(0,1,b) for b in range(5)]+[(0,0,1)]
adj=[{j for j,y in enumerate(vectors) if sum(a*b for a,b in zip(x,y))%5==0} for x in vectors]
assert all(len(a&b)==1 for a,b in combinations(adj,2))
inc=[(i,31+j) for i,x in enumerate(adj) for j in x]
assert len(inc)==186
rnd=Random(44)
for trial in range(200):
    selected=[e for e in inc if trial==0 or rnd.randrange(10)<9]
    rnd.shuffle(selected)
    total=sum(bool(set(e)&set(d)) for e,d in combinations(selected,2))
    assert len(selected)-124<=total
print('PASS pointwise path inequality for 200 ordered incidence samples')

# Rounding boundaries include nonintegral sqrt(f/q). These sizes are for
# the raw blow-up only. All comparisons use integer arithmetic.
cases=0
for q in (2,8,32,128,512,2048):
    S=1+q**3+q**6+q**9
    n=(q*q+1)*S
    lines=(q+1)*S
    for a in (1,2,3,17,q,10**12):
        for f in (q*a*a,q*(a+1)**2-1):
            X=n*a
            Y=lines*q*a
            N=X+Y
            M=n*(q+1)*q*a*a
            for Z in (X,Y):
                assert n**21*f**11<=8**21*4**11*Z**22
                assert Z**22<=8**22*n**21*f**11
            assert n**12*f**11<=8**12*4**11*M**11
            assert M**11<=8**22*n**12*f**11
            assert f**3*N**8<=4**3*16**8*M**7
            assert M**7<=8**14*f**3*N**8
            cases+=1
print('PASS',cases,'two-sided raw counts')
