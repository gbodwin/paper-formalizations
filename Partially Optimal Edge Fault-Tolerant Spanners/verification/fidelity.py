"""Small independent controls for the reading and the repaired proofs."""
from itertools import combinations, permutations, product
from collections import deque
from math import isqrt

def girth(adj):
    minimum=float('inf')
    for x in adj:
        q=deque([(x,None,0)])
        seen={x:0}
        while q:
            v,p,d=q.popleft()
            for y in adj[v]:
                if y==p:continue
                if y in seen: minimum=min(minimum,seen[y]+1+d)
                else:
                    seen[y]=d+1
                    q.append((y,v,d+1))
    return minimum

# An equitable vertex split may create a simple cycle.
# Five triangles on a common hub, with extra leaves making the split threshold explicit.
windmill=[(0,i) for i in range(1,21)]+[(i,i+1) for i in range(1,11,2)]
assert 20*21>=4*2*len(windmill)
split=[(21 if x==0 and y%2==0 else x,y) for x,y in windmill]
assert sum(21 in e for e in split)==sum(0 in e for e in split)==10
assert all(e in split or e[::-1] in split for e in zip([0,1,2,21,4,3],[1,2,21,4,3,0]))
# Removing hub 0 from the original leaves only a matching and singletons.
assert max(sum(i in e for e in windmill if 0 not in e) for i in range(1,21))==1
print('PASS equitable split of degree-20 hub creates a simple 6-cycle')

# Direct point and line permutations, independent of the incidence BFS.
cases=literal_only=0
for size in (2,3,4):
    points=range(size)
    orders=[tuple(permutations(points,j)) for j in range(2,size+1)]
    for mask in range(1<<(size*size)):
        lines=[{i for i in points if mask & (1<<(i+size*j))} for j in points]
        adj={i:set() for i in range(2*size)}
        for j,row in enumerate(lines):
            adj[size+j]=row
            for i in row:adj[i].add(size+j)
        g=girth(adj)
        literal=any(len(line)>=2 for line in lines)
        if literal and g==float('inf'):literal_only+=1
        def smallest():
            for j,seq in enumerate(orders,2):
                for vs in seq:
                    if vs[0]!=min(vs): continue
                    req=[adj[a]&adj[b] for a,b in zip(vs,vs[1:]+vs[:1])]
                    if not all(req):continue
                    if any(len(set(ls))==j for ls in product(*req)):return 2*j
            return float('inf')
        assert g==smallest()
        cases+=1
print('PASS',cases,'incidence structures,',literal_only,'acyclic structures with a literal 2-gon')

# Check the three exact mass equations by enumeration. The cover consists
# of lists with possible shared edges and opposite orientations.
totals=0
for q in range(1,6):
    for b in ([(2,0),(2,1)],[(1,0),(2,0),(3,2)]):
        edges=range(5)
        for k in range(1,5):
            cover=[p for p in permutations(edges,k) if all(i not in p or j not in p for i,j in b)]
            mc=bc=cc=del_count=0
            for colors in product(range(q),repeat=len(edges)):
                picked={i for i,x in enumerate(colors) if x==0}
                blocks=[(i,j) for i,j in b if i in picked and j in picked]
                mc+=len(picked)
                bc+=len(blocks)
                cc+=sum(all(i in picked for i in p) for p in cover)
                del_count+=len({i for i,j in blocks})
                totals+=1
            assert mc*q==len(edges)*q**len(edges)
            assert bc*q**2==len(b)*q**len(edges)
            assert cc*q**k==len(cover)*q**len(edges)
            assert del_count<=bc
            if b[0][0]==b[1][0]:assert del_count<bc
print('PASS',totals,'coloring cases with three separate survival counts')

def root(n):
    lo,hi=0,n+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**11<=n:lo=mid
        else: hi=mid
    return lo
ztests=ctests=0
for C in range(1,8):
    for base in range(1,30):
        for d in (0,1,11,100,10000):
            n=(C*base)**11+d
            q=root(n)//C
            assert q>=base and (C*q)**11<=n<=(2*C*q)**11
            for r in (1,2,10):
                x=root(n**r)
                for u in (max(1,(x+1+C-1)//C),C*x):
                    if n**r<=(C*u)**11 and u**11<=C**11*n**r:
                        assert q**r<=u<=C*(2*C)**11*q**r
                        ztests+=1
for n in range(1,130):
    for q in range(1,n+1):
        for fun in (lambda x:x,lambda x:q,lambda x:max(q,isqrt(x)),lambda x:q if x<n*2 else x):
            a=next(i for i in range(n+1) if fun(n*(i+1))<q*(i+1)**2)
            assert a>=1 and q*a**2<=fun(n*a)<=4*q*a**2
            ctests+=1
print('PASS',ztests,'normalization cases and',ctests,'prescribed budget cases')
