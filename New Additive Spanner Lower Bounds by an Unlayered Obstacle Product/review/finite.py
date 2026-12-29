"""Independent finite regression checks. Uses only the Python standard library."""
from itertools import combinations
from collections import deque
from fractions import Fraction
from math import isqrt

def distances(edges,start):
    adj={}
    for a,b in edges:
        adj.setdefault(a,[]).append(b)
        adj.setdefault(b,[]).append(a)
    todo=deque([start]); d={start:0}; count={start:1}
    while todo:
        a=todo.popleft()
        for b in adj.get(a,[]):
            if b not in d:
                d[b]=d[a]+1
                count[b]=0
                todo.append(b)
            if d[b]==d[a]+1: count[b]+=count[a]
    return d,count

U=list(combinations(range(4),2))
cuts=0
for mask in range(64):
    E={e for i,e in enumerate(U) if (mask>>i)&1}
    for k in range(4):
        links={}
        for e in E:
            route=[e[0]]+[(e,i) for i in range(k)]+[e[1]]
            for a,b in zip(route,route[1:]):links[a,b]=e
        assert len(links)==len(E)*(k+1)
        for x,y in U:
            d,c=distances(E,x)
            if y not in d: continue
            expected=(k+1)*d[y]
            assert distances(links,x)[0][y]==expected
            if c[y]>1: continue
            for f,e in links.items():
                if distances(E-{e},x)[0].get(y,100)<=d[y]:continue
                assert distances(set(links)-{f},x)[0].get(y,100)>=expected+k+1
                cuts+=1
print(cuts,'unique-route link deletions tested by BFS on every four-vertex graph, k = 0 through 3')

def plus(p,q):return tuple(x+y for x,y in zip(p,q))
inequalities=0
for c in range(2,41):
    r=c**102
    # Compute by differences rather than division by two.
    e=[None,(r-c+1,sum(range(1,c+1)))]
    for j in range(1,c):e.append(plus(e[-1],(1,-j)))
    assert plus((2,1),e[1])==plus((1,2),e[2])
    if c>=3:
        assert plus((3,2),e[1])==plus((1,5),e[3])
        assert plus(plus((3,2),e[1]),e[3])==plus(plus((3,1),e[2]),e[2])
    for i,(x,y) in enumerate(e[1:],1):
        assert 2*(x-y)>=r
        cols=[(s*u-x,s*v-y) for u,v in e[1:] for s in (-1,1)]
        for dx,dy in cols:
            assert dy<=min(-i*dx,(1-i)*dx)
            inequalities+=2
        if i==1:
            assert max(Fraction(-dy,dx) for dx,dy in cols if dx<0)<0
            assert (0,0) in cols and (1,-1) in cols
        assert max(Fraction(-dy,dx) for dx,dy in cols[::2])==Fraction(-cols[-2][1],cols[-2][0])
print(inequalities,'signed supporting inequalities and both prefix identities checked with exact integers')
for m in range(1,101):
    ball=sum(2*isqrt(m*m-x*x)+1 for x in range(-m,m+1))-1
    assert ball<=8*m*m
print('Euclidean integer ball counts, radii 1 through 100')
