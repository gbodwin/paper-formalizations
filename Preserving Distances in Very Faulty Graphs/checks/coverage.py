"""Finite checks for v1 L244, L276, L295 and L739. No Lean imports."""
from collections import deque
from itertools import combinations, product

def bfs(E,s):
    adj={}
    for x,y in E:
        adj.setdefault(x,[]).append(y)
    queue=deque([s])
    dist={s:0}
    count={s:1}
    prev={}
    while queue:
        x=queue.popleft()
        for y in adj.get(x,[]):
            if y not in dist:
                dist[y]=dist[x]+1
                prev[y]=x
                count[y]=0
                queue.append(y)
            if dist[x]+1==dist[y]:
                count[y]+=count[x]
    return dist,count,prev

E={(0,i) for i in range(1,4)}|{(i,4) for i in range(1,4)}
H=E-{(1,4)}
for F in [set()]+[{e} for e in E]:
    assert bfs(E-F,0)[0]==bfs(H-F,0)[0]
assert {(0,1),(1,4)} <= E-{(0,2)} and (1,4) not in H
print('7 one-edge-or-empty scenarios preserve all source distances despite omitted tied route')

cases=0
for m in range(2,65):
    v=list(range(m+1))
    q=list(range(m+1,3*m+1))+[m]
    E=set(zip(v,v[1:]))|set(zip(q,q[1:]))|set(zip(v[:-1],q[::2]))
    d,c,p=bfs(E,0)
    assert d[m]==m and c[m]==1
    for i in range(m):
        d,c,p=bfs(E-{(i,i+1)},0)
        assert d[m]==2*m+1-i and c[m]==1
        route=[m]
        while route[-1]:
            route.append(p[route[-1]])
        assert route[::-1]==v[:i+1]+q[2*i:]
        cases+=1
print(cases,'unique replacement paths with varying divergence and common final arc within each graph')

def test(n,sets,r):
    k=len(sets).bit_length()
    U=[s for s in sets if len(s)>=r]
    W=set()
    for _ in range((n//r+1)*k):
        if not U: break
        total=sum(map(len,U))
        x=next(x for x in range(n) if n*sum(x in s for s in U)>=total)
        W.add(x)
        prev=len(U)
        U=[s for s in U if x not in s]
        assert n*len(U)<=(n-r)*prev
    assert not U and len(W)<=(n//r+1)*k
    assert all(W&s for s in sets if len(s)>=r)

cases=0
for n in range(1,5):
    values=[set(i for i in range(n) if mask>>i&1) for mask in range(1<<n)]
    for l in range(5):
        for sets in combinations(values,l):
            for r in range(1,n+2):
                test(n,sets,r)
                cases+=1
    for v in values:
        for r in range(1,n+2):
            test(n,[v]*8,r)
            cases+=1
print(cases,'finite-family and threshold cases including repetitions, empty families and oversized thresholds')
