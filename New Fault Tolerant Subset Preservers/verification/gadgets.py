"""Independent small unit-arc models for the conditional transfers.
These are illustrations of extraction, not hard instances or an input to Lean.
"""
from collections import defaultdict, deque
from itertools import product
from random import Random

def distance(E,s,t,cut=None,skip=None):
    dist={s:0}
    q=deque([s])
    while q:
        u=q.popleft()
        if u==t: return dist[u]
        for v in E[u]:
            if v!=cut and v not in dist and skip!=(u,v):
                dist[v]=dist[u]+1
                q.append(v)

def grid(d):
    k=len(d)
    z=2*k*k
    E=defaultdict(list)
    def edge(a,b): E[a].append(b)
    rank={}
    critical={}
    for a in range(z): edge(a,a+1)
    for i in range(k):
        for r,j in enumerate(sorted(range(k),key=lambda j:(d[i][j],j))):
            rank[i,j]=r
            u=('s',i)
            for a in range(d[i][j]-1):
                v=('core',i,j,a)
                edge(u,v)
                u=v
            critical[i,j]=u,('t',j)
            edge(*critical[i,j])
        L=z+(k-i)*4*k-2*i*k
        edge(2*i*k,('in',i,0))
        for a in range(L):edge(('in',i,a),('in',i,a+1))
        edge(('in',i,L),('s',i))
    for j in range(k):
        edge(('t',j),('out',j,0))
        for a in range(8*k*k):edge(('out',j,a),('out',j,a+1))
        for i in range(k):
            p=2*(i*k+rank[i,j])+2
            edge(('out',j,p+4*k*i+rank[i,j]),p)
    answers=[]
    for i,j in product(range(k),repeat=2):
        cut=2*(i*k+rank[i,j])+1
        got=distance(E,0,z,cut)
        assert got==2*z+4*k*k+4+d[i][j]+rank[i,j]
        alt=distance(E,0,z,cut,critical[i,j])
        assert alt is None or alt>got
        answers.append([cut,got])
    return answers

def arms(a,b,g,dir,rng):
    E=defaultdict(list)
    def edge(x,y):
        E[x].append(y)
        if not dir:E[y].append(x)
    critical={}
    for i,r,j in product(range(a),range(a),range(b)):
        x=('s',i)
        for u in range(g+rng.randint(0,g)):
            y=('core',i,r,j,u)
            edge(x,y)
            x=y
        critical[i,r,j]=x,('t',r,j)
        edge(*critical[i,r,j])
    for r,j in product(range(a),range(b)):
        edge((r,j),(r,j+1))
        x=('t',r,j)
        for u in range((j+1)*(g+2)+1):
            y=('arm',r,j,u)
            edge(x,y)
            x=y
        edge(x,(r,j+1))
    for i,r,j in critical:
        s=('s',i)
        got=distance(E,s,(r,b),(r,j))
        base=distance(E,s,('t',r,j))
        assert got==base+(j+1)*(g+2)+2+b-j-1
        alt=distance(E,s,(r,b),(r,j),critical[i,r,j])
        assert alt is None or alt>got
    return len(critical)

examples=[[[3,1,2],[1,4,2],[2,2,1]],[[1]*3 for _ in range(3)],[[4,1,1],[2,3,4],[4,2,1]]]
if __name__=='__main__':
    rng=Random(157)
    count=sum(len(grid(d)) for d in examples)
    for k in range(1,6):
        for _ in range(10):
            count+=len(grid([[rng.randint(1,k+1) for j in range(k)] for i in range(k)]))
    print('Grid PASS',count,'faults, each checked with and without a required base arc')
    for direction in (False,True):
        queries=sum(arms(a,b,g,direction,rng) for a,b,g in product(range(1,4),range(1,5),range(4)))
        print('DAG' if direction else 'Undirected','PASS',queries,'faults with base distance and removal checks')
