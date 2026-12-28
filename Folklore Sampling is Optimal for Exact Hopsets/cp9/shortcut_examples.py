"""Checks independent of the Lean API. Use the explicit cost-increment formula."""
from collections import Counter, defaultdict
from itertools import product, combinations
from math import inf

def run(k,w):
    L=2**k
    R=2*w
    Y=4*w*w
    rev=lambda i:int(f"{i:0{k}b}"[::-1],2)
    cost=lambda i,x:L*x*x+(L-1-2*rev(i))*x
    graph=defaultdict(list)
    starts=list(product(range(w),range(2*w*w)))
    for i,x,y in product(range(L),range(R),range(Y)):
        for a in range(R-x):
            b=y+cost(i,a)
            if 0<=b<Y: graph[i,x,y].append((i+1,x+a,b))
    load=Counter()
    paths=[]
    for x,y in starts:
        count=Counter({(0,x,y):1})
        for i in range(L):
            for u in [u for u in count if u[0]==i]:
                for v in graph[u]: count[v]+=count[u]
        for d in range(w):
            path=[(0,x,y)]
            for i in range(L):
                a=(d+rev(i))//L
                u=path[-1]
                v=(i+1,u[1]+a,u[2]+cost(i,a))
                assert v in graph[u]
                path.append(v)
            assert path[-1][1]==x+d and count[path[-1]]==1
            for u,v in combinations(path,2):load[u,v]+=v[0]-u[0]
            paths.append(path)
    assert max(load.values())<=5*L
    print(f"directed L={L}, w={w}, unique={len(paths)}, peak_charge={max(load.values())}, limit={5*L}")
for k,w in [(1,5),(2,3),(3,4),(4,2)]: run(k,w)
