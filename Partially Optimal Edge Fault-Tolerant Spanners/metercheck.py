"""Independent loop simulation of the recursive Lean meter and shortest-distance oracle."""
from pathlib import Path
import ast, itertools, sys

edges=[(0,1),(1,3),(0,2),(2,3),(0,3)]
weights=[[1]*5,[0]*5,[3,0,1,1,2],[0,4,0,0,3],[5,4,3,2,1],[2,8,5,3,0]]

def distances(D,W):
    d=[[0 if i==j else float('inf') for i in range(4)] for j in range(4)]
    for e in D:
        i,j=edges[e]
        d[i][j]=d[j][i]=W[e]
    for z,i,j in itertools.product(range(4),repeat=3):
        d[i][j]=min(d[i][j],d[i][z]+d[z][j])
    return d

def replay(mask,k,f,w):
    a=[2,3,1,2,0]
    l=[e for e in [4,1,2,0,3,4,2] if mask & 1<<e]
    key=lambda e:(w[e],e)
    cost=0
    def add(x,xs,key):
        nonlocal cost
        cost+=1
        j=0
        while j<len(xs) and key(xs[j])<key(x):
            cost+=1
            j+=1
        if j==len(xs) or xs[j]!=x:
            xs.insert(j,x)
    def sort(xs,key):
        nonlocal cost
        cost+=1+len(xs)
        result=[]
        for x in reversed(xs):
            add(x,result,key)
        return result
    def first(xs,func):
        nonlocal cost
        for x in xs:
            cost+=1
            v=func(x)
            if v is not None:
                return v
        cost+=1
    def lookup(rows,x):
        def fun(row):
            nonlocal cost
            cost+=1
            if row[0]==x:
                return row
        return first(rows,fun)
    def best(rows,es,x):
        nonlocal cost
        old=lookup(rows,x)
        def visit(row):
            y,path=row
            def step(e):
                nonlocal cost
                cost+=1
                if {x,y}==set(edges[e]):
                    return x,[e]+path
            return first(es,step)
        new=first(rows,visit)
        cost+=1
        return old or new
    def search(es,s,t):
        nonlocal cost
        rows=[(t,[])]
        cost+=1
        for _ in range(min(2*k-1,len(vs))):
            cost+=1+len(vs)+1
            rows=[r for x in vs if (r:=best(rows,es,x)) is not None]
        cost+=1
        found=lookup(rows,s)
        return found[1] if found else None
    def cut(H,e):
        nonlocal cost
        es=H[:]
        for i in range(f+1):
            cost+=1
            path=search(es,*edges[e])
            if path is None:return True
            if i==f:return False
            cost+=1
            for d in es:
                cost+=3+(path.index(d) if d in path else len(path))
            es=[d for d in es if d not in path]
    vs=sort(a,lambda v:v)
    es=sort(l,key)
    cost+=len(vs)+1+len(es)+1+1
    H=[]
    cost+=1
    for e in es:
        cost+=1
        if cut(H,e):
            add(e,H,key)
    assert cost<=64*(len(a)+len(l)+1)**6
    return H,cost

seen=set()
checks=0
largest=0
for line in Path(sys.argv[1]).read_text().splitlines():
    mask,k,f,i,actual,ref,cost=ast.literal_eval(line)
    assert actual==ref and (actual,cost)==replay(mask,k,f,weights[i]), line
    D={x for x in range(5) if mask & (1<<x)}
    H=set(actual)
    assert H<=D and len(H)==len(actual)
    for j in range(min(f,len(D))+1):
        for failure in itertools.combinations(D,j):
            F=set(failure)
            g=distances(D-F,weights[i])
            h=distances(H-F,weights[i])
            assert all(h[x][y]<=(2*k-1)*g[x][y] for x in range(4) for y in range(4))
            checks+=1
    seen.add((mask,k,f,i))
    largest=max(largest,cost)
assert seen==set(itertools.product(range(32),[1,2,3,1000000],[0,1,2,5,1000000],range(6)))
print('PASS',len(seen),'exact list and cost comparisons,',checks,'weighted fault instances, max charged steps',largest)
