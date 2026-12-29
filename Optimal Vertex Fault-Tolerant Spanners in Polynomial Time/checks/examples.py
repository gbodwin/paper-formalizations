"""Offline cross-check, independent of the Lean implementation. Python 3.10+."""
from itertools import combinations, product
from collections import deque
from random import Random
from math import inf

def measured(xs):
    if len(xs)<2:
        return xs,len(xs)
    h=(len(xs)+1)//2
    l,a=measured(xs[:h])
    r,b=measured(xs[h:])
    out=[]
    i=j=0
    while i<len(l) and j<len(r):
        if l[i][0]>=r[j][0]:
            out.append(l[i])
            i+=1
        else:
            out.append(r[j])
            j+=1
    return out+l[i:]+r[j:],a+b+4*len(xs)+2*len(out)

def distances(n,edges):
    d=[[0 if u==v else inf for v in range(n)] for u in range(n)]
    for w,x,y in edges:d[x][y]=d[y][x]=w
    for j in range(n):
        for x in range(n):
            for y in range(n):d[x][y]=min(d[x][y],d[x][j]+d[j][y])
    return d

def verify(n,es,k):
    t=2*k-1
    m=len(es)
    L=max(1,n.bit_length())
    ordered,bill=measured(es)
    assert ordered==sorted(es,key=lambda e:-e[0]) and bill<=13*L*m
    # Keep layers 0 through t, with n source rows and explicit arc lists.
    adj=[[] for _ in range(n*(t+1))]
    rows=[{s} for s in range(n)]
    paid=4*n*n*(t+1)
    clock=0
    def push(u,v):
        nonlocal clock,paid
        clock+=1
        adj[u].append(v)
        paid+=4
        for row in rows:
            paid+=8
            q=deque([v] if u in row else [])
            fuel=clock
            while q:
                assert fuel>0
                fuel-=1
                y=q.popleft()
                paid+=2
                if y in row:continue
                paid+=2+2*len(adj[y])
                row.add(y)
                q.extend(adj[y])
    for j in range(t):
        for v in range(n):push(n*j+v,n*(j+1)+v)
    chosen=[]
    graph=[set() for _ in range(n)]
    for w,x,y in reversed(ordered):
        reached={x}
        for _ in range(t):reached|={b for a in reached for b in graph[a]}
        assert (y in reached)==(t*n+y in rows[x])
        if y in reached:continue
        chosen.append((w,x,y))
        graph[x].add(y)
        graph[y].add(x)
        for j in range(t):
            push(n*j+x,n*(j+1)+y)
            push(n*j+y,n*(j+1)+x)
    d=distances(n,es)
    z=distances(n,chosen)
    assert all(z[x][y]<=t*d[x][y] for x in range(n) for y in range(n))
    assert len(chosen)==len(set(chosen)) and len(chosen)**k<=2**k*n**(k+1)
    U=n*2**((L-1)//k+1)
    total=paid+m+bill+4*n*(2*k)+(8+4*(2*k))*m
    assert n**(k+1)<=U**k<=2**k*n**(k+1)
    assert total<=226*k*n*U and total**k<=(452*k)**k*n**(2*k+1)
    return chosen

def main():
    tests=0
    for n in range(5):
        ps=list(combinations(range(n),2))
        for ws in product([None,0,1,2],repeat=len(ps)):
            es=[(w,*xy) for w,xy in zip(ws,ps) if w!=None]
            for k in (1,2,3):
                verify(n,es,k)
                tests+=1
    print('PASS exhaustive simple weighted inputs through four vertices with k=1,2,3',tests)
    rng=Random(200708401)
    extra=0
    for n in range(5,13):
        for k in (1,2,4,8,15):
            for _ in range(3):
                es=[(rng.randrange(10),x,y) for x,y in combinations(range(n),2) if rng.randrange(4)]
                rng.shuffle(es)
                verify(n,es,k)
                extra+=1
    print('PASS randomized larger inputs, shuffled ties and k above log n',extra)
    chord=(2,0,4)
    assert chord in verify(5,[(1,i,i+1) for i in range(4)]+[chord],2)
    print('PASS weighted slack keeps the chord and still achieves stretch')
if __name__=='__main__':main()

def moments():
    # Enumerate actual draw functions. Verify moments with exact rational
    # arithmetic and compare fractional powers numerically for several k.
    from fractions import Fraction
    laws=0
    for n in range(1,6):
        for f in range(1,n+1):
            xs=[r.count(0) for r in product(range(2*f),repeat=n)]
            mu=Fraction(n,2*f)
            assert Fraction(sum(xs),len(xs))==mu
            assert Fraction(sum(x*x for x in xs),len(xs))==Fraction(n*(2*f+n-1),4*f*f)
            for k in [1,2,3,10]:
                p=1+1/k
                assert sum(x**p for x in xs)<=4*len(xs)*float(mu)**p
            laws+=1
    # Cardinality profiles with small population sizes. The moment
    # implication only requires the two deterministic input inequalities.
    profiles=0
    for n in range(2,8):
        for f in range(1,n+1):
            for xs in product(range(n+1),repeat=4):
                m=len(xs)
                if 8*f*sum(xs)<n*m or f*f*sum(x*x for x in xs)>12*n*n*m:continue
                for k in (1,2,5,100):
                    p=1+1/k
                    moment=sum(x**p for x in xs)/m
                    assert moment<=13*(n/f)**p and moment<=832*(sum(xs)/m)**p
                profiles+=1
    print('PASS sampling laws and empirical cardinality profiles',laws,profiles)
if __name__=='__main__':moments()
