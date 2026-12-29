"""Finite stress tests for the new reductions, using only Python's standard library."""
from collections import deque,defaultdict
from fractions import Fraction as Q
from itertools import combinations,product
from math import inf
if not __debug__: raise RuntimeError('Assertions are needed')

def graph_dist(n,edges):
    a=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for (i,j),w in edges.items():
        a[i][j]=a[j][i]=w
    for z in range(n):
        for row in a:
            for j in range(n):
                row[j]=min(row[j],row[z]+a[z][j])
    return tuple(sum(a,[]))

def weighted():
    # Collisions on all 4-vertex topologies, with a shortcut of unbounded weight.
    n=4
    E=list(combinations(range(n),2))
    choices=[None,0,Q(11,59),Q(1,4),Q(3,4),Q(1001,1000),Q(12499,10000),9,10**50]
    # Exhaust all topologies and vary the weights independently on a triangle.
    groups=defaultdict(set)
    for triple in product(choices,repeat=3):
        for tail in product([None,Q(1),Q(17,16)],repeat=3):
            edges={e:w for e,w in zip(E,triple+tail) if w is not None}
            key=tuple((e,min(int(w*n),2*n*n+1)) for e,w in edges.items())
            groups[key].add(graph_dist(n,edges))
    comparisons=0
    for key,distances in groups.items():
        for row in zip(*distances):
            lo=min(row)
            if lo<=2*n:
                assert max(row)<=lo+1
                comparisons+=1
            if lo==inf:assert all(x==inf for x in row)
    # Distinct weighted distance matrices can share a quantized table.
    assert any(len(g)>1 for g in groups.values())
    print('Weight schedules',len(choices)**3*27,'tables',len(groups),'bounded distance checks',comparisons)

def shortest(adj,start,end):
    queue=deque([start])
    d={start:0}
    count={start:1}
    while queue:
        x=queue.popleft()
        for y in adj[x]:
            if y not in d:
                d[y]=d[x]+1
                queue.append(y)
                count[y]=0
            if d[y]==d[x]+1:
                count[y]+=count[x]
    return d.get(end,inf), count.get(end,0)

def widths():
    total=0
    for p in range(1,6):
        for lengths in product(range(1,10),repeat=p):
            L=sum(lengths)
            d=max(1,L//(2*p))
            q=sum(x//d for x in lengths)
            assert 0<d and p<=q<=4*p and p*d<=L<=4*p*d and q*d<=L<=2*q*d
            total+=1
    print('Ordered nonempty length vectors',total)
    for lengths in ((1,8),(1,2),(1,1,21),(4,5,6),(3,11,9,4)):
        # Paths in a tree share a central vertex but never an edge.
        paths=[]
        for i,length in enumerate(lengths):
            paths.append([None if j==length//2 else (i,j) for j in range(length+1)])
        d=max(1,sum(lengths)//(2*len(paths)))
        allpieces=[p[j:j+d+1] for p in paths for j in range(0,len(p)-d,d)]
        for pieces in [allpieces,allpieces[:len(paths)]]:
            adj=defaultdict(set)
            ends=set()
            for piece in pieces:
                for u,v in zip(piece,piece[1:]):
                    assert v not in adj[u]
                    adj[u].add(v)
                    adj[v].add(u)
            for p in pieces:
                ends.add(frozenset([p[0],p[-1]]))
                assert shortest(adj,p[0],p[-1])==(d,1)
            assert len(ends)==len(pieces)
    print('Both segment choices checked on five intersecting path families')

def layers():
    checked=0
    for N in range(1,7):
        for k in range(1,5):
            for flag in range(1,1<<N):
                A=[a+1 for a in range(N) if flag>>a&1]
                if any(sum(v)==k*a and len(set(v))>1 for v in product(A,repeat=k) for a in A):
                    continue
                g=defaultdict(set)
                for j in range(k):
                    for a in A:
                        for x in range(1,(k+1)*N+1-a):
                            u=(x,j)
                            v=(x+a,j+1)
                            g[u].add(v)
                            g[v].add(u)
                owned=set()
                for x in range(1,N+1):
                    for a in A:
                        path=[(x+j*a,j) for j in range(k+1)]
                        assert shortest(g,path[0],path[-1])==(k,1)
                        for u,v in zip(path,path[1:]):
                            e=frozenset([u,v])
                            assert v in g[u] and e not in owned
                            owned.add(e)
                        checked+=1
    print('Layered geodesics',checked)
    # Paper's narrower prose restriction cannot reach this endpoint.
    N=k=2
    x=a=2
    assert k*N < x+k*a <= (k+1)*N
    print('Endpoint test',x+k*a,'versus printed cutoff',k*N)

def subdivision(d,k,m):
    import subprocess
    rows=subprocess.check_output(['lean','--run','Main.lean',str(d),str(k),str(m)],text=True)
    chains,labels={},{}
    for row in rows.splitlines():
        tag,*fields=row.split()
        v=list(map(int,fields))
        if tag=='G':
            assert v[:3]==[d,k,m]
            n,r,width,D=v[3:]
        elif tag=='A':
            i,x,y=v
            assert i not in chains and x!=y
            chains[i]=(x,y)
        elif tag=='Q':
            i,cut,x,y,*steps=v
            a=steps[:2*k]
            assert cut==0 and i not in labels
            assert x==a[0]*(width+1) and y==a[-1]*(width+1)+width
            assert steps[2*k:]==[z for u,w in zip(a,a[1:]) for z in (u*(width+1)+width,w*(width+1))]
            assert all(chains[u][1]==chains[w][0] for u,w in zip(a,a[1:]))
            labels[i]=a
        else:
            raise ValueError(tag)
    points=(2*k*m)**d*(d+2)*k*m**2
    pairs=m**d*(k*m)**d*m**2
    assert len(labels)==r==pairs**2 and len(chains)==2*pairs*k*points
    assert n==len(chains)*(width+1) and D==2*k*(width+1)-1
    for L in (2*k,2*k+1,width):
        graph=defaultdict(set)
        ports=defaultdict(list)
        def link(x,y):
            graph[x].add(y)
            graph[y].add(x)
        for i,(x,y) in chains.items():
            start=i*(L+1)
            ports[x].append(start)
            ports[y].append(start+L)
            for j in range(L):link(start+j,start+j+1)
        for group in ports.values():
            for x,y in combinations(group,2):link(x,y)
        assert len(graph)==len(chains)*(L+1)
        old=2*k*L+2*k-1
        ends={}
        turns=set()
        for i,a in labels.items():
            ends[i]=(a[0]*(L+1),a[-1]*(L+1)+L)
            assert shortest(graph,*ends[i])==(old,1)
            for x,y in zip(a,a[1:]):
                t=(x*(L+1)+L,y*(L+1))
                assert t not in turns
                turns.add(t)
        assert len(set(map(frozenset,ends.values())))==r
        equal=0
        for i,a in labels.items():
            removed=[(x*(L+1)+L,y*(L+1)) for x,y in zip(a,a[1:])]
            for x,y in removed:
                graph[x].remove(y)
                graph[y].remove(x)
            new=shortest(graph,*ends[i])[0]
            assert new>=old+2*k-1
            equal+=new==old+2*k-1
            if (d,k,m,i)==(1,1,2,68):assert new==old+1
            if r>1:assert shortest(graph,*ends[(i+1)%r])==(old,1)
            for x,y in removed:link(x,y)
        for x,y in turns:
            graph[x].remove(y)
            graph[y].remove(x)
        assert all(shortest(graph,*e)[0]>=old+2*k-1 for e in ends.values())
        print('d,k,m',d,k,m,'length',L,'pairs',r,'tight single deletions',equal)

def arithmetic():
    tests=0
    for d,p,k in [(2,3,2),(3,4,2),(3,3,3),(4,2,4)]:
        shells=defaultdict(list)
        for v in product(range(1,p+1),repeat=d):
            shells[sum(x*x for x in v)].append(v)
        shell=max(shells.values(),key=len)
        assert len(shell)*d*p*p>=p**d
        b=(k+1)*p
        enc={sum(x*b**j for j,x in enumerate(v)) for v in shell}
        assert len(enc)==len(shell) and min(enc)>0 and max(enc)<=b**d
        for xs in product(enc,repeat=k):
            t=sum(xs)
            if t%k==0 and t//k in enc:assert len(set(xs))==1
            tests+=1
    scores={}
    for d in range(2,1001):
        s=Q(d-1,d*d+2*d+3)
        q=1+2*s
        assert q==1-s+Q(d*(d-1),d+1)*(Q(1,d)-s)
        scores[d]=s/(1+q+2*s)
    assert max(scores.values())==Q(1,22)
    assert [d for d,x in scores.items() if x==Q(1,22)]==[3,4]
    print('Sphere tuples',tests,'integer dimensions',len(scores))

weighted()
widths()
layers()
arithmetic()
for args in [(1,1,2),(1,2,1),(1,3,1),(2,2,1)]:
    subdivision(*args)
print('PASS')
