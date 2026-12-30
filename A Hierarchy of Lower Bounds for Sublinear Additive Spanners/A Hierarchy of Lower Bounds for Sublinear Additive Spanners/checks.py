"""Independent finite checks. No Lean runtime or third-party package required."""
from itertools import combinations
from fractions import Fraction as F
from collections import deque, Counter, defaultdict
from pathlib import Path
from hashlib import sha256
from random import Random
import json,sys
assert __debug__
rng=Random(160707497)
counts=Counter()
INF=10**7
def powers(n):
    for i in range(1<<n): yield frozenset(x for x in range(n) if i>>x&1)
def weight(n,k,q): return q**k*(1-q)**(n-k)
def coins(n,q,r):
    t=q+(1-q)*r
    observed=defaultdict(F)
    for A in powers(n):
        for B in powers(n):
            observed[A|B,B]+=weight(n,len(A),q)*weight(n,len(B),r)
    for (C,B),p in observed.items():
        assert B<=C
        assert p==weight(n,len(C),t)*weight(len(C),len(B),r/t)
        counts['joint probabilities']+=1
    assert sum(observed.values())==1
def adj(n,E):
    a=[[] for _ in range(n)]
    for x,y in sorted(E):
        a[x].append(y);a[y].append(x)
    return a
def bfs(a,x):
    dist=[INF]*len(a); path=[None]*len(a)
    dist[x]=0; path[x]=[x]; queue=deque([x])
    while queue:
        u=queue.popleft()
        for v in a[u]:
            if dist[v]==INF:
                dist[v]=dist[u]+1
                path[v]=path[u]+[v]
                queue.append(v)
    return dist,path
def edges(path):return {tuple(sorted(e)) for e in zip(path,path[1:])}
def test(n,E,A,B,g):
    V=range(n)
    d,p=zip(*(bfs(adj(n,E),x) for x in V))
    near=lambda row,T:min((row[t] for t in T),default=INF)
    pivot=[near(d[x],B) for x in V]
    strict={(x,y) for x in A for y in A if d[x][y]<pivot[x]}
    assert strict=={(x,y) for x in A|B for y in A|B if d[x][y]<pivot[x]}
    # An actual nearest-center forest with deterministic identifier ties.
    cent={x:min(A,key=lambda t:(d[x][t],t)) for x in V if near(d[x],A)<=g}
    D={e for e in E if not set(e)<=cent.keys()}
    for x,u in cent.items():D.update(edges(p[x][u]))
    base=len(D)
    def distances():return [bfs(adj(n,D),x)[0] for x in V]
    H=distances()
    def score(H):
        return sum(2*max(0,d[x][y]+4*g+1-H[x][y]) for x,y in strict)
    initial=score(H)
    # Greedy extension, as an independent implementation of the local move.
    items=[(x,y) for x in cent for y in cent if d[x][y]+3*g<pivot[x]]
    rng.shuffle(items)
    for x,y in items:
        L=d[x][y]
        if H[x][y]<=L+6*g:continue
        u,v=cent[x],cent[y]
        m=edges(p[x][y])-D
        assert m
        touched={cent[z] for z in p[x][y] if z in cent}
        assert len(m)<=(2*g+1)*len(touched)
        counts['touched checks']+=1
        D.update(m)
        J=distances()
        tickets=set()
        for i,z in enumerate(p[x][y][:-1]):
            if tuple(sorted((z,p[x][y][i+1]))) not in m:continue
            c=cent[z]
            if H[u][c]>i+2*g: flag,a,b,T=0,u,c,i+2*g
            else: flag,a,b,T=1,c,v,L-i+2*g
            assert (a,b) in strict and T<pivot[a]
            assert d[a][b]<=J[a][b]<=T<H[a][b] and T<=d[a][b]+4*g
            tickets.add((flag,a,b,T))
            counts['right tickets' if flag else 'left tickets']+=1
        assert len(tickets)==len(m)<=score(J)-score(H)
        H=J
        counts['path purchases']+=1
    assert D<=E and len(D)-base<=score(H)-initial
    assert score(H)<=2*(4*g+1)*len(strict)
    for x in V:
        for y in V:
            if d[x][y]==INF:continue
            if H[x][y]>d[x][y]+6*g:
                assert max(pivot[x],pivot[y])<=d[x][y]+3*g
                counts['incomplete pairs']+=1
            counts['reachable ordered pairs']+=1
    supplement=len(D)-base
    P={x:min(B,key=lambda t:(d[x][t],t)) for x in V if pivot[x]<INF}
    forest=set()
    for x,t in P.items():
        if x!=t:forest.add(tuple(sorted((x,p[x][t][1]))))
    assert len(forest)<=n
    D.update(forest)
    assert D<=E and len(D)-base<=supplement+n
    J=distances()
    for x,t in P.items():assert J[x][t]==pivot[x]
    for x in V:
        for y in V:
            if d[x][y]==INF:continue
            counts['output tests']+=1
            if J[x][y]>d[x][y]+6*g:
                assert x in P and J[x][P[x]]<=d[x][y]+3*g
                counts['incomplete in output']+=1
    counts['graph sample cases']+=1
    return supplement,len(strict)
def trials():
    for n in range(7):
        for q,r in [(F(2,3),F(1,3)),(F(1),F(1,2)),(F(1,4),F(1,64)),(F(1,4),F(1,32))]:
            coins(n,q,r)
    for n in range(1,5):
        K=list(combinations(range(n),2))
        for subset in powers(len(K)):
            E={K[i] for i in subset}
            q,r=F(2,3),F(1,3)
            mean=pairs=F(0)
            for A in powers(n):
                for B in powers(n):
                    u,w=test(n,E,A,B,1)
                    p=weight(n,len(A),q)*weight(n,len(B),r)
                    mean+=p*u;pairs+=p*w
            assert mean<=10*pairs and pairs<=2*n*q*q/r
            counts['exhaustive graphs']+=1
    for g in range(1,6):
        for j in range(48):
            n=rng.randrange(4*g+4,8*g+18)
            E={(x,x+1) for x in range(n-1)}
            if j%2:E.add((0,n-1))
            for _ in range(n//3):
                x,y=sorted(rng.sample(range(n),2))
                if bfs(adj(n,E),x)[0][y]>=2*g:E.add((x,y))
            A={x for x in range(n) if rng.randrange(g+2)==0}
            B={x for x in range(n) if rng.randrange(2*n)==0}
            test(n,E,A,B,g)
            counts['girth-controlled larger graphs']+=1
    assert counts['right tickets']>0 and counts['left tickets']>0
    for g in range(1,33):
        for a in [F(1001,1000),F(3,2),F(2),F(7),F(1024)]:
            q,r=a**(-g),a**(-2*g-1)
            assert 0<r<q<1 and q*q/r==a and (r<=q**3)==(g==1)
            counts['balanced rates']+=1
        for l in range(2,41):
            I,C=g,0
            for i in range(1,17):
                assert l**i+2*I<=(l+2*g)**i
                C,I=max(l*C,(l-1)*C+4*I+(2*g if i==1 else 0)),l**i+3*I
                if i==1:assert (C,I)==(6*g,l+3*g)
                if (g,l,i)==(1,2,3):assert C==102>3**4
                if l>=4:assert l*(l-3)*C<=(4*i+2)*(l+2)*g*l**i
                counts['cutoff checks']+=1
    for l in [2,3]:
        I,C=1,0
        for i in range(1,101):
            C,I=(6 if i==1 else max(l*C,(l-1)*C+4*I)),l**i+3*I
            if l==2:
                assert I==3**(i+1)-2**(i+1)
                assert C+4*2**(i+1)==2*3**(i+1)+4
                assert C<=2*3**(i+1)
            else:
                assert I==(i+1)*3**i and C<=4*i*3**i
                assert C+12*3**i==4*I+9*2**i
            counts['endpoint identities']+=1
    for k in range(2,31):
        D=2**(k+1)-1;h=F(3*2**(k-1)-k-2,D)
        assert 0<h<F(3,4)
        for R in [4,5,18,1001,10**6]:
            ratio=F(0)
            for i in range(k+1):
                factor=lambda r:1 if i<=1 else r**i
                discount=F(factor(R),factor(2*R))
                assert discount==(1 if i<=1 else F(1,2**i))
                ratio+=discount
                counts['geometric levels']+=1
            assert ratio==F(5,2)-F(1,2**k)
            assert 2**(k+1)<=2*D
    from math import exp,log
    for g in range(1,9):
        for k in range(2,11):
            for n in (1,31,10**9,10**48):
                for R in (2*g*k,3*g*k+9,500):
                    den=(g+1)*(2**k)-1
                    a=(log(n)+(3*2**(k-1)-k-2)*log(R))/den
                    q=-g*a
                    b=2*q-a
                    assert abs(b+(2*g+1)*a)<1e-9
                    actual=b
                    for i in range(2,k+1):
                        following=2*b+i*log(R)-a
                        assert abs(following-((3*2**(i-1)-(i+2))*log(R)-((g+1)*2**i-1)*a))<1e-8
                        assert i*log((R+2*g)/R)<=1+1e-10
                        if i<k:
                            actual+=min(0,following-b)
                            assert actual<=following+1e-10
                            counts['clipped steps']+=int(following>b+1e-9)
                        b=following
                    assert abs(b+log(n))<1e-8
                    counts['schedules']+=1
    print(json.dumps(counts,sort_keys=True,indent=2))
def ranges(src):
    b=Path(src).read_bytes()
    assert sha256(b).hexdigest()=='5cc19c7d4a854213919bb3e07879459e11d717a5dcdf5b2704905c9b2279a4e1'
    lines=b.splitlines(keepends=True)
    out={}
    for l,u in [(1527,1542),(1623,1644),(1682,1709),(1858,1887),(2669,2681),(2753,2776),(2777,2805),(2806,2898),(2914,2930)]:
        assert lines[l].startswith(('L%d@'%l).encode()) and lines[u].startswith(('L%d@'%u).encode())
        out[f'L{l}-{u}']=sha256(b''.join(lines[l:u+1])).hexdigest()
    print(json.dumps(out,indent=2),file=sys.stderr)
if __name__=='__main__':
    if len(sys.argv)>1:ranges(sys.argv[1])
    trials()
