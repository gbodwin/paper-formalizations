"""Independent graph checks. Only the Python standard library is required."""
from collections import deque
from itertools import product
from fractions import Fraction
from random import Random

assert __debug__
rng = Random(160707497)

# Graph data consist of order, left ports, right ports, unit edges, and
# a dictionary from endpoint pair to the edges removed by that query.
def pair(x,y):
    assert x!=y
    return tuple(sorted((x,y)))

def base(g):
    if g==1:
        E={pair(i,j) for i in range(2) for j in (2,3)}
        return 4,[0,1],[2,3],E,{e:{e} for e in E}
    E={pair(i,(i+1)%6) for i in range(6)}
    return 6,[0,3],[2,5],E,{(0,2):{(0,1)},(3,5):{(3,4)}}

def expand(g,k,l,C,M,N,A,B):
    n,L,R,child,mask=C
    assert len(L)==len(A) and len(R)==len(B)
    for modulus,alphabet in ((M,A),(N,B)):
        for x in alphabet:
            assert 0<x*l<=modulus
            assert all(sum(v)!=x*l or set(v)=={x} for v in product(alphabet,repeat=l))
    p=M*N
    t=g*(2*l-1)**k
    def idx(i,x,y):
        return 2*p+n*((i-1)*p+x*N+y)
    def port(i,x,y,u):
        return (int(i!=0)*p+x*N+y) if i in (0,2*l) else idx(i,x,y)+u
    L=L[:]
    R=R[:]
    rng.shuffle(L)
    rng.shuffle(R)
    E=set()
    copies=range(1,2*l)
    for i,x,y in product(copies,range(M),range(N)):
        j=idx(i,x,y)
        E.update((j+a,j+b) for a,b in child)
    order=2*p+n*(2*l-1)*p
    for i,x,y in product(range(2*l),range(M),range(N)):
        for c,u in (zip(A,L) if i%2==0 else zip(B,R)):
            a,b=((x+c)%M,y) if i%2==0 else (x,(y+c)%N)
            tail=port(i,x,y,u)
            for _ in range(1,t):
                E.add(pair(tail,order))
                tail=order
                order+=1
            E.add(pair(tail,port(i+1,a,b,u)))
    assert order==2*p+n*(2*l-1)*p+l*p*(len(L)+len(R))*(t-1)
    assert len(E)==len(child)*(2*l-1)*p+l*p*(len(L)+len(R))*t
    out={}
    used=set()
    for x,y,(u,v) in product(range(M),range(N),mask):
        a=A[L.index(u)]
        b=B[R.index(v)]
        m=set()
        i,j=x,y
        for layer in range(1,2*l+1):
            if layer%2: i=(i+a)%M
            else: j=(j+b)%N
            if layer<2*l:
                d=idx(layer,i,j)
                m.update((d+c,d+r) for c,r in mask[u,v])
        q=(x*N+y,p+i*N+j)
        assert q not in out and len(m)==(2*l-1)**k and m<=E and m.isdisjoint(used)
        used.update(m)
        out[q]=m
    assert len(out)==p*len(mask)
    return order,list(range(p)),list(range(p,2*p)),E,out

def bfs(H,x):
    d=[10**9]*len(H)
    c=[0]*len(H)
    q=deque([x])
    d[x]=0
    c[x]=1
    while q:
        i=q.popleft()
        for j in H[i]:
            if d[j]>d[i]+1:
                d[j]=d[i]+1
                q.append(j)
            if d[j]==d[i]+1:
                c[j]+=c[i]
    return d,c

def verify(g,k,l,C):
    n,L,R,E,M=C
    length=g*(2*k*l+1)*(2*l-1)**k
    tests=0
    for H in (set(),set(M),set(rng.sample(list(M),len(M)//2))):
        deleted={e for i in H for e in M[i]}
        G=[[] for _ in range(n)]
        for i,j in E-deleted:
            G[i].append(j)
            G[j].append(i)
        if not H:
            # In each radius-g ball, exclude non-tree edges and second parents.
            # These detect every cycle with length at most 2g+1.
            for root in range(n):
                p={root:None}
                level=[root]
                for depth in range(g+1):
                    nxt=[]
                    for v in level:
                        for z in G[v]:
                            if z==p[v]: continue
                            assert z not in p
                            if depth<g:
                                p[z]=v
                                nxt.append(z)
                    level=nxt
        for x in L if n<10000 else rng.sample(L,10):
            d,c=bfs(G,x)
            for u,v in M:
                if x!=u: continue
                if (u,v) in H:
                    assert d[v]>=length+2*(2*l-1)**k
                else:
                    assert d[v]==length and c[v]==1
                tests+=1
    print('graph',g,k+1,l,n,len(E),len(M),'BFS query checks',tests)
for g in [1,2]:
    verify(g,1,2,expand(g,1,2,base(g),4,5,[1,2],[1,2]))
    n,L,R,E,M=base(g)
    small=(n,L[:1],R[:1],E,{(L[0],R[0]):M[L[0],R[0]]})
    mid=expand(g,1,2,small,2,2,[1],[1])
    verify(g,2,2,expand(g,2,2,mid,10,10,[1,2,4,5],[1,2,4,5]))

# Exact rational checks at odd rounding boundaries and immediately below.
count=0
for k in range(1,41):
    for i in range(4*k,4*k+130):
        for x in [Fraction(i), Fraction(i+1)-Fraction(1,10**6)]:
            eps=1/(k*x)
            l=int((x+1)//2)
            r=2*l-1
            assert 2<=l<=1/eps and eps*k*k<=Fraction(1,4)
            assert eps*(k*(r+1)+1)*r**k+x**k/4<=2*r**k
            count+=1
print('odd rounding exact checks',count)

# Check the direct checksum alphabet and the no-averages property by
# enumerating all multisets of at most three letters at small dimensions.
from itertools import combinations_with_replacement
def symbols(h,b,l):
    for x in product(range(b),repeat=h):
        code=1+sum(t*t for t in x)
        for t in x:
            code=code*(l+1)*b+t
        yield code

checks=0
for l,h,b in [(2,2,5),(3,2,4),(3,3,3),(2,3,5)]:
    S=set(symbols(h,b,l))
    assert len(S)==b**h
    for j in range(1,l+1):
        multiples={i*j for i in S}
        for x in combinations_with_replacement(S,j):
            assert sum(x) not in multiples or x[0]==x[-1]
            checks+=1
for h in (1,2,3):
    m=h+2
    s=set(symbols(h,m**h,m-1))
    assert len(s)==m**(h*h) and (m-1)*max(s)<=m**(h*h+3*h+2)
print('checksum multiset checks',checks)

# Disjoint directed component used to attain exact diameter. Compare full
# reachability matrices before and after contracting the extra path.
def run_directed(k,l,p,m):
    assert k*l<=m<k*(l+1)
    starts=list(product(range(p),repeat=k))
    rank={x:i for i,x in enumerate(starts)}
    w=len(starts)
    n=(k*l+1)*w
    G=[set() for _ in range(n+m+1+2)]
    for i,x,a in product(range(k*l),starts,(1,2)):
        y=list(x)
        y[i%k]=(y[i%k]+a)%p
        G[i*w+rank[x]].add((i+1)*w+rank[tuple(y)])
    for i in range(n,n+m):
        G[i].add(i+1)
    def measure(G):
        pairs=set()
        D=0
        for x in range(len(G)):
            d,_=bfs(G,x)
            for y,r in enumerate(d):
                if r<10**9:
                    pairs.add((x,y))
                    D=max(D,r)
        return pairs,D
    T,diam=measure(G)
    assert diam==m
    U={(x,y) for x,y in T if x<n}
    assert all(y<n for _,y in U)
    assert len(U)==sum(1 for i,j in T if i<n and j<n)
    checked=0
    for q in [0,0.1,0.4,0.9,1]:
        H=[a.copy() for a in G]
        for x,y in sorted(T):
            if rng.random()<q: H[x].add(y)
        T1,D=measure(H)
        assert T1==T
        H0=[set() for _ in range(n)]
        for x,neighbors in enumerate(H):
            for y in neighbors:
                H0[x if x<n else 0].add(y if y<n else 0)
        T0,d=measure(H0)
        assert T0==U and d<=D
        assert sum(map(len,H0))<=sum(map(len,H))
        if d*(k-1)<k*l:
            assert sum(map(len,H0))>=(p*2)**k
            checked+=1
    assert checked
    print('contracted replacement matrices',k,l,p,m,len(G),len(T),checked)
run_directed(2,2,4,5)
run_directed(2,3,6,7)
run_directed(3,2,4,8)
