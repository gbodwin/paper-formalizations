"""Independent finite checks of the separation property and legal-query decoder.
The dense examples use an explicit toy palette and D=3 to exercise collisions.
There is no inference about the asymptotic code size from the toy tests.
"""
from itertools import combinations, product
from collections import deque
from math import inf, comb
from functools import lru_cache

def edge(x,y):
    return (min(x,y),max(x,y))
def links(g,u,v):
    return frozenset(edge(x,y) for x in u for y in v if edge(x,y) in g)
def subsets(s,lo=0,hi=None):
    a=sorted(s)
    for k in range(lo,1+(len(a) if hi is None else hi)):
        yield from map(frozenset,combinations(a,k))
def nbr(g,x,W):
    return frozenset(y for y in W if edge(x,y) in g)
def palette(U,W,h,k):
    # Precolor pairs of far-apart neighborhoods alike. All others get unique colors.
    color={}
    for x in sorted(U):
        a,b=nbr(h,x,W),nbr(k,x,W)
        assert len(a)==len(b) and 3*len(a-b)>len(W) and 3*len(b-a)>len(W)
        assert a not in color and b not in color
        color[a]=color[b]=x
    for s in subsets(W):color.setdefault(s,('singleton',s))
    for a,b in combinations(color,2):
        if color[a]==color[b]:
            assert len(a)==len(b) and 3*min(len(a-b),len(b-a))>len(W)
    return color
def dense(U,W,h,k,f):
    row,col=palette(U,W,h,k),palette(W,U,h,k)
    def code(g):
        return tuple((len(s),c[s]) for a,b,c in [(U,W,row),(W,U,col)]
                     for x in sorted(a) for s in [nbr(g,x,b)])
    assert code(h)==code(k)
    m,l=len(U)//3+1,len(W)//3+1
    # Monotone in each side, so only minimal admissible sizes matter.
    return [min(len(links(g,a,b)) for a in subsets(U,m,m) for b in subsets(W,l,l))
            for g in [h,k]]

def distances(n,g):
    adj=[set() for _ in range(n)]
    for a,b in g:adj[a].add(b);adj[b].add(a)
    for x in range(n):
        dist=[inf]*n
        dist[x]=0
        q=deque([x])
        while q:
            v=q.popleft()
            for y in adj[v]:
                if dist[y]==inf:
                    dist[y]=dist[v]+1
                    q.append(y)
        yield from dist

def exercise(n,h,k,f):
    legal=shared=answers=exclusive=0
    for F in set(subsets(h,0,f))|set(subsets(k,0,f)):
        G=[g for g in [h,k] if F<=g]
        assert G
        legal+=1
        shared+=int(len(G)==2)
        ds={g:list(distances(n,g-F)) for g in [h,k]}
        for g in G:
            for x,y in g-F:
                assert ds[h][n*x+y]<=3 and ds[k][n*x+y]<=3
                exclusive+=int(len(G)==1 and (x,y) not in h&k)
        for vals in zip(*(ds[g] for g in G)):
            answer=max(vals)
            assert all(z<=answer<=3*z for z in vals)
            answers+=1
    assert exclusive
    print('Inputs',n,'vertices, f',f,'legal sets in union',legal,'in both',shared,
          'ordered endpoint answers',answers,'exclusive edge checks on one-sided queries',exclusive)
    return legal,shared

def small(n):
    # Exact r=1, D=32 logic, depth 3. A singleton always gives a sparse witness.
    X=frozenset(range(n))
    @lru_cache(None)
    def candidates(U,W):
        return sorted([(a,b) for a in subsets(U,len(U)//32+1)
                        for b in subsets(W,len(W)//32+1)],key=lambda z:-len(z[0])*len(z[1]))
    def code(U,W,g,d):
        if not d:return ('literal',links(g,U,W))
        for a,b in candidates(U,W):
            m=links(g,a,b)
            if len(m)<=1:return ('split',a,b,m,code(U-a,W,g,d-1),code(a,W-b,g,d-1))
        assert not U or not W
        return ('empty',)
    def recover(c):
        if c[0]=='literal':return c[1]
        if c[0]=='empty':return frozenset()
        _,a,b,m,l,r=c
        return m|recover(l)|recover(r)
    count=0
    for g in subsets(combinations(X,2)):
        assert recover(code(X,X,g,3))==g
        count+=1
    print('Recovered',count,'simple graphs on',n,'vertices')
    assert count==2**comb(n,2)

if __name__=='__main__':
    small(5)
    S=frozenset(range(9))
    full=frozenset(combinations(S,2))
    H=frozenset((x,y) for x,y in full if x%3==y%3 or x//3==y//3)
    K=full-H
    assert dense(S,S,H,K,1)==[2,2]
    assert exercise(9,H,K,1)==(37,1)
    T=frozenset(range(9,18))
    H=frozenset((x,y) for x,y in product(S,T) if (x-y)%9 in {0,1,2,4,5})
    K=frozenset((x,y) for x,y in product(S,T) if (x-y)%9 in {0,3,6,7,8})
    assert len(H&K)==9
    # Valid common sparse splits S x S followed by T x T.
    assert all(len(q)*3>len(S|T) and not links(g,q,q) for g in (H,K) for q in (S,T))
    assert dense(S,T,H,K,2)==dense(T,S,H,K,2)==[5,6]
    assert exercise(18,H,K,2)==(2026,46)
    # Check numerical inequalities of the integer palette argument separately.
    cases=0
    for n,r in product([0,1,2,31,32,33,127,128,129,511,512,1024,2048],range(1,8)):
        D=32*r*r
        m=sum(comb(n,i) for i in range(n//D+1))
        assert m**(4*r)<=2**(2*n)
        assert m*m<2**(n//r+1)
        cases+=1
    print('Small-subset and palette inequalities checked on',cases,'integer cases')
