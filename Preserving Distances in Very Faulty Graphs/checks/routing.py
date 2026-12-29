"""Independent tests of the finite construction. Contract private chains,
restrict starts to active ones, and retain all directions at each such start.
The long port-free paths keep their exact unit length as edge weights.
"""
from itertools import combinations, product
from heapq import heappop, heappush
from collections import defaultdict
from random import Random

def square(x): return product(x,repeat=2)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def test(g,nc,nr,ni,nj):
    xy=[(0,1),(1,0)]
    C=xy[:nc]
    R=xy[:nr]
    I=xy[:ni]
    J=xy[:nj]
    A=[i+j for i,j in product(I,J)]
    def left(c,r): return add(c,r)
    def right(c,r): return add(c,tuple(1-x for x in r))
    for c,r in product(C,R):
        assert [(d,u,v) for d,u,v in product(C,R,R)
            if left(c,r)==left(d,u) and right(c,r)==right(d,v)]==[(c,r,r)]
    def point(s,a,i): return add(s,tuple(i*x for x in a))
    def start(r,i): return add(r,tuple(g*(2-x) for x in i))+(0,0)
    def finish(r,j): return add(r,(2*g,2*g))+tuple(g*x for x in j)
    S={start(r,i) for r,i in product(R,I)}
    P={point(s,a,k) for s,a,k in product(S,A,range(g+1))}
    ids={}
    def node(*x): return ids.setdefault(x,len(ids))
    E={}
    def edge(u,v,d=1,owner=-1):
        assert u!=v
        k=min(u,v),max(u,v)
        assert k not in E or E[k]==(d,owner)
        E[k]=(d,owner)
    cl=defaultdict(set)
    def port(c,k,p,q,b,a):
        t=(c,k,p,q)
        u=node('cl',t,b,a)
        cl[t].add(u)
        return u
    def segment(c,k,p,q,a):
        x=point(p,a,1) if k%2==0 else p
        y=q if k%2==0 else point(q,a,1)
        return port(c,k,p,q,1,a),port(c,k+1,x,y,0,a)
    for c,k,s,a,p in product(square(C),range(g),S,A,P):
        x=point(s,a,k)
        edge(*segment(c,2*k,x,p,a),6*g+1)
        edge(*segment(c,2*k+1,p,x,a),6*g+1)
    def entries(B,mark,key):
        return [( (mark(c,r),i), (c,key(r,i)) ) for c,r,i in product(C,R,B)]
    def stages(tag,entries,k,b):
        keys={z for _,z in entries}
        marks={u for u,_ in entries}
        for (a,x),m in product(entries,marks):
            edge(node(tag,a,m),node('half',tag,x,m),g+1)
        for (c,p),(a,(d,q)) in product(keys,entries):
            edge(node('half',tag,(c,p),a),port((c,d),k,p,q,b,None),g+1)
        return {node(tag,a,m) for a,m in square(marks)}
    X=stages('X',entries(I,left,start),0,0)
    Y=stages('Y',entries(J,right,finish),2*g,1)
    owner={}
    D={}
    for z,((c,r,i,j),(d,s,u,v)) in enumerate(square(product(C,R,I,J))):
        x=node('X',(left(c,r),i),(left(d,s),u))
        y=node('Y',(right(c,r),j),(right(d,s),v))
        assert (x,y) not in D and x in X and y in Y
        D[x,y]=z
        p,q=start(r,i),start(s,u)
        prev=None
        for k in range(2*g):
            a=i+j if k%2==0 else u+v
            m,n=segment((c,d),k,p,q,a)
            assert (min(m,n),max(m,n)) in E
            if prev is not None:
                key=min(prev,m),max(prev,m)
                assert key not in owner
                owner[key]=z
            prev=n
            if k%2==0:p=point(p,a,1)
            else:q=point(q,a,1)
        assert (p,q)==(finish(r,j),finish(s,v))
    assert len(owner)==len(D)*(2*g-1)
    for k,ports in cl.items():
        # One unused port suffices to represent all unlinked ports.
        for u,v in combinations(sorted(ports|{node('free',k)}),2):
            edge(u,v,1,owner.get((u,v),-1))
    L=2*g*(6*g+2)+1+4*(g+1)
    assert (L+g)%2==1
    for side,sites in enumerate((X,Y)):
        for x in sites:edge(x,node('hub',side),(L+g-1)//2)
    edge(node('hub',0),node('hub',1))
    adj=[[] for _ in ids]
    for (u,v),(w,z) in E.items():
        adj[u].append((v,w,z))
        adj[v].append((u,w,z))
    def solve(x,bits):
        d={x:0}
        Q=[(0,x)]
        while Q:
            t,u=heappop(Q)
            if d[u]!=t:continue
            for v,w,z in adj[u]:
                if z>=0 and not bits>>z&1:continue
                if t+w<d.get(v,L+g+1):
                    d[v]=t+w
                    heappush(Q,(t+w,v))
        return d
    full=(1<<len(D))-1
    rng=Random(372)
    masks={0,full,*[1<<k for k in range(len(D))],*[full^(1<<k) for k in range(len(D))],
           *[rng.randrange(full+1) for _ in range(6)]}
    for x in X:
        for y in Y:
            if (x,y) in D:
                z=D[x,y]
                assert solve(x,1<<z)[y]==L
                assert solve(x,full^(1<<z))[y]==L+g
        for bits in masks if len(D)<=16 else [0,full,*sorted(masks)[-4:-1]]:
            d=solve(x,bits)
            for y in Y:
                assert L<=d[y]<=L+g
                if (x,y) in D:assert d[y]==(L if bits>>D[x,y]&1 else L+g)
    print('gap',g,'C,R,I,J',nc,nr,ni,nj,'L',L,'nodes',len(ids),'edges',len(E),
          'terminals',len(X),len(Y),'demands',len(D),'extreme bit tests',2*len(D),
          'cross tests',len(X)*len(Y)*(len(masks) if len(D)<=16 else 5),flush=True)
for case in [(2,2,2,1,1),(4,2,2,1,1),(2,1,2,1,2),(2,2,2,1,2),(2,1,1,2,2)]:
    test(*case)
for a in (4,5,9,19):
    h=(2*a)**a
    m=a*(2*a)**34999
    assert (a*m*m+1)*m**(a-3)<m**a
    assert (2*m)**a==h**35000
    assert m**a*m**(a-3)*(4**a*m**3)==h**70000
print('integer count checks passed')
