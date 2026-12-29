"""Independent BFS. Restrict the point alphabet to positions used on lines.
Retain all port slots in every generated clique. Use no Lean distance labels.
"""
from itertools import product, combinations
from collections import defaultdict
from math import inf

def test(h, ns):
    adj=[]
    def new():
        adj.append([])
        return len(adj)-1
    def edge(u,v,k=-1):
        assert u!=v
        adj[u].append((v,k))
        adj[v].append((u,k))
    def path(u,v,d):
        for _ in range(d-1):
            w=new()
            edge(u,w)
            u=w
        edge(u,v)
    def bfs(u,mask=0,cut=()):
        d=[inf]*len(adj)
        d[u]=0
        queue=[u]
        for v in queue:
            for w,k in adj[v]:
                if d[w]==inf and (k<0 or mask>>k&1) and (v,w) not in cut:
                    d[w]=d[v]+1
                    queue.append(w)
        return d
    A=[(1,0),(0,1)]
    S=[(0,i) for i in range(ns)]
    C=[0,1]
    def pos(s,a,i):return tuple(x+y*i for x,y in zip(s,a))
    P={pos(s,a,i) for s,a,i in product(S,A,range(h+1))}
    cliques={}
    for c,i,p,q in product(C,range(2*h+1),P,P):
        cliques[c,i,p,q]={(b,u):new() for b,u in product(range(2),[None]+list(product(C,A)))}
    def link(c,i,p,q,a,r,t):
        return (cliques[c if i else 0,i,p,q][1,(c,a)],cliques[c,i+1,r,t][0,(c,a)])
    for c,i,s,a,p in product(C,range(h),S,A,P):
        u,v=pos(s,a,i),pos(s,a,i+1)
        path(*link(c,2*i,u,p,a,v,p),6*h+1)
        path(*link(c,2*i+1,p,u,a,p,v),6*h+1)
    pairs=[]
    owner={}
    for k,(c,s,t,a,b) in enumerate(product(C,S,S,A,A)):
        x=cliques[0,0,s,t][0,None]
        prev=None
        for i in range(h):
            p,q=pos(s,a,i),pos(t,b,i)
            r,w=pos(s,a,i+1),pos(t,b,i+1)
            for u,v in [link(c,2*i,p,q,a,r,q),link(c,2*i+1,r,q,b,r,w)]:
                if prev is not None:
                    assert (prev,u) not in owner
                    owner[prev,u]=k
                prev=v
        pairs.append((x,cliques[c,2*h,r,w][1,None]))
    assert len(set(pairs))==len(pairs)
    assert len(owner)==len(pairs)*(2*h-1)
    for cl in cliques.values():
        for u,v in combinations(cl.values(),2):edge(u,v,owner.get((u,v),-1))
    I,J=map(lambda a:sorted(set(a)),zip(*pairs))
    L=2*h*(6*h+2)+1
    masks=range(256) if ns==1 else [0,(1<<32)-1,0x55555555,0xaaaaaaaa,0x12345678,0x6d8f70aa]
    for mask in masks:
        ds={u:bfs(u,mask) for u in I}
        assert all(ds[u][v]>=L for u in I for v in J)
        for k,(u,v) in enumerate(pairs):
            assert (ds[u][v]==L if mask>>k&1 else ds[u][v]>=L+h)
    def tree(d,sites,B=0):
        spine=[new() for i in range(d)]
        out={}
        for i,u in enumerate(spine):
            cut=[]
            if i+1<d:
                v=spine[i+1]
                edge(u,v)
                cut=[(u,v),(v,u)]
            tip=sites[i] if i in sites else new()
            path(u,tip,(d-i)*(B+3))
            out[tip]=(i+(d-i)*(B+3),cut)
        return spine[0],out
    s,X=tree(h*len(I),{i*h:u for i,u in enumerate(I)})
    m=2 if ns==1 else 4
    e=max(m*h+1,(len(J)+m-1)//m)
    subs={}
    leaves={}
    for i in range(e):
        sub,F=tree(e,{(j+1)*h:u for j,u in enumerate(J[i*m:(i+1)*m])})
        subs[i]=sub
        for v in J[i*m:(i+1)*m]:leaves[v]=(sub,*F[v])
    t,Y=tree(e,subs,3*e)
    for k,(u,v) in enumerate(pairs):
        a,f=X[u]
        sub,b,g=leaves[v]
        c,q=Y[sub]
        F=set(f+g+q)
        assert len(F)<=6
        for mask in masks:
            D=bfs(s,mask,F)[t]
            assert (D==a+b+c+L if mask>>k&1 else D>=a+b+c+L+h)
    print('h',h,'pairs',len(pairs),'clique turns',len(owner),'graphs',len(masks),'cross checks',len(masks)*len(I)*len(J),'bit checks each before and after glue',len(masks)*len(pairs))
test(2,1)
test(3,2)
