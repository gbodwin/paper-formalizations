"""Independent finite checks using ordinary integer Dijkstra on adjacency lists."""
from heapq import heappop, heappush
from itertools import product
from math import inf

def distance(n, edges, failed, s, t, directed=False):
    adj=[[] for _ in range(n)]
    for (x,y),w in edges.items():
        if (x,y) in failed: continue
        adj[x].append((y,w))
        if not directed: adj[y].append((x,w))
    heap=[(0,s)]
    done=set()
    while heap:
        d,x=heappop(heap)
        if x in done: continue
        done.add(x)
        if x==t: return d
        for y,w in adj[x]: heappush(heap,(d+w,y))
    return inf

checks=0
for k in range(1,4):
    pairs=list(product(range(k),repeat=2))
    for two in (False,True):
        for mask in range(1<<len(pairs)):
            E={(a+i,a+i+1):0 for a in ([0,k] if two else [0]) for i in range(k-1)}
            for b,(i,j) in enumerate(pairs):
                if mask>>b&1: E[i,k+j]=6*k-i-j
            for b,(i,j) in enumerate(pairs):
                F={(i,i+1)} if i+1<k else set()
                if two and j+1<k: F.add((k+j,k+j+1))
                assert F<=E.keys()
                d=distance(2*k,E,F,0,k if two else k+j)
                assert (d<=6*k-i-j)==bool(mask>>b&1)
                checks+=1
print('Crossing thresholds verified',checks)
checks=0
for costs in product([None,0,1,3],repeat=6):
    arcs=[(x,y) for x in range(3) for y in range(3) if x!=y]
    K={e:w for e,w in zip(arcs,costs) if w is not None}
    P=[(0,1),(2,1),(0,2)]
    m=len(P)
    W=1+sum(K.values())
    G={(x+m+1,y+m+1):w for (x,y),w in K.items()}
    for i,(x,y) in enumerate(P):
        G[i,i+1]=0
        G[i,x+m+1]=(m-i)*W
        G[y+m+1,i+1]=i*W
    for i,(x,y) in enumerate(P):
        d=distance(3,K,set(),x,y,True)
        v=distance(7,G,{(i,i+1)},0,m,True)
        if d<inf: assert v==m*W+d
        else: assert v>=(m+1)*W
        checks+=1
print('Directed selector queries verified',checks)

# Build the unweighted selectors with individual connector lengths independently of Lean.
from itertools import count
def comb(d,h):
    if h==0:
        x=next(ids)
        return x, [(x,set())]
    row=[next(ids) for _ in range(d)]
    for x,y in zip(row,row[1:]): G[x,y]=1
    choices=[]
    length=3*(d+1)**(h-1)
    for i,x in enumerate(row):
        tail=[x]+[next(ids) for _ in range((d-i)*length-1)]
        for a,b in zip(tail,tail[1:]): G[a,b]=1
        root,leaves=comb(d,h-1)
        G[tail[(d-i)*length-1],root]=1
        F={(x,row[i+1])} if i+1<d else set()
        choices.extend((y,F|f) for y,f in leaves)
    return row[0],choices

checks=0
for d,h in product(range(1,4),range(1,4)):
    ids=count()
    G={}
    s,S=comb(d,h)
    t,T=comb(d,h)
    n=next(ids)
    assert len(S)==len(T)==d**h
    assert n<=3*(h+1)*(d+1)**(h+1)
    for root,leaves in [(s,S),(t,T)]:
        assert max(distance(n,G,set(),root,x) for x,_ in leaves)==3*((d+1)**h-1)
    for (x,_),(y,_) in product(S,T): G[x,y]=1
    for (x,a),(y,b) in product(S,T):
        F=a|b
        assert len(F)<=2*h and F<=G.keys()
        opt=distance(n,G,F,s,t)
        assert opt<inf and opt+2<=distance(n,G,F|{(x,y)},s,t)
        checks+=1
print('Unweighted omissions verified',checks)
