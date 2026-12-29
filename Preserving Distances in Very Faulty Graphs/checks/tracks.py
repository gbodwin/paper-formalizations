"""Independent shortest-path checks of the new oracle core and three-fault assembly."""
from itertools import product,count
from heapq import heappush,heappop
from math import inf

def shortest(s,t,allowed,failed=frozenset()):
    heap=[(0,s)]
    seen=set()
    while heap:
        d,x=heappop(heap)
        if x==t:return d
        if x in seen:continue
        seen.add(x)
        for y,w,label,key in edges[x]:
            if y not in seen and key not in failed and (label is None or allowed(label)):
                heappush(heap,(d+w,y))
    return inf

def vertex(v):
    if v not in ids: ids[v]=len(ids);edges.append([])
    return ids[v]

def join(a,b,w=1,label=None):
    key=frozenset((a,b))
    edges[a].append((b,w,label,key))
    edges[b].append((a,w,label,key))
    return key

def at(s,a,i): return (s[0]+i*a,s[1]+i*a*a)
def hub(c,i,p,q):return vertex(('hub',c if i else 0,i,p,q))
def side(tag,c,i,p,q,a):return vertex((tag,c,i,p,q,a))
def source(s,t):return hub(0,0,s,t)
def goal(c,s,t,a,b):return hub(c,h,at(s,a,h),at(t,b,h))

def core(h):
    # Contract each degree-two length h+1 lane to a weighted edge.
    # Include even the lanes indexed by places that are not on any selected path.
    starts=list(product(range(2),range(4)))
    places=list(product(range(2*(h+1)),range(4*(h+1))))
    for c,i,s,p,a in product(range(2),range(h),starts,places,range(2)):
        u,v=at(s,a,i),at(s,a,i+1)
        join(hub(c,i,u,p),side('in',c,i,v,p,a),h+1)
        join(side('out',c,i,p,u,a),hub(c,i+1,p,v),h+1)
    keys={}
    for r in product(range(2),starts,starts,range(2),range(2)):
        c,s,t,a,b=r
        for i in range(h):
            p,q=at(s,a,i+1),at(t,b,i)
            k=join(side('in',c,i,p,q,a),side('out',c,i,p,q,b),1,r)
            assert k not in keys
            keys[k]=r
        yield r

def adapter(d,levels):
    width=(h+3)*(d+1)**(levels-1)
    row=[vertex(('rail',next(seq))) for _ in range(d)]
    cuts=[join(x,y) for x,y in zip(row,row[1:])]
    leaves=[]
    for i,u in enumerate(row):
        if levels==1:
            child=vertex(('leaf',next(seq)))
            tail=vertex(('terminal',next(seq)))
            join(child,tail,h+1)
            more=[(tail,set(),h+1)]
        else:
            child,more=adapter(d,levels-1)
        join(u,child,(d-i)*width)
        for dest,F,w in more:
            leaves.append((dest,F|({cuts[i]} if i<d-1 else set()),w+i+(d-i)*width))
    return row[0],leaves

for h in (1,2,3):
    ids,edges={},[]
    L=h*(2*(h+1)+1)
    rs=list(core(h))
    assert len(rs)==512
    for r in rs:
        c,s,t,a,b=r
        src=source(s,t)
        dst=goal(*r)
        assert shortest(src,dst,lambda key:key==r)==L
        assert shortest(src,dst,lambda key:key!=r)>=L+h
    print('All isolated-on and isolated-off tests',h,len(rs)*2,flush=True)

# Eight varying demands chosen from the full h=3 network. Attach two
# one-level and nine two-level selector leaves with explicit fault cuts.
seq=count()
left,S=adapter(2,1)
right,T=adapter(3,2)
queries=[]
for j,(c,b,a) in enumerate(product(range(2),repeat=3)):
    s,t=(a,0),(0,0)
    r=c,s,t,a,b
    u,F,x=S[a]
    v,D,y=T[j]
    if j in (0,1):join(u,source(s,t))
    join(v,goal(*r))
    assert len(F|D)<=3
    queries.append((r,F|D,x+1+L+1+y))
assert len(set(goal(*r) for r,_,_ in queries))==8
assert len(set(frozenset(F) for _,F,_ in queries))==8
for mask in range(256):
    on={r for j,(r,_,_) in enumerate(queries) if mask>>j&1}
    for r,F,cut in queries:
        val=shortest(left,right,on.__contains__,F)
        assert (val==cut if r in on else val>=cut+h)
print('Three-fault assembled queries',len(queries)*256)
