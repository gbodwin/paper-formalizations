"""Independent finite searches for the two-fault constructions.
Use explicit fault sets and Dijkstra after contracting private chains.
No filtering of walks by layer, matching, direction or potential.
"""
from collections import defaultdict
from itertools import product, combinations, count
from heapq import heappop, heappush
from math import inf

def link(x,y,w=1):
    assert x!=y
    assert adj[x].get(y,w)==w
    adj[x][y]=adj[y][x]=w
    return frozenset((x,y))

def shortest(x,y,cut):
    seen=set()
    pq=[(0,next(seq),x)]
    while pq:
        d,_,v=heappop(pq)
        if v==y:return d
        if v in seen:continue
        seen.add(v)
        for u,w in adj[v].items():
            if u not in seen and frozenset((u,v)) not in cut:
                heappush(pq,(d+w,next(seq),u))
    return inf

def adapter(tag,ports,g):
    labels=sorted(ports)
    row=[(tag,i) for i in range(len(labels))]
    cuts=[link(x,y) for x,y in zip(row,row[1:])]
    out={}
    for i,z in enumerate(labels):
        # branch, private terminal path and attachment edge
        span=(len(labels)-i)*(g+3)+(g+1)+1
        link(row[i],z,span)
        out[z]=({cuts[i]} if i<len(cuts) else set(),span+i)
    return row[0],out

def check(L,g):
    root,a=adapter('s',{u for u,v,b in queries},g)
    target,b=adapter('t',{v for u,v,b in queries},g)
    tests=faults=0
    for x,y,blocks in queries:
        f,dx=a[x]
        d,dy=b[y]
        F=f|d
        assert len(F)<=2
        faults+=len(F)==2
        ref=L+dx+dy
        assert shortest(root,target,F)==ref
        for block in blocks:
            assert block.isdisjoint(F) and len(block)==g
            assert shortest(root,target,F|block)>=ref+g
            tests+=1
    print('two selectors',len(queries),'demands,',faults,'with both cuts,',tests,'block deletions, g =',g,flush=True)

def matching(width,weight,n):
    centers=[(1,)*width,(0,)*width,tuple(i%2 for i in range(width)),tuple(1-i%2 for i in range(width))]
    vectors=[tuple(int(i in s) for i in range(width)) for s in combinations(range(width),weight)][:n]
    assert len(vectors)==n
    rows=[[(tuple(c+v for c,v in zip(p,x)),tuple(c+1-v for c,v in zip(p,x))) for x in vectors] for p in centers]
    owner={}
    for c,row in enumerate(rows):
        for i,(x,y) in enumerate(row):
            assert (x,y) not in owner
            owner[x,y]=(c,i)
    for c,row in enumerate(rows):
        for i,(x,_) in enumerate(row):
            for j,(_,y) in enumerate(row):
                if (x,y) in owner:assert owner[x,y]==(c,i) and i==j
    return rows

seq=count()
for h in (2,3):
    rows=matching(6,3,16) if h==2 else matching(9,4,81)
    adj=defaultdict(dict);queries=[];used=set()
    for c,row in enumerate(rows):
        for (a,z),(u,v) in zip(product(range(h),range(h**3)),row,strict=True):
            for r,s in product(range(h),repeat=2):
                x,y=('left',u,r),('right',v,s)
                w=h*r+s
                path=[(c,i,w+i*a,z+2*a*w+i*a*a) for i in range(h+1)]
                link(x,path[0]);link(path[-1],y)
                blocks=[]
                for p,q in zip(path,path[1:]):
                    e=link(p,q)
                    assert e not in used
                    used.add(e);blocks.append({e})
                queries.append((x,y,blocks))
    assert len(used)==len(rows)*h**7
    print('Tangent',h,'distinct internal edges',len(used),flush=True)
    if h==2: check(h+2,1)
    else:
        # Count shortest paths at every nominated terminal pair by BFS.
        from collections import deque
        for x in {x for x,y,b in queries}:
            ways={x:1};dist={x:0};q=deque([x])
            while q:
                p=q.popleft()
                if dist[p]==h+2:continue
                for t in adj[p]:
                    if t not in dist: dist[t]=dist[p]+1;ways[t]=0;q.append(t)
                    if dist[t]==dist[p]+1:ways[t]+=ways[p]
            assert all(dist[y]==h+2 and ways[y]==1 for u,y,_ in queries if x==u)
        print('Unique minimum walks',len(queries),flush=True)

# A small two-track instance with all turns present. Coordinates outside
# any active route contribute only dangling lanes and are omitted.
adj=defaultdict(dict);queries=[];used=set()
h=4;g=2
starts=[(0,0),(1,0)]
def at(x,a,i):return x[0]+a*i,x[1]+a*a*i
demands=list(product(starts,starts,range(2),range(2)))
for c,row in enumerate(matching(6,3,len(demands))):
    for (s,t,a,b),(u,v) in zip(demands,row,strict=True):
        x,y=('left',u),('right',v)
        def hub(i):return (c,i,at(s,a,i),at(t,b,i))
        link(x,hub(0),g+1);link(hub(h),y,g+1)
        turns=[]
        for i in range(h):
            p=(c,i,at(s,a,i+1),at(t,b,i))
            l,r=('in',p,a),('out',p,b)
            link(hub(i),l,h+1);link(r,hub(i+1),h+1)
            e=link(l,r)
            assert e not in used
            used.add(e);turns.append(e)
        queries.append((x,y,[set(turns[j:j+g]) for j in range(h-g+1)]))
check(h*(2*(h+1)+1)+2*(g+1),g)
for p in range(1,100001):
    assert (100*p+12)*(11*p-1)<=(110*p+4)*10*p
assert 30734*10001<=30738*10000
print('Exponent comparisons passed')
