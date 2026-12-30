"""Independent graph tests for §§4 and 5. No Lean code or stored graph data required."""
from collections import defaultdict
from heapq import heappush, heappop
from itertools import product, permutations
assert __debug__
INF=10**9

def edge(G,x,y,w=1):
    assert x!=y and w>0 and y not in G[x]
    G[x][y]=G[y][x]=w

def distances(G,x):
    d={x:0}
    ways={x:1}
    heap=[(0,x)]
    while heap:
        cost,u=heappop(heap)
        if d[u]!=cost:continue
        for v,w in G[u].items():
            m=cost+w
            if m==d.get(v,INF):ways[v]+=ways[u]
            if m<d.get(v,INF):
                d[v]=m;ways[v]=ways[u]
                heappush(heap,(m,v))
    return d,ways

def test(gamma,left,right):
    # H1 for §4 has two disjoint length-two paths, one modular label.
    # For §5 use a star with two inputs and one output.
    p,r,l=4,2 if gamma else 4,2
    starts=list(product(range(p),range(r)))
    G=defaultdict(dict)
    cells={}
    def v(i,z,a):
        x=(i,*z,a if 0<i<2*l else -1)
        cells[x]=(i,*z)
        return x
    inner=range(1,2*l)
    for z in starts:
        for i in inner:
            if gamma:
                for a in range(3):edge(G,v(i,z,a),v(i,z,3))
            else:
                for a in range(4):edge(G,v(i,z,a),v(i,z,2*(a//2+1)+(a+1)%2))
    links=set()
    for i in range(2*l):
        for z in starts:
            for a,u in enumerate(right if i%2 else left,1):
                t=list(z);k=i%2;t[k]=(t[k]+a)%(r if k else p)
                x,y=v(i,z,u),v(i+1,tuple(t),u)
                assert (cells[x],cells[y]) not in links
                links.add((cells[x],cells[y]))
                if gamma:
                    prev=x
                    for j in range(1,gamma*(2*l-1)):
                        nxt=(10,i,*z,a,j);edge(G,prev,nxt);prev=nxt
                    edge(G,prev,y)
                else:edge(G,x,y,2*l-1)
    assert len(links)==l*p*r*(len(left)+len(right))
    assert len(G)==p*r*(2+(2*l-1)*(4 if gamma else 6))+(gamma*(2*l-1)-1)*len(links)*bool(gamma)
    D={};visited=[];requests=set()
    for z in starts:
        x=v(0,z,0)
        d,ways=distances(G,x)
        for a,b in product(range(1,3),range(1,len(right)+1)):
            if not gamma and left[a-1]+4!=right[b-1]:continue
            y=v(2*l,((z[0]+a*l)%p,(z[1]+b*l)%r),0)
            assert (x,y) not in requests
            requests.add((x,y))
            assert d[y]==(gamma*(2*l+1)*(2*l-1) if gamma else 3*l*(2*l-1)) and ways[y]==1
            rev=distances(G,y)[0]
            visit={w for w in d if d[w]+rev.get(w,INF)==d[y]}
            assert len({cells[w] for w in visit if w in cells})==2*l+1
            visited.append((visit,{cells[w] for w in visit if w in cells}))
    assert len(requests)==p*r*2
    if gamma:return len(G),len(requests)
    def long(x,y):
        if cells[x]==cells[y]:return x!=y and y not in G[x]
        return (cells[x],cells[y]) not in links and (cells[y],cells[x]) not in links
    for x in G:D[x]=distances(G,x)[0]
    # Independently solve the interval splitting problem on the shortest-path DAG.
    pairs=0
    for x in G:
        opt={(x,0):0}
        for y in sorted(D[x],key=D[x].get):
            if x==y:continue
            pairs+=1
            if long(x,y):opt[y,1]=1
            else:
                for z in D[x]:
                    if z==y or D[x][z]+D[z][y]!=D[x][y]:continue
                    c=int(long(z,y))
                    if not c and y not in G[z]:continue
                    for j in range(c,3):opt[y,j]=min(opt.get((y,j),INF),1+opt.get((z,j-c),INF))
            assert min(opt.get((y,j),INF) for j in range(3))<=5
            if long(x,y):
                if cells[x]==cells[y]:owners=sum(x in a and y in a for a,b in visited)
                else:owners=sum(cells[x] in b and cells[y] in b for a,b in visited)
                assert owners<=1
    return len(G),len(requests),pairs

# A permutation on the port indices is shared on both sides in §4.
for pi in permutations(range(2)):
    print('weighted',pi,test(0,pi,tuple(i+4 for i in pi)))
    print('imbalanced',pi,test(2,pi,(2,)))

def gap():
    # All metric hops unowned by one actual query, even allowing unowned short hops.
    # Dynamic programming by hop count, with multisource Dijkstra for each allowed
    # class of tails. Input edges are always available, including on the route.
    from heapq import heapify
    l,p=3,15
    alphabet=(1,2,5)
    assert all(sum(c)!=3*a or len(set(c))==1 for a in alphabet for c in product(alphabet,repeat=3))
    G=defaultdict(dict)
    def out(i,x,y,j,k):
        return (i,x,y,j,k) if 0<i<6 else (i,x,y,-1,-1)
    for x,y in product(range(p),repeat=2):
        for i in range(1,6):
            for j,k in product(range(3),repeat=2):
                edge(G,out(i,x,y,j,k),out(i,x,y,j+1,(k+1)%3))
        for i in range(6):
            for k,a in enumerate(alphabet):
                z=(x,(y+a)%p) if i%2 else ((x+a)%p,y)
                edge(G,out(i,x,y,3*(i%2),k),out(i+1,*z,3*(i%2),k),5)
    assert len(G)==13950
    x=out(0,0,0,0,0);y=out(6,3,3,0,0)
    a,w=distances(G,x);b,_=distances(G,y)
    assert a[y]==45 and w[y]==1
    path={v for v in a if a[v]+b[v]==a[y]}
    cells={v[:3] for v in path}
    assert len(cells)==7 and len(path)==22
    def relax(seeds,domain):
        res={u:c for u,c in seeds.items() if u in domain}
        queue=[(c,u) for u,c in res.items()]
        heapify(queue)
        while queue:
            c,u=heappop(queue)
            if res[u]<c:continue
            for v,h in G[u].items():
                if v in domain and c+h<res.get(v,INF):
                    res[v]=c+h;heappush(queue,(c+h,v))
        return res
    active={v for v in a if v[:3] in cells}
    groups={k:{v for v in active if v[:3]==k} for k in cells}
    dp={x:0}
    for _ in range(4):
        trial=dict(dp)
        for u,c in dp.items():
            for v,h in G[u].items():trial[v]=min(trial.get(v,INF),c+h)
        # Hops with either endpoint outside all visited sites.
        for v,c in relax(dp,a).items():
            if v not in active:trial[v]=min(trial.get(v,INF),c)
        for v,c in relax({u:c for u,c in dp.items() if u not in active},a).items():
            trial[v]=min(trial.get(v,INF),c)
        for group in groups.values():
            if not group-path:continue
            # The ambient metric is required, even between vertices in one site.
            for v,c in relax({u:c for u,c in dp.items() if u in group},a).items():
                if v in group-path:trial[v]=min(trial.get(v,INF),c)
            for v,c in relax({u:c for u,c in dp.items() if u in group-path},a).items():
                if v in group:trial[v]=min(trial.get(v,INF),c)
        dp=trial
    # Cross-check using explicit enumeration of all metric arcs in the connected component.
    allowed={}
    for u in a:
        du,_=distances(G,u)
        allowed[u]={v:c for v,c in du.items() if u[:3] not in cells or v[:3] not in cells or
            (u[:3]==v[:3] and (u not in path or v not in path)) or v in G[u]}
    explicit={x:0}
    for _ in range(4):
        trial=dict(explicit)
        for u,c in explicit.items():
            for v,h in allowed[u].items():trial[v]=min(trial.get(v,INF),c+h)
        explicit=trial
    assert explicit==dp and dp[y]==55 and dp[y]>=45+2*(l+1)
    print('weighted gap',len(G),'vertices',len(a),'reachable, four hops',dp[y],'base',a[y])
gap()
