"""Independent bounded tests for the repaired inferences in the v1 manuscript."""
from itertools import product, combinations
from collections import deque
from math import inf

def edge(x,y):
    return min(x,y), max(x,y)

def paths(g,s,t):
    def walk(route,w):
        u=route[-1]
        if u==t:
            yield w, route
            return
        for v in range(4):
            e=edge(u,v)
            if v not in route and e in g:
                yield from walk(route+(v,),w+g[e])
    items=list(walk((s,),0))
    opt=min((w for w,_ in items),default=inf)
    return [r for w,r in items if w==opt]

def touches(r,f):
    return any(edge(x,y)==f for x,y in zip(r,r[1:]))

def crossing(P,g,f):
    def safe(s,x):
        return all(not touches(r,f) for r in paths(g,s,x))
    return any(safe(0,x) and safe(3,y) for x,y in zip(P,P[1:]))

cases=zero_bad=0
for w in product((-1,0,1,2), repeat=6):
    g={e:c for e,c in zip(combinations(range(4),2),w) if c>=0}
    for f,c in g.items():
        G={e:w for e,w in g.items() if e!=f}
        for P in paths(G,0,3):
            if c>0:
                assert crossing(P,g,f)
                cases+=1
            elif not crossing(P,g,f):
                zero_bad+=1
print('Positive fault ordered replacement paths',cases)
print('Zero fault ordered failures of literal crossing',zero_bad)
tie={(0,1):4,(1,3):1,(0,2):1,(2,3):8,(1,2):1}
fault=(1,2)
assert paths(tie,0,3)==[(0,2,1,3)]
assert paths({e:w for e,w in tie.items() if e!=fault},0,3)==[(0,1,3)]
assert not crossing((0,1,3),dict.fromkeys(tie,0),fault)

diamond={(0,1),(0,2),(1,3),(2,3)}
for a,b in ((1,2),(2,1)):
    for threshold in range(4):
        short={v for v,i in ((0,2),(a,1),(3,0)) if i<=threshold}
        literal={(u,v) for u,v in diamond if v not in short}
        assert all(v!=3 for _,v in literal)
        corrected={(u,v) for u,v in diamond if v not in {0,a} and (u,v)!=(a,3)}
        assert {(0,b),(b,3)}<=corrected
print('Tie and diamond witnesses checked')

def dist(adj,x,y,removed):
    Q=deque([(x,0)])
    visited={x}
    while Q:
        u,h=Q.popleft()
        if u==y: return h
        for v in adj[u]:
            if v not in visited and edge(u,v) not in removed:
                visited.add(v)
                Q.append((v,h+1))
    return inf

def adjlist(n,edges):
    g=[set() for _ in range(n)]
    for x,y in edges:
        g[x].add(y)
        g[y].add(x)
    return g

g=adjlist(7,[(0,2),(1,2),(2,3),(3,4),(2,5),(5,6),(6,4)])
for x in (0,1):
    assert dist(g,x,4,set())==3
    for e in [(2,3),(3,4)]: assert dist(g,x,4,{e})==4
print('Ownership coupled deletions checked')

# Verify the independent-set inequality by brute-force maximum, separately
# from the degree-averaging proof. Every row contains its own bit.
cases=tight=0
for n in range(1,5):
    for raw in product(range(1<<(n-1)),repeat=n):
        A=[(r&((1<<i)-1))|1<<i|((r>>i)<<(i+1)) for i,r in enumerate(raw)]
        d=max(r.bit_count() for r in A)
        best=max(mask.bit_count() for mask in range(1<<n)
            if all(not (mask>>i&1) or mask&r==1<<i for i,r in enumerate(A)))
        assert n<=(2*d-1)*best
        tight+=n==(2*d-1)*best
        cases+=1
print('Self-containing interference matrices',cases,'tight',tight)

cases=0
for d in (2,3):
    S,T=d**2,d**3
    L=d+2
    N=(2*L)**6
    nxt=S+T
    gates={}
    edges=[]
    for p in product(range(S),range(S,S+T)):
        chain=[p[0],*range(nxt,nxt+L-1),p[1]]
        nxt+=L-1
        gates[p]=edge(chain[0],chain[1])
        edges.extend(zip(chain,chain[1:]))
    assert len(gates)==d**5 and nxt<=N and S*T*d<=N
    G=adjlist(nxt,edges) # isolate padding cannot affect these distances
    all_gates=set(gates.values())
    for (x,y),f in gates.items():
        assert dist(G,x,y,all_gates-{f})==L
        assert dist(G,x,y,{f})==3*L
        cases+=1
print('Subdivided terminal pairs, individual and simultaneous deletions',cases)
