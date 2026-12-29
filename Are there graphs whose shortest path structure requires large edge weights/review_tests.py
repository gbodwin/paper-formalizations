"""Independent finite tests for the second-reader findings. No proof uses this file."""
from fractions import Fraction as Q
from itertools import permutations,product,combinations

# All simple paths through K_{2,3}. Express weights per oriented edge.
V=range(5)
D={}
for i,(f,r) in enumerate([(100,120),(120,100),(104,104)],1):
    D[0,i]=D[i,4]=f
    D[i,0]=D[4,i]=r
H={(a,b):D[a,b]+D[b,a] for (a,b) in D}
paths={(x,y):[] for x,y in product(V, repeat=2)}
for length in range(1,6):
    for p in permutations(V,length):
        arcs=list(zip(p,p[1:]))
        if all(e in D for e in arcs): paths[p[0],p[-1]].append(arcs)
def cost(w,p):return sum(w[e] for e in p)
def opt(w,P):return {i for i,p in enumerate(P) if cost(w,p)==min(cost(w,q) for q in P)}
def aspect(w):return Q(max(w.values()),min(w.values()))

for C in (105,150):
    G={e:C if 3 in e else 100 for e in D}
    assert all(opt(D,P)<=opt(G,P) for P in paths.values())
    bad=[k for k,P in paths.items() if not opt(H,P)<=opt(G,P)]
    assert bad==[(0,4),(4,0)] and aspect(H)<=aspect(D)
    if C==150:assert aspect(D)<aspect(G)

    # Use a fresh undirected edge bump on a tie, as in Perturb.lean.
    W=G.copy()
    comparisons=[(p,q) for P in paths.values() for p,q in combinations(P,2)]
    steps=0
    for p,q in comparisons:
        if cost(W,p)!=cost(W,q):continue
        diff=set(map(frozenset,p))-set(map(frozenset,q))
        assert diff
        edge=min(diff,key=lambda e:tuple(sorted(e)))
        smaller=[abs(cost(W,r)-cost(W,s)) for r,s in comparisons if cost(W,r)!=cost(W,s)]
        delta=Q(min(smaller,default=1),2)
        W={e:v+delta*(frozenset(e)==edge) for e,v in W.items()}
        steps+=1
    for p,q in comparisons:
        x=cost(G,p)-cost(G,q)
        y=cost(W,p)-cost(W,q)
        assert y!=0 and x*y>=0
    assert all(W[a,b]==W[b,a] for a,b in W)
    assert all(len(opt(W,P))==1 and opt(W,P)<=opt(G,P) for P in paths.values())
    assert len(opt(G,paths[0,4]))==2 and len(opt(W,paths[0,4]))==1
    print('C =',C,'directed check passed, combined failures',bad,'bumps',steps,
          'strict comparisons protected and all distinct paths separated')

# Three linked pentagons with free matching edges.
cross={((i,j),(i+1,2*j%5)) for i in range(2) for j in range(5)}
def chain(a):return {(0,a),(1,2*a%5),(2,4*a%5)}
chains=[chain(a) for a in range(5)]
assert all(c.isdisjoint(d) for c,d in combinations(chains,2))
assert all(any(u in c and v in c for c in chains) for u,v in cross)
for a in range(5):
    u=(2,4*a%5)
    v=(2,(4*a-1)%5)
    assert u in chain(a) and v in chain((a+1)%5)
    assert Q(1,27)<2*Q(1,9)
print('Free crossings form five disjoint chains. One deeper pentagon step beats the intended path.')
