"""Independent ordinary Python checks. These do not enter the Lean proof."""
from collections import Counter,defaultdict
from itertools import pairwise

# Each entry gives the colorful reading and the reversed gray reading.
# For 8 a gray reading can use a seam in either direction.
cases={
  3: ("ace adf bde bcf", "ade acf bce bdf"),
  4: ("adf bef bdg ceg cdh aeh","aef bdf beg cdg ceh adh"),
  5: ("bdgi cehj abe acd fgj fhi","behi cdgj ace abd fhj fgi"),
  6: ("acd bda cab dbc","abd bca cdb dac"),
  8: ("abeh klda ilgh kjef cdgf cbji","adgh kjba ijeh klgf cbef cdli"),
  9: ("cea dfa bde bcf","cfa dea bce bdf")
}
def component(adj,first):
    seen=set()
    todo=[first]
    while todo:
        x=todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(adj[x])
    return seen

def surface(n,c,g):
    C,G=c.split(),g.split()
    assert all(u[0]+u[-1]==v[0]+v[-1] for u,v in zip(C,G,strict=True))
    assert set(C).isdisjoint(G)
    # Mark endpoints by face index. Match ordinary sides by their ordered
    # labels in directed examples, using unordered labels in Figure 8.
    sides=defaultdict(list)
    for color,words in enumerate([C,G]):
        for i,w in enumerate(words):
            for t,(x,y) in enumerate(pairwise(w+w[0])):
                mark=t==len(w)-1
                key=('mark',i) if mark else ('edge',''.join(sorted(x+y)) if n==8 else x+y)
                sides[key].append(((color,i),x,y))
    dual=defaultdict(set)
    lifted=defaultdict(set)
    links=defaultdict(lambda:defaultdict(list))
    for key,pair in sides.items():
        (f,x,y),(g,u,v)=pair
        assert f[0]==0 and g[0]==1 and {x,y}=={u,v}
        for z in (x,y):
            links[z][f].append(g)
            links[z][g].append(f)
        dual[f].add(g)
        dual[g].add(f)
        for b in (0,1):
            d=b^(x!=u)
            lifted[f,b].add((g,d))
            lifted[g,d].add((f,b))
    assert len(component(dual,(0,0)))==len(C+G)
    for link in links.values():
        assert all(len(L)==2 for L in link.values())
        assert len(component(link,next(iter(link))))==len(link)
    k=component(lifted,((0,0),0))
    assert {p for p,_ in k}==set(dual)
    orientable=len(k)==len(dual)
    chi=len(links)-len(sides)+len(dual)
    assert (chi,orientable)==({6:(0,True),8:(0,False)}.get(n,(2,True)))
    print(f"Figure {n}: V={len(links)}, E={len(sides)}, F={len(dual)}, chi={chi}, orientable={orientable}, lifted component={len(k)} faces")
for n,(c,g) in cases.items():
    surface(n,c,g)

# Direct exact arithmetic in Z[t] with t^2+t=1. A coefficient (a,b)
# denotes a+b*t. All inequalities below use integer arithmetic.
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def sub(x,y):return plus(x,neg(y))
def mul_t(x):return (x[1],x[0]-x[1])
def positive(x):
    a,b=2*x[0]-x[1],x[1]
    if b==0:return a>0
    if b>0:return a>=0 or a*a<5*b*b
    return a>0 and a*a>5*b*b
Z=(0,0)
def change(W,p,m):
    W[p]=plus(W.get(p,Z),m)
    if W[p]==Z:del W[p]
    else:assert positive(W[p])
def boundary(W):
    D={}
    for word,mass in W.items():
        for x,y in pairwise(word):
            if x!=y: D[x,y]=plus(D.get((x,y),Z),mass)
        e=(word[0],word[-1])
        if e[0]!=e[1]: D[e]=sub(D.get(e,Z),mass)
    return {e:x for e,x in D.items() if x!=Z}
W={'0121':(1,0),'0131':(0,1)}
D=boundary(W)
for n in range(512):
    p,q=sorted(('0121','0131'),reverse=bool(n%2))
    x,y=W[p],W[q]
    assert positive(sub(x,y)) and y==mul_t(x)
    assert p[:2]==q[0]+q[-1]
    m=q+p[2:]
    change(W,p,neg(y))
    change(W,q,neg(y))
    change(W,m,y)
    assert boundary(W)==D
    assert m[3]==m[5] and m[:4]==q
    change(W,m,neg(y))
    change(W,m[:4],y)
    change(W,m[3:],y)
    assert boundary(W)==D and W[p]==mul_t(y)
print("512 merge/split rounds with exact algebraic weights and unchanged boundary")
assert boundary({'013':(1,0),'123':(1,0)})==boundary({'0123':(1,0)})
print("013+123 and 0123 agree on every boundary coordinate")

# Counterexample to the fixed-matching procedure in the proof of 4.3.
# Start with Figure 6, subdivide ab and bd by z and add an octahedron.
P="acd bzda cazb dbc azf aeg bzg bef".split()
Q="azbzd bca cdb dac aef azg beg bzf".split()
R=["azd","zbz"]+Q[1:]
def verify_reduced(words):
    assert all(len(w)>=3 and len(set(w))==len(w)-(w[0]==w[-1]) for w in words)
    assert set((w[0],w[-1]) for w in words).isdisjoint(e for w in words for e in pairwise(w))
verify_reduced(P)
verify_reduced(R)
assert {x for w in P for x in w}=={x for w in R for x in w}
assert set(P).isdisjoint(R)
assert boundary({w:(1,0) for w in P})==boundary({w:(1,0) for w in R})
assert all(len(w)==len(set(w)) for w in P)
segments={}
for w in P:
    for i in range(len(w)):
        for j in range(i+1,len(w)):
            assert segments.setdefault((w[i],w[j]),w[i:j+1])==w[i:j+1]
def positions(words):
    D=defaultdict(list)
    for i,w in enumerate(words):
        for k,e in enumerate(pairwise(w)):
            D[''.join(e)].append((i,k))
    return D
p,q=positions(P),positions(Q)
assert set(p)==set(q)
assert {e for e in p if len(p[e])!=1}=={'az','bz'}
links=defaultdict(list)
dual=defaultdict(set)
def glue(i,k,j,l):
    dual[0,i].add((1,j))
    dual[1,j].add((0,i))
    for d in [0,1]:
        x=(0,i,(k+d)%len(P[i]))
        y=(1,j,(l+d)%len(Q[j]))
        assert P[i][x[-1]]==Q[j][y[-1]]
        links[x].append(y)
        links[y].append(x)
for e in p:
    for (i,k),(j,l) in zip(p[e],q[e][::-1],strict=True):
        glue(i,k,j,l)
for i in range(len(P)):
    glue(i,len(P[i])-1,i,len(Q[i])-1)
assert len(component(dual,(0,0)))==16
assert all(len(v)==2 for v in links.values())
a,b=(1,0,1),(1,0,3)
assert b in component(links,a)
x=a
path=[a]
while x!=b:
    x=next(y for y in links[x] if y not in path)
    path.append(x)
print("Fixed incidence obstruction. Both z corners of gray azbzd lie on the same link.")
print(' = '.join(('P' if d==0 else 'Q')+str(i)+'['+str(k)+']' for d,i,k in path))

# Finite-scope supplement. Enumerate all directed graphs on three vertices
# with each arc absent or of cost -1,0,1,2. Reject negative cycles. Use
# integral binary perturbations scaled by 128 to separate simple paths.
from itertools import permutations, product
from fractions import Fraction as Q
from math import lcm
vertices=range(3)
arcs=list(permutations(vertices,2))
def price(w,word):
    return sum(w[e] for e in pairwise(word))
def available(w,word):
    return all(e in w for e in pairwise(word))
circuits=[p+(p[0],) for n in (2,3) for p in permutations(vertices,n)]
graphs=queries=0
for choices in product([None,-1,0,1,2],repeat=6):
    w={e:c for e,c in zip(arcs,choices) if c is not None}
    if any(available(w,c) and price(w,c)<0 for c in circuits): continue
    z={e:128*w[e]+2**i for i,e in enumerate(arcs) if e in w}
    assert all(price(z,c)>0 for c in circuits if available(z,c))
    graphs+=1
    for a,b in arcs:
        ways=[p for p in [(a,b),(a,3-a-b,b)] if available(w,p)]
        if not ways:continue
        queries+=1
        costs=[price(z,p) for p in ways]
        assert len(costs)==len(set(costs))
        p=min(ways,key=lambda r:price(z,r))
        assert price(w,p)==min(price(w,r) for r in ways)
        for q in ways:
            if p!=q: assert set(pairwise(p))-set(pairwise(q))
print(graphs,"three-vertex graphs with nonnegative cycles and",queries,"reachable distinct pairs verified")
def budget(p):return max(1,2*(len(p)-1)-1)
ns=nm=0
for n in range(1,8):
    for word in product(vertices,repeat=n):
        for i,j in permutations(range(n),2):
            if i>=j or (i==0 and j==n-1) or word[i]!=word[j]:continue
            a,b=word[:i]+word[j:],word[i:j+1]
            assert budget(a)+budget(b)==budget(word)-1
            ns+=1
        for i in range(n-1):
            for mid in [(0,),(1,2),(2,1,0)]:
                p=(word[i],)+mid+(word[i+1],)
                assert budget(word[:i]+p+word[i+2:])==budget(word)+budget(p)-1
                nm+=1
for x,y in product([Q(i,j) for i in range(1,7) for j in range(1,8)],repeat=2):
    scale=lcm(x.denominator,y.denominator)
    moved=min(x,y)
    assert scale*moved==min(scale*x,scale*y)
    assert all((scale*r).denominator==1 for r in (x,y,x-moved,y-moved,moved))
print(ns,"proper splits and",nm,"merges including diagonal steps verified, with 1764 rational weight tests")
def load(paths):return Counter(e for p in paths for e in pairwise(p))
assert load(['01346','02356'])==load(['01356','02346'])
assert 'adc'=='axdc'.replace('x','') and ('a','d') not in load(['abc','axd','dc'])
assert ('a','d') in load(['abc','ad','dc'])
print('Fixed-demand decompositions and vertex-deletion counterexample verified')
