"""Independent exact-integer regression checks. No Lean declarations depend on this file."""
from itertools import combinations, product
from collections import defaultdict

def minimizers(n,g):
    result={}
    for s in range(n):
        paths=defaultdict(list)
        def visit(p,c):
            paths[p[-1]].append((c,p))
            for (x,y),w in g.items():
                if x==p[-1] and y not in p: visit(p+(y,),c+w)
        visit((s,),0)
        for t,ps in paths.items():
            best=min(c for c,_ in ps)
            result[s,t]=frozenset(p for c,p in ps if c==best)
    return result

count=tied=0
for n in range(1,5):
    edges=list(combinations(range(n),2))
    for weights in product(range(4),repeat=len(edges)):
        g={e:w for e,w in zip(edges,weights) if w}
        W=max(g.values(),default=1)
        h={(i,j):w+W*(j-i) for (i,j),w in g.items()}
        paths=minimizers(n,g)
        assert paths==minimizers(n,h)
        assert not h or max(h.values())<=(n+1)*min(h.values())
        count+=1
        tied+=any(len(ps)>1 for ps in paths.values())
print(count,'ordered DAGs passed, including',tied,'with ties')
tested=accepted=0
for m in range(2,6):
    for h in product(range(1,8),repeat=m+1):
        # Every other reachable pair has a single path.
        preserves=h[-1]>sum(h[:-1])
        if preserves:
            assert max(h)>m*min(h)
            accepted+=1
        tested+=1
print(tested,'chain reweightings checked,',accepted,'preservers')
# Footnote 1: a shared minimizer exists but H has an additional bad tie.
g={(0,1):1,(1,2):1,(0,2):3}
h=dict(g); h[0,2]=2
G,H=minimizers(3,g),minimizers(3,h)
assert all(G[k] & H[k] for k in G) and not H[0,2]<=G[0,2]
print('Footnote 1 counterexample reproduced')
# Independent cycle test, with the alternating orientation of the PDF.
from fractions import Fraction as F
cycles=paths=0
for k,alpha in [(3,F(1)),(3,F(7,3)),(3,F(100)),(5,F(1)),(5,F(13,12))]:
 for K in (2,3):
    g={}
    def add(u,v,w):
        g[u,v]=w
        if k==5:g[v,u]=w
    for i in range(K):
        for j in range(k):
            step=-1 if k==3 and i%2 else 1
            add((i,j),(i,(j+step)%k),(3*(alpha if k==3 else F(1)))**(-i-1))
            if i+1<K:
                add((i,j),(i+1,j if k==3 else 2*j%k),
                    (3*alpha)**(-K)/2 if k==3 else (F(1) if alpha==1 else F(3)**(-i)))
    for i in range(K-1):
        for j in range(k):
            a=j if k==3 else 2*j%k
            step=-1 if k==3 and i%2==0 else 1
            P=((i,j),(i+1,a),(i+1,(a+step)%k),(i+1,(a+2*step)%k))
            cost=sum(g[e] for e in zip(P,P[1:]))
            def test(p,w):
                global paths
                if p[-1]==P[-1]:
                    assert p==P or w>alpha*cost
                    paths+=1
                    return
                for (x,y),z in g.items():
                    if x==p[-1] and y not in p:test(p+(y,),w+z)
            test((P[0],),0)
            cycles+=1
print(cycles,'cycle pairs,',paths,'simple paths. All gaps passed.')

# Grid regression independent of Lean. All monotone paths, exact rational arithmetic.
grids=contenders=0
for s in range(2,7):
 for a in (F(101,100), F(2), F(19,3)):
    B=a*s
    for i,j in product(range(s),repeat=2):
        for k,l in product(range(i+1),range(j,s)):
            G=lambda v:B**(2*v)
            best=(i-k)*G(j)+l-j
            def verify(row,col,cost,horizontal,late):
                global contenders
                if row==k and col==l:
                    assert cost>a*best if late else cost==best
                    contenders+=1
                    return
                if row>k:verify(row-1,col,cost+G(col),horizontal,late or horizontal)
                if col<l:verify(row,col+1,cost+1,True,late)
            verify(i,j,0,False,False)
            grids+=1
    # With identical H and G, alpha_H = alpha_G, every path transfers.
    for t in range(1,s):
        assert t+t*G(t)>=a**t
print(grids,'grid endpoint tests,',contenders,'paths. All gaps and identity rim checks passed.')

# Footnote 3. Later, a unique shortest-path perturbation fixes this example.
# Branches have orientations s->v->t. Each pair in the table gives
# the cost of one arc along that branch forward and backward.
G,D,H={}, {}, {}
for v,x,(f,r) in [(1,100,(100,120)),(2,100,(120,100)),(3,105,(104,104))]:
    for u,w in [(0,v),(v,4)]:
        G[u,w]=G[w,u]=x
        D[u,w]=f;D[w,u]=r
        H[u,w]=H[w,u]=f+r
gp,dp,hp=(minimizers(5,w) for w in (G,D,H))
assert all(dp[k]<=gp[k] for k in gp)
assert hp[0,4]=={(0,3,4)} and not hp[0,4]<=gp[0,4]
print('Footnote 3 counterexample reproduced for all 25 ordered pairs.')
def perturb(weights):
    edges=sorted((x,y) for x,y in weights if x<y)
    power={arc:2**i for i,arc in enumerate(edges)}
    return {k:v*(2**len(edges))+power[tuple(sorted(k))] for k,v in weights.items()}
Gp=perturb(G)
opt=minimizers(5,Gp)
assert all(len(opt[k])==1 and opt[k]<=gp[k] for k in gp)
Dp={k:1000*v+(1 if k[0]<k[1] else 0) for k,v in Gp.items()}
Hp={(u,v):w+Dp[v,u] for (u,v),w in Dp.items()}
assert minimizers(5,Dp)==opt==minimizers(5,Hp)
print('Footnote 3 perturbation repair tested on the counterexample.')

# Non-strict doubling can be tight in Lemmas 2.2 and 3.2.
for k in (3,5):
    w={}
    def edge(x,y,c):
        w[x,y]=c
        if k==5:w[y,x]=c
    for i in range(k):
        edge(i,(i+1)%k,2)
        edge(i,k+2*i%k,1)
        edge(k+i,k+(i+1)%k,1)
    ps=minimizers(2*k,w)
    for i in range(k):
        j=k+2*(i+1)%k
        assert {(i,k+2*i%k,k+(2*i+1)%k,j),(i,(i+1)%k,j)}<=ps[i,j]
print('Equal doubling witnesses passed for both widths.')

