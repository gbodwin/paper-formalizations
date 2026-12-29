"""Small undirected graph checks independent of Lean. No asymptotic inference."""
from collections import deque,defaultdict
from itertools import product, combinations
from math import inf,isqrt

def distances(E,s):
    adj=defaultdict(list)
    for x,y in E:
        adj[x].append(y)
        adj[y].append(x)
    d={s:0}
    todo=deque([s])
    while todo:
        u=todo.popleft()
        for v in adj[u]:
            if v not in d:
                d[v]=d[u]+1
                todo.append(v)
    return d

def matrix(E,S,T):
    D={s:distances(E,s) for s in S}
    return {(s,t):D[s].get(t,inf) for s,t in product(S,T)}

def minimum(E,S,T):
    d=matrix(E,S,T);L=min(d.values())
    if L==inf:return False
    P={z for z in d if d[z]==L}
    H=set(E)
    for e in sorted(E):
        m=matrix(H-{e},S,T)
        if all(m[z]==L for z in P):H.remove(e)
    for e in H:
        m=matrix(H-{e},S,T)
        assert any(m[z]>L for z in P)
    q=matrix(H,S,T)
    assert min(q.values())==L and all(q[z]==L for z in P)
    return True

edges=list(combinations(range(5),2))
total=sum(minimum({e for j,e in enumerate(edges) if mask>>j&1},[0,1],[3,4])
          for mask in range(1<<len(edges)))
print('Five-vertex inputs with a finite cross distance tested after pruning',total)

# One center, h=2, all 16 (a,z) groups. Include all first and last edges.
h=2; E=set(); S=set(); T=set(); demands=[]
for a,z,r,s in product(range(h),range(h**3),range(h),range(h)):
    u=('left',a,z,r); v=('right',a,z,s)
    S.add(u);T.add(v)
    x=h*r+s
    path=[u]+[(i,x+i*a,z+2*a*x+i*a*a) for i in range(h+1)]+[v]
    chain=list(zip(path,path[1:]))
    E.update(chain);demands.append((u,v,chain))
assert len(E)==h**6*(h+2)
S.update(('unusedL',i) for i in range(4))
T.update(('unusedR',i) for i in range(4))
n=36**2
assert not S&T and len(S)==len(T)==isqrt(n)
assert len(S|T|{x for e in E for x in e})<=n
assert min(matrix(E,S,T).values())==h+2
for u,v,path in demands:
    assert distances(E,u)[v]==h+2
    for e in path:assert distances(E-{e},u).get(v,inf)>h+2
print('Exact tangent graph, with unused terminals and all connectors checked',len(E))

# One matching with four routes, unit edges throughout. Only the zero start
# is retained on each track. All undirected reversals are available.
h=4;g=2;E=set();turns=[];P=[];ids=iter(range(100000))
def chain(x,y,k):
    vs=[x]+[next(ids) for i in range(k-1)]+[y]
    E.update(zip(vs,vs[1:]))
def hub(i,a,b):return ('hub',i,i*a,i*a*a,i*b,i*b*b)
lanes=set()
for a,b in product(range(2),repeat=2):
    s=('S',a,b); t=('T',a,b)
    chain(s,hub(0,a,b),g+1)
    chain(hub(h,a,b),t,g+1)
    P.append((s,t))
    for i in range(h):
        pts=((i+1)*a,(i+1)*a*a,i*b,i*b*b)
        u=('in',i,pts,a);v=('out',i,pts,b)
        for lane in [(hub(i,a,b),u),(v,hub(i+1,a,b))]:
            if lane not in lanes:chain(*lane,h+1);lanes.add(lane)
        turns.append((u,v))
assert len(set(turns))==16
S={s for s,t in P}|{'unused-left'}
T={t for s,t in P}|{'unused-right'}
assert not S&T and len(S)==len(T)==5
L=h*(2*(h+1)+1)+2*(g+1)
d=matrix(E|set(turns),S,T)
assert min(d.values())==L and all(d[p]==L for p in P)
# Even granting all non-turn edges, seven turns cannot suffice. By
# monotonicity this covers every smaller number of retained turns too.
tested=0
for take in combinations(turns,7):
    H=E|set(take)
    assert any(distances(H,s).get(t,inf)>=L+g for s,t in P)
    tested+=1
print('Additive example, fixed demands, seven retained turns',tested)
assert 15367-15366==1 and 2*15367==30734
assert 30735*20001 <= 30738*20000 and 30735 < 2*30734
print('B.6 exponent comparisons passed')
