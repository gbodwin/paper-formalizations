"""Check the new one-sided patch fields independently, including graph edges outside the patch."""
from itertools import combinations,product
from collections import defaultdict
if not __debug__: raise RuntimeError('Enable assertions')
U=tuple(range(4))
W=(2,3,4)
q=2
f=1
def edge(i,j):
    return min(i,j),max(i,j)
def fields(G,n):
    adj=[{j for j in range(n) if edge(i,j) in G} for i in range(n)]
    rare={(i,j):adj[i]&adj[j] for i,j in product(U,repeat=2) if len(adj[i]&adj[j])<=2*f}
    rest=set(U)
    groups=[]
    while True:
        g=next((s for k in range(len(rest),q,-1) for s in combinations(sorted(rest),k)
                  if not any(p in rare for p in product(s,repeat=2))),None)
        if not g: break
        groups.append(g)
        rest.difference_update(g)
    assert len(groups)<=q
    lists=tuple(tuple(sorted(rare.get(p,()))) for p in product(U,repeat=2))
    sides=[]
    for y in W:
        literal=tuple(sorted(i for i in rest&adj[y] if not any((i,j) in rare for j in set(U)&adj[y])))
        assert len(literal)<=q
        sides.append((literal,tuple(len(adj[y].intersection(g)) for g in groups)))
    return tuple(groups),lists,tuple(sides)
def reachable(G,x,y):
    seen={x}
    for _ in range(3):
        seen|={j for i,j in G if i in seen}|{i for i,j in G if j in seen}
    return y in seen
classes=defaultdict(list)
edges=list(combinations(range(6),2))
for mask in range(1<<len(edges)):
    G=frozenset(p for i,p in enumerate(edges) if mask>>i&1)
    classes[fields(G,6)].append(G)
patch={edge(i,j) for i,j in product(U,W) if i!=j}
tests=one_sided=0
for family in classes.values():
    for G,H in product(family,repeat=2):
        # Identical surviving edges transfer directly. Test every missing edge.
        for x,y in patch.intersection(G-H):
            for fault in (None,*G):
                if fault==(x,y):continue
                assert reachable(H-{fault},x,y)
                one_sided+=int(fault is not None and fault not in H)
                tests+=1
print(1<<len(edges),'graphs on six vertices with overlap on labels 2 and 3,',len(classes),'records,',tests,'survival tests,',one_sided,'failures legal only in the source')
assert one_sided>0
# All labels in U are near thanks to a clique and extra neighbors outside the patch.
core=frozenset(combinations((0,1,2,3,5,6),2))
G=core|{(0,4)}
H=core|{(1,4)}
assert fields(G,7)==fields(H,7)
assert (1,4) not in G and not reachable(H-{(1,4)},0,4)
assert all(reachable(H-{d},0,4) for d in G-{(0,4)})
print('The same record fails an intentionally illegal query deleting the only edge at vertex 4 in the target.')
