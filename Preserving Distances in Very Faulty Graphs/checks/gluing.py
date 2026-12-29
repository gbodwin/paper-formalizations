"""Independent undirected queue BFS on identified vertices. No proof library code."""
from collections import deque
from itertools import product,combinations
from math import inf

def bfs(E,s):
    adj={}
    for x,y in E:
        adj.setdefault(x,[]).append(y)
        adj.setdefault(y,[]).append(x)
    D={s:0}
    q=deque([s])
    while q:
        x=q.popleft()
        for y in adj.get(x,()):
            if y not in D:
                D[y]=D[x]+1
                q.append(y)
    return lambda v:D.get(v,inf)

def tree(side,d):
    roots=[(side,i,0) for i in range(d)]
    E=set(zip(roots,roots[1:]))
    leaves=[]
    cuts=[]
    for i,x in enumerate(roots):
        cuts.append({(x,roots[i+1])} if i+1<d else set())
        for j in range(1,3*(d-i)+1):
            y=(side,i,j)
            E.add((x,y))
            x=y
        leaves.append(x)
    assert 2*(len(E)+1)==3*d*d+5*d
    return E,roots[0],leaves,cuts

def join(E,x,y,n):
    for j in range(n-1):
        z=('path',x,y,j)
        E.add((x if not j else ('path',x,y,j-1),z))
    E.add((x if n==1 else z,y))

def greedy(d,g):
    # Enumerate every possible final set by branching on the next retained leaf.
    seen=set()
    def visit(A,B):
        if A in seen: return
        seen.add(A)
        if not B:
            yield sorted(A)
        for i in B:
            yield from visit(A|{i},{j for j in B if abs(2*(i-j))>g})
    yield from visit(frozenset(),set(range(d)))

sets=cuts=0
for d in range(1,12):
    A,s,X,F=tree(0,d)
    rr=bfs(A,s)
    assert [rr(x) for x in X]==[3*d-2*i for i in range(d)]
    for g in range(2*d+2):
        for Z in greedy(d,g):
            sets+=1
            assert d<=len(Z)*(2*g+1) and len(Z)*(g+1)<=3*d+g+1
            for i in Z:
                cuts+=1
                dist=bfs(A-F[i],s)
                assert dist(X[i])==rr(X[i])
                assert all(dist(x)>=rr(X[i])+2 for x in X if x!=X[i])
                assert all(dist(X[j])>rr(X[i])+g for j in Z if i!=j)
print('Greedy final sets',sets,'selected leaves',cuts)
b4=exact=0
for d in range(1,4):
    A,s,X,F=tree(0,d)
    B,t,Y,R=tree(1,d)
    pairs=list(product(range(d),repeat=2))
    for L in range(1,4):
        for mask in range(1,2**len(pairs)):
            K=set()
            who={}
            for b,(i,j) in enumerate(pairs):
                if (mask>>b)&1:
                    path=set()
                    join(path,X[i],Y[j],L)
                    K.update(path)
                    who.update({k:(i,j) for k in path})
            E=A|B|K
            for x in X:
                dist=bfs(E,x)
                assert all(dist(y)>=L for y in Y)
            for k,(i,j) in who.items():
                assert bfs(E,X[i])(Y[j])==L and bfs(E-{k},X[i])(Y[j])>L
                b4+=1
                H=E-F[i]-R[j]
                assert bfs(H-{k},s)(t)>bfs(H,s)(t)==6*d-2*(i+j)+L
                exact+=1
print('B.4 and exact two-fault edge tests',b4,exact)

additive=0
for d in range(1,8):
    A,s,X,F=tree(0,d)
    B,t,Y,R=tree(1,d)
    for g in range(1,7):
        for Z in greedy(d,g-1):
            # Short same-side core edges can invalidate a tree-only bound
            # on the full distance to a different terminal.
            for L in (1,2,3):
                for i,j in product(Z,repeat=2):
                    K=set()
                    join(K,X[i],Y[j],L)
                    for x in Z:
                        for y in Z:
                            if (x,y)!=(i,j): join(K,X[x],Y[y],L)
                    U=K.copy()
                    path=set()
                    join(path,X[i],Y[j],L)
                    U-=path
                    chords=[(X[x],X[y]) for x,y in combinations(Z,2)]+[(Y[x],Y[y]) for x,y in combinations(Z,2)]
                    for C in (set(),set(chords)):
                        if bfs(U|C,X[i])(Y[j])<L+g:continue
                        E=(A-F[i])|(B-R[j])|C
                        da=bfs(E|K,s)
                        assert da(t)==6*d-2*(i+j)+L
                        assert bfs(E|U,s)(t)>=da(t)+g
                        additive+=1
print('Additive gap tests',additive)
# Probe the incorrect use of a whole-graph distance independently of the gap premise.
A,s,X,F=tree(0,4)
B,t,Y,R=tree(1,4)
G=(A-F[0])|(B-R[0])|{(X[0],X[3]),(X[3],Y[0])}
assert bfs(A-F[0],s)(X[3])==inf and bfs(G,s)(X[3])==13
print('Whole-graph shortcut witnessed at width four')
