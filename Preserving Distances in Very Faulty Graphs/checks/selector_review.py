"""Independent finite tests of the interface between the inner code and
the two identified selectors. Use a tiny complete set of private paths as
a metric fixture only. This is not the B.8 construction or its size proof.
"""
from itertools import product
from collections import defaultdict, deque, Counter

def rows():
    F = [(0, 1), (1, 0)]
    C = list(product(range(4), repeat=2))
    def marks(c,r):
        return (tuple(x+y for x,y in zip(c,r)), tuple(x+3-y for x,y in zip(c,r)))
    checks=ties=0
    for c,r in product(C,F):
        l,b=marks(c,r)
        A=[(d,u) for d,u in product(C,F) if marks(d,u)[0]==l]
        B=[(d,v) for d,v in product(C,F) if marks(d,v)[1]==b]
        joins=[(d,u,v) for (d,u),(e,v) in product(A,B) if d==e]
        assert joins==[(c,r,r)]
        ties+=min(len(A),len(B))>1
        checks+=1
    # Negative control. A third vector at the midpoint breaks the property.
    assert marks((1,1),(1,1))[0]==marks((2,0),(0,2))[0]
    assert marks((1,1),(1,1))[1]==marks((2,0),(2,0))[1]
    print('rows',checks,'two ambiguous ends',ties,'non-spherical negative control passed')

def run(g):
    adj=defaultdict(list)
    cnt=0
    def new():
        nonlocal cnt
        cnt+=1
        return cnt
    def edge(u,v,bit=-1):
        adj[u].append((v,bit))
        adj[v].append((u,bit))
        return (min(u,v),max(u,v))
    def link(u,v,length,bit=-1):
        for _ in range(length-1):
            w=new()
            edge(u,w)
            u=w
        edge(u,v,bit)
    def spine(k,B):
        path=[new() for _ in range(k)]
        cuts=[{edge(u,v)} for u,v in zip(path,path[1:])]+[set()]
        leaves=[new() for _ in range(k)]
        for i,w in enumerate(leaves):
            link(path[i],w,(k-i)*(B+3))
        return path[0],leaves,cuts
    d,e=2*g,2*g+1
    s,left,first=spine(d,0)
    t,top,upper=spine(e,3*e)
    X=[(left[i],first[i],i+3*(d-i)) for i in [0,g]]
    Y=[]
    for j in range(e):
        root,low,lower=spine(e,0)
        # Identify this subtree root with the upper tip.
        for w,k in adj.pop(root):
            adj[w].remove((root,k))
            edge(top[j],w,k)
        if j in (0,e-1):
            for k in (g,2*g):
                Y.append((low[k],upper[j]|lower[k], j+(e-j)*(3*e+3)+k+3*(e-k)))
    L=g+1
    queries=[]
    for bit,((x,F,a),(y,H,b)) in enumerate(product(X,Y)):
        link(x,y,L,bit)
        link(x,y,L+g)
        Q=F|H
        assert len(Q)<=3
        assert all((v,-1) in adj[u] for u,v in Q)
        queries.append((Q,a+L+b))
    def bfs(Q,mask):
        D={s:0}
        todo=deque([s])
        while todo:
            u=todo.popleft()
            if u==t:return D[t]
            for v,k in adj[u]:
                if v in D or (min(u,v),max(u,v)) in Q or (k>=0 and not (1<<k)&mask):continue
                D[v]=D[u]+1
                todo.append(v)
        raise AssertionError('unexpected disconnection')
    answers=set()
    for mask in range(256):
        reads=[]
        for i,(Q,base) in enumerate(queries):
            z=bfs(Q,mask)
            on=(mask>>i)&1
            assert z==base+(0 if on else g)
            reads.append(z<=base+1)
        answers.add(tuple(reads))
    assert len(answers)==256
    print('gap',g,'cuts per query',dict(Counter(len(q) for q,_ in queries)),
          'distinct answer vectors',len(answers),'BFS tests',256*len(queries))
rows()
for gap in (3,4):run(gap)
