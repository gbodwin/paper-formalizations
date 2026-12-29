"""Independent exact small witnesses for the source notes. Python 3.11+."""
from collections import defaultdict
def figure():
    ps=[[0,*range(1,9),17,18,19,20],[0,*range(9,17),17,18,19,20]]
    E={e for p in ps for e in zip(p,p[1:])}|{(x,16) for x in range(1,7)}|{(x,8) for x in range(9,15)}
    C=[(i,) for i in range(21) if i not in (7,8,15,16)]+[(7,8),(15,16)]
    assert len(C)==19
    def prices(E):
        adj=defaultdict(list)
        for x,y in E:adj[x].append(y)
        def paths(p):
            yield p
            for y in adj[p[-1]]:yield from paths(p+[y])
        D={}
        for s in range(21):
            P=list(paths([s]))
            R={p[-1] for p in P}
            first={next(v for v in c if v in R) for c in C if set(c)&R}
            for p in P:
                if p[-1] not in first:continue
                value=0
                for c in C:
                    loc=[i for i,v in enumerate(p) if v in c]
                    if loc:
                        if loc[-1]-loc[0]+1!=len(loc) or p[loc[0]] not in first:break
                        value+=1
                else:D[s,p[-1]]=min(D.get((s,p[-1]),100),value)
            assert all((s,t) in D for t in first)
        return D
    before=prices(E)
    after=prices(E|{(3,7)})
    assert before[0,20]==max(before.values())==12
    assert after[0,20]==9
    assert before[1,17]==after[1,17]==3
    assert before[1,20]==after[1,20]==6
    print('Fig 2 chord 3->7, L=12',[(p,before[p],after[p]) for p in [(0,20),(1,17),(1,20)]])
def nonunique(q=9):
    # Named vertices are pairs (type,index), with a pair index on private paths.
    edges=set()
    rank=dict(S=0,U=1,A=2,B=3,V=4,T=5,x=1,y=2,z=2,w=3)
    def path(*args):edges.update(zip(args,args[1:]))
    for i in range(q):
        for j in range(q):
            path(('S',i),('U',i),('A',i),('B',j),('V',j),('T',j))
            path(('S',i),('x',(i,j)),('y',(i,j)),('V',j))
            path(('U',i),('z',(i,j)),('w',(i,j)),('T',j))
    def distances(E):
        V=sorted({v for e in E for v in e},key=lambda x:rank[x[0]])
        adj=defaultdict(list)
        for u,v in E:
            assert rank[u[0]]<rank[v[0]]
            adj[u].append(v)
        D={}
        for s in V:
            d={s:0}
            for u in V:
                if u in d:
                    for v in adj[u]:d[v]=min(d.get(v,100),d[u]+1)
            for t,z in d.items():D[s,t]=z
        return D
    D=distances(edges)
    active={p:h for p,h in D.items() if h>3}
    assert active=={(('S',i),('T',j)):4 for i in range(q) for j in range(q)}
    def drop(e):
        u,v=e
        return sum(h for (s,t),h in active.items() if D.get((s,u),100)+1+D.get((v,t),100)<=3)
    gain=max(drop(e) for e in D if e[0]!=e[1])
    H={(('S',i),('A',i)) for i in range(q)}|{(('B',i),('T',i)) for i in range(q)}
    B=max(distances(edges|H).values())
    assert gain==4 and B==3 and sum(active.values())>len(active)*B+len(H)*gain
    print('§4.2 nonunique',len(active),sum(active.values()),len(H),gain,B)
def greedy(k):
    a=2**k+3*k
    beta=a+3
    n=3*beta-8
    # Explicitly enumerate paths by their source and terminal. There is
    # exactly one original path per such pair, of length beta+1.
    paths={}
    for i in range(k):
        for j in range(2**i):
            for t in range(2):
                p=[('s',i,j),('x',i),('y',i),('z',i)]+[('t',t,u) for u in range(a+1)]
                paths[i,j,t]=p
    assert len(set().union(*(set(p) for p in paths.values())))==n
    assert all(len(p)==beta+2 for p in paths.values())
    gains=[]
    for m in reversed(range(k)):
        saves=defaultdict(set)
        for d,p in paths.items():
            for j,y in enumerate(p):
                for x in p[:max(0,j-1)]:saves[x,y].add(d)
        best=max(map(len,saves.values()))
        assert best==2**(m+1)
        active={d for d in paths if d[0]==m}
        assert all(A==active for A in saves.values() if len(A)==best)
        for d in active:del paths[d]
        gains.append(best)
    print('Algorithm 1 k n beta removals',k,n,beta,gains)
if __name__=='__main__':
    figure()
    nonunique()
    for k in range(1,7):greedy(k)
