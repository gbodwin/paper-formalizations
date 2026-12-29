"""Exhaust all valid paths and all legal insertions, then compare an independent row DP."""
from collections import defaultdict
import json

def fixture():
    # 0 = root. 1..7, 8 = A including the late vertex, 9..15, 16 = B.
    # 17..19 = common suffix. 20..39 = the second component. All others isolated.
    paths = [[0,*range(1,9),17,18,19], [0,*range(9,17),17,18,19],list(range(20,40))]
    E={e for p in paths for e in zip(p,p[1:])}
    E.update((x,16) for x in range(1,7))
    E.update((x,8) for x in range(9,15))
    C=[(i,) for i in range(40) if i not in (7,8,15,16)]+[(7,8),(15,16)]
    return E,C

def main():
    E,C=fixture()
    D=10; n=D**3; L=2*D
    assert len(C)<=2*D**2 and all(set(zip(c,c[1:]))<=E for c in C)
    labels={v:i for i,c in enumerate(C) for v in c}
    assert sum(map(len,C))==len(labels)==40 and all(u in labels and v in labels for u,v in E)
    # uncovered vertices are isolated. No important pairs or strict candidates there.
    order=[0,*range(1,8),*range(9,16),8,16,*range(17,40)]
    assert all(order.index(u)<order.index(v) for u,v in E)
    R={v:{v} for v in order}
    for v in reversed(order):
        for a,b in E:
            if a==v: R[v]|=R[b]
    cand=sorted((s,t) for s in R for t in R[s] if t!=s)
    S={(s,next(v for v in c if v in R[s])) for s in order for c in C if set(c)&R[s]}
    def brute(F):
        adj=defaultdict(list)
        for a,b in F: adj[a].append(b)
        best={}
        def visit(p):
            s,v=p[0],p[-1]
            for c in C:
                loc=[i for i,x in enumerate(p) if x in c]
                if not loc:continue
                if loc[-1]-loc[0]+1!=len(loc) or (s,p[loc[0]]) not in S:return
            if (s,v) in S:best[s,v]=min(best.get((s,v),100),len({labels[x] for x in p}))
            for y in adj[v]:visit(p+[y])
        for s in order:visit([s])
        assert set(best)==S
        return best
    def dp(F):
        # Independent topological source filters. Each two-vertex chain is consecutive
        # whenever both vertices occur, since there is no intermediate vertex.
        best={}
        for s in order:
            dist={s:1}
            for v in order:
                if v not in dist:continue
                for x,y in F:
                    if x!=v:continue
                    if y in (8,16) and x!=y-1 and y-1 in R[s]:continue
                    dist[y]=min(dist.get(y,100),dist[x]+int(labels[x]!=labels[y]))
            for t in R[s]:
                if t not in (8,16) or t-1 not in R[s]:best[s,t]=dist[t]
        return best
    H=set();log=[]
    for step in range(10):
        old=brute(E|H)
        assert old==dp(E|H)
        gain={}
        for e in cand:
            F=E|H|{e}
            new=dp(F)
            assert brute(F)==new and all(new[k]<=old[k] for k in S)
            gain[e]=sum(old.values())-sum(new.values())
        from scoring import scores
        assert scores(order,E,C,H)==(old,gain)
        m=max(gain.values())
        winners=[e for e in cand if gain[e]==m]
        log.append(dict(step=step,maximum=max(old.values()),potential=sum(old.values()),gain=m,
            maximizing=winners,core_best=max(g for (u,v),g in gain.items() if u<20),
            path_best=max(g for (u,v),g in gain.items() if u>=20)))
        assert max(old.values())>D
        if m*256<L**3:break
        H.add(winners[0])
    assert log[0]['maximum']==L and old[0,19]==11 and m*256<L**3
    print(json.dumps(dict(n=n,D=D,L=L,chains=len(C),important=len(S),strict_pairs=len(cand),trace=log),indent=2))
if __name__=='__main__':main()
