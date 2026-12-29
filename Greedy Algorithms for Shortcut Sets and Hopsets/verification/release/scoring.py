"""Source-anchored scoring. Inputs use a supplied topological order and chain lists.
E contains original and within-chain preprocessing arcs. H contains the old shortcuts.
For clarity this reference uses Python sets. The operation bound in Runtime.md
uses direct addressing for these membership tests.
"""
def scores(order, E, chains, H):
    rank={v:i for i,v in enumerate(order)}
    n=len(order)
    assert len(rank)==n and all(rank[u]<rank[v] for u,v in E)
    R={v:{v} for v in order}
    adj={v:[] for v in order}
    for u,v in E:adj[u].append(v)
    for u in reversed(order):
        for v in adj[u]:R[u].update(R[v])
    candidates={(u,v) for u in order for v in R[u] if u!=v}
    assert H<=candidates
    label={v:i for i,c in enumerate(chains) for v in c}
    assert len(label)==sum(map(len,chains))
    assert all((x,y) in E for c in chains for x,y in zip(c,c[1:]))
    def charge(x,y):return int(y in label and label.get(x)!=label[y])
    gain=dict.fromkeys(candidates,0)
    dist={}
    inf=n+1
    for s in order:
        targets=set()
        for c in chains:
            for v in c:
                if v in R[s]:
                    targets.add(v)
                    break
        def allowed(x,y):return not charge(x,y) or y in targets
        graph={x:[] for x in order}
        for x,y in E|H:
            if allowed(x,y):graph[x].append(y)
        A={u:dict.fromkeys(order,inf) for u in order}
        for u in reversed(order):
            A[u][u]=0
            for v in graph[u]:
                fee=charge(u,v)
                for t in order:A[u][t]=min(A[u][t],fee+A[v][t])
        for t in targets:
            assert A[s][t]<inf
            dist[s,t]=int(s in label)+A[s][t]
        for x,y in candidates:
            if A[s][x]>=inf or not allowed(x,y):continue
            start=A[s][x]+charge(x,y)
            gain[x,y]+=sum(max(0,A[s][t]-start-A[y][t]) for t in targets)
    return dist,gain

def run(order,E,chains,D):
    assert D>=2
    H=set()
    while True:
        d,g=scores(order,E,chains,H)
        if max(d.values(),default=0)<=D:return H
        e=max(g,key=lambda e:(g[e],-e[0],-e[1]))
        assert g[e]>0 and e not in H
        H.add(e)
