"""Independent enumeration for the outgoing-only variant and the corrected recipe."""
from itertools import combinations, product

def build(n,g,S,d):
    out=[sorted(y for x,y in g if x==u) for u in range(n)]
    nbr=[sorted({y for x,y in g if x==u}|{x for x,y in g if y==u}) for u in range(n)]
    def pay(rows):
        return {(x,y) for x,row in enumerate(rows) for y in row[:d]}
    color={x:min(S.intersection(row)) for x,row in enumerate(out) if S.intersection(row)}
    reps={}
    for x,y in sorted(g):
        if x in color:reps.setdefault((color[x],y),(x,y))
    H=set(color.items())|set(reps.values())
    assert H<=g and len(H)<=n+n*len(S)
    B=pay(out)
    assert B<=g and len(B)<=n*d
    hit=all(len(row)<=d or x in color for x,row in enumerate(out))
    return H,pay(nbr),B,hit

def near(H,x,k):
    h=H|{t[::-1] for t in H}
    a={x}
    for _ in range(k):
        a|={y for x,y in h if x in a}
    return a

def palettes(n):
    for mask in range(1<<n):
        yield {x for x in range(n) if mask>>x&1}

bridge=trials=hits=edits=tight=0
for d in range(1,6):
    u,v,n=2*d,2*d+1,2*d+2
    g={(i,u) for i in range(d)}|{(i,v) for i in range(d,u)}|{(u,v)}
    for S in palettes(n):
        H,B,R,hit=build(n,g,S,d)
        assert (u,v) not in B and (v,u) not in B
        assert (u,v) in R and hit
        if v not in S:
            assert v not in near(H|B,u,n)
            bridge+=1
n=4
pairs=list(combinations(range(n),2))
for actions in product((0,1,2),repeat=len(pairs)):
    g={p if a==1 else p[::-1] for p,a in zip(pairs,actions) if a}
    for d in range(1,n+1):
        for S in palettes(n):
            H,B,R,hit=build(n,g,S,d)
            trials+=1
            if hit:
                hits+=1
                for x,y in g-R:
                    assert y in near(H,x,3)
                    tight+=y not in near(H,x,2)
        for t in g:
            assert len(R^build(n,g-{t},set(),d)[2])<=2
            edits+=1
assert bridge and tight
print('Missed-head double stars',bridge,'disconnected')
print('n=4 oriented graph, quota and palette trials',trials,'hit trials',hits,'distance-three witnesses',tight,'single-edge changes',edits)
