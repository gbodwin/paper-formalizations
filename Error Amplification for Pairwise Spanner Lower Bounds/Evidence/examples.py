"""Finite checks for claims in sections 2 and 4. Uses only the standard library."""
from itertools import combinations
from collections import Counter

def edge(x,y):
    return frozenset((x,y))

def touch(E,S):
    return {e for e in E if e & S}

def ball(E,x):
    return {x}.union(*touch(E,{x}))

def cases():
    E = {edge(0,i) for i in range(1,5)} | {edge(1,5),edge(1,6),edge(2,7),edge(2,8),edge(3,9)}
    assert len(E)==9
    P = E | set(list(edge(i,j) for i,j in combinations(range(10),2) if edge(i,j) not in E)[:18])
    assert len(P)==27
    for x in range(10):
        for S in combinations(ball(E,x),3):
            assert len(touch(E,set(S)))<9
    assert {0,1,2,3} <= ball(E,0)
    assert len(touch(E,{0,1,2,3}))==9
    print("10-vertex tree, p=27, all closed triples below 9, printed first block hits 9.")
    for r in range(2,14):
        m=r*r
        star = {edge(0,i) for i in range(1,m+1)}
        extra = list(combinations(range(1,m+1),2))[:r**3-m]
        assert len(extra)==r**3-m
        # Graph is star plus extra unit edges. Every BFS tree at 0 is the star.
        H=set()
        S=set(range(r))
        for i in range(1,m+1):
            assert len(H)<m
            H.add(edge(0,i))
        assert S <= ball(H,0) and touch(H,S)==star
        for i,j in extra:
            paid = star | {edge(i,j)}
            B = set([0,i]+[z for z in range(1,r+1) if z!=i][:r-2])
            assert len(B)==r and B<=ball(paid,0)
            assert len(touch(paid,B))>=m and edge(i,j) in touch(paid,B)
            assert paid-{edge(i,j)}==star
    print("Star BFS retriggers on each extra unit path, r=2..13.")
    # A private subdivision vertex for each unordered base edge.
    P = list(combinations(range(11),2))+[(0,11),(11,12)]
    G = {edge(x,i) for i,q in enumerate(P,13) for x in q}
    assert len(G)==2*len(P)==114
    for i,(x,y) in enumerate(P,13):
        assert edge(x,y) not in G and ball(G,x)&ball(G,y)=={i}
    deg = Counter(x for q in P for x in q)
    threshold = len(P)//(2*len(deg))
    assert threshold==2
    remaining = [q for q in P if all(deg[x]>=threshold for x in q)]
    after = Counter(x for q in remaining for x in q)
    assert len(remaining)==56 and after[11]==1 and after[11]//threshold==0
    assert 114//(2*len(deg))==4 and 2*after[11]==2
    print("One simultaneous pass, p=57 t=13, threshold 2 leaves degree 1.")
    # Balanced independent endpoint copies need not make pair copies distinct.
    # Four disjoint eight-edge paths plus three redundant unit demands per path.
    # Assign each path's eight edges to its own end demand.
    E = {edge(i,i+1) for z in range(4) for i in range(9*z,9*z+8)}
    Q = [(9*z,9*z+8) for z in range(4)]
    P = Q+[(i,i+1) for z in range(4) for i in range(9*z,9*z+3)]
    assert len(E)//(2*len(P))==1 and len(set(P))==16
    old = [q for q in Q for _ in range(8)]
    a = len(old)//(2*8)
    assert a==2
    new = [((x,(i//2)%4),(y,(i//2)%4)) for i,(x,y) in enumerate(old)]
    assert len(set(new))==16 and all(c==2 for c in Counter(new).values())
    assert set(Counter(v for q in new for v in q).values())=={2}
    print("32 pair records assigned evenly to 32 leaves, only 16 distinct requests.")
if __name__=='__main__':
    cases()

def copied_token_failure():
    # Base graph is the 32-edge line. The three long requests cover it by disjoint intervals.
    intervals=[(0,4),(4,7),(7,32)]
    P=intervals+[(i,i+1) for i in range(13)]
    assert len(set(P))==16
    E=set(range(32))
    bins=[(x,y,i) for x,y in intervals for i in range(x,y)]
    assert 32//(2*len(P))==1 and {i for x,y,i in bins}==E and len(bins)==len(E)
    endpoints=Counter(z for x,y,_ in bins for z in (x,y))
    a=len(bins)//(2*len(endpoints))
    assert a==4 and min(endpoints.values())>=a
    used=Counter()
    def port(z):
        k=used[z]
        used[z]+=1
        return (z,k%(endpoints[z]//a))
    lifted=[(port(x),port(y),i) for x,y,i in bins]
    counts=Counter(z for x,y,_ in lifted for z in (x,y))
    assert used==endpoints and len(counts)==sum(val//a for val in endpoints.values())
    for z in endpoints:
        loads=[v for (w,_),v in counts.items() if z==w]
        assert a<=min(loads)<=max(loads)<=2*a and max(loads)-min(loads)<=1
    # The base line with pendant ports is a tree. Lift each unique path to both sheets.
    records=[]
    for (x,b),(y,c),i in lifted:
        assert x<=i<y
        for j in (0,1):
            records.append((((x,b),j),((y,c),(j+y-x+2)%2),(i,(j+1+i-x)%2)))
    assert len(set(e for x,y,e in records))==64
    deg=Counter(z for x,y,_ in records for z in (x,y))
    assert min(deg.values())==4 and max(deg.values())==7
    def peers(z):
        return {w for x,y,i in records for v,w in [(x,y),(y,x)] if v==z}
    for sheet in (0,1):
        u=((0,0),sheet)
        v=((4,0),sheet)
        assert peers(u)=={v} and len(peers(v))==4
        assert (2*a)%len(peers(v))==0 and (2*a)//len(peers(v))==2<a
    print("32-edge line through ownership, balanced copies and double cover. With symmetric peers, k=1 and alpha=4, each first port receives 2 < 4.")

if __name__=='__main__':
    copied_token_failure()
