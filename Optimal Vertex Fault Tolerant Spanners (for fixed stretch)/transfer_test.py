"""Independent finite checks. Small analogues of the local moves, no asymptotic inference."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from random import Random
from math import comb

def sets(items):
    items=sorted(items)
    for j in range(len(items)+1):
        yield from map(frozenset, combinations(items,j))

def boxes(P):
    return [((x,v),(u,v),(u,y),(x,y)) for x,y in P for u,v in P
            if x!=u and y!=v and (u,y) in P and (x,v) in P]

def wedges(P,n,blocked):
    def partner(a,b):
        return a==b or frozenset((a,b)) in blocked
    g=max([1]+[sum(1 for b in P if a[i]==b[i] and partner(a,b))
               for a in P for i in range(2)])
    W=[(a,b) for a in P for b in P if a[0]==b[0] and not partner(a,b)]
    q=sum(1 for a,b,c,d in boxes(P) if all(not partner(x,y) for x,y in [(a,b),(b,c),(c,d),(d,a)]))
    m,w=len(P),len(W)
    assert m*m<=n*(w+m*g)
    assert w*w<=n*n*(q+2*g*w)
    if 2*n*g<=m and 8*n**3*g<=m*m:
        assert m**4<=8*n**4*q
        return 1
    return 0

def scan(P,H,S,i,threshold,cap):
    def cells(y):
        yield ()
        for a in range(i+1,4):
            yield (a,y[a])
            for b in range(a):
                yield (b,y[b],a,y[a])
    ids={y:tuple(cells(y)) for y in S}
    def opened(count,y):
        return all(2*count[c]<cap[len(c)] for c in ids[y])
    def perform(replay=None):
        U=set()
        count=Counter()
        F=set()
        for x in sorted(P):
            add={y for y in S if y[i]==x and opened(count,y)}
            if x in replay if replay is not None else x in H and len(add)>=threshold:
                assert x in H
                F.add(x)
                U.update(add)
                count.update(c for y in add for c in ids[y])
        return F,U,count
    F,U,count=perform()
    assert perform(F)==(F,U,count)
    assert all(y[i] in F for y in U)
    assert len(U)>=threshold*len(F)
    assert all(count[c]<=cap[len(c)] for c in count)
    left=Counter(y[i] for y in S if y not in U and opened(count,y))
    Z={x for x in left if left[x]>=threshold}
    assert not Z&H
    return frozenset(F),frozenset(U),frozenset(Z)

def check():
    P3=frozenset(product(range(3),repeat=2))
    R=Random(171003164)
    inputs=checks=0
    for H in sets(P3):
        inputs+=1
        for B in [set(),{frozenset((a,b)) for a,b in combinations(H,2) if R.randrange(3)==0}]:
            wedges(H,3,B)
            checks+=1
    large=0
    for n in [9,10,12,16]:
        P=set(product(range(n),repeat=2))
        large+=wedges(P,n,set())
    print('Ordered wedge tests',checks,'on',inputs,'incidence sets, plus',large,'nonvacuous final bounds')
    full=boxes(P3)
    histories=defaultdict(list)
    sparse=0
    for H in sets(P3):
        U=full
        key=[]
        for i in range(3):
            F,U,Z=scan(P3,H,U,i,1,{0:16,2:8,4:4})
            key.append(F)
            sparse+=bool(Z)
        histories[tuple(key)].append((H,U))
    assert all(len({U for _,U in group})==1 for group in histories.values())
    print('Three-round scans',inputs,'transcripts',len(histories),'rounds certifying absences',sparse)
    # A toy dense case on genuine bipartite data, with shared endpoints on opposite axes.
    n=6
    P=frozenset(product(range(n),range(n,2*n)))
    full=boxes(P)
    H=P-{(x,x+n) for x in range(n)}
    U=full
    for i in range(3):
        F,U,Z=scan(P,H,U,i,1,{0:2000,2:200,4:50})
    paths=defaultdict(list)
    for a,b,c,d in U:
        assert {a,b,c}<=H
        paths[d].append({a,b,c})
    total=0
    for d in P:
        assert len(paths[d])>0
        for e,g in combinations(P,2):
            assert any(not (p & {e,g}) for p in paths[d])
            total+=1
    print('Terminal surviving-walk checks for all pairs of failed labels',total)
    # Unequal ordered labels may denote the same undirected link.
    n=7
    P=frozenset(permutations(range(n),2))
    undirected=frozenset(map(frozenset,P))
    walks=defaultdict(list)
    for a,b,c,d in boxes(P):
        walks[d].append(set(map(frozenset,[a,b,c])))
    checked=0
    for pos,paths in walks.items():
        load=max(sum(e in w for w in paths) for e in undirected)
        assert 2*load<len(paths)
        for e,g in combinations(undirected,2):
            assert any(p.isdisjoint([e,g]) for p in paths)
            checked+=1
    print('Unordered terminal checks with overlapping axes',checked)
    # Check the numerical constants at a remote example using exact integers.
    # Take n=2^N, kappa=2^s, 5 divides s. No graphs of these sizes are allocated.
    tests=0
    for u in (100,200):
        h=2**u; f=h**4; N=20000; n=2**N; a=2**18; lam=100*a*64**3
        for s in (u+5,4*u,8*u,8*u+5,N//2):
            k=2**s; r=2**(s*6//5); m=k*2**(N*3//2)
            z=1000*lam*f*r**3; D=z*((k**3*2**(N//2))//z)
            assert 2*D>=k**3*2**(N//2)
            if k>h**8:assert 32*(1+3000*lam*f*r)<=k*k
            for i in range(3):
                M=D//r**(i+1); ai=a*64**i
                assert M*r>=8*ai and m>=2*r
                assert (M*r)//(1000*lam*f*r)*2<=M//(100*lam*f)
                assert M//(100*lam*f)>=8
                if i<2:assert M//(1000*lam*f*r)>=8
                L=r//(8*ai*r.bit_length())
                assert 0<2*L<=2**r.bit_length() and L*8*ai*r.bit_length()<=r
            assert 6*f*(M//(100*lam*f))*2*a*64**3<M
            tests+=1
    print('Exact cap and threshold arithmetic cases',tests)
if __name__=='__main__':check()

def verify_packing(P,D,B,rng):
    """Choose maximal ordered boxes, independently check every omission."""
    full=boxes(P)
    rng.shuffle(full)
    assert B>4
    single,pair=Counter(),Counter()
    kept=set()
    for y in full:
        e=list(map(frozenset,combinations(y,2)))
        if any(single[x]>=D for x in y) or any(pair[q]>=B for q in e):
            continue
        kept.add(y)
        single.update(y)
        pair.update(e)
    hot={x for x in P if single[x]>=D}
    bad={p for p in pair if pair[p]>=B}
    for x in P:
        assert sum(x in p for p in bad)*B<=3*D
    for p in bad:
        (a,b),(c,d)=p
        assert (a==c)!=(b==d)
        if a==c:
            common={z for z,w in P if w==b} & {z for z,w in P if w==d}
        else:
            common={w for z,w in P if z==a} & {w for z,w in P if z==c}
        assert (len(common)-1)*4>=B
    for y in full:
        if y in kept or set(y)&hot:continue
        assert any(frozenset((y[i],y[(i+1)%4])) in bad for i in range(4))
    return len(hot),len(bad),len(full)-len(kept)

if __name__=='__main__':
    rng=Random(314159)
    totals=Counter()
    for P in sets(product(range(3),repeat=2)):
        totals.update(dict(zip(['hot','pairs','omitted'],verify_packing(P,12,5,rng))))
    for i in range(100):
        P={p for p in product(range(8),repeat=2) if rng.randrange(4)}
        totals.update(dict(zip(['hot','pairs','omitted'],verify_packing(P,25+i,5+i%17,rng))))
    assert all(v>0 for v in totals.values())
    print('Maximal packing checks on 612 inputs',dict(totals))
