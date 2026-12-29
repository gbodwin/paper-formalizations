"""Finite model of the two overview claims, using no Lean declarations."""
from itertools import permutations,combinations
from fractions import Fraction
from math import comb
from functools import lru_cache

def subsets(items):
    values=tuple(items)
    for k in range(len(values)+1):
        for choice in combinations(values,k):
            yield frozenset(choice)

# Floyd-Warshall supplies directed distances independently of the search trees.
@lru_cache(maxsize=8192)
def metric(n,g):
    a=[[0 if i==j else (1 if (i,j) in g else n+1) for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                a[i][j]=min(a[i][j],a[i][k]+a[k][j])
    return a

# Independently test a pair of outward and inward search trees for every root.
def trees(g,roots):
    edges=set()
    for root in roots:
        for reverse in (False,True):
            queue=[root]
            visited={root}
            for v in queue:
                for (x,y) in sorted(g):
                    a,b=(y,x) if reverse else (x,y)
                    if a==v and b not in visited:
                        edges.add((x,y))
                        visited.add(b)
                        queue.append(b)
    return frozenset(edges)

def transfer():
    cases=through=checks=0
    for n in range(1,5):
        pairs=list(permutations(range(n),2))
        for g in subsets(pairs):
            d=metric(n,g)
            for roots in subsets(range(n)):
                f=trees(g,roots)
                assert f<=g
                a=metric(n,f)
                cases+=1
                for r in roots:
                    for i in range(n):
                        assert a[i][r]==d[i][r] and a[r][i]==d[r][i]
                        for j in range(n):
                            if d[i][r]<=n and d[r][j]<=n:
                                assert a[i][j]<=n
                                through+=1
                # Least positive D for which the forest kept all pairs of distance >= D.
                D=1+max((d[i][j] for i,j in pairs if d[i][j]<=n<a[i][j]),default=0)
                closure=frozenset((i,j) for i,j in pairs if a[i][j]<=n)
                # Exhaust all admissible shortcut sets through n=3. For n=4 test both extremes.
                for h in (subsets(closure) if n<=3 else (frozenset(),closure)):
                    reduced=metric(n,f|h)
                    bound=max((reduced[i][j] for i,j in closure),default=0)
                    full=metric(n,g|h)
                    assert all(d[i][j]<=n for i,j in h)
                    assert all(full[i][j]<=max(D,bound) for i,j in pairs if d[i][j]<=n)
                    checks+=1
    assert cases==66066
    print('PASS',cases,'directed graph/root-set pairs,',through,'two-way reachability tests,',checks,'shortcut transfers')

def rates():
    checks=unsaturated=0
    for n in (1,2,7,16,31,32,33,64,127,256,1024,4096):
        for d in sorted({1,n,max(1,n//2),min(n,32),min(n,33),min(n,65),min(n,129)}):
            for h in (0,1,2,3,4,8,n.bit_length()):
                k=min(n,(32*h*n+d-1)//d)
                for g in sorted({(d+15)//16,d,n}):
                    assert 2**h*comb(n-g,k)<=comb(n,k)
                    checks+=1
                    unsaturated+=k<n
    print('PASS',checks,'binomial checks,',unsaturated,'unsaturated')
    best=1
    previous=Fraction(0)
    for r in range(2,257):
        exponents={c:Fraction(2*c,c+1)-Fraction(c-1,r) for c in range(1,257)}
        value=max(exponents.values())
        winners={c for c in exponents if exponents[c]==value}
        if r==3:assert value==1 and winners=={1,2}
        if r==4:assert value==Fraction(13,12) and winners=={2}
        assert value>=previous
        previous=value
        assert min(winners)>=best
        best=max(winners)
    print('PASS exact rational exponent maxima and order of optimizers')
def sampled_costs():
    """Independent exact counts for tiny covers and the ceiling corner cases."""
    from math import ceil
    checks=0
    for d in range(1,6):
        pools=[(),(1,),(d*d,),tuple([d*d]*d),tuple([1]*max(0,d-1)+[d*d])]
        for lengths in pools:
            q=len(lengths)
            assert sum(lengths)<=d**3
            for k in range(q+1):
                volumes=[sum(lengths[i] for i in choice) for choice in combinations(range(q),k)]
                m=len(volumes)
                assert m>0 and q*sum(volumes)==m*k*sum(lengths)
                if q:
                    bound=Fraction(k*sum(lengths),q)
                    assert 4*sum(v>4*bound for v in volumes)<=m
                for v in volumes:
                    checks+=1
                    assert v<=d**3
    # q small, k rounded up, saturation, empty cover, and a nonzero abort count.
    cases=overflows=0
    for d in (1,2,7,16,40,127,256,1024,4096):
        for h in (0,1,2,5,d.bit_length()):
            for q in (0,1,2,d,d*d):
                k=min(q,ceil(Fraction(32*h*q,d)))
                mean=Fraction(k*min(d**3,q*2*d*d),q) if q else 0
                assert mean<=(32*h+2)*d*d
                cases+=1
    # Without the capped route length, ceiling on a singleton family
    # can select a whole n-vertex path. A rate bound would fail here.
    d=256
    assert min(1,ceil(Fraction(32,d)))*d**3>(32+2)*d*d
    # Some samples are much heavier than their mean.
    lengths=(100,1,1,1,1,1,1,1,1,1)
    mean=Fraction(sum(lengths),len(lengths))
    overflows=sum(x>4*mean for x in lengths)
    assert 0<4*overflows<=len(lengths)
    print('PASS',checks,'sample volumes,',cases,'ceiling cases, and skewed heavy samples')

    # A supported draw can also exceed the actual fourfold allowance.
    # Count disjoint long and short chains without materializing a huge graph.
    d=2**16
    n=d**3
    h=5*n.bit_length()
    q=8*d
    k=min(q,ceil(Fraction(32*h*q,d)))
    heavy=33000
    long_length=d*d-1
    short_length=d
    total=heavy*long_length+(q-heavy)*short_length
    M=(32*h+2)*d*d
    assert heavy<=k<=q and total<=n and k*total<=M*q
    # A sample containing every long chain must abort, while one
    # containing only short chains goes through.
    assert heavy*long_length+(k-heavy)*short_length>4*M
    assert k<=q-heavy and k*short_length<=4*M
    print('PASS supported samples on both sides of the fourfold cap')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    transfer()
    rates()
    sampled_costs()
