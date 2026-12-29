"""Independent exhaustive order and vertex-restriction checks. Python 3.10+."""
from functools import cache
from itertools import combinations, permutations
from math import inf
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
def subsets(xs,bound=None):
    xs=tuple(xs)
    for n in range(1+min(len(xs),len(xs) if bound is None else bound)):
        yield from combinations(xs,n)
def weight(edge,profile):
    a,b=edge
    return 1 if profile==0 else (a+2*b)%3
@cache
def greedy(V,L,mode,f,profile):
    kept=[]
    for edge in L:
        x,y=edge
        universe=[v for v in V if v not in edge] if mode=='vertex' else kept
        for faults in subsets(universe,f):
            d={v:inf for v in V}
            d[x]=0
            for _ in range(len(V)-1):
                for a,b in kept:
                    if (a,b) in faults or a in faults or b in faults:continue
                    w=weight((a,b),profile)
                    d[a]=min(d[a],d[b]+w)
                    d[b]=min(d[b],d[a]+w)
            if d[y]>3*weight(edge,profile):
                kept.append(edge)
                break
    return tuple(kept)
def test():
    count=Counter()
    for mode in ['vertex','edge']:
        for f in [0,1,2,7]:
            for n in range(5):
                V=tuple(range(n))
                E=tuple(combinations(V,2))
                for es in subsets(E):
                    for L in permutations(es):
                        for profile in [0,1]:
                            if tuple(sorted(L,key=lambda e:weight(e,profile)))!=L:continue
                            params=mode,f,profile
                            H=greedy(V,L,*params)
                            count['ordered inputs']+=1
                            for deletions in subsets(e for e in L if e not in H):
                                assert greedy(V,tuple(e for e in L if e not in deletions),*params)==H
                                count['rejected-edge deletion checks']+=1
                            for T in subsets(H):
                                assert greedy(V,T,*params)==T
                                count['selected subsequences']+=1
                            for S in subsets(V):
                                inside=tuple(e for e in H if set(e)<=set(S))
                                assert greedy(S,inside,*params)==inside
                                count['vertex restrictions']+=1
                greedy.cache_clear()
        base=((0,1),(0,2),(2,3),(1,3),(0,4),(4,5),(1,5))
        v=tuple(range(6))
        assert greedy(v,base,mode,1,0)==base
        assert greedy(v,base[1:]+base[:1],mode,1,0)==base[1:]
        print(mode,'tie-order control passed on two length-three detours')
    for k,v in count.items():print(k,v)
if __name__=='__main__':test()
