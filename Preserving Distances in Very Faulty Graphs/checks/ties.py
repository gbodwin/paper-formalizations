"""Independent finite checks. Route enumeration is separate from the
reverse-BFS implementation. The diagnostic W hits all long suffixes
by construction, so this is not a statistical test of the sampler."""
from itertools import permutations,combinations
from collections import deque,Counter
from functools import lru_cache

stats=Counter()
def greedy(d,b):
    V=set(range(d))
    dist=lambda j:3*d-2*j
    def band(i): return {j for j in V if abs(dist(i)-dist(j))<=b}
    def visit(U,G,D):
        assert U|G|D==V and not ((U&G)|(G&D)|(U&D))
        assert U=={a for a in V if not any(a in band(i) for i in G)}
        assert all(j not in band(i) for i,j in combinations(G,2))
        if not U:
            stats['completed greedy sequences']+=1
            assert d<=len(G)*(2*b+1) and len(G)*(b+1)<=3*d+b+1
        for i in U:
            assert {i}-band(i)==set()
            visit(U-band(i),G|{i},D|((U-{i})&band(i)))
    visit(V,set(),set())
for d in range(8):
    for b in range(2*d+2): greedy(d,b)

V=range(4)
arcs=list(permutations(V,2))
@lru_cache(maxsize=50000)
def ordered(E,t,rev):
    # Process one complete BFS layer before choosing the least successor.
    near={t:0}
    todo=deque([t])
    while todo:
        y=todo.popleft()
        for x in V:
            if (x,y) in E and x not in near:
                near[x]=1+near[y]
                todo.append(x)
    results={t:(t,)}
    for x in sorted((x for x in near if x!=t),key=near.get):
        ys=[y for y in near if (x,y) in E and near[y]+1==near[x]]
        results[x]=(x,)+results[max(ys) if rev else min(ys)]
    return results

@lru_cache(maxsize=50000)
def brute(E,s,t,rev):
    if s==t:return (s,)
    for n in range(3):
        options=[]
        for perm in permutations([x for x in V if x not in (s,t)],n):
            p=(s,)+perm+(t,)
            if all(e in E for e in zip(p,p[1:])):options.append(p)
        if options:
            if len(options)>1:stats['distinct tied optima encountered']+=1
            return (max if rev else min)(options)
    return ()

def hit(e,x,y,sym):
    a,b=e
    return (a==b and a in (x,y)) or e==(x,y) or (sym and e==(y,x))
def alive(E,F,sym):
    return frozenset((x,y) for x,y in E if not any(hit(e,x,y,sym) for e in F))
def faults(E,sym,f):
    names=[(x,x) for x in V]+list({tuple(sorted(e)) if sym else e for e in E})
    return [F for j in range(f+1) for F in combinations(names,j)]

def run(E,S,t,f,sym,rev):
    orig=ordered(E,t,rev)
    T={x for s in S for x in orig.get(s,())[:-1]}
    B={x for x in T if (x,t) in E}
    if not f:return B
    threshold=1
    Q=frozenset((x,y) for x,y in E if x!=t and y not in T and (y!=t or x not in B))
    U={x for x in T if len(orig[x])-1<=threshold}
    need=set()
    for F in faults(E,sym,f):
        A=alive(E,F,sym)
        rest=[e for e in F if not any(hit(e,x,y,sym) for x in T for y in T|({t} if x in B else set()))]
        for s in S:
            p=ordered(A,t,rev).get(s,())
            if len(p)<2:continue
            need.add(p[-2])
            if p[-2] in B:continue
            assert len(rest)<len(F)
            i=max(i for i,x in enumerate(p[:-1]) if x in T)
            x=p[i]
            assert x!=t
            if len(orig[x])-1<=threshold:
                stats['short detours']+=1
                assert x in U
            else:
                stats['long detours']+=1
                inside=p[i+1:-1]
                assert len(inside)>=threshold and set(inside).isdisjoint(T|{t})
                i+=1
                U.add(p[i])
            assert ordered(alive(Q,rest,sym),t,rev)[p[i]]==p[i:]
    result=B|run(Q,U,t,f-1,sym,rev)
    assert need<=result
    return result

for sym in (False,True):
    names=list(combinations(V,2)) if sym else arcs
    for mask in range(1<<len(names)):
        E=frozenset(e for i,e in enumerate(names) if mask>>i&1)
        if sym:E=E|frozenset((y,x) for x,y in E)
        stats['graphs']+=1
        for rev in (False,True):
            S={0,1}
            f=2 if sym else 1
            H=frozenset((x,t) for t in V for x in run(E,S,t,f,sym,rev))
            assert H<=E
            if sym:H=H|frozenset((y,x) for x,y in H)
            for F in faults(E,sym,f):
                A,J=alive(E,F,sym),alive(H,F,sym)
                for s in S:
                    for t in V:
                        p=brute(A,s,t,rev)
                        assert ordered(A,t,rev).get(s,())==p==brute(J,s,t,rev)
                        stats['path comparisons']+=1
assert all(stats[k]>0 for k in ['long detours','short detours','distinct tied optima encountered'])
for k in sorted(stats): print(k,stats[k])
