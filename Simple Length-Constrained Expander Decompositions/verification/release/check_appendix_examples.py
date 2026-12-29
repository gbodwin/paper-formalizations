"""Exact checks of the counterexamples in the private Appendix proposal.
Unit capacities, lengths and node budgets. h=1, s=2, union multiplier 2.
"""
from fractions import Fraction as Q
from math import inf

if not __debug__:
    raise ValueError('Enable assertions')

def distance(E):
    n = 1 + max(max(e) for e in E)
    d = [[0 if i == j else inf for j in range(n)] for i in range(n)]
    for (i,j),l in E.items():
        d[i][j]=d[j][i]=l
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return d

def apply(E,C):
    return {e:w+2*(e in C) for e,w in E.items()}

def eligible(E,F,h,b):
    d,z=distance(E),distance(F)
    return {(i,j) for i in range(len(d)) for j in range(len(d)) if d[i][j]<=h and z[i][j]>b}

def reciprocal(edges):
    return edges | {(v,u) for u,v in edges}

edge=(0,1)
copies=[{edge}]*3
alpha=1
assert len(set.union(*copies))==1
assert Q(1,2*alpha) < Q(2,2*alpha) < Q(sum(len(reciprocal(E)) for E in copies),4*alpha)
assert sum(len(reciprocal(E)) for E in copies)==6
print('A.6: original mass 1/2 (or 1), target 3/2, repaired mass 6')
for k in [3,5]:
    graph={(2*i,2*i+1):1 for i in range(k)}
    for cut in [{edge},set(graph)]:
        after=apply(graph,cut)
        # Each pair of reciprocal units can be sent simultaneously on disjoint edges.
        assert eligible(graph,after,1,2)==eligible(graph,after,2,1)==reciprocal(cut)
        target=Q(2*len(cut),4*alpha)
        if k==5 and len(cut)==1: assert len(eligible(graph,after,2,1))==2
        if k==5 and len(cut)==5: assert target>2
        if k==3 and len(cut)==3: assert target>1
        print('A.7: edges',k,'cut',len(cut),'maximum',2*len(cut),'target',target)
xy,yz,xz=(0,1),(1,2),(0,2)
path={xy:1,yz:1}
first=apply(path,{xy})
last=apply(first,{yz})
assert eligible(path,first,1,2)==reciprocal({xy})
assert eligible(first,last,1,2)==reciprocal({yz})
assert Q(1,2)<Q(4,4)
print('Two-edge path: canonical mass 1/2 < 1 with both witnesses attaining')
triangle={xy:1,yz:1,xz:1}
mid=apply(triangle,{xy,yz})
end=apply(mid,{xy,yz})
assert distance(mid)[0][1]>2 and distance(end)[1][2]>2
assert distance(triangle)[1][2]<=1<distance(mid)[1][2]
assert distance(end)[0][2]==1
print('Triangle: original-only near, output distance exactly 1, strict separation fails')
# Each stage cuts a disjoint matching. The prefix is the sum of the actual earlier cuts.
E={(i,5+j):1 for i in range(5) for j in range(5)}
star=set()
used=set()
M=0
for t in range(5):
    matching={(i,5+(i+t)%5) for i in range(5)}
    assert not used.intersection(matching)
    used.update(matching)
    nextE=apply(E,matching)
    assert eligible(E,nextE,1,2)==reciprocal(matching)
    assert len({u for u,v in reciprocal(matching)})==10
    assert len({v for u,v in reciprocal(matching)})==10
    M+=10
    assert (0,5+t) in matching
    star.add((0,5+t))
    E=nextE
assert len(star)==5 and len(used)==25
# The nonempty star is a forest, so literal arboricity is one.
assert M==50 and Q(M,4)>10
print('K(5,5): M=50, alpha=1, required mass 25/2 > total budget 10')
