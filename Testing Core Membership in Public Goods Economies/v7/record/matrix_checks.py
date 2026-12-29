"""Independent rational checks for the concrete replies printed by RunBatch."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations, product
from ast import literal_eval
import re

def raw(s):
    # Lean formats a nonintegral rational as (num : Rat)/den.
    return literal_eval(re.sub(r'\((-?\d+) : Rat\)/(\d+)', r"'\1/\2'", s))

def solve_square(rows):
    a=[list(map(Q,lhs))+[Q(rhs)] for lhs,rhs in rows]
    for i in range(len(a)):
        h=next((j for j in range(i,len(a)) if a[j][i]),None)
        if h is None: return
        a[i],a[h]=a[h],a[i]
        a[i]=[t/a[i][i] for t in a[i]]
        for j in range(len(a)):
            if i!=j: a[j]=[v-a[j][i]*t for v,t in zip(a[j],a[i])]
    return tuple(row[-1] for row in a)

half=Q(1,2)
swap=lambda x,i:x[1-i]
def mixed(x,i):
    if i==1:return (x[0]+x[1])/2
    return min(1+4*x[0]+x[1],5-4*x[0]+x[1])/6
def partners(x,i):
    if i==2:return sum(x)/3
    return Q(1,8)+x[1-i]/4+x[2]/16+min(x[i],1-x[i])/2

cases={
    'zero-cap price':([0,1],[0,1],swap),
    'inactive agent':([1],[0,1],swap),
    'tied pieces':([0],[half],lambda x,i:2*min(x[0],1-x[0])),
    'mixed':([0,1],[1,1],mixed),
    'balanced':([0,1],[1,1],lambda x,i:(1-x[i]+x[1-i])/2),
    'partners':([0,1,2],[1,1,1],partners),
}
lines=Path('record/batch.log').read_text().splitlines()
for name,(S,X,u) in cases.items():
    row=next(l for l in lines if l.startswith(f'PASS {name}, matrix '))
    matrix,answer=row.split(', matrix ')[1].split(', residual ')
    w=[list(map(Q,r)) for r in raw(matrix)]
    s,r=raw(answer)
    r=list(map(Q,r))
    x=list(map(Q,X))
    N=range(len(x))
    assert all(w[i][j]>=0 for i in S for j in S)
    assert sum(w[i][j] for i in S for j in S)==1
    assert all(r[i]==0 for i in N if i not in S)
    assert sum(r)==Q(s)
    # Each objective separates by input row. On these examples each row is
    # affine on either side of its own 1/2 break, including the boundary.
    grid=[sorted({Q(0),t,min(t,half)}) for t in x]
    def contribution(i,y):
        return w[i][i]*(u(y,i)-u(x,i))+sum(w[j][i]*y[i]-w[i][j]*y[j] for j in S if j!=i)
    maximum=sum(max(contribution(i,y) for y in product(*grid)) for i in S)
    assert maximum==0
    # Independent primal verification by vertices. Constraints use A v <= b.
    constraints=[]
    for i in S:
        constraints.append(([int(i==j) for j in S],x[i] if w[i][i] else 0))
        constraints.append(([-int(i==j) for j in S],0))
        constraints.append(([int(i==j)*sum(w[t][i] for t in S)-w[i][j] for j in S],0))
    feasible=lambda v:all(sum(a*b for a,b in zip(lhs,v))<=rhs for lhs,rhs in constraints)
    actual=tuple(x[i]-r[i] for i in S)
    assert feasible(actual)
    vertices={v for rows in combinations(constraints,len(S)) if
              (v:=solve_square(rows)) is not None and feasible(v)}
    assert vertices and all(all(a>=b for a,b in zip(actual,v)) for v in vertices)
    print(f'PASS {name}, maximum weighted margin {maximum}, {len(vertices)} feasible vertices, least residual {s}')
