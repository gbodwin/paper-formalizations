"""Construct the smallest octagon by a binary flag orbit and test it independently.
Generator coordinates follow Wilson, A simple construction of the Ree groups
of type 2F4, author's 2009 draft, sections 1 and 4. The graph checks need
no assumption about the abstract group. Python 3, standard library only.
"""
from collections import deque
import hashlib,sys
from pathlib import Path
# a, b, c are Wilson's unprimed, primed and double-primed bases.
# Use a 26-bit normal form with c0 = a0 + b0 in the quotient.
names=[f'{b}{i}' for b in 'abc' for i in range(-4,5) if b!='c' or i]
bits={name:1<<i for i,name in enumerate(names)}
bits['c0']=bits['a0']^bits['b0']
def matrix(table,swaps=False):
    d=bits.copy()
    for row in table.splitlines():
        if not row:continue
        a,*ys=row.split()
        if swaps:
            b,=ys
            d[a],d[b]=d[b],d[a]
        else:
            for b in ys:d[a]^=bits[b]
    def apply(x):
        out=0
        while x:
            low=x&-x
            out^=d[names[low.bit_length()-1]]
            x^=low
        return out
    return apply
rho=matrix("""a-1 a1
a-2 a2
b-4 b-3
b-2 b-1
b1 b2
b3 b4
c-4 c-3
c-2 c1
c-1 c2
c3 c4""",True)
sigma=matrix("""a0 c0
a-4 c-4
a-1 c1
a1 c-1
a4 c4
a-3 c-2
a-2 c-3
a3 c2
a2 c3
b-3 b-2
b3 b2
b-1 b1""",True)
long=matrix("""c-4 a-4
a4 c4
a-1 c1
c-1 a1
b-2 b-3
b3 b2
a0 b-1
b1 b0 b-1
a-2 c-2 a-3 c-3
c-2 c-3
a-3 c-3
c2 a2
a3 a2
c3 a3 c2 a2""")
short=matrix("""b-4 c-4
b-3 b-4 c-4
c-3 b-3 c-4
c-2 b-2
c1 c-2 b-2
b-1 c1 b-2
c-1 b1
c2 c-1 b1
b2 c2 b1
b3 c3
b4 b3 c3
c4 b4 c3
a-1 a-2
b0 a-1
a1 a0 a-1 a-2
a2 a1 a0 a-2""")
gens=[rho,sigma,long,short]
def orbit():
    for v in bits.values():
        for g in gens[:3]:assert g(g(v))==v
        assert short(short(short(short(v))))==v
    a,b=bits['a-4'],bits['c-4']
    seed=tuple(sorted([a,b,a^b]))
    lines={seed}
    todo=[seed]
    while todo:
        u=todo.pop()
        for g in gens:
            v=tuple(sorted(map(g,u)))
            if v not in lines:
                assert 0<v[0]<v[1]<v[2] and v[0]^v[1]==v[2]
                lines.add(v)
                todo.append(v)
                assert len(lines)<=2925
    assert len(lines)==2925
    return sorted(lines)
def check(lines):
    # Dualize so the larger side has degree q+1.
    labels=sorted({v for row in lines for v in row})
    assert len(labels)==1755
    index={v:j for j,v in enumerate(labels)}
    edges=[(i,index[v]) for i,row in enumerate(lines) for v in row]
    n=len(lines)
    adj=[[] for _ in range(n+len(labels))]
    for i,j in edges:
        adj[i].append(n+j)
        adj[n+j].append(i)
    assert all(len(set(row))==len(row)==(3 if i<n else 5) for i,row in enumerate(adj))
    # Full BFS from every vertex. Every vertex below level 8 must have
    # a unique predecessor. All edges move one level in a bipartite graph.
    for root in range(len(adj)):
        dist=[-1]*len(adj)
        dist[root]=0
        todo=deque([root])
        while todo:
            i=todo.popleft()
            pred=0
            d=dist[i]
            for j in adj[i]:
                if dist[j]==-1:
                    dist[j]=d+1
                    todo.append(j)
                if dist[j]<d:pred+=1
            if 0<d<8:assert pred==1
        assert min(dist)==0 and max(dist)==8
    return edges
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    edges=check(orbit())
    data=''.join(f'{i} {j}\n' for i,j in edges).encode('ascii')
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('xb') as f:f.write(data)
    print('PASS q=2, point count 2925, line count 1755, edges',len(edges))
    print('PASS all 4680 roots, diameter 8, unique predecessor below level 8')
    print('dual edge-list SHA256',hashlib.sha256(data).hexdigest())
