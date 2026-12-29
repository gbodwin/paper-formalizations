"""Checks of the coordinate filtration outside Lean.
Use the original basis order in binary_octagon. Compare its actual
operators to the permuted Lean support tables and to BFS on all vertices.
"""
import ast,json,re,sys
from collections import Counter,deque
from itertools import product
from pathlib import Path
from random import Random
sys.dont_write_bytecode=True
import binary_octagon as B
from panel_test import GF
here=Path(__file__).parent
V=B.bits
A,C=V['a-4'],V['c-4']
def rank(k):
    if k in ('a-4','c-4'):return 1
    if k in ('a4','b2','b3','b4','c4'):return 7
    if int(k[1:])<=-2:return 3
    return 5
def table_test():
    code=(here.parent/'PartialEFT/Bands.lean').read_text()
    order=['a-4','c-4']+[k for k in B.names if k not in ('a-4','c-4')]
    assert ', '.join(order) in code
    mat=[ast.literal_eval(s.strip()) for s in code.splitlines() if s.strip().startswith('[')]
    rows=[ast.literal_eval(r) for r in re.findall(r'\| [0-8] => (\[.+\])',code)]
    assert len(rows)==9 and len(mat)==4
    def supp(f,k):
        return [i for i,y in enumerate(order) if f(V[k])&V[y]]
    for m,g in zip(mat[:2],B.gens[:2]):
        for i,k in enumerate(order):
            if k in ('a0','b0'):
                assert m[i]==i and set(supp(g,k))<={5,14}
            else:assert [m[i]]==supp(g,k)
    for e,g in zip(mat[2:],[B.short,B.long]):
        assert e==[(i,j) for i,k in enumerate(order) for j in supp(g,k) if i!=j]
    for i,row in enumerate(rows):
        def word(z):
            for t in reversed(range(1,i)):
                z=(B.rho if t%2 else B.sigma)(z)
            return z
        assert row==[max(rank(order[t]) for t in supp(word,k)) for k in order]
    print('PASS 26 basis columns, two reflections, both root supports, all nine transported weight rows')

def binary():
    lines=B.orbit()
    labels=sorted(set().union(*lines))
    idv={v:len(lines)+i for i,v in enumerate(labels)}
    start=lines.index(tuple(sorted((A,C,A^C))))
    n=len(lines)+len(labels)
    adj=[[] for _ in range(n)]
    for j,L in enumerate(lines):
        for v in L:
            t=idv[v]
            adj[j].append(t)
            adj[t].append(j)
    def point_rank(v):
        return max(rank(k) for k in B.names if V[k]&v)
    coords=[0 if j==start else min(map(point_rank,L))+1 for j,L in enumerate(lines)]
    coords.extend(map(point_rank,labels))
    dist=[-1]*n
    dist[start]=0
    todo=deque([start])
    while todo:
        v=todo.popleft()
        for w in adj[v]:
            if dist[w]<0:
                dist[w]=dist[v]+1
                todo.append(w)
    assert coords==dist and max(dist)==8
    sizes=Counter(coords)
    rows=[]
    for i in range(9):
        layers=[v for v in range(n) if coords[v]==i]
        counts=set()
        for v in layers:
            assert all(abs(i-coords[w])==1 for w in adj[v])
            down=sum(coords[w]<i for w in adj[v])
            assert down==(0 if not i else (3 if i==8 else 1))
            counts.add((down,len(adj[v])-down))
        (parents,children),=counts
        rows.append([sizes[i],parents,children])
    assert sum(x[0]*x[2] for x in rows)==8775
    # Corrupt one coordinate block, keeping the same number of labels.
    def wrong(v):
        return max(rank({'a4':'a2','a2':'a4'}.get(k,k)) for k in B.names if V[k]&v)
    mismatch=sum(wrong(v)!=dist[idv[v]] for v in labels)
    assert mismatch>0
    print('PASS q=2 all 4680 labels agree with BFS, 8775 flags, level counts',[x[0] for x in rows])
    print('PASS swapping a4 and a2 is detected on',mismatch,'of 1755 point labels')
    return dict(root=start,rows=rows,points=labels,names=B.names)

def extension(m,poly,trials):
    F=GF(m,poly)
    q,M,T=F.q,F.mul,F.sigma
    def unit(key):return bytes(int(k==key) for k in B.names)
    root,last=unit('a-4'),unit('c-4')
    weights=list(map(rank,B.names))
    def combine(a,b,t):return bytes(x^M[t][y] for x,y in zip(a,b))
    def norm(v):return bytes(F.normalize(v))
    def band(v):return max(w for w,z in zip(weights,v) if z)
    def binary(g):
        cols=[[j for j in range(26) if g(1<<i)>>j&1] for i in range(26)]
        def act(v):
            out=bytearray(26)
            for c,J in zip(v,cols):
                for j in J:out[j]^=c
            return bytes(out)
        return act
    rho,sigma,long,short=map(binary,B.gens)
    # The alpha torus with beta=1 suffices for both Lifts scaling assertions.
    exponents={'a-4':1,'c-4':0,'a-3':F.theta-1,'c-2':0,'b-4':F.theta-1,'a-2':-1,
        'b-3':1,'c1':2-F.theta,'c-3':F.theta,'a-1':1-F.theta,'b-2':1-F.theta,'b-1':1}
    for k,n in list(exponents.items()):exponents[k[0]+str(-int(k[1:]))]=-n
    exponents.update(a0=0,b0=0)
    def diag(alpha):
        col=[M[F.power(alpha,exponents[k]%(q-1))] for k in B.names]
        return lambda v:bytes(r[c] for r,c in zip(col,v))
    def ray(x,y):
        v=bytearray(26)
        for k,c in zip(('c-3','b-3','b-4','c-4'),(1,x,y,F.norm(x,y))):
            v[B.names.index(k)]=c
        return bytes(v)
    assert rho(root)==root and rho(last)==ray(0,0)
    assert sigma(root)==last and sigma(last)==root and long(last)==combine(last,root,1)
    for k in B.names:
        v=unit(k)
        assert rho(rho(v))==v and sigma(sigma(v))==v
    for x,y in product(range(q),repeat=2):assert short(ray(x,y))==ray(x^1,y^x)
    for a in range(1,q):
        assert diag(a)(combine(last,root,1))==combine(last,root,a)
        u=M[a][T[a]]
        scale=diag(F.inv[u])
        for x,y in product(range(q),repeat=2):
            assert norm(scale(ray(x,y)))==norm(ray(M[a][x],M[u][y]))
    print('PASS q',q,'local lifts across all directions and nonzero scalars')
    if not trials:return
    rng=Random(13000+m)
    ops=[rho,sigma,long,short,diag(F.gen)]
    # Generate actual transported stars from the elementary matrices.
    rays=[last]+[ray(x,y) for x,y in product(range(q),repeat=2)]
    def apply(w,v):
        for i in w:v=ops[i](v)
        return v
    def line(v,w):
        levels=[band(v)]+[band(combine(w,v,t)) for t in range(q)]
        if max(levels)==1:return 0
        return min(levels)+1
    def check(i,word):
        u,v=apply(word,root),apply(word,last)
        if i%2:
            h=band(u)
            other=[line(u,apply(word,r)) for r in rays]
        else:
            h=line(u,v)
            other=[band(u)]+[band(combine(v,u,t)) for t in range(q)]
        assert all(abs(j-h)==1 for j in other)
        assert sum(j<h for j in other)==(0 if h==0 else q+1 if h==8 else 1)
        return h
    # Use explicit conjugates which preserve the height filtration.
    subgroup=[(1,),(2,),(4,)]
    for i in range(1,9):
        w=tuple(k%2 for k in range(i-1))
        for op in ([1,2] if i==8 else [2+(i%2)]):
            subgroup.append(w+(op,)+w[::-1])
    for i in range(9):
        path=tuple(reversed([k%2 for k in range(i-1)]))
        for _ in range(trials):
            pos=sum((rng.choice(subgroup) for _ in range(6)),())
            assert check(i,path+pos)==i
    for _ in range(trials):
        w=tuple(rng.randrange(5) for _ in range(80))
        for i in range(2):check(i,w)
    print('PASS q',q,11*trials,'transported candidate neighborhoods, all levels, step and descent checks')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    table_test()
    record=binary()
    extension(1,3,10)
    extension(3,11,20)
    extension(5,37,0)
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x') as f:json.dump(record,f,separators=(',',':')); f.write('\n')
