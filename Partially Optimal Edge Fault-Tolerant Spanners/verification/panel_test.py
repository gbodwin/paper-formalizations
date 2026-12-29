"""Independent binary-polynomial checks of the local Suzuki--Tits panel.
No external modules. Generator restrictions are read from the entire binary
matrices used previously, then extended by linearity. Geometry is not assumed.
"""
from itertools import product, combinations
from random import Random
from collections import deque
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
import binary_octagon as B

class GF:
    def __init__(self,m,pol):
        self.q=q=1<<m
        self.theta=1<<((m+1)//2)
        def multiply(x,y):
            total=0
            while y:
                if y&1:total^=x
                x<<=1
                if x>=q:x^=pol
                y>>=1
            return total
        self.mul=[[multiply(x,y) for y in range(q)] for x in range(q)]
        self.inv=[0]+[row.index(1) for row in self.mul[1:]]
        self.gen=1 if q==2 else 2
        # A complete power cycle and all inverses check the field modulus.
        assert {self.power(self.gen,i) for i in range(q-1)}==set(range(1,q))
        self.sigma=[self.power(x,self.theta) for x in range(q)]
    def power(self,x,n):
        y=1
        while n:
            if n&1:y=self.mul[y][x]
            x=self.mul[x][x]
            n>>=1
        return y
    def scale(self,a,v):return tuple(self.mul[a][x] for x in v)
    def normalize(self,v):return self.scale(self.inv[next(x for x in v if x)],v)
    def norm(self,x,y):return self.power(x,2+self.theta)^self.mul[x][y]^self.sigma[y]
    def equations(self,v):
        w,x,y,z=v
        m,T=self.mul,self.sigma
        if w==0:return x==0 and y==0 and z!=0
        b=m[w][z]^m[x][y]
        return (m[T[z]][m[w][w]]^m[T[x]][b]^m[T[w]][m[y][y]])==0 and (
            m[T[y]][m[w][w]]^m[T[x]][m[x][x]]^m[T[w]][b])==0

basis=[B.bits[k] for k in ('c-3','b-3','b-4','c-4')]
def restrict(g):
    cols=[g(x) for x in basis]
    assert all(not (c & ~sum(basis)) for c in cols)
    def apply(v):
        out=[0]*4
        for j,c in enumerate(cols):
            for i,b in enumerate(basis):
                if c&b:out[i]^=v[j]
        return tuple(out)
    return apply

def test(m,pol):
    rng=Random(210211360+m)
    F=GF(m,pol)
    q,M,T=F.q,F.mul,F.sigma
    for x in range(q):
        assert T[T[x]]==M[x][x]
        assert F.power(T[x],1<<((m-1)//2))==x
        assert T[x]!=(x^1)
        for y in range(q):
            assert T[x^y]==T[x]^T[y] and T[M[x][y]]==M[T[x]][T[y]]
            assert (F.norm(x,y)==0)==(x==y==0)
    # Wilson section 4, beta=1 and alpha the inverse of the field generator.
    alpha=F.inv[F.gen]
    diag=[T[alpha],alpha,F.power(alpha,F.theta-1),1]
    def torus(v):return tuple(M[a][b] for a,b in zip(diag,v))
    def matrices(v):
        a,b,c,d=v
        s=F.gen
        r=reverse(v)
        u=short(v)
        t=torus(v)
        assert r==(d,c,b,a)
        assert u==(a,a^b,b^c,a^b^c^d)
        assert F.scale(T[s],t)==(a,M[M[T[s]][F.inv[s]]][b],M[s][c],M[T[s]][d])
        return [F.normalize(z) for z in (r,u,t)]
    reverse,short=restrict(B.rho),restrict(B.short)
    seed=(0,0,0,1)
    todo=deque([seed])
    words={seed:''}
    arcs={}
    while todo:
        v=todo.popleft()
        arcs[v]=matrices(v)
        for code,w in zip('RSD',arcs[v]):
            if w not in words:
                words[w]=words[v]+code
                todo.append(w)
                assert len(words)<=q*q+1
    atlas={seed}|{(1,x,y,F.norm(x,y)) for x,y in product(range(q),repeat=2)}
    assert set(words)==atlas
    assert all({a[j] for a in arcs.values()}==atlas for j in range(3))
    if q==2:
        # Compare all edges on the base pencil with the old 26-bit construction.
        root=B.bits['a-4']
        pencil=set()
        for coord in atlas:
            mask=sum(b for b,c in zip(basis,coord) if c)
            pencil.add(tuple(sorted((root,mask,mask^root))))
        assert pencil=={row for row in B.orbit() if root in row}
    def homogeneous():
        if q<=32:yield from product(range(q),repeat=4)
        else:
            for _ in range(50000):yield tuple(rng.randrange(q) for _ in range(4))
            for v in sorted(atlas):yield F.scale(rng.randrange(1,q),v)
    cases=0
    for v in homogeneous():
        assert F.equations(v)==(any(v) and F.normalize(v) in atlas)
        cases+=1
    rays=sorted(atlas)
    pairs=combinations(rays,2) if q<=8 else (rng.sample(rays,2) for _ in range(750))
    count=0
    for a,b in pairs:
        assert M[a[0]][b[3]]^M[a[3]][b[0]]^M[a[1]][b[2]]^M[a[2]][b[1]]
        for t in range(1,q):
            mix=tuple(u^M[t][v] for u,v in zip(a,b))
            assert F.normalize(mix) not in atlas
            count+=1
    print('PASS q',q,'orbit',len(words),'homogeneous tests',cases,'interior secant points',count)
    # Small oracle for comparison with JavaScript in the local reading guide.
    return [dict(v=v,word=words[v],steps=arcs[v]) for v in rays] if q<=8 else []

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    oracle={}
    for m,pol in [(1,3),(3,11),(5,37),(7,131)]:
        a=test(m,pol)
        if a:oracle[str(1<<m)]=a
    # Negative controls. There is no square root of Frobenius among the two
    # automorphisms of GF(4). The zero chart cannot reuse the two polynomials.
    F=GF(2,7)
    assert all(any(F.power(F.power(x,e),e)!=F.mul[x][x] for x in range(4)) for e in [1,2])
    assert not F.equations((0,0,1,0))
    print('PASS even-degree and zero-chart negative controls')
    if len(sys.argv)>1:
        with Path(sys.argv[1]).open('x') as out:
            json.dump(oracle,out,separators=(',',':'))
            out.write('\n')
