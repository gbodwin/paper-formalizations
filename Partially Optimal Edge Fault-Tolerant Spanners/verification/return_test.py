"""Bounded global return check for the 26-coordinate generators.
A state is an actual projective flag, not an element or a word.
Enumerate all flags reached within a fixed number of matrix applications.
"""
import sys
sys.dont_write_bytecode=True
import binary_octagon as B
from panel_test import GF

def test(binary,depth):
    F=GF(1,3) if binary else GF(3,11)
    q,T=F.q,F.theta
    A,C=B.bits['a-4'],B.bits['c-4']
    plane=(1<<26)-1
    def basis(m,a):
        return (m if a&1 else 0)|((m<<26) if a&2 else 0)|((m<<52) if a&4 else 0)
    def read(v,m):
        return int(bool(v&m))+2*bool((v>>26)&m)+4*bool((v>>52)&m)
    def pivot(v):
        z=(v|(v>>26)|(v>>52))&plane
        return z&-z
    # Multiplication by t in three parallel bit planes. t^3=t+1.
    def times(v,k):
        if not k:return 0
        if k==1:return v
        a,b,c=v&plane,(v>>26)&plane,v>>52
        u=c|((a^c)<<26)|(b<<52)
        w=b|((b^c)<<26)|((a^c)<<52)
        return (v if k&1 else 0)^(u if k&2 else 0)^(w if k&4 else 0)
    for x in range(q):
        for y in range(q):assert times(basis(plane,x),y)==basis(plane,F.mul[x][y])
    def flag(a,c):
        k=pivot(a)
        a=times(a,F.inv[read(a,k)])
        c^=times(a,read(c,k))
        j=pivot(c)
        assert j and k
        return a,times(c,F.inv[read(c,j)])
    # Lookup tables apply each binary-linear transformation in six chunks.
    def operator(f):
        tabs=[]
        for i in range(6):
            u=[0]
            for j in range(13):
                t=f(1<<(13*i+j))
                u.extend([x^t for x in u])
            tabs.append(u)
        a,b,c,d,e,g=tabs
        return lambda z:a[z&8191]^b[(z>>13)&8191]^c[(z>>26)&8191]^d[(z>>39)&8191]^e[(z>>52)&8191]^g[z>>65]
    def lift(g):
        return operator(lambda v:g(v&plane)^(g((v>>26)&plane)<<26)^(g(v>>52)<<52))
    ops=[lift(g) for g in B.gens]
    if not binary:
        expo={'a-4':(1,0),'c-4':(0,1),'a-3':(T-1,0),'c-2':(0,T-1),
            'b-4':(T-1,T-1),'a-2':(-1,T),'b-3':(1,1-T),
            'c1':(2-T,1-T),'c-3':(T,-1),'a-1':(1-T,2-T),
            'b-2':(1-T,1),'b-1':(1,-1)}
        for lab,(i,j) in list(expo.items()):expo[lab[0]+str(-int(lab[1:]))]=(-i,-j)
        expo['a0']=expo['b0']=(0,0)
        def torus(index):
            def apply(v):
                col=B.names[(v.bit_length()-1)%26]
                return times(v,F.power(2,expo[col][index]%7))
            return operator(apply)
        ops.extend([torus(0),torus(1)])
    for i,op in enumerate(ops):
        for j in range(26):
            k=1<<j
            for x in range(q):
                z=basis(k,x)
                assert op(z)==times(op(k),x)
                for _ in range((2,2,2,4,7,7)[i]):z=op(z)
                assert z==basis(k,x)
    block=[B.bits[k] for k in ('c-3','b-3','b-4','c-4')]
    allowed=sum(block)
    def valid(c):
        return (c&~basis(allowed,7))==0 and F.equations(tuple(read(c,m) for m in block))
    # Fault injection: an invertible ambient linear shear fixing the apex
    # takes the second vector outside the prescribed block.
    assert not valid(flag(A,C^B.bits['b1'])[1])
    states={(A,C)}
    todo=states.copy()
    sizes=[1]
    returns={C}
    for _ in range(depth):
        nexts=set()
        for a,c in todo:
            for op in ops:
                v=flag(op(a),op(c))
                if v not in states:
                    if v[0]==A:
                        assert valid(v[1])
                        returns.add(v[1])
                    nexts.add(v)
        if not nexts:break
        states.update(nexts)
        assert len(states)<6000000
        sizes.append(len(nexts))
        todo=nexts
    else:
        assert not binary
    if binary:
        assert len(states)==8775
        assert {(a,tuple(sorted((a,c,a^c)))) for a,c in states}=={
            (v,L) for L in B.orbit() for v in L}
    assert len(returns)==q*q+1
    # Validate the distance-step test on every flag by a rank test on
    # its projected columns. The point direction is a. The two-space
    # meets the low space iff a,c become dependent in the quotient.
    hi1=basis(plane^A^C,7)
    hi3=basis(sum(B.bits[k] for k in B.names if int(k[1:])>=-1),7)
    hi5=basis(sum(B.bits[k] for k in ['a4','b2','b3','b4','c4']),7)
    def dependent(a,c):
        if not a or not c:return True
        j=pivot(a)
        factor=F.mul[read(c,j)][F.inv[read(a,j)]]
        return c==times(a,factor)
    counts=[0]*8
    for a,c in states:
        r=7 if a&hi5 else 5 if a&hi3 else 3 if a&hi1 else 1
        if not (a|c)&hi1:p=0
        elif dependent(a&hi1,c&hi1):p=2
        elif dependent(a&hi3,c&hi3):p=4
        elif dependent(a&hi5,c&hi5):p=6
        else:p=8
        assert abs(p-r)==1
        counts[min(p,r)]+=1
    assert all(counts) and sum(counts)==len(states)
    print('PASS q',q,'flag levels by quotient rank',counts)
    print('PASS q',q,'flags',len(states),'layers by generator length',sizes)
    print('PASS q',q,'distinct directions on return',len(returns),'negative control rejected')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    test(True,50)
    test(False,14)
