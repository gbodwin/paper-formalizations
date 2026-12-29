"""Root neighborhoods using parabolic orbits and transport, for q=2,8.
These are tests of candidate flags. A truncated tree cannot verify a
generalized octagon. See Geometry.md for the exact proof boundary.
"""
import sys
sys.dont_write_bytecode=True
import binary_octagon as B

def test(q,depth):
    # q=8 uses X^3+X+1. Build the multiplication table by powers of X.
    assert q in (2,8)
    theta=2 if q==2 else 4
    powers=[1]
    for _ in range(q-2):
        y=powers[-1]<<1
        powers.append(y if y<q else y^11)
    assert sorted(powers)==list(range(1,q))
    def exp(i):return powers[i%(q-1)]
    def mul0(x,y):
        return 0 if not x or not y else exp(powers.index(x)+powers.index(y))
    times=[[mul0(x,y) for y in range(q)] for x in range(q)]
    inv=[0]+[exp(-powers.index(x)) for x in range(1,q)]
    assert all(times[i][inv[i]]==1 for i in range(1,q))
    def norm(v):
        i=next(i for i,x in enumerate(v) if x)
        return i,bytes(map(times[inv[v[i]]].__getitem__,v))
    def clear(u,v,i):
        row=times[u[i]]
        return bytes(x^row[y] for x,y in zip(u,v))
    def line(u,v):
        i,a=norm(u)
        j,b=norm(clear(v,a,i))
        a=clear(a,b,j)
        return (a,b) if i<j else (b,a)
    def basis(key):return bytes(int(x==key) for x in B.names)
    A,C=basis('a-4'),basis('c-4')
    # Lift the four GF(2) transformations to the extension field.
    def lift(op):
        columns=[op(1<<i) for i in range(26)]
        def mult(v):
            out=bytearray(26)
            for val,col in zip(v,columns):
                if val:
                    while col:
                        bit=col&-col
                        out[bit.bit_length()-1]^=val
                        col^=bit
            return bytes(out)
        return mult
    rho,sigma,t,x=map(lift,B.gens)
    # Torsion exponents for the two diagonal maps from Wilson section 4.
    ex={'a-4':(1,0),'c-4':(0,1),'a-3':(theta-1,0),'c-2':(0,theta-1),
        'b-4':(theta-1,theta-1),'a-2':(-1,theta),'b-3':(1,1-theta),
        'c1':(2-theta,1-theta),'c-3':(theta,-1),'a-1':(1-theta,2-theta),
        'b-2':(1-theta,1),'b-1':(1,-1)}
    for lab,(i,j) in list(ex.items()):
        ex[lab[0]+str(-int(lab[1:]))]=(-i,-j)
    ex['a0']=ex['b0']=(0,0)
    def diagonal(index):
        rows=[times[exp(ex[k][index])] for k in B.names]
        return lambda v:bytes(row[val] for row,val in zip(rows,v))
    ops=[rho,sigma,t,x,diagonal(0),diagonal(1)]
    def apply(hist,v):
        for i in hist:v=ops[i](v)
        return v
    def image(hist,dim):
        u=apply(hist,A)
        return norm(u)[1] if dim==1 else line(u,apply(hist,C))
    def panel(root):
        # For a point use the short root subgroup. For a line use the long.
        stabilizers=[0,3,4,5] if root==1 else [1,2,4,5]
        origin=image((),root)
        words={image((),3-root):()}
        queue=[()]
        while queue:
            w=queue.pop()
            for op in stabilizers:
                new=w+(op,)
                assert image(new,root)==origin
                y=image(new,3-root)
                if y not in words:
                    words[y]=new
                    queue.append(new)
                    assert len(words)<=q**(3-root)+1
        assert len(words)==q**(3-root)+1
        return list(words.values())
    panels={i:panel(i) for i in (1,2)}
    for start in (1,2):
        seen={image((),start)}
        frontier=[((),None)]
        d=start
        sizes=[1]
        for layer in range(depth):
            nex=[]
            for w,parent in frontier:
                here=image(w,d)
                adj={}
                for tword in panels[d]:
                    h=tword+w
                    target=image(h,3-d)
                    assert target not in adj
                    adj[target]=h
                if parent is not None:del adj[parent]
                for target,h in adj.items():
                    assert target not in seen
                    seen.add(target)
                    nex.append((h,here))
            d=3-d
            sizes.append(len(nex))
            frontier=nex
        print('PASS q',q,'root dimension',start,'collision-free transported levels',sizes)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    test(2,7)
    test(8,3)
