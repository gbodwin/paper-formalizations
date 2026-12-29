"""Check compression and lifting independently by reflexive transitive closure."""
from itertools import product
from reference import contract, preserver
from random import Random

def closure(n,E):
    rows=[1<<i for i in range(n)]
    for i,j in E:rows[i]|=1<<j
    for k in range(n):
        for i in range(n):
            if rows[i]>>k&1:rows[i]|=rows[k]
    return rows

def subsets(items):
    vals=list(items)
    for mask in range(1<<len(vals)):
        yield {v for i,v in enumerate(vals) if mask>>i&1}

def tests():
    orders=lifts=collisions=0
    for n in range(1,5):
        pairs=list(product(range(n),repeat=2))
        for E in subsets(pairs):
            orders+=1
            reps,K,F=contract(n,E)
            h=len(set(reps))
            assert len(K)<=2*(n-h) and K<=E and all(x<y for x,y in F)
            assert all((reps[u],reps[v])==a and (u,v) in E for a,(u,v) in F.items())
            collisions+=int(h<n)
            G=closure(n,E)
            Q=closure(h,F)
            assert all(((G[i]>>j)&1)==((Q[reps[i]]>>reps[j])&1) for i,j in pairs)
            for B in subsets(F):
                H=K|{F[e] for e in B}
                assert len(H)<=len(B)+2*(n-h)
                L,D=closure(n,H),closure(h,B)
                assert all(((L[i]>>j)&1)==((D[reps[i]]>>reps[j])&1) for i,j in pairs)
                lifts+=1
    print(orders,'directed input graphs with loops allowed,',collisions,'with merged vertices,',lifts,'quotient subgraphs')
    rng=Random(171011250)
    for n in range(2,81):
        E={(i,(i+1)%n) for i in range(n)}
        c,K,F=contract(n,E)
        assert len(set(c))==1 and not F and K==E
        assert preserver(n,E,{(0,1)},rng=rng,debug=True)[0]==E and (0,1) in E
    print('79 cycle examples. The single requested edge suffices. The SCC skeleton uses the whole cycle.')
if __name__=='__main__':tests()
