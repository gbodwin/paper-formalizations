"""Independent checks of the new rectangle cases and the two different caps."""
from itertools import product

def rectangle_test():
    # Test every proper candidate at the smallest budget giving each rectangle.
    # Larger budgets allow the same deletion.
    checked=0
    for n in range(2,9):
        for b in range(1,n//2+1):
            a=n-b
            edges=list(product(range(a),range(a,n)))
            full=(1<<len(edges))-1
            for h in range(full):
                missing=full^h
                i=(missing&-missing).bit_length()-1
                x,y=edges[i]
                deleted=sum(1<<j for j,e in enumerate(edges) if x in e and i!=j)
                assert deleted.bit_count()<=b and (full^deleted)>>i&1
                # Compute the reachable set in the surviving candidate.
                reached={x}
                for _ in range(n):
                    before=len(reached)
                    for j,(u,v) in enumerate(edges):
                        if (h&~deleted)>>j&1 and (u in reached or v in reached):
                            reached.update([u,v])
                    if len(reached)==before: break
                assert y not in reached
                checked+=1
    print('PASS',checked,'proper rectangle subgraphs refuted by explicit fault sets')

def bounds_test():
    count=0
    for n in [*range(2,150),2**29-1,2**29,2**29+1,10**70]:
        for f in sorted(set([1,2,n-1,n,n+1,2*n,n*n-1,n*n,n*n+1,n**3,10**99])):
            # Find the smallest positive integral C directly.
            lo,hi=0,1
            while (hi*f)**11<n: hi*=2
            while hi-lo>1:
                mid=(hi+lo)//2
                if (mid*f)**11>=n: hi=mid
                else: lo=mid
            c=hi
            assert ((c-1)*f)**11<n<=(c*f)**11
            # The old exact-order construction is handled in exact_sizes.py.
            if 2<=f<=n and n>=2**29: continue
            b=min(f,n//2)
            m=(n-b)*b
            k=6**7*(2**29+c**11+1)
            assert min(f,n*n)**3*n**8<=k*m**7 and min(f,n)*n<=6*m
            for d in [n,n*n]:
                B=(f+d-1)//d
                assert f<=(B+1)*min(f,d)
                if d==n: assert f*n<=(B+1)*6*m
                else: assert f**3*n**8<=(B+1)**3*k*m**7
            count+=1
    print('PASS',count,'bounded orders, unit budgets and above-linear budgets')
    for a in [0,1,2,6,64,10**80]:
        n=a+2
        # Even the loose endpoint cap n² cannot support fixed constants
        # along f=n² for the joint statement or f=n³ for the first term.
        assert n**2*n>a*n**2
        assert (n**3)**3*n**8>a*(n**2)**7
        # At f=n² the first term itself is still possible.
        assert (n**2)**3*n**8<=(6*((n//2)*(n-n//2)))**7
    print('PASS separate obstructions and the boundary f=N²')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    rectangle_test()
    bounds_test()
