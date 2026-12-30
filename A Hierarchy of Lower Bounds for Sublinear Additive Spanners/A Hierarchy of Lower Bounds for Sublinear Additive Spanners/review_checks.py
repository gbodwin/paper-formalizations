"""Independent finite tests for the corrected statements. Run with Python 3.10+."""
from itertools import combinations
from math import comb
assert __debug__
def ceildiv(a,b): return -(-a//b)
def terminals():
    # Enumerate disjoint outcomes directly. Keep the left sphere fixed by symmetry.
    tests=0
    for n in range(2,11):
        for a in range(1,n):
            for b in range(1,n-a+1):
                for s in range(1,n):
                    for t in range(1,n-s+1):
                        total=comb(n,s)*comb(n-s,t)
                        good=0
                        for X in combinations(range(n),s):
                            if min(X)>=a:continue
                            r=b-sum(a<=x<a+b for x in X)
                            good+=comb(n-s,t)-comb(n-s-r,t)
                        assert good*(ceildiv(n,s*a)+1)*(ceildiv(n,t*b)+1)>=total
                        tests+=1
    return tests
def reserve(g):
    m=2*g+2
    starts=range(4) if g==1 else [1,2,4,5] if g==2 else [0,g,2*g]
    covered=set()
    adj=[set() for _ in range(m)]
    for i in starts:
        j=(i+g)%m
        adj[i].add(j)
        adj[j].add(i)
        covered.update((i+k)%m for k in range(g))
        assert m-g>g
    assert len(covered)==m
    side={}
    for i in range(m):
        if i in side:continue
        side[i]=0
        stack=[i]
        while stack:
            u=stack.pop()
            for v in adj[u]:
                if v not in side:
                    side[v]=1-side[u]
                    stack.append(v)
                assert side[v]!=side[u]
def paths():
    # Four copies of a 4-cycle, with a bridge between consecutive copies
    # at distinct ports. Enumerate simple paths, including non-shortest ones.
    adj=[set() for _ in range(16)]
    def link(x,y):
        adj[x].add(y)
        adj[y].add(x)
    for a in range(4):
        for j in range(4):link(4*a+j,4*a+(j+1)%4)
        link(4*a+2,4*((a+1)%4))
    def long(x,y):
        return y not in adj[x] if x//4==y//4 else abs(x//4-y//4)==2
    total=returns=0
    stack=[[x] for x in range(16)]
    while stack:
        path=stack.pop()
        total+=1
        returns+=int(path[0]//4==path[-1]//4 and any(v//4!=path[0]//4 for v in path))
        stack.extend(path+[y] for y in adj[path[-1]] if y not in path)
        # DP by endpoint and number of long steps, independent of the first-exit proof.
        best=[[0,99,99]]
        for j,y in enumerate(path[1:],1):
            row=[v+1 for v in best[-1]]
            for i,x in enumerate(path[:j]):
                if long(x,y):
                    for b in (1,2):row[b]=min(row[b],1+best[i][b-1])
            best.append(row)
        assert min(best[-1])<=5
    assert returns>0
    return total,returns
def recurrence():
    for l in range(2,81):
        I,C=1,0
        for i in range(1,101):
            I,C=l**i+3*I,6 if i==1 else max(l*C,(l-1)*C+4*I)
            if l==2:assert C<=2*3**(i+1)
            if l>=4:
                assert (l-3)*I<=l*l**i and (l-3)*C<=4*l*l**i
                assert l*(l-3)*C<=(4*l*i+2*(l-3))*l**i
if __name__=='__main__':
    print('disjoint sampling cases',terminals())
    for g in range(1,1001):reserve(g)
    print('exact girth cycles',1000)
    print('simple paths and returns',*paths())
    recurrence()
    print('recurrence indices',7900)
