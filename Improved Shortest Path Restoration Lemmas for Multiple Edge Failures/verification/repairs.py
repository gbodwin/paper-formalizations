"""Independent small checks of all three approved changes. No Lean dependencies."""
from itertools import product,combinations
from collections import defaultdict,deque

count=0
for n in range(14):
    for tail in product((False,True),repeat=n):
        flags=(True,)+tail+(False,)
        lo,hi=0,n+1
        for _ in range(n.bit_length() or 1):
            mid=(lo+hi)//2
            if flags[mid]:lo=mid
            else:hi=mid
        assert hi==lo+1 and flags[lo] and not flags[hi]
        count+=1
print("PASS binary brackets",count)

count=0
for n in range(9):
    for a in product(range(4),repeat=n):
        pre={i for i in range(1,n) if a[i]<=a[i-1]}
        post={i for i in range(n-1) if a[i]<=a[i+1]}
        assert len(pre)+len(post)>=n-1
        assert all(i in post or i+1 in pre for i in range(n-1))
        count+=1
print("PASS adjacency patterns",count)

count=0
for r in [2,3,4,5,6]:
    M=4*(2**r)+1
    n=2*M
    edges=[]
    for i in range(n+1):
        for j in range(r+1):
            mid=n+2+(r+1)*i+j
            edges.extend([(i,mid),(mid,i+1)])
    chords=[]
    for j in range(r):
        s=2**(j//2)
        u,v=(s,4*s) if j%2==0 else (4*s,s)
        chords.append((u,n-v))
    rails=len(edges)
    edges.extend(chords)
    assert all(u!=v for u,v in edges)
    assert len(set(tuple(sorted(e)) for e in edges))==len(edges)
    adj=defaultdict(list)
    for no,(u,v) in enumerate(edges):
        adj[u].append((v,no))
        adj[v].append((u,no))
    def distance(x,y,D):
        q=deque([x])
        d={x:0}
        while q:
            p=q.popleft()
            if p==y:return d[p]
            for v,e in adj[p]:
                if v not in d and e not in D:
                    d[v]=d[p]+1
                    q.append(v)
        return float('inf')
    assert distance(0,n,set(range(rails,len(edges))))==2*n
    # All allowed sets for r <= 3. For larger r, cover every choice
    # of a surviving pair of chords, and mixed chord/rail deletions.
    sets=list(combinations(range(len(edges)),r-2)) if r<=3 else list(combinations(range(rails,len(edges)),r-2))
    if r>3:
        for s in range(r-2):
            sets.append(tuple(range(rails,rails+s))+tuple(range(r-2-s)))
    for deleted in sets:
        D=set(deleted)
        assert distance(0,M,D)<2*M and distance(M,n,D)<2*M
        count+=1
print("PASS protected graph deletion cases",count)
