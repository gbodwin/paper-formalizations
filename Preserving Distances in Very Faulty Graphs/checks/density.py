"""Independent finite checks of the key rigidity and elimination implications."""
from itertools import product, combinations
from collections import defaultdict

def norm(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))

def check_geometric():
    examined=collisions=single=0
    examples=[]
    for h in range(2,6):
        groups=defaultdict(list)
        for s,a in product(product(range(6),repeat=2),product(range(-2,3),repeat=2)):
            t=tuple(x+h*u for x,u in zip(s,a))
            mid=tuple(x+u for x,u in zip(s,a))
            r=norm(s,t)
            assert tuple((h-1)*x+y for x,y in zip(s,t))==tuple(h*u for u in mid)
            groups[mid,r].append((s,t))
            examined+=1
        for (_,r),g in groups.items():
            for (s,t),(u,v) in combinations(g,2):
                collisions+=1
                cross=norm(s,v),norm(u,t)
                assert sum(cross)+2*(h-1)*norm(s,u)==2*r
                assert cross!=(r,r)
                single+=r in cross
                if not examples: examples.append((h,s,t,u,v,r,cross))
    # With weight zero, equal endpoints can share the final position.
    assert norm((1,0),(0,0))==norm((0,1),(0,0))
    print('integer sphere segments',examined,'distinct collisions',collisions,
          'one crossed distance equal',single,'both equal',0)
    print('example h source target other-source other-target radius-squared crossed-squares',examples[0])

def check_elimination():
    V=list(product(range(-1,2),repeat=3))
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    count=0
    for pivot in V:
        for k,c in enumerate(pivot):
            if c==0:continue
            for b in V:
                if dot(pivot,b)!=0:continue
                for a in V:
                    e=sum((c*a[j]-a[k]*pivot[j])*b[j] for j in range(3) if j!=k)
                    assert e==c*dot(a,b)
                    assert (e==0)==(dot(a,b)==0)
                    count+=1
    print('exact pivot tests',count)

def check_subsets():
    # Realize a collision at the first even position in two one-dimensional tracks.
    # Every selected subset of the 16 canonical pairs is allowed here.
    lines=[]
    for s1,s2 in product([(0,1),(1,0)],repeat=2):
        s=s1+s2
        for a1,a2 in product([(1,2),(2,1)],repeat=2):
            a=a1+a2
            y=tuple(x+2*v for x,v in zip(s,a))
            b=tuple(x+v for x,v in zip(s,a))
            assert norm(s,y)==40
            lines.append((s,y,b))
    grouped=0
    for mask in range(1<<len(lines)):
        used=defaultdict(list)
        for j,(s,y,b) in enumerate(lines):
            if (mask>>j)&1: used[b].append((s,y))
        grouped+=any(len(g)>1 for g in used.values())
        for g in used.values():
            for (s,y),(u,v) in combinations(g,2):
                assert norm(s,y)+norm(u,v)>norm(s,v)+norm(u,y)
                assert (norm(s,v),norm(u,y))!=(40,40)
    print('active subrelations',1<<len(lines),'containing a label collision',grouped)
    # The varying-radius control can identify two demands even when their
    # crossed pairs are also allowed. This rules out treating arbitrary
    # displacements as one sphere.
    # h=2, two tracks with nonnegative directions. Both diagonal
    # demands have midpoint (3,3), both crossed demands have valid
    # integer slopes, and the four demands do not share one radius.
    s,u,y,v=(0,0),(2,2),(6,6),(4,4)
    assert tuple(a+b for a,b in zip(s,y))==tuple(a+b for a,b in zip(u,v))
    assert all((b-a)%2==0 and b>=a for x,z in product([s,u],[y,v]) for a,b in zip(x,z))
    assert len({norm(x,z) for x,z in product([s,u],[y,v])})>1

check_geometric()
check_elimination()
check_subsets()

def digits():
    tests=collisions=normalized=0
    for q in [2,3,4,5,7,9]:
        encode=lambda d:sum(u*q**i for i,u in enumerate(d))
        seen=set()
        raw=set()
        for d in product(range(2*q),repeat=3):
            n=encode(d)
            c=tuple(u<q for u in d)
            assert (n,c) not in seen
            seen.add((n,c))
            collisions+=n in raw
            raw.add(n)
            tests+=1
        for h in [2,3,4]:
            if q%(h+1):continue
            M=q//(h+1)
            for s in range(1,q**3+1):
                x=tuple((s-1)//q**i%q for i in range(3))
                for a in product(range(1,M+1),repeat=3):
                    for t in range(h+1):
                        w=tuple(u+t*v for u,v in zip(x,a))
                        assert max(w)<2*q
                        assert encode(w)==s+t*encode(a)-1
                        normalized+=1
    print('digit strings',tests,'raw repeats',collisions,'augmented repeats 0','translated positions',normalized)
digits()
