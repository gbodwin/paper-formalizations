"""A transitive binary linear orbit with a closed Chart and an 8-cycle.
Tests why the Layers hypothesis in the orbit reduction cannot be dropped.
"""
from itertools import product
from collections import defaultdict, deque

def main():
    words=list(product(range(3),repeat=5))
    zero=words[0]
    # F4 = F2[t]/(t^2+t+1). Encode 1,t,t^2 as bit pairs 1,2,3.
    def label(w):
        return sum((x+1)<<(2*i) for i,x in enumerate(w))
    assert len({label(w) for w in words})==243
    def plus(w,v):
        return tuple((x+y)%3 for x,y in zip(w,v))
    def direction(j):
        return tuple(2 if i in (j,(j+1)%5) else 1 for i in range(5))
    def step(w,j):return plus(w,direction(j))
    # Map the standard axes to the base flag by an explicit change of
    # binary basis. Its first two columns project invertibly on bits 0,1.
    a,b=label(zero),label(direction(0))
    assert (a&3,b&3)==(1,3)
    def basis(v):return (v&~3)^(a if v&1 else 0)^(b if v&2 else 0)
    def back(v):
        low=(0,1,3,2)[v&3]
        return (v^basis(low))|low
    def point(w):return frozenset((0,back(label(w))))
    def line(w,j):
        u,v=back(label(w)),back(label(step(w,j)))
        assert u^v==back(label(step(step(w,j),j)))
        return frozenset((0,u,v,u^v))
    start=line(zero,0),point(zero)
    assert start==(frozenset(range(4)),frozenset(range(2)))
    # Multiplication by t in any pair, or cyclic permutation of pairs.
    # All operations fix the 16 remaining basis vectors.
    def raw(v,j):
        if j==5:return (v&~1023)|((v&255)<<2)|((v>>8)&3)
        k=2*j
        pair=(v>>k)&3
        return v^(pair<<k)^((0,2,3,1)[pair]<<k)
    def op(v,j):return back(raw(basis(v),j))
    for j in range(6):
        cols=[op(1<<i,j) for i in range(26)]
        for v in list(range(1024))+[1<<i for i in range(10,26)]:
            x=0
            for i,c in enumerate(cols):
                if (v>>i)&1:x^=c
            assert x==op(v,j) and back(basis(v))==v
            for _ in range((5 if j==5 else 3)-1):x=op(x,j)
            assert x==v
    flags={start}
    todo=[start]
    while todo:
        L,P=todo.pop()
        for j in range(6):
            edge=tuple(frozenset(op(k,j) for k in A) for A in (L,P))
            if edge not in flags:
                todo.append(edge)
                flags.add(edge)
                assert len(flags)<=1215
    assert flags=={(line(w,j),point(w)) for w in words for j in range(5)}
    adj=defaultdict(set)
    for L,P in flags:
        adj[L].add(P)
        adj[P].add(L)
    assert len(flags)==1215 and len(adj)==648
    assert all(len(v)==(5 if len(k)==2 else 3) for k,v in adj.items())
    # Matching is combinatorial as in Chart, without an assertion that
    # these five directions are the given four-coordinate representatives.
    lines=[line(zero,j) for j in range(5)]
    apex=point(zero)
    chart=[apex]+[x for L in lines for x in sorted(adj[L]-{apex},key=max)]
    assert len(set(chart))==11 and len(set(lines))==5
    assert adj[apex]==set(lines)
    for i,L in enumerate(lines):
        assert adj[L]=={apex,*chart[1+2*i:3+2*i]}
        for j,P in enumerate(chart):
            assert ((L,P) in flags)==(j==0 or i==(j-1)//2)
    corner=[zero,direction(0),plus(direction(0),direction(1)),direction(1)]
    cycle=[v for i,w in enumerate(corner) for v in (point(w),line(w,i%2))]
    assert len(set(cycle))==8 and cycle[1]==start[0]
    assert all(cycle[(i+1)%8] in adj[v] for i,v in enumerate(cycle))
    root=start[0]
    dist={root:0}
    queue=deque([root])
    while queue:
        v=queue.popleft()
        for y in adj[v]:
            if y not in dist:
                dist[y]=dist[v]+1
                queue.append(y)
    assert len(dist)==648 and dist[cycle[5]]==4 and dist[cycle[4]]==dist[cycle[6]]==3
    print('PASS 1215 binary linear diagonal flags, 405 generators, 243 points, degrees 3 and 5')
    print('PASS closed chart at base, 55 incidence decisions')
    print('PASS negative control: 8-cycle, two parents at level 4')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
