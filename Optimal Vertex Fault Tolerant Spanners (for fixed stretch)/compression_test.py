"""Independent, finite check of the grouping and decoder definitions.
Only a single base edge is used. Does not rely on a Lean executable.
"""
from itertools import permutations, combinations, product, islice
from collections import Counter,defaultdict
from math import isqrt,inf
import json
if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def bits(x,w):
    assert 0<=x<2**w
    return format(x,'0%db'%w)

def pad(T,b,w):
    assert len(T)<=b
    return ''.join(bits(i+1,w) for i in sorted(T))+'0'*((b-len(T))*w)

def encode(H,t,f):
    q=isqrt(t-1)+1
    L,B=t.bit_length(),(2*t).bit_length()
    side=(tuple(range(t)),tuple(range(t,2*t)))
    adj=[set() for x in range(2*t)]
    for a,b in H:
        adj[a].add(b)
        adj[b].add(a)
    out=''
    for X,Y in (side,side[::-1]):
        near={(a,b) for a,b in product(X,repeat=2) if len(adj[a]&adj[b])>2*f}
        U=set(X)
        labels={i:0 for i in X}
        for h in range(1,q+1):
            A=next((A for r in range(len(U),q,-1) for A in combinations(sorted(U),r)
                    if all(pair in near for pair in product(A,repeat=2))),None)
            if A is None: break
            U.difference_update(A)
            for i in A: labels[i]=h
        out+=''.join(bits(labels[i],L) for i in X)
        for a,b in product(X,repeat=2):
            out+=pad(set() if (a,b) in near else adj[a]&adj[b],2*f,B)
        for y in Y:
            S={i%t for i in U if i in adj[y] and all((i,j) in near for j in adj[y])}
            out+=pad(S,q,L)
            for h in range(1,q+1):
                out+=bits(sum(labels[i]==h for i in adj[y]),L)
    assert len(out)==2*t*L+2*t*t*(2*f)*B+2*t*(q*L+q*L)
    return out

def dists(H,t):
    out=[]
    adj=[set() for i in range(2*t)]
    for a,b in H:
        adj[a].add(b)
        adj[b].add(a)
    for i in range(2*t):
        d=[inf]*(2*t)
        d[i]=0
        queue=[i]
        for v in queue:
            for z in adj[v]:
                if d[z]==inf:
                    d[z]=d[v]+1
                    queue.append(z)
        out.extend(d)
    return out

def check(t,f,graphs):
    groups=defaultdict(list)
    stat=Counter()
    for H in graphs:
        groups[encode(H,t,f)].append(H)
        stat['inputs']+=1
    stat['distinct_codes']=len(groups)
    stat['max_class']=max(map(len,groups.values()))
    for group in groups.values():
        if len(group)<2: continue
        stat['nontrivial_classes']+=1
        U=set.union(*group)
        for r in range(f+1):
            for F in combinations(U,r):
                failure=set(F)
                variants=[H for H in group if failure<=H]
                if not variants: continue
                distances=[dists(H-failure,t) for H in variants]
                stat['legal_fault_scenarios']+=1
                for answers in zip(*distances):
                    # The common decoder returns the largest legal distance.
                    assert max(answers)<=3*min(answers)
                    stat['checked_decoder_answers']+=1
    return dict(stat)

def all_inputs(t):
    E=list(product(range(t),range(t,2*t)))
    for n in range(len(E)+1):
        for A in combinations(E,n):
            yield set(A)

def complements(t,limit):
    E=set(product(range(t),range(t,2*t)))
    for perm in islice(permutations(range(t,2*t)),limit):
        yield E-set(enumerate(perm))

if __name__=='__main__':
    for t,f,graphs,label in [(4,1,all_inputs(4),'all K4,4 subgraphs'),
        (5,1,complements(5,120),'all K5,5 matching complements'),
        (7,2,complements(7,64),'first 64 K7,7 matching complements')]:
        stats=check(t,f,graphs)
        if t>4: assert stats['distinct_codes']==1
        print(json.dumps(dict(case=label,f=f,**stats)),flush=True)
