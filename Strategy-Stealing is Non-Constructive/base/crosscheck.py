"""Recompute answers directly from Lean-emitted words. No use of proof definitions."""
if not __debug__: raise SystemExit('Enable Python assertions')
import json,sys
from functools import cache
from itertools import product
from collections import Counter
C=Counter()

def solve(a,b,red,blue,turn,allbits):
    @cache
    def search(x,y,t):
        if red(x): return True
        if blue(y): return False
        rest=[1<<i for i in range(allbits.bit_length()) if (allbits & ~(x|y))>>i&1]
        assert rest
        if t: return any(search(x|m,y,False) for m in rest)
        return all(search(x,y|m,True) for m in rest)
    return search(a,b,turn)

def checkhex(n,d,stream):
    v=iter(stream)
    def read_id():
        x=next(v)
        if x in (0,1): return (x,)
        assert x==2
        return x,next(v),next(v),next(v)
    def reg(): return tuple(next(v) for _ in range(4))
    def expr():
        a=next(v)
        if a in (0,1):
            f,g=expr(),expr()
            return (lambda S,R:f(S,R) and g(S,R)) if a==0 else (lambda S,R:f(S,R) or g(S,R))
        if a==2:
            b=next(v)
            assert b in (0,1)
            return lambda S,R:bool(b)
        if a==3:
            j=reg()
            return lambda S,R:R.get(j,False)
        assert a==4
        i=ids.index(read_id())
        return lambda S,R:bool(S>>i&1)
    ids=[]
    a=next(v)
    while a==8:
        ids.append(read_id())
        a=next(v)
    assert ids==[(1,),(0,)]+[(2,k,i//n,i%n) for k in (0,1) for i,x in enumerate(d) if x==0]
    def circuit(a):
        stages=[]
        while a==6:
            L={}
            a=next(v)
            while a==5:
                j=reg()
                assert j not in L
                L[j]=expr()
                a=next(v)
            assert a==7 and len(L)==4*n*n
            stages.append(L)
            a=next(v)
        assert a==9 and len(stages)==n*n
        z=expr()
        @cache
        def win(S):
            R={}
            for L in stages:
                R={j:f(S,R) for j,f in L.items()}
            return z(S,R)
        return win
    A=circuit(a)
    B=circuit(next(v))
    assert next(v,None) is None
    def path(S,t):
        todo=[(i//n,i%n) for i in range(n*n) if S>>i&1 and (i//n,i%n)[t]==0]
        seen=set(todo)
        for i,j in todo:
            if (i,j)[t]==n-1: return True
            for di,dj in ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)):
                p,q=i+di,j+dj
                if (p,q) not in seen and 0<=p<n and 0<=q<n and S>>(p*n+q)&1:
                    todo.append((p,q))
                    seen.add((p,q))
        return False
    X,Y=[sum(1<<i for i,c in enumerate(d) if c==z) for z in (1,2)]
    source=solve(X,Y,lambda s:path(s,0),lambda s:path(s,1),True,(1<<(n*n))-1)
    full=(1<<len(ids))-1
    for S in range(full+1):
        U=[sum(1<<(i*n+j) for l,(_,t,i,j) in enumerate(ids[2:],2) if t==k and S>>l&1) for k in (0,1)]
        expected=bool((S&3)==3 or (S&1 and any(path(X|u,0) for u in U)) or
                      (S&2 and all(path(Y|u,1) for u in U)))
        assert A(S)==B(S)==expected and A(S)!=B(full^S)
        C['hands']+=1
    wins=[i for i in range(len(ids)) if solve(1<<i,0,A,B,False,full)]
    assert wins and all((i!=1)==source for i in wins)
    assert wins==([0] if source else [1])
    if source:
        for i in range(1,len(ids)):
            assert not A(1<<i) and not solve(1<<i,1,A,B,True,full)
            C['redReply']+=1
    else:
        for i in range(len(ids)):
            if i!=1:
                assert not A(1<<i) and not solve(1<<i,2,A,B,True,full)
                C['blueReply']+=1
    C['hex']+=1
    C['hexMoves']+=len(ids)
    C['hexWinningMoves']+=len(wins)

def checkposet(n,d,stream):
    assert stream==[n+1]+[1]*(n+1)+sum(([0]+d[i*n:i*n+n] for i in range(n)),[])
    C['matrix']+=1
    D=lambda i,j:d[i*n+j]
    if not all(D(i,i) for i in range(n)): return
    if any(i!=j and D(i,j) and D(j,i) for i,j in product(range(n),repeat=2)): return
    if any(D(i,j) and D(j,k) and not D(i,k) for i,j,k in product(range(n),repeat=3)): return
    def moves(m,table):
        @cache
        def good(A):
            return [i for i in A if not good(tuple(j for j in A if not table[j*m+i]))]
        return good(tuple(range(m)))
    source=bool(moves(n,d))
    wins=moves(n+1,stream[1:])
    assert wins and all((i!=0)==source for i in wins)
    assert wins==([i+1 for i in moves(n,d)] or [0])
    C['orders']+=1
    C['orderMoves']+=n+1


def audit_truth(n,a,b,choice):
    def reaches(t,U):
        return any((t>>Y)&1 and U&Y==Y for Y in range(1<<n))
    @cache
    def play(U,V,t):
        if reaches(a,U): return 1
        if reaches(b,V): return -1
        if U|V==(1<<n)-1: return 0
        return (max if t else min)(
           play(U|(t<<i),V|((not t)<<i),not t) for i in range(n) if not (U|V)>>i&1)
    options=[play(1<<i,0,False) for i in range(n)]
    assert 0<=choice<n and options[choice]==max(options)
    C['opt'+str(options[choice])]+=1

def audit_six(lean_result):
    F=["01","23","245","124","125","145","035","034"]
    G=["03","12","145","134","135","345","025","024"]
    convert=lambda e:frozenset(map(int,e))
    A,B=[list(map(convert,f)) for f in (F,G)]
    p=(0,3,1,2,4,5)
    assert set(frozenset(p[i] for i in e) for e in A)==set(B)
    assert set(frozenset(p[i] for i in e) for e in B)!=set(A)
    wins=lambda X,U:any(e<=U for e in X)
    board=frozenset(range(6))
    for mask in range(64):
        U=frozenset(i for i in board if mask>>i&1)
        assert wins(A,U) or wins(B,board-U)
        C['sixPartitions']+=1
    @cache
    def outcome(U,V,t):
        if wins(A,U): return 1
        if wins(B,V): return -1
        assert U|V!=board
        return (max if t else min)(
            outcome(U|{i},V,False) if t else outcome(U,V|{i},True)
            for i in board-U-V)
    # A separate policy certificate with no appeal to optimal play.
    for x,(y,z,w) in enumerate([(1,2,3),(0,3,2),(3,0,1),(2,1,0),(0,3,2),(0,3,2)]):
        assert wins(B,{y,z}) and not wins(B,{y})
        for a in board-{x,y}:
            assert not wins(A,{x,a})
            if a!=z:
                C['pairWins']+=1
                continue
            for b in board-{x,y,z,w}:
                assert not wins(A,{x,z,b}) and wins(B,board-{x,z,b})
                C['finalWins']+=1
    assert C['pairWins']==18 and C['finalWins']==12
    replies=[]
    for x in range(6):
        replies.append([y for y in range(6) if x!=y and
          outcome(frozenset([x]),frozenset([y]),True)==-1])
    assert replies==[[1],[0],[3],[2],[0,3],[0,3]]
    assert outcome(frozenset(),frozenset(),True)==-1 and lean_result==1
    print("Six-cell witness, winning replies to 0 through 5",replies)

for line in sys.stdin:
    fields=json.loads(line)
    if fields[1]==4:
        audit_truth(fields[0],*fields[2:])
        continue
    if fields[1]==5:
        audit_six(fields[2])
        continue
    n,b,k,cost,bound,*s=fields
    assert len(s)<=cost<=bound
    d=[k//b**i%b for i in range(n*n)]
    (checkposet if b==2 else checkhex)(n,d,s)
assert C['orders']==24 and C['hex']==84 and C['matrix']==531
assert C['sixPartitions']==64 and C['opt1']+C['opt0']+C['opt-1']==576
print('Independent finite checks passed',dict(C))

# Separate flood fill for every full two-coloring of a square up to side four.
def exhaustive(n):
    N=n*n
    row=(1<<n)-1
    left=sum(1<<(i*n) for i in range(n))
    right=left<<(n-1)
    full=(1<<N)-1
    def crossed(s,front,end):
        a=front&s
        while a:
            old=a
            a |= s&((a<<n)|(a>>n)|((a&~left)>>1)|((a&~right)<<1)|
                    ((a&~left)<<(n-1))|((a&~right)>>(n-1)))
            if a==old:break
        return bool(a&end)
    for red in range(full+1):
        assert crossed(red,row,row<<(N-n))!=crossed(full^red,left,right)
    return full+1
assert sum(exhaustive(n) for n in range(1,5))==66066
print('Passed 66066 full-coloring Hex checks')
