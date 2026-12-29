"""Recompute prefixes, banks, windows and spanners independently on small streams."""
from collections import defaultdict,Counter
from itertools import combinations
from random import Random
from pathlib import Path
from subprocess import check_output

rng=Random(198701)
stats=Counter()
def toggle(rows,e):
    for i,j in [e,e[::-1]]:
        if j in rows[i]:
            row=rows[i]; row[row.index(j)]=row[-1]; row.pop()
        else: rows[i].append(j)
def prefix(g,n,k):
    return {(x,y) for x in range(n) for y in sorted(v for u,v in g if u==x)[:k]}
def oracle(n,k,a,es):
    S={v for v in range(n) if a>>v&1}
    def enc(g): return sum(1<<(x*n+y) for x,y in g)
    def blank():return [[] for _ in range(n)]
    rows=blank(); build=blank()
    G=set(); F=set(); R=set(); seq=[]; debt=[]; C=set()
    M=N=clock=0
    for e in es:
        G.symmetric_difference_update([e])
        P=prefix(G,n,k)
        old=F;F=G-P
        B=P|prefix({(y,x) for x,y in F},n,k)
        assert len(old^F)<=1 and len(B^R)<=4
        R=B
        if old!=F:
            f,=old^F
            toggle(rows,f)
            if f in F:seq.insert(0,f)
            else:
                seq.remove(f)
                if f in debt:
                    stats['deleted before copy']+=1
                    debt.remove(f)
            nxt=F-set(debt[8:])
            for t in ([f] if f in C^nxt else [])+debt[:8]:toggle(build,t)
            C=nxt;debt=debt[8:]
            stats['carry']+=bool(debt)
            clock+=1
            if clock>=N//8+1:
                assert not debt and C==F
                stats['promotions']+=1
                M,N,clock=N,len(F),0
                rows=build;build=blank();C=set();debt=seq[:]
        K=k+1+M//n
        D=max(Counter(x for x,y in G).values(),default=0)
        assert not F or K<=5*D
        book={(x,frozenset(y for u,y in G if x==u)) for x in range(n)}
        for x,r in enumerate(rows):
            assert set(r)=={y for y in range(n) if (x,y) in F or (y,x) in F}
            for j in range(0,len(r)+1,K):book.add((x,frozenset(r[j:j+2*K])))
        X=set();color=defaultdict(set);hit=True
        for u,row in book:
            if S&row:
                c=min(S&row);X.add((u,c))
                for v in row:color[u,v].add(c)
            elif len(row)>k:hit=False
        stats['hit' if hit else 'miss']+=1
        for length in [3,5]:
            tab={}
            for u,v in sorted(F):
                for i in color[u,v]:
                    for j in ([v] if length==3 else color[v,u]):
                        tab.setdefault((i,j),(u,v))
            H=X|set(tab.values())
            assert all(t in G or t[::-1] in G for t in H)
            assert len(book)<=10*n and len(H)<=10*n+len(S)*(n if length==3 else len(S))
            if hit:
                for u,v in G-R-{t[::-1] for t in R}:
                    stats['unpaid paths']+=1
                    seen={u}
                    for _ in range(length):seen|={y for x,y in H|{t[::-1] for t in H} if x in seen}
                    assert v in seen
        code=sum(1<<(u*(1<<n)+sum(1<<v for v in row)) for u,row in book)
        yield [enc(P),enc(F),enc(R),enc(F),enc(C),enc(debt),K,len(book),enc(X),code]

data=[];expected=[]
for n in [5,7,9]:
    for k in [1,2]:
        for mask in [0,19,(1<<n)-1]:
            g=[t if rng.randrange(2) else t[::-1] for t in combinations(range(n),2)]
            rng.shuffle(g)
            es=g+[rng.choice(g) for _ in range(18)]+list(reversed(g))
            data.append(' '.join(map(str,[n,k,mask]+[u*n+v for u,v in es])))
            expected.extend(oracle(n,k,mask,es))
out=check_output(['lean','-DautoImplicit=false','-DwarningAsError=true','--run',
    str(Path(__file__).with_name('DensityCheck.lean'))],input='\n'.join(data)+'\n',text=True).splitlines()
assert len(out)==len(expected)
for i,(a,b) in enumerate(zip(out,expected)):
    row=list(map(int,a.split()))
    assert row==b,(i,[j for j in range(len(b)) if row[j]!=b[j]])
assert all(stats[t] for t in ['hit','miss','unpaid paths','carry','deleted before copy','promotions'])
print('Density match',len(data),'streams',len(expected),'edits, 10 fields each',dict(stats))
