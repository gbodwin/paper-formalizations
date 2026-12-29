"""Full-rebuild oracle and independent record counts for Appendix A and the new three-spanner."""
from itertools import combinations
from collections import Counter,defaultdict
from random import Random
from pathlib import Path
from subprocess import check_output
stats=Counter()
def proj(g):
    return g|{(b,a) for a,b in g}
def enc(n,g):
    return sum(1<<(u*n+v) for u,v in g)
def windows(rows,k,S):
    W={}; colors=defaultdict(set); spokes=set()
    for u,row in enumerate(rows):
        for j in range(0,len(row),k):
            W[u,j//k]=x=set(row[j:j+2*k])
            if x&S:
                c=min(x&S)
                spokes.add((u,c))
                for v in x: colors[u,v].add(c)
    return W,colors,spokes

def test(n,k,d,D,mask,es):
    S={a for a in range(n) if mask>>a&1}; t=min(d,D*d//k)
    rows=[[] for _ in range(n)]
    G=set();R=set()
    for u,v in es:
        H=G^{(u,v)}
        assert len(proj(H))==2*len(H) and max(Counter(a for a,b in H).values(),default=0)<=D
        W,C,_=windows(rows,k,S)
        focus=set();instructions=1
        for a,b in [(u,v),(v,u)]:
            L=rows[a]
            if b in L:
                old=len(L)-1;idx=L.index(b)
                log=[old]+([idx,idx] if idx!=old else [])
                L[idx]=L[-1];L.pop()
                stats['swaps']+=idx!=old
            else:
                log=[len(L)];L.append(b)
            instructions+=len(log)
            for i in log:
                focus.add((a,i//k));focus.add((a,max(0,i//k-1)))
        new,col,X=windows(rows,k,S)
        visited=[(a,b) for W0 in (W,new) for a,j in focus for b in W0.get((a,j),())]
        dirty=proj(set(visited))|{(u,v)}
        postings=sum(len(y[e]) for x,y in [(G,C),(H,col)] for e in x&dirty)
        cost=12+instructions+len(focus)+len(visited)+len(dirty)+postings
        mapcost=6+2*sum(x in (u,v) for g in [G,H] for x,y in g)
        assert cost<=654*k and mapcost<=6+8*D
        G=H
        old=R.copy()
        R-={(u,v),(v,u)}
        for a in [u,v]:
            free=set(rows[a])-{y for x,y in proj(R) if x==a}
            if free and len(rows[a])-len(free)<t:R.add((a,min(free)))
        assert len(R^old)<=3 and len(proj(R))==2*len(R)
        assert max(Counter(a for a,b in R).values(),default=0)<=t
        stats['zero quota']+=t==0
        stats['reoriented']+=bool(R-G)
        stats['multiple colors']+=any(len(a)>1 for a in col.values())
        table={};keys=0
        for a,b in sorted(G):
            for c in col[a,b]:
                keys+=1<<((c*n+b)*n*n+a*n+b)
                table.setdefault((c,b),(a,b))
        A=X|set(table.values())
        assert len(A)<=n+2*len(G)//k+n*len(S) and proj(A|R)<=proj(G)
        hit=all(len(B)<=t or B&S for B in new.values())
        stats['hit' if hit else 'miss']+=1
        if hit:
            for a,b in G-proj(R):
                seen={a}
                for dist in range(1,4):
                    seen|={y for x,y in proj(A) if x in seen}
                    if b in seen:break
                assert b in seen
                stats['length three']+=dist==3
        label=[min(set(row)&S,default=n) for row in rows]
        labels=heads=pairs=0
        for c in label:labels=labels*(n+1)+c
        for a,b in G:
            heads+=1<<(label[a]*n*n+a*n+b)
            pairs+=1<<((label[b]*(n+1)+label[a])*n*n+a*n+b)
            stats['free head']+=label[b]==n
            stats['free tail']+=label[a]==n
        yield [enc(n,T) for T in [G,R,X,A]]+[keys,labels,heads,pairs,pairs,mapcost,cost]

def main():
    rng=Random(1094)
    data=[];expected=[]
    def add(n,k,d,D,mask,es):
        data.append(' '.join(map(str,[n,k,d,D,mask,*[a*n+b for a,b in es]])))
        expected.extend(test(n,k,d,D,mask,es))
    for n,k,d,D in [(5,2,1,4),(6,3,2,5),(5,4,1,2)]:
        for mask in [0,5,(1<<n)-1]:
            edges=[(u,v) if D==n-1 or v-u<=D else (v,u) for u,v in combinations(range(n),2)]
            rng.shuffle(edges);back=edges.copy();rng.shuffle(back)
            add(n,k,d,D,mask,edges+back+[rng.choice(edges) for _ in range(5)])
    # Two tail colors change pair buckets on the same head insertion and deletion.
    add(6,2,1,2,56,[(0,3),(1,4),(0,2),(1,2),(5,2),(5,2),(3,1),(3,1)])
    # A shared representative forces distance three on 1->2.
    add(5,3,1,3,24,[(0,3),(1,3),(2,4),(0,2),(1,2)])
    out=check_output(['lean','-DautoImplicit=false','-DwarningAsError=true','--run',
        str(Path(__file__).with_name('AlignCheck.lean'))],input='\n'.join(data)+'\n',text=True)
    lines=out.splitlines()
    assert len(lines)==len(expected)
    for t,(line,row) in enumerate(zip(lines,expected)):
        fields=list(map(int,line.split()))
        assert fields==row,(t,[(i,f,e) for i,(f,e) in enumerate(zip(fields,row)) if f!=e])
    assert all(stats[k]>0 for k in ['length three','swaps','free head','free tail','hit','miss','zero quota','multiple colors','reoriented'])
    print('Differential match',len(data),'streams',len(lines),'edits, 11 fields each, both charges exact')
    print(dict(sorted(stats.items())))
if __name__=='__main__':main()
