"""Independent Floyd–Warshall oracle for Cycles.lean, with all ordered arc faults."""
import ast, itertools, subprocess, math
V=range(4)
arcs=[(0,1),(1,2),(2,0),(1,3),(2,3),(0,3)]
def weight(i,j,p):
    if j==3: return [9,5,1][i]
    return [0,1,i+1][p]
def row(G,root,p,f):
    d=[[0 if i==j else math.inf for j in V] for i in V]
    for i,j in G:
        if f in (i,j,(i,j)):continue
        d[i][j]=weight(i,j,p)
    for k,i,j in itertools.product(V,repeat=3):
        d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return d[root]
def main():
    seen=set()
    tests=miss=cyclic=zero=0
    for line in subprocess.check_output(['lean','--run','verification/Cycles.lean'],text=True).splitlines():
        pr,ms,rt,out=line.split('|')
        p,mask,s=map(int,[pr,ms,rt])
        seen.add((p,mask,s))
        E={a for i,a in enumerate(arcs) if (mask>>i)&1}
        D=ast.literal_eval(out)
        assert len(D)==len(set(D)) and set(D)<=E
        if mask&7==7:
            cyclic+=1
            zero+=int(p==0)
        for f in [None,*V,*itertools.product(V,repeat=2)]:
            a=row(E,s,p,f)
            b=row(D,s,p,f)
            assert a==b,(line,f,a,b)
            tests+=len(a)
            miss+=a.count(math.inf)
    assert seen==set(itertools.product(range(3),range(64),[0,2]))
    assert tests==32256 and cyclic==48 and zero==16
    print(f'PASS {len(seen)} directed outputs, {cyclic} cyclic including {zero} zero-cost cycles, {tests} comparisons including {miss} unreachable')
if __name__=='__main__':main()
