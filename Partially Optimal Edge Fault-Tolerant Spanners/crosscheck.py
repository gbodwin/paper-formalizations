"""Independently test actual Lean outputs against all-pairs shortest distances."""
import ast, itertools, sys
from pathlib import Path
edges = [(0,1),(1,3),(0,2),(2,3),(0,3)]
def distances(D,W):
    d=[[float('inf') if i!=j else 0 for j in range(4)] for i in range(4)]
    for e in D:
        x,y=edges[e]
        d[x][y]=d[y][x]=W[e]
    for b,a,c in itertools.product(range(4),repeat=3):
        d[a][c]=min(d[a][c],d[a][b]+d[b][c])
    return d
cases=set()
checks=0
for line in Path(sys.argv[1]).read_text().splitlines():
    mask,k,f,out,calls,visits=ast.literal_eval(line)
    H=set(out)
    D={i for i in range(5) if mask & (1<<i)}
    assert H <= D and calls <= len(D)**2 and visits <= len(D)**2 * 4**3 * (1+len(D))
    if mask==31 and k==2:
        if f==1: assert H=={0,1,2,3} and calls==7
        if f==2: assert H==D
    for num in range(min(f,len(D))+1):
        for faults in itertools.combinations(D,num):
            F=set(faults)
            for W in ([1]*5,[0]*5,[0,0,1,1,4],[1,2,3,4,5]):
                g=distances(D-F,W)
                h=distances(H-F,W)
                assert all(h[i][j] <= (2*k-1)*g[i][j] for i in range(4) for j in range(4))
                checks+=1
    cases.add((mask,k,f))
assert len(cases)==640
print('PASS',len(cases),'Lean runs,',checks,'fault and weight combinations, all 16 ordered pairs')
