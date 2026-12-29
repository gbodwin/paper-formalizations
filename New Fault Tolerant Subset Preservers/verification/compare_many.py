"""Independent unit-distance checks of each returned multi-target preserver."""
import ast,itertools,subprocess,collections
V=range(4)
slots=[(0,1),(1,2),(2,0),(0,2),(1,3),(2,3),(3,1),(1,1)]
def bfs(E,s,t,f):
    todo=collections.deque([s])
    dist={s:0}
    while todo:
        u=todo.popleft()
        for i,j in E:
            if i==u and f not in (i,j,(i,j)) and j not in dist:
                dist[j]=dist[i]+1
                todo.append(j)
    return dist.get(t)
def main():
    lines=subprocess.check_output(['lean','--run','verification/ManyCases.lean'],text=True)
    seen=set()
    tests=miss=0
    for line in lines.splitlines():
        mask,s,S,D=map(ast.literal_eval,line.split('|'))
        E={a for i,a in enumerate(slots) if (mask>>i)&1}
        assert len(set(D))==len(D) and set(D)<=E and len(D)**6<=(2784*(4).bit_length())**6*4**8*len(S)**5
        seen.add((mask,s,tuple(S)))
        for t in S:
            for f in [None,*V,*itertools.product(V,repeat=2)]:
                a=bfs(E,s,t,f)
                b=bfs(D,s,t,f)
                assert a==b,(line,t,f,a,b)
                tests+=1
                miss+=int(a is None)
    assert seen=={(m,s,t) for m in range(256) for s,t in [(0,(1,2,3)),(3,(0,3)),(1,())]}
    assert tests==26880
    print(f'PASS {len(seen)} multi-target outputs, {tests} comparisons against BFS including {miss} unreachable')
if __name__=='__main__':main()
