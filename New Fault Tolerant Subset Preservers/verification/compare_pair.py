"""Independent unit-distance checks of each returned singleton preserver."""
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
    lines=subprocess.check_output(['lean','--run','verification/PairCases.lean'],text=True)
    seen=set()
    tests=miss=0
    for line in lines.splitlines():
        mask,s,t,D=map(ast.literal_eval,line.split('|'))
        E={a for i,a in enumerate(slots) if (mask>>i)&1}
        assert len(set(D))==len(D) and set(D)<=E and len(D)**3<=136**3*4**4
        seen.add((mask,s,t))
        for f in [None,*V,*itertools.product(V,repeat=2)]:
            a=bfs(E,s,t,f)
            b=bfs(D,s,t,f)
            assert a==b,(line,f,a,b)
            tests+=1
            miss+=int(a is None)
    assert seen=={(m,s,t) for m in range(256) for s,t in [(0,3),(3,0),(1,1)]}
    assert tests==16128
    print(f'PASS {len(seen)} singleton outputs, {tests} comparisons against BFS including {miss} unreachable')
if __name__=='__main__':main()
