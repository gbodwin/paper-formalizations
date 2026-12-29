"""Independent distance oracle for the output emitted by Cases.lean."""
import ast,itertools,subprocess
def distances(E,x):
    d=[[0 if i==j else 1 if (i,j) in E and x not in (i,j) else 99 for j in range(4)] for i in range(4)]
    for k,i,j in itertools.product(range(4),repeat=3):
        d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    return d
def graphs(mask,dag):
    E={e for i,e in enumerate(itertools.combinations(range(4),2)) if mask & (1<<i)}
    return E if dag else E|{(v,u) for u,v in E}
def main():
    raw=subprocess.check_output(['lean','--run','verification/Cases.lean'],text=True)
    seen=set()
    checked=0
    for l in raw.splitlines():
        kind,num,*fields=l.split('|')
        dag=kind=='true'
        S,T,D,O=map(ast.literal_eval,fields)
        E=graphs(int(num),dag)
        H=set(O)
        assert H<=E and len(set(D))==len(D)
        assert set(D)<=H
        assert H==(set(D) if dag else set(D)|{(v,u) for u,v in D})
        assert (kind,num,tuple(S),tuple(T)) not in seen
        seen.add((kind,num,tuple(S),tuple(T)))
        if not S: assert not H
        for x in [None,0,1,2,3]:
            a,b=distances(E,x),distances(H,x)
            for s,t in itertools.product(S,T):
                assert a[s][t]==b[s][t], (l,x,s,t)
                checked+=1
    assert len(seen)==512 and checked==5760
    print(f'PASS {len(seen)} computed matrices, {checked} distance comparisons against Floyd-Warshall')
if __name__=='__main__':main()
