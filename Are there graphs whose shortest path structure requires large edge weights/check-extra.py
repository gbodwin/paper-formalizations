"""Executable check independent of the Bellman labels in Split.lean.
Uses the unreflected v4 labels. Does not certify any infinite family."""
from heapq import heappop, heappush
from pathlib import Path
from itertools import product
import re,csv,subprocess,tarfile,hashlib
root=Path(__file__).resolve().parent
def verify():
    pdf=(root/'2308.13054v4.pdf').read_bytes()
    assert hashlib.sha256(pdf).hexdigest()=='2e86a5665a8cf48dbabda05bb0997d96d4f9d2fba6474dab5eee804b76fcd632'
    pages=subprocess.check_output(['pdftotext','-layout','-','-'],input=pdf).decode().split('\f')
    files={p.name:p.read_text() for p in (root/'supplement').glob('*.lean')}
    files.update({p.name:p.read_text() for p in root.glob('*.lean')})
    rows=list(csv.DictReader((root/'additional-map.csv').open()))
    for r in rows:
        p,i,j=map(int,r['PDF'].replace('-',':').split(':'))
        assert 1<=i<=j<=len(pages[p-1].splitlines())
        for token in r['Lean'].split():
            module,decl=token.split('.',1)
            assert re.search('^(theorem|def|abbrev|structure) '+re.escape(decl)+r'\b',files[module+'.lean'],re.M),token
    print(len(rows),'additional map rows. PDF bounds and names verified.')
verify()
def dijkstra(edges,s):
    # All predecessor sets, including ties.
    d={s:0}
    prev={s:set()}
    heap=[(0,s)]
    while heap:
        dis,x=heappop(heap)
        if dis!=d[x]:continue
        for y,cost in edges[x]:
            z=dis+cost
            if y not in d or z<d[y]:
                d[y]=z
                prev[y]={x}
                heappush(heap,(z,y))
            elif z==d[y]:
                prev[y].add(x)
    return d,prev
def make(n,fast):
    arcs={}
    for i,j in product(range(n+1),range(3)):
        arcs[i,j]=[((i,(j+(-1)**i)%3),2**(n-i) if fast else n-i+1)]
        if i<n: arcs[i,j].append(((i+1,j),1))
    return arcs
count=0
for n in list(range(13))+[20,50,100]:
    g=make(n,True)
    h=make(n,False)
    for x in g:
        dg,pg=dijkstra(g,x)
        dh,ph=dijkstra(h,x)
        assert dg.keys()==dh.keys()
        for y in dg:
            assert ph[y]<=pg[y]
            count+=1
        i,j=x
        if i<n:
            k=(j+(-1)**i)%3
            y=(i+1,k)
            assert dg[y]==1+2*2**(n-i-1)
            assert (i,k) in pg[y] and (i+1,(j-(-1)**i)%3) in pg[y]
            if n-i>=2:
                assert ph[y] == {(i,k)}
print(count,'reachable ordered pairs including ties across 16 unreflected graphs.')
print('PASS supplementary checks')
