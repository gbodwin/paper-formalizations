"""Source dependency audit and finite checks independent of the Lean implementation."""
from pathlib import Path
from math import isqrt, log, ceil
from itertools import combinations, product, islice
from collections import Counter
import re

def dependency_check():
    files = {p.stem:p.read_text() for p in Path('.').glob('*.lean')}
    logtext = Path('replay.txt').read_text()
    replays = re.findall('^replaying (.+)$',logtext,re.M)
    assert sorted(replays)==sorted(files)
    assert not re.search(r'\b(sorryAx|sorry|admit|axiom|unsafe|native_decide)\b', '\n'.join(files.values()))
    assert not re.search('sorryAx|error:|warning:', logtext)
    names = set()
    for source in files.values():
        ns, = re.findall(r'^namespace ([\w.]+)',source,re.M)
        names.update(ns+'.'+name for name in re.findall(r'^theorem ([^\s(:{]+)',source,re.M))
    printed = set(re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",logtext,re.M))
    assert printed==names, (names-printed,printed-names)
    print(len(names),'theorem reports checked')
    for ax in re.findall(r'depends on axioms: \[(.*?)\]',logtext):
        assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    def imports(name):
        direct=set(re.findall(r'^import (\w+)',files[name],re.M)) & files.keys()
        return direct.union(*(imports(dep) for dep in direct))
    for name in ('Results','Corollary','Attainment','Layers','Appendix','Repair','LocalRepair','Multipliers'):
        deps=imports(name)
        assert not deps & {'Cited','Scope','Intersections','Critical'}
        print(name,'imports',', '.join(sorted(deps)))
    print(len(files),'modules match stored replay, no placeholder tokens or unexpected printed axioms')

def check_repair(n,p):
    t=ceil(log(n))
    a=isqrt(p*t)+1
    b=p//a+1
    k=(n//(32*a)).bit_length()-1
    assert k>=0
    L=2**k
    assert (L+1)*16*a<=n and 32*a*L<=n<64*a*L
    assert b*n<=n+64*L*p and (p<t or b*n<=192*L*p)
    vertices=Counter()
    pair=Counter()
    ends=set()
    for j,i in islice(product(range(b),range(a)),p):
        d=8*j
        x=i
        path=[(0,x)]
        for step in range(L):
            rev=int(f'{step:0{k}b}'[::-1],2)
            x+=(d+rev)//L
            assert x<16*a
            path.append((step+1,x))
        assert x==i+d
        ends.add((i,x))
        vertices.update(path)
        pair.update(combinations(path,2))
    assert len(ends)==p and max(vertices.values())<=b
    charge=max(m*(v[0]-u[0]) for (u,v),m in pair.items())
    assert charge<=L
    print('repair',n,p,'layers',L+1,'peak vertex load',max(vertices.values()),'pair charge',charge)

dependency_check()
for n,p in [(4096,1),(12000,5),(32768,500),(65536,5000),(4096,1200)]:
    check_repair(n,p)
