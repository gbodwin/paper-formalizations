"""Re-expand the Lean polynomials as multisets, independent of the mask implementation.
Run python3 -B verification/cubic_test.py. No Lean build, fields or word bounds required.
"""
from ast import literal_eval
from collections import Counter
from itertools import product
from pathlib import Path
import re
import binary_octagon as B

root = Path(__file__).resolve().parents[1] / 'PartialEFT'
def read():
    src = (root/'WilsonOps.lean').read_text()
    mats = [literal_eval(s) for s in re.findall(r'def (?:rho|sigma|long|short) : Op := fun j =>\s*\((\[.*?\]) : List Row\)', src, re.S)]
    pairs = re.findall(r'⟨([0-9,]+)⟩ -- ([abc]-?\d)',src)
    labels = [k for _, k in pairs]
    w = [literal_eval(s) for s, _ in pairs]
    data = (root/'Relations.lean').read_text()
    rows = [literal_eval(line.strip().replace('⟨','(').replace('⟩',')').rstrip(',').rstrip(']'))
            for line in data.splitlines() if line.startswith('  ⟨')]
    assert data.count('  emptyPacket') == 23 and len(rows) == 1001
    assert len(mats)==4 and labels == ['a-4','c-4']+[k for k in B.names if k not in ('a-4','c-4')]
    return mats, labels, w, rows

def decode(t):
    i, v = divmod(t,676)
    j, k = divmod(v,26)
    assert 0<=i<=j<26
    return (i,j,k)

def expand(row,mat):
    raw = Counter()
    for i,j,k in map(decode,row):
        for a,b,c in product(mat[i],mat[j],mat[k]):
            raw[min(a,b),max(a,b),c]+=1
    return raw

def odd(c):
    return {t for t,n in c.items() if n%2}

def check():
    mats, labels, weights, packets = read()
    for m, f in zip(mats,B.gens,strict=True):
        assert m == [[i for i,k in enumerate(labels) if f(B.bits[k]) & B.bits[y]] for y in labels]
    # Two exact integer evaluations determine linear polynomials in the twist exponent.
    for t in (2,4):
        e={'a-4':(1,0),'c-4':(0,1),'a-3':(t-1,0),'c-2':(0,t-1),
            'b-4':(t-1,t-1),'a-2':(-1,t),'b-3':(1,1-t),
            'c1':(2-t,1-t),'c-3':(t,-1),'a-1':(1-t,2-t),
            'b-2':(1-t,1),'b-1':(1,-1)}
        for name,(a,b) in list(e.items()):
            e[name[0]+str(-int(name[1:]))]=(-a,-b)
        e['a0']=e['b0']=(0,0)
        assert [(a+b*t-2-t,c+d*t-2-t) for a,b,c,d in weights] == [e[k] for k in labels]
    print('PASS four matrices match the earlier Wilson columns and all 26 diagonal weights match after scalar shift')
    pivots={}
    terms=0
    expanded=0
    for row,degree,*refs in packets:
        assert len(set(row)) == len(row)>0 and not {1,703}.intersection(row)
        terms+=len(row)
        # Independence as formal coefficient vectors, without reducing by finite-field equations.
        v=set(row)
        while v and max(v) in pivots:
            v ^= pivots[max(v)]
        assert v
        pivots[max(v)]=v
        for i,j,k in map(decode,row):
            a,b,c,d=weights[k]
            assert tuple(map(sum,zip(weights[i],weights[j],(2*b,a,2*d,c))))==degree
        for m,ids in zip(mats,refs,strict=True):
            assert ids and min(ids)>=0 and max(ids)<len(packets)
            lhs=expand(row,m)
            expanded+=sum(lhs.values())
            rhs=Counter(decode(t) for k in ids for t in packets[k][0])
            assert odd(lhs)==odd(rhs)
            # Dropping one summand must invalidate every identity.
            rhs[next(iter(rhs))]-=1
            assert odd(lhs)!=odd(rhs)
    print('PASS',len(pivots),'independent formal equations,',terms,'terms, both seed exclusions, all symbolic degrees')
    print('PASS 4004 substitutions,',expanded,'expanded monomials, 4004 single-deletion errors detected')
    anchors = [[k for i,j,k in map(decode,p[0]) if i==j==0] for p in packets[:20]]
    six = {0,1,2,10,11,19}
    assert anchors==[[i] for i in range(26) if i not in six]
    def restriction(r,S):
        return {t for t in map(decode,packets[r][0]) if set(t)<=S}
    assert restriction(5,six)=={(2,2,2)}
    w,x,b,z=19,11,10,1
    for r,expected in [(7,{(z,z,x),(z,w,z),(b,b,b),(b,x,z)}),
                       (8,{(z,w,w),(b,x,w),(x,x,x),(w,w,b)}),
                       (16,{(z,w,x),(b,b,w),(b,x,x),(w,w,z)})]:
        assert restriction(r,six-{2})==expected
    print('PASS 20 anchor eliminations, sixth coordinate removed, exceptional branch and two chart identities')
    shear = [[j] for j in range(26)]
    shear[labels.index('b1')].append(1)
    # A stays A, C becomes C+b1. Evaluate the purported pullback at the seed.
    bad=[r for r,p in enumerate(packets) if (0,0,1) in odd(expand(p[0],shear))]
    assert bad
    print('PASS spurious apex-fixing shear rejected by rows',bad)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check()
