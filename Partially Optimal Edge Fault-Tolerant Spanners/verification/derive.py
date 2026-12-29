"""Rediscover the certificate from Wilson columns and formal torus weights.
This provenance check is outside the proof. The kernel checks each substitution
directly and does not rely on rank or on completeness of this search.
"""
from itertools import combinations_with_replacement, product
import binary_octagon as B
from cubic_test import read, decode

def ones(bits):
    while bits:
        t = bits & -bits
        yield t.bit_length()-1
        bits -= t

def evaluate(matrix, v):
    result = 0
    for i in ones(v):
        result ^= matrix[i]
    return result

def derive():
    _, labels, weights, packets = read()
    basis=[(i,j,k) for i,j in combinations_with_replacement(range(26),2) for k in range(26)]
    index={t:i for i,t in enumerate(basis)}
    def weight(i,j,k):
        a,b,c,d=weights[k]
        return tuple(map(sum,zip(weights[i],weights[j],(2*b,a,2*d,c))))
    degrees=[weight(*t) for t in basis]
    # Form the representation acting on columns of monomial values.
    # Its transpose acts on coefficients by polynomial substitution.
    actions=[]
    for f in B.gens:
        columns=[[i for i,y in enumerate(labels) if B.bits[y]&f(B.bits[x])] for x in labels]
        action=[]
        for i,j,k in basis:
            col=0
            for a,b,c in product(columns[i],columns[j],columns[k]):
                if i==j and b<a: continue  # only one orientation of each output pair
                if i!=j and a==b: continue  # mixed terms in squares cancel
                col ^= 1<<index[min(a,b),max(a,b),c]
            action.append(col)
        actions.append(action)
    pivots={}
    todo=[]
    def reduce(v):
        residual=0
        while v:
            i=v.bit_length()-1
            if i in pivots:
                v ^= pivots[i]
            else:
                residual |= 1<<i
                v ^= 1<<i
        return residual
    def insert(v):
        r=reduce(v)
        if r:
            pivots[r.bit_length()-1]=r
            todo.append(r)
    insert(1<<index[0,0,0])
    while todo:
        v=todo.pop()
        for m in actions:
            parts={}
            for i in ones(evaluate(m,v)):
                d=degrees[i]
                parts[d]=parts.get(d,0)|(1<<i)
            for p in parts.values():
                insert(p)
    assert len(basis)==9126 and len(pivots)==8125
    print('PASS cyclic span split by formal weights has dimension 8125 in dimension 9126')
    # Each free column defines a dual equation by reading off that bit of the residual.
    forms={i:1<<i for i in range(len(basis)) if i not in pivots}
    for i in pivots:
        for j in ones(reduce(1<<i)):
            forms[j] |= 1<<i
    assert len(forms)==len(packets)
    for (i,equation),p in zip(forms.items(),packets,strict=True):
        assert degrees[i]==p[1] and [basis[k] for k in ones(equation)]==list(map(decode,p[0]))
    for h,m in enumerate(actions):
        transpose=[0]*len(m)
        for i,col in enumerate(m):
            for j in ones(col):
                transpose[j] |= 1<<i
        for equation,p in zip(forms.values(),packets,strict=True):
            rhs=evaluate(transpose,equation)
            ids=[i for i,key in enumerate(forms) if rhs & (1<<key)]
            assert ids==p[2+h] and evaluate(list(forms.values()),sum(1<<j for j in ids))==rhs
    print('PASS recovered all 1001 equations, degrees and 4004 lists of references in order')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    derive()
