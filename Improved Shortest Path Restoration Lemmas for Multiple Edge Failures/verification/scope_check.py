"""Independent finite check of pp. 4 and 16 with unit weights."""
from collections import deque
from itertools import combinations
P = 'xacdy'
edges = list(zip(P, P[1:])) + [('x','u'),('u','y'),('u','v'),('v','y')]
V = sorted({v for e in edges for v in e})
F = {('u','y'), ('u','v')}
e = ('x','u')
b = ('u','y')
def distance(x, y, fails=()):
    todo = deque([(x,0)])
    seen = {x}
    while todo:
        z,d = todo.popleft()
        if z == y: return d
        for a in edges:
            if a in fails or z not in a: continue
            w = a[1] if z == a[0] else a[0]
            if w not in seen:
                seen.add(w)
                todo.append((w,d+1))
    return float('inf')
assert distance('x','y',F) == distance('x','y',{e}) == len(P)-1 == 4
for count in [0,1]:
    for D in combinations(F,count):
        print('delete',D,'distance',distance('x','y',D))
        assert distance('x','y',D) < 4
assert e[0]=='x' and e[1]==b[0] and b[1]=='y' and e not in F and b in F
assert distance('x','y') == 2
terms = [distance('x',r,F)+distance(s,t)+distance(w,'y')+2
          for r,s in [b,b[::-1]] for t,w in [e,e[::-1]]]
print('printed four lengths',terms)
assert min(terms)>=4
print('PASS length-4 original survives both deletions, strict length-2 shortcut e then b, printed minimum',min(terms))
