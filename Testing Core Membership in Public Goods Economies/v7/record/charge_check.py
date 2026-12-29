"""Independently reconstruct the charged example layouts, using integer arithmetic."""
import re
from pathlib import Path
def size(d,m,c):
    rank=m+2*d+2
    return 1+2*(rank**2+c*rank+2*c*rank**3)
def exchange(d,m,c):
    return (3+d+m+c + m*(d+2)*(3+2*c)
            + (1+2*d+m)*(3+2*size(d,m,c)))
def widths(n,k,b):
    g=n*(k+2)
    p=n*(k+1+n)
    e=lambda t:b+n*(b+t+1)+1
    x=size(n,g,b+e(b)+1)
    pc=2*b+e(x)+2+2*x
    w=p*(size(n*n,p,pc)+1)
    flux=w+n*(w+1)+1
    return [2*e(b)+1, b+e(b)+1, pc, x+flux+n*(flux+x+1), b+1]
f,g,p,r,v=widths(1,1,2)
_,_,p2,r2,_=widths(2,0,1)
params=[(1,1,f),(1,3,g),(1,2,p),(1,5,r),(1,2,v),(4,4,p2),(2,9,r2)]
text=Path("record/lp.log").read_text()
rows=re.findall(r"dimension (\d+), rows (\d+), charges (\d+), budget (\d+)",text)
assert len(rows)==len(params)
for row,(d,m,c) in zip(rows,params):
    charges=4*m*d+9*m+7*d+4
    assert tuple(map(int,row))==(d,m,charges,exchange(d,m,c)),(row,charges,exchange(d,m,c))
    assert charges<=12*(d+1)*(m+1)
F,G,P,R=map(lambda t:exchange(*t),params[:4])
assert list(map(int,re.findall(r"volume := (\d+)",text)))==[F+2*G+P+R,F+G]
print("PASS seven measured certificates and both controller volume totals")
