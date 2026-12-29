"""Independent rational examples from raw winner and loser payments.
These are falsification checks, separate from the universally quantified Lean proofs.
"""
from fractions import Fraction as F
from itertools import product

half=F(1,2)
quarter=F(1,4)
def check(v):
    if not v: raise RuntimeError('countercheck failed')
def clamp(x,c): return max(-c,min(x,c))
def raw(skill,stake=lambda x,y:1):
    def payment(x,y): return stake(x,y)*skill(y,x)
    def gain(x,u,y,v): return payment(x,y)*skill(u,v)-payment(y,x)*skill(v,u)
    return payment,gain
def spread(x,y): return half+clamp(F(x,1600),quarter)-clamp(F(y,1600),quarter)
def cap(x,y): return half+clamp(x-y,quarter)
a,g=raw(spread)
ratings=range(-500,501,50)
for x,y in product(ratings,repeat=2):
    check(0<=spread(x,y)<=1 and spread(x,y)+spread(y,x)==1)
    check(a(x,y)>=0 and a(x,y)+a(y,x)==1 and g(x,x,y,y)==0)
    for u in ratings: check(g(x,u,y,y)==g(x,u,0,0))
for x in range(-400,1): check(spread(x+400,x)==3*quarter)
check(spread(400,-400)==1 and 350-(-350)>600)
print('PASS spread model, raw OI and all 401 integer calibrations')
a,g=raw(cap)
check(g(0,1,0,0)==quarter and g(0,1,-1,-1)==0)
check(cap(half,0)-half!=half and cap(1,0)-half==quarter)
check(1-a(1,0)!=a(1,0) and 1-a(0,1)==a(1,0))
t=F(1,16)
check(cap(0,t)!=cap(0,t)-cap(t,0)+half)
check(cap(0,t)==cap(t,t)-cap(t,0)+half)
print('PASS plateau, gain difference, swapped deposits and Theorem 5 typo')
for base in (2,3):
    for radius in (1,3,100):
        def logistic(x,y):
            return 1/(1+F(base)**clamp(y-x,radius))
        a,g=raw(logistic)
        for x,u in product(range(-6,7,2),repeat=2):
            m=(x+u)//2
            peak=abs(g(x,u,m,m))
            for y in range(-10,11):
                check(peak>=abs(g(x,u,y,y)))
print('PASS absolute raw Elo gain, 6174 exact comparisons, including ties and both tails')
a,g=raw(logistic,lambda x,y: 2/(logistic(2,0)-half) if x==y else 1)
check(abs(g(0,2,1,1))<abs(g(0,2,0,0))==2)
print('PASS variable-stake logistic example')
