"""Independent finite review of roles, the one-copy explanation and the Chomp split."""
from functools import cache
from itertools import product
import hashlib,sys,json,zipfile,pathlib
if not __debug__:raise SystemExit("Enable Python assertions")
P=pathlib.Path
base=P(__file__).resolve().parent/'StrategyStealing-1911.06907v1-SingleTape-Lean.zip'
assert hashlib.sha256(base.read_bytes()).hexdigest()=='a57503204f09a01c90e1d072e4f2fdc1d7b20f1fcde426955ced70265ba7db36'
if len(sys.argv)>1:
 with zipfile.ZipFile(base) as z:
  pin=json.loads(z.read('StrategyStealing-v1-single-tape/Source-pin.json'))
 data=P(sys.argv[1]).read_bytes()
 assert hashlib.sha256(data).hexdigest()==pin['sha256']
 lines=data.split(b'\n')[:-1]
 assert len(lines)==422
 for key,h in pin['range_sha256'].items():
  a,b=map(int,key.split('–'))
  assert hashlib.sha256(b''.join(s+b'\n' for s in lines[a:b+1])).hexdigest()==h
 for i,t in [(72,'for any combinatorial game'),(75,'determining the winner'),(83,'second player has a winning strategy'),(142,'not in NP'),(217,'either'),(358,'game tree is equal')]:
  assert t in lines[i].decode(),i
 print('Pinned v1 and eight ranges agree. Role, verifier, token and tree-value passages located.')
def score(g,s=1):
 if type(g)==int:return g
 return s*max(s*score(c,-s) for c in g)
def rev(g):return -g if type(g)==int else tuple(map(rev,g))
def size(g):return 1 if type(g)==int else 1+sum(map(size,g))
leaves=[-1,0,1]
trees=leaves
for _ in range(2):trees=leaves+[g for k in (1,2) for g in product(trees,repeat=k)]
for t in trees:
 wrapped=((t,),rev(t))
 assert size(wrapped)==2*size(t)+2 and score(wrapped)==abs(score(t))
 assert [i for i,c in enumerate(wrapped) if score(c,-1)>0]=={1:[0],-1:[1],0:[]}[score(t)]
assert score((0,(1,-1)))==0
print(len(trees),'trees independently scored by minimax including',sum(score(t)==0 for t in trees),'draws')
# Test all monotone complementary goal pairs through three free cells.
count=0
for n in range(4):
 allcells=(1<<n)-1
 for table in range(1<<(1<<n)):
  R=lambda h:bool((table>>h)&1)
  B=lambda h:not R(allcells^h)
  if any(R(h) and not R(h|1<<i) for h in range(1<<n) for i in range(n)):continue
  def won(h):
   tag=h>>n
   return tag==3 or tag==1 and R(h&allcells) or tag==2 and B(h&allcells)
  @cache
  def can(a,b,tag): # current mover's chances, tag=0 for the target
   f,g={1:(R,B),2:(B,R),0:(won,won)}[tag]
   if g(b):return False
   if f(a):return True
   return any(not can(b,a|1<<i,3-tag if tag else 0) for i in range(n if tag else n+2) if not ((a|b)>>i&1))
  for tag in (1,2):
   assert (not can(0,tag<<n,0))==can(0,0,tag)
  count+=1
print(count,'monotone dual goal pairs checked for both one-copy token openings')
@cache
def winning(rows):
 return [(i,j) for i,l in enumerate(rows) for j in range(l) if not winning(cut(rows,i,j))]
def cut(rows,i,j):return tuple(min(l,j) if a<=i else l for a,l in enumerate(rows))
for m,n in product(range(1,9),repeat=2):
 rows=(n,)*(m-1)+(n-1,)
 if (m,n)==(1,1):assert not winning(rows);continue
 left=winning(cut(rows,0,0))
 assert ((0,0) in winning(rows))== (not left)
 assert set(winning(rows))-{(0,0)}==set(left)
print('Chomp 1–8 on both axes. Both branches verified on 63 rectangles plus the poison-only exception.')
