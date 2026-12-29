import Machine
namespace ShortcutRAM
open E Cmd
infixr:60 " >>ₛ " => Cmd.seq
infix:50 " =ₛ " => E.bin Op.eq
infix:50 " <ₛ " => E.bin Op.lt
def N : E := .size
def r (i : Nat) := atWord 0 (.lit i)
def put (i : Nat) (x : E) := store 0 (.lit i) x
def up (i : Nat) := put i (r i + 1)
def doFor (i f : Nat) (len : E) (body : E → Cmd) := loop i f len (body (r i))
def each (i : Nat) (body : E → Cmd) := doFor i 1 N body
def ix (x y : E) := x*N+y
def edge (x y : E) := atWord 1 (ix x y)
def reach (x y : E) := atWord 2 (ix x y)
def top (i : E) := atWord 3 i
def width := r 1
def cutoff := r 2
def least := E.bin Op.small
def most := E.bin Op.big

/-- Original labels retained, top is ordered by (ancestor count, label). -/
def prepare : Cmd :=
  (each 3 fun i =>
    let a := i+1
    guard (a*a*a <ₛ 8*N*N+1) (put 1 a) >>ₛ
    guard (a*a*a <ₛ N+1) (put 2 a) >>ₛ
    each 4 fun j => store 2 (ix i j) (edge i j + (i =ₛ j))) >>ₛ
  (each 3 fun k => each 4 fun i => guard (reach i k) (
    each 5 fun j => guard (reach k j) (store 2 (ix i j) 1))) >>ₛ
  (each 3 fun i =>
    put 6 0 >>ₛ (each 4 fun j => guard (reach j i) (up 6)) >>ₛ store 4 i (r 6)) >>ₛ
  (each 3 fun i =>
    put 6 0 >>ₛ (each 4 fun j =>
      guard (atWord 4 j <ₛ atWord 4 i) (up 6) >>ₛ
      guard ((atWord 4 j =ₛ atWord 4 i)*(j <ₛ i)) (up 6)) >>ₛ
    store 3 (r 6) i)

/-- Source 0, sink 1, then groups entry, bypass, mark, exit. -/
def nodes := 4*N+2
def arc (x y : E) := x*nodes+y
def cap (x y : E) := atWord 5 (arc x y)
def reward (x y : E) := atWord 6 (arc x y)
def amt (x y : E) := atWord 7 (arc x y)
def full (x y : E) := store 5 (arc x y) width
def splitNetwork : Cmd :=
  full 0 1 >>ₛ
  each 3 fun v =>
    let a := 4*v+2
    full 0 a >>ₛ full a (a+1) >>ₛ full (a+1) (a+3) >>ₛ
    store 5 (arc a (a+2)) 1 >>ₛ store 6 (arc a (a+2)) 1 >>ₛ
    store 5 (arc (a+2) (a+3)) 1 >>ₛ full (a+3) 1 >>ₛ
    each 4 fun w => guard (edge v w) (full (a+3) (4*w+2))

def dist (x : E) := atWord 8 x
def inf := 4*nodes
def relax (x y d : E) :=
  guard ((dist x <ₛ inf)*(d <ₛ dist y)) (store 8 y d >>ₛ store 9 y x)

def augment : Cmd :=
  (doFor 4 4 nodes fun x => store 8 x inf) >>ₛ store 8 0 nodes >>ₛ
  (doFor 4 4 (nodes-1) fun _ =>
    doFor 5 4 nodes fun x => doFor 6 4 nodes fun y =>
      guard (amt x y <ₛ cap x y) (relax x y (dist x - reward x y)) >>ₛ
      guard (amt x y) (relax y x (dist y + reward x y))) >>ₛ
  put 7 1 >>ₛ
  doFor 4 4 nodes fun _ => guard (r 7) (
    put 8 (atWord 9 (r 7)) >>ₛ
    guard (cap (r 8) (r 7)) (store 7 (arc (r 8) (r 7)) (amt (r 8) (r 7)+1)) >>ₛ
    guard (cap (r 7) (r 8)) (store 7 (arc (r 7) (r 8)) (amt (r 7) (r 8)-1)) >>ₛ
    put 7 (r 8))

def color (v : E) := atWord 10 v
def len (chain : E) := atWord 11 chain
def vertex (chain pos : E) := atWord 12 (ix chain pos)

def extract (chain : E) : Cmd :=
  put 7 0 >>ₛ
  doFor 4 4 nodes fun _ => guard ((r 7 =ₛ 1) =ₛ 0) (
    put 8 nodes >>ₛ
    (doFor 5 4 nodes fun y => guard (amt (r 7) y) (put 8 y)) >>ₛ
    guard (reward (r 7) (r 8)) (
      put 9 ((r 7-2)/4) >>ₛ store 10 (r 9) (chain+1) >>ₛ
      store 12 (ix chain (len chain)) (r 9) >>ₛ store 11 chain (len chain+1)) >>ₛ
    store 7 (arc (r 7) (r 8)) (amt (r 7) (r 8)-1) >>ₛ
    put 7 (r 8))

def cover : Cmd :=
  splitNetwork >>ₛ (doFor 3 1 width fun _ => augment) >>ₛ doFor 3 1 width extract
end ShortcutRAM
