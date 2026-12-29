import Split
namespace ShortcutRAM
open E Cmd

def chosen (u v : E) := atWord 13 (ix u v)
def emit (c i j : E) :=
  guard (i <ₛ j) (store 13 (ix (vertex c i) (vertex c j)) 1)

/-- A pair of FIFO queues. Items are (offset, length). Omit leaves. -/
def pushBlock (a k : E) :=
  guard (2 <ₛ k) (store 14 (r 5) a >>ₛ store 15 (r 5) k >>ₛ up 5)
def pushMedian (a k : E) :=
  guard (1 <ₛ k) (store 16 (r 6) a >>ₛ store 17 (r 6) k >>ₛ up 6)
def point (i : E) := atWord 18 i

def median (c : E) :=
  doFor 7 2 (2*N) fun i => guard (i <ₛ r 6) (
    let a := atWord 16 i
    let k := atWord 17 i
    let h := k/2
    let p := a+h
    (doFor 8 2 h fun j => emit c (point (a+j)) (point p)) >>ₛ
    (doFor 8 2 (k-h-1) fun j => emit c (point p) (point (p+1+j))) >>ₛ
    pushMedian a h >>ₛ pushMedian (p+1) (k-h-1))

def blocks (c a k : E) :=
  put 9 1 >>ₛ put 10 0 >>ₛ
  (each 11 fun _ => guard (r 9 <ₛ k) (put 9 (2*r 9) >>ₛ up 10)) >>ₛ
  put 12 ((k+r 10-1)/r 10) >>ₛ
  (doFor 11 1 (r 12) fun j =>
    let b := a+j*r 10
    let z := least (b+r 10) (a+k)
    store 18 (2*j) b >>ₛ store 18 (2*j+1) (z-1) >>ₛ
    pushBlock b (z-b) >>ₛ
    doFor 13 1 (z-b) fun t => emit c b (b+t) >>ₛ emit c (b+t) (z-1)) >>ₛ
  put 6 0 >>ₛ pushMedian 0 (2*r 12) >>ₛ median c

def fourHop : Cmd :=
  doFor 3 1 width fun c =>
    (doFor 4 1 (len c-1) fun i => emit c i (i+1)) >>ₛ
    put 5 0 >>ₛ pushBlock 0 (len c) >>ₛ
    each 4 fun i => guard (i <ₛ r 5) (blocks c (atWord 14 i) (atWord 15 i))

end ShortcutRAM
