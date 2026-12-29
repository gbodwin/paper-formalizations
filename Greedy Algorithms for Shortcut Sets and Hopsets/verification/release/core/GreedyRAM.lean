import FourHop
namespace ShortcutRAM
open E Cmd

def need (s v : E) := atWord 19 (ix s v)
def entries :=
  each 3 fun s => doFor 4 1 width fun c =>
    put 5 1 >>ₛ
    doFor 6 1 (len c) fun j =>
      let v := vertex c j
      guard (r 5 * reach s v) (store 19 (ix s v) 1 >>ₛ put 5 0)

def allowed (s u v : E) := (color u =ₛ color v) + (color v =ₛ 0) + need s v
def shared (u v : E) := (color u =ₛ color v)*(0 <ₛ color v)
def charge (u v : E) := (0 <ₛ color v) - shared u v
def loc (s y t : E) := ix (ix s y) t
def price (s y t : E) := atWord 20 (loc s y t)
def high := N+1

/-- Each sweep is rooted at s even when the starting vertex y differs. -/
def tabulate :=
  each 3 fun s => each 4 fun y =>
    (each 5 fun t => store 20 (loc s y t) high) >>ₛ
    store 20 (loc s y y) (0 <ₛ color y) >>ₛ
    each 5 fun i =>
      let u := top i
      each 6 fun v =>
        guard ((edge u v + chosen u v)*allowed s u v) (
          store 20 (loc s y v) (least (price s y v) (price s y u+charge u v)))

def testStop :=
  put 7 0 >>ₛ
  (each 3 fun s => each 4 fun t =>
    guard (need s t) (put 7 (most (r 7) (price s s t)))) >>ₛ
  put 8 (cutoff <ₛ r 7)

def cell (old a b common : E) := least old (a+b-common)
def contribution (s t u v : E) :=
  put 11 (price s s t) >>ₛ
  guard (allowed s u v) (put 11 (cell (r 11) (price s s u) (price s v t) (shared u v))) >>ₛ
  put 10 (r 10 + r 11)

def evaluate (u v : E) :=
  put 10 0 >>ₛ
  (each 5 fun s => each 6 fun t =>
    guard (need s t) (contribution s t u v)) >>ₛ
  guard (r 10 <ₛ r 9) (put 9 (r 10) >>ₛ put 12 u >>ₛ put 13 v)

def select :=
  put 9 (N*N*N+1) >>ₛ
  (each 3 fun u => each 4 fun v =>
    guard (reach u v * ((u =ₛ v) =ₛ 0)) (evaluate u v)) >>ₛ
  store 13 (ix (r 12) (r 13)) 1 >>ₛ
  store 21 (r 15) (r 12) >>ₛ store 22 (r 15) (r 13) >>ₛ
  store 23 (r 15) (r 9) >>ₛ up 15

/-- Bank 21–23 records the selected pairs and post-potentials for audit.
The last pass of the loop is reserved for the stopping test. -/
def greedy :=
  put 8 1 >>ₛ put 15 0 >>ₛ
  doFor 14 (2^130+3) (N*N+1) fun _ =>
    guard (r 8) (tabulate >>ₛ testStop >>ₛ guard (r 8) select)

/-- Length followed by interleaved output coordinates at bank 24. -/
def serialize :=
  put 16 0 >>ₛ
  (each 3 fun u => each 4 fun v =>
    guard (chosen u v) (
      store 24 (2*r 16+1) u >>ₛ store 24 (2*r 16+2) v >>ₛ up 16)) >>ₛ
  store 24 0 (r 16)

def program := prepare >>ₛ cover >>ₛ fourHop >>ₛ entries >>ₛ greedy >>ₛ serialize

def run (n : Nat) (input : Records) := execute ⟨n,input⟩ program

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem degree : program.cost.d = 5 := by decide +kernel

theorem all_stages (n : Nat) (input : Records) :
    (run n input).2 ≤ 8+20*input.size+program.cost.k*(n+1)^5 := by
  have h := execute_le ⟨n,input⟩ program
  unfold Poly.bound at h
  rw [degree] at h
  exact h

end ShortcutRAM
