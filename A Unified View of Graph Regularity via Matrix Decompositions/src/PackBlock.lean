import PackPair
namespace GraphRegularity.Gate.Pack
open Addr Machine PositiveSelector NotesBridge SelectorRun Cost
variable {n b w k l : ℕ} {A : QMat n} {d : Fin n → ℕ} {r : Bank} {a c : Cmd}
open LP
def line (d : Fin n → ℕ) (g : Guess n) (x : Row n) :=
  (coordinates n).map (WS.cell d g x) ++ [rhs g x]
def sign (u : Bool) := if u then Addr.one else zero
def boxes (a u : Bool) := each .p (join (bound a u) (sign u ⋉ .save))
def boxesTime (n b : ℕ) := eachTime n (both (length n b) (slot n b))
def pairs (z : Option Bool) := each .p (each .q (join (pair z) (zero ⋉ .save)))
def pairsTime (n b : ℕ) := eachTime n (boxesTime n b)
def boxRows (n : ℕ) (a u : Bool) : List (Row n) := (List.finRange n).map fun i => .inl (a,u,i)
def pairRows (n : ℕ) (z : Option Bool) : List (Row n) := (List.finRange n).flatMap fun i =>
  (List.finRange n).map fun j => .inr (.inl (z,i,j))
theorem boxesT (g : Guess n) (a u : Bool) :
    Emit A d (Wd n b) (fresh n) (boxes a u) (boxesTime n b) ((boxRows n a u).flatMap (line d g)) := by
  rw [boxRows,List.flatMap_map]
  apply many (r:=fresh n) (n:=n) (z:=.p) rfl (by decide) rfl
  intro i
  have h := (loopReady n).set .p i.val (.inl rfl)
  have v : Atom A d b (put (fresh n) .p i.val) (sign u) (limit n (Wd n b)) (if u then 1 else 0) := by
    cases u
    · exact c0 h.toReady
    · exact c1 h.toReady
  exact (boundT h g a u i (by simp [put])).joinT (v.save (enough n _))
theorem pairsT (g : Guess n) (z : Option Bool) :
    Emit A d (Wd n b) (fresh n) (pairs z) (pairsTime n b) ((pairRows n z).flatMap (line d g)) := by
  rw [pairRows,List.flatMap_assoc]
  apply many (r:=fresh n) (n:=n) (z:=.p) rfl (by decide) rfl
  intro i
  have h := (loopReady n).set .p i.val (.inl rfl)
  rw [List.flatMap_map]
  apply many (z:=.q) h.hn (by decide) (by simp [put,fresh])
  intro j
  have t := h.set .q j.val (.inr rfl)
  exact (pairT t g z i j (by simp [put]) (by simp [put])).joinT ((c0 t.toReady).save (enough n _))

def first := join (join (boxes true true) (boxes true false))
  (join (boxes false true) (boxes false false))
def second := join (pairs none) (join (pairs (some true)) (pairs (some false)))
def inequalities := join first second
def fixedTime (n b : ℕ) :=
  let u := boxesTime n b
  let v := pairsTime n b
  both (both (both u u) (both u u)) (both v (both v v))
def fixed (n : ℕ) :=
  ((boxRows n true true ++ boxRows n true false) ++
   (boxRows n false true ++ boxRows n false false)) ++
   (pairRows n none ++ (pairRows n (some true) ++ pairRows n (some false)))
theorem fixedT (g : Guess n) :
    Emit A d (Wd n b) (fresh n) inequalities (fixedTime n b) ((fixed n).flatMap (line d g)) := by
  simp only [fixed,List.flatMap_append]
  exact ((Emit.joinT (boxesT g true true) (boxesT g true false)).joinT
    ((boxesT g false true).joinT (boxesT g false false))).joinT
    ((pairsT g none).joinT ((pairsT g (some true)).joinT (pairsT g (some false))))
end GraphRegularity.Gate.Pack
