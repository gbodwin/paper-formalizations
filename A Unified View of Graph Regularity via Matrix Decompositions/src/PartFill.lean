import PartSpread
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
variable (f : V → Bool) (l : List V) (hl : l.Nodup)
    (S : Finset V) (hs : ∀ i ∈ S, f i = true)
def bitsFor (f : V → Bool) (l : List V) (S : Finset V) :=
  (Gate.mask (l.filter f) S).map some
omit [DecidableEq V] in
theorem tagCount : (tags f l).count true=(l.filter f).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold tags at *
    by_cases a : f i = true <;> simp [a,ih]
def each (n : ℕ) := 2*n+1+1+1
def slices (f : V → Bool) (l : List V) (S : Finset V) (k u : ℕ) :=
  (List.range' k (u+1)).map (subset f l S)
include hl hs
theorem one (u k : ℕ) (x y : Rows) :
    let v := tags f l
    let a := bitsFor f l S ++ x
    Within step (2*l.length+1+1) (.emit u k v a y)
      (.back u k v a (Gate.row (Gate.mask l (subset f l S k)).reverse ++ y) []) := by
  intro v a
  have h := readT (tags f l) (Gate.mask (l.filter f) S)
    (by rw [tagCount];simp [Gate.mask]) u k x (none::y) []
  rw [spreadEq f l hl S hs k,show (tags f l).length=l.length by simp [tags]] at h
  simp only [Gate.row,List.append_assoc,List.singleton_append]
  exact .cons rfl h
theorem fill (u k : ℕ) (x y : Rows) :
    let v := tags f l
    let a := bitsFor f l S ++ x
    Within step ((u+1)*each l.length) (.emit u k v a y)
      (.skip (k+u) v a (Pool.input l (slices f l S k u) ++ y)) := by
  intro v a
  induction u generalizing k y with
  | zero =>
    rw [zero_add,one_mul,show slices f l S k 0=[subset f l S k] by simp [slices,List.range'_succ],
      Pool.inputCons]
    exact (one f l hl S hs 0 k x y).trans (.one rfl)
  | succ u ih =>
    rw [show slices f l S k (u+1) = subset f l S k :: slices f l S (k+1) u by
      simp [slices,List.range'_succ],Pool.inputCons,List.append_assoc,Nat.succ_mul,
      add_comm ((u+1)*each l.length),show k+(u+1)=k+1+u by omega]
    exact ((one f l hl S hs (u+1) k x y).trans (.one rfl)).trans (ih _ _)
end GraphRegularity.Gate.Trial.Partition.Looped
