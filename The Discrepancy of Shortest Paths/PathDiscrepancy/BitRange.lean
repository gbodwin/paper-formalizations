import PathDiscrepancy.PreCost

/-! Integer cost comparisons in the relaxation algorithm. All suffix
sums of candidates lie in a common signed-word range. -/
namespace PathDiscrepancy.Search
open Ordered
variable {V : Type*} {z : V → V → ℤ} {b : ℕ}

theorem cost_limit (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (p : List V) :
    (cost z p).natAbs ≤ p.length * 2^b := by
  induction p using List.twoStepInduction with
  | nil => simp [cost]
  | singleton x => simp [cost]
  | cons_cons x y t _ ih =>
    rw [cost,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (scale x y) (ih y))

variable [DecidableEq V] {a : V → V → Prop} [DecidableRel a] {L : List V}
variable {s t : V} {p : List V} {h : ℕ}

theorem fits (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (le : h ≤ L.length)
    (cand : p ∈ choices a s t (layer a z L t h)) (q : List V) (suf : q <:+ p) :
    (cost z q).natAbs < 2^(L.length+1+b) := by
  have len : p.length ≤ L.length+1 := by
    by_cases e : p = []
    · simp [e]
    exact (choices_valid (layer_valid a z L t h) cand e).1.trans (Nat.succ_le_succ le)
  have bound := suf.length_le.trans len
  apply (cost_limit scale q).trans_lt
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right (bound.trans_lt Nat.lt_two_pow_self) (Nat.two_pow_pos _)

theorem incumbent_fits (scale : ∀ x y, (z x y).natAbs ≤ 2^b) (le : h ≤ L.length)
    {T : List (List V)} (tail : T <:+ choices a s t (layer a z L t h))
    (q : List V) (suf : q <:+ pick z T) :
    (cost z q).natAbs < 2^(L.length+1+b) := by
  by_cases e : pick z T = []
  · have len := suf.length_le
    rw [e,List.length_nil] at len
    rw [List.eq_nil_of_length_eq_zero (by omega : q.length = 0)]
    exact Nat.two_pow_pos _
  exact fits scale le (tail.subset (picked e)) q suf

end PathDiscrepancy.Search
