import Spanning.Marginal

/-! Printed pp. 20–21. Avoiding a specified set of edges in one row.
Each avoided edge makes the next avoidance at most as likely. -/
namespace Spanning
open Finset

theorem avoid_choose {n M : ℕ} (h : n ≤ M) (k : ℕ) {s : ℕ} (le : s ≤ n) :
    (n-s).choose k * M^s ≤ n.choose k * (M-k)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have prev := ih (by omega)
    have eq : n-s = (n-(s+1))+1 := by omega
    have rel : (n-(s+1)).choose k * (n-s) = (n-s).choose k * (n-s-k) := by
      rw [eq]
      exact Nat.choose_mul_succ_eq _ _
    have dec : (n-s-k)*M ≤ (M-k)*(n-s) := by
      rw [Nat.sub_mul,Nat.sub_mul M k,Nat.mul_comm (n-s) M]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-s by omega)
    calc
      _ = ((n-(s+1)).choose k * (n-s)) * (M^s*M) := by ring
      _ = (n-s).choose k * M^s * ((n-s-k)*M) := by rw [rel]; ring
      _ ≤ n.choose k * (M-k)^s * ((M-k)*(n-s)) := Nat.mul_le_mul prev dec
      _ = _ := by ring

variable {A : Type} [DecidableEq A]

def avoid (E S : Finset A) (k : ℕ) :=
  (draw E k).filter fun t => Disjoint t S

theorem avoid_row {E S : Finset A} {M : ℕ}
    (sub : S ⊆ E) (bound : S.Nonempty → E.card ≤ M) (k : ℕ) :
    (avoid E S k).card * M^S.card ≤ (draw E k).card * (M-k)^S.card := by
  by_cases h : S.Nonempty
  · have eq : avoid E S k = (E \ S).powersetCard (min k E.card) := by
      ext T
      simp only [avoid,draw,mem_filter,mem_powersetCard,subset_sdiff,and_assoc,and_comm]
    rw [eq,draw,card_powersetCard,card_powersetCard,card_sdiff_of_subset sub]
    rcases le_total k E.card with a|a
    · rw [min_eq_left a]
      exact avoid_choose (bound h) k (card_le_card sub)
    · have lt := card_pos.mpr h
      have pos := card_le_card sub
      rw [min_eq_right a,Nat.choose_eq_zero_of_lt (show E.card-S.card < E.card by omega)]
      simp
  · simp [not_nonempty_iff_eq_empty.mp h,avoid]

end Spanning
