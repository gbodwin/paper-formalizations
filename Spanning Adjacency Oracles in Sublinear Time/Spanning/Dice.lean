import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite adaptive experiments. Each node draws uniformly from its own
nonempty finite set. Different branches can use different sample spaces. -/
namespace Spanning
open Finset

inductive Dice (A : Type) : Type 1
| done (value : A)
| roll {I : Type} (options : Finset I) (live : options.Nonempty) (next : I → Dice A)

namespace Dice
variable {A I : Type} {E B : Finset I}

noncomputable def prob (P : A → Prop) [DecidablePred P] : Dice A → ℚ
| .done a => if P a then 1 else 0
| .roll E _ next => (∑ w ∈ E, prob P (next w)) / E.card

theorem prob_unit (P : A → Prop) [DecidablePred P] (d : Dice A) :
    0 ≤ prob P d ∧ prob P d ≤ 1 := by
  induction d with
  | done a =>
    simp only [prob]
    split <;> simp
  | @roll I S live f ih =>
    rw [prob]
    have pos : (0 : ℚ) < S.card := by exact_mod_cast card_pos.mpr live
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => (ih i).1) pos.le
    · rw [div_le_iff₀ pos,one_mul]
      simpa using (sum_le_sum (s := S) fun i _ => (ih i).2)

theorem step [DecidableEq I] (P : A → Prop) [DecidablePred P] (live : E.Nonempty)
    (next : I → Dice A) (q k : ℕ)
    (small : q * B.card ≤ E.card) (sub : B ⊆ E)
    (rest : ∀ w ∈ E, w ∉ B → prob P (next w) * q ≤ k) :
    prob P (.roll E live next) * q ≤ (k : ℚ) + 1 := by
  have pos : (0 : ℚ) < E.card := by exact_mod_cast card_pos.mpr live
  rw [prob,div_mul_eq_mul_div,div_le_iff₀ pos,Finset.sum_mul]
  calc
    _ ≤ ∑ w ∈ E, ((k : ℚ) + if w ∈ B then (q : ℚ) else 0) := by
      apply sum_le_sum
      intro w hw
      by_cases hb : w ∈ B
      · rw [ite_eq_left hb]
        have a := mul_le_mul_of_nonneg_right (prob_unit P (next w)).2
          (Nat.cast_nonneg (α := ℚ) q)
        rw [one_mul] at a
        exact le_trans a (le_add_of_nonneg_left (Nat.cast_nonneg _))
      · simpa [hb] using rest w hw hb
    _ = (E.card : ℚ)*k + B.card*q := by
      rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
      simp
    _ ≤ _ := by
      have a : (q : ℚ)*B.card ≤ E.card := by exact_mod_cast small
      linarith

end Dice
end Spanning
