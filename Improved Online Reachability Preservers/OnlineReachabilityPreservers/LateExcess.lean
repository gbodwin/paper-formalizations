import OnlineReachabilityPreservers.LocalOffBaseMoment
import Mathlib.Analysis.MeanInequalitiesPow

/-! Remove the linear vertex term from every subfamily bound at a
total cost of C times the number of vertices. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset

noncomputable def fee (n a b q : ℝ) :=
  max (n^a*q^(2-2*a)) (max (n^(2-2*b)*q^b) q)

theorem fee_subadditive {n a b x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    fee n a b (x+y) ≤ fee n a b x + fee n a b y := by
  unfold fee
  apply max_le
  · refine (mul_le_mul_of_nonneg_left
      (Real.rpow_add_le_add_rpow hx hy (show 0 ≤ 2-2*a by linarith) (by linarith))
      (Real.rpow_nonneg hn a)).trans ?_
    rw [mul_add]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  apply max_le
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hx hy hb hb')
      (Real.rpow_nonneg hn (2-2*b))).trans ?_
    rw [mul_add]
    exact add_le_add ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
  exact add_le_add ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Disjoint subfamilies with positive excess have positive excess
in their union. Take an inclusion-maximal such family. -/
theorem discard (t : I → ℝ) {n a b C : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C)
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (prior : ∀ J : Finset I, ∑ i ∈ J, t i ≤ C * max n (fee n a b J.card)) :
    ∃ T : Finset I, (∑ i ∈ T, t i) ≤ C*n ∧
      ∀ J : Finset I, Disjoint T J → ∑ i ∈ J, t i ≤ C * fee n a b J.card := by
  classical
  let B := univ.filter fun J : Finset I => C * fee n a b J.card < ∑ i ∈ J, t i
  by_cases has : B.Nonempty
  · obtain ⟨T,m,top⟩ := exists_max_image B card has
    have bad := (mem_filter.mp m).2
    have bound := prior T
    rw [mul_max_of_nonneg _ _ hC] at bound
    refine ⟨T,(le_max_iff.mp bound).resolve_right bad.not_ge,?_⟩
    intro J apart
    by_contra! violation
    have both : T ∪ J ∈ B := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [card_union_of_disjoint apart,Nat.cast_add,sum_union apart]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (fee_subadditive hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha ha' hb hb') hC) ?_
      rw [mul_add]
      exact add_lt_add bad violation
    have size := top _ both
    rw [card_union_of_disjoint apart] at size
    have empty : J = ∅ := card_eq_zero.mp (by omega)
    rw [empty,sum_empty] at violation
    exact violation.not_ge (mul_nonneg hC ((Nat.cast_nonneg _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨∅,by rw [sum_empty]; exact mul_nonneg hC hn,?_⟩
  intro J _
  exact le_of_not_gt fun e => has ⟨J,mem_filter.mpr ⟨mem_univ _,e⟩⟩

end OnlineReachabilityPreservers.Late
