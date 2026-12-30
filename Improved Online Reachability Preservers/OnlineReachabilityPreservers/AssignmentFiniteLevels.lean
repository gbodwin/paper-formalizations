import OnlineReachabilityPreservers.AssignmentNativeQuotaBoundary

/-! Theorem 16 with the comparisons restricted to levels actually used.
No geometric growth at small quotas, or beyond the last level, is needed. -/
namespace OnlineReachabilityPreservers
open Finset NativeIndexQuota
variable {V : Type*} [LinearOrder V] {base p : ℕ}

theorem finalQuota_strict (pos : 0 < base) (long : base < p) :
    p ≤ answer base (p-1) ∧ answer base (p-1) < 2*p := by
  have live := pos.trans long
  refine ⟨(range_iff pos live).1,?_⟩
  unfold answer
  cases eq : indexLevel base (p-1) with
  | zero => simp only [dyadicQuota,pow_zero,mul_one]; omega
  | succ j =>
    have low : dyadicQuota base j < p := by
      by_contra! h
      have := indexLevel_le_of_cover (i := p-1) pos (h.trans' (by omega))
      omega
    rw [dyadicQuota_succ]; omega

theorem finiteLevels (choose : PathRule V) (Q : Arcs V) (pos : 0 < base)
    (budget F : ℕ → ℕ) (D : List (V × V)) (sub : ∀ d ∈ D, d ∈ Q)
    (cert : ∀ q, 0 < q → KnownBudgetCertified choose Q q (budget q))
    (upper : ∀ q, 0 < q → budget q ≤ F q)
    (A B : ℕ)
    (geometric : base < D.length →
      (∑ j ∈ range (indexLevel base (D.length-1)+1), F (dyadicQuota base j)) ≤
        A * F (answer base (D.length-1)))
    (scale : base < D.length → ∀ q, D.length ≤ q → q < 2*D.length → F q ≤ B * F D.length) :
    let p := D.length
    (indexSensitiveOutput choose Q base budget D).card ≤
      if p = 0 then 0 else if p ≤ base then 2 * F base else 2 * A * B * F p := by
  dsimp only
  by_cases h : D.length = 0
  · have empty := List.length_eq_zero_iff.mp h
    simp [empty,indexSensitiveOutput]
  rw [ite_eq_right h]
  apply (indexSensitive_certified_sum_bound choose Q base budget pos cert D sub).trans
  apply (sum_le_sum (g := fun j => 2 * F (dyadicQuota base j)) fun j _ =>
    Nat.mul_le_mul_left 2 (upper _ (by unfold dyadicQuota; positivity))).trans
  rw [← mul_sum]
  split
  · rename_i small
    have zero := indexLevel_le_of_cover (i := D.length-1) (k := 0) pos
      (by simp only [dyadicQuota,pow_zero,mul_one]; omega)
    simp [Nat.eq_zero_of_le_zero zero,dyadicQuota]
  · rename_i large
    have live := lt_of_not_ge large
    have range := finalQuota_strict pos live
    exact (Nat.mul_le_mul_left 2 ((geometric live).trans (Nat.mul_le_mul_left A
      (scale live _ range.1 range.2)))).trans_eq (by ring)

end OnlineReachabilityPreservers
