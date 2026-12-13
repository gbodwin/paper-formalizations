import OnlineReachabilityPreservers.BudgetBox

/-! Accounting along a sequence of simultaneous doublings, starting
from arbitrary dyadic budgets. A failed box has almost linear growth,
unless the maximum is already within a constant of a linear bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BudgetGrid
open Finset
open scoped Classical
variable {k : ℕ}

noncomputable def ray (half : Bool) (k a b l : ℕ) :=
  (range (l+1)).filter fun j => Box half k (2^(a+j)) (2^(b+j))

theorem account (half : Bool) (two : 2 ≤ k) (a b l : ℕ)
    (paths : Fin (2^(b+l)) → List (Fin (2^(a+l)))) (ss : ∀ i, (paths i).Nodup)
    (ok : localOrderAdmissible half k paths) :
    (∑ i, (paths i).length)^96 ≤ 2^(96*(3+a+b)+97*l+95*(ray half k a b l).card) := by
  induction l with
  | zero =>
    have size : (∑ i, (paths i).length) ≤ 2^(a+b) := calc
      _ ≤ ∑ _i : Fin (2^(b+0)), 2^(a+0) := by
        apply sum_le_sum
        intro i _
        rw [← List.toFinset_card_of_nodup (ss i)]
        simpa using card_le_univ (paths i).toFinset
      _ = _ := by simp [pow_add,mul_comm]
    apply (Nat.pow_le_pow_left size 96).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ l ih =>
    obtain ⟨prev,nd,legal,top,_,_⟩ := localOrderExtremal_isDense (2^(a+l)) (2^(b+l))
      k half (by positivity) (by positivity)
    have lower := ih prev nd legal
    have vx : 2^(a+(l+1)) = 2*2^(a+l) := pow_succ' _ _
    have px : 2^(b+(l+1)) = 2*2^(b+l) := pow_succ' _ _
    by_cases thin : (∑ i, (paths i).length) ≤ 8*max (2^(a+(l+1))) (2^(b+(l+1)))
    · have big : max (2^(a+(l+1))) (2^(b+(l+1))) ≤ 2^(a+b+(l+1)) :=
        max_le (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
      apply (Nat.pow_le_pow_left (thin.trans (Nat.mul_le_mul_left 8 big)) 96).trans
      rw [show (8:ℕ)=2^3 by decide,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_cases good : Box half k (2^(a+(l+1))) (2^(b+(l+1)))
    · have more : (ray half k a b (l+1)).card = (ray half k a b l).card+1 := by
        have fresh : (l+1) ∉ ray half k a b l := by simp [ray]
        have add : ray half k a b (l+1) = insert (l+1) (ray half k a b l) := by
          unfold ray
          rw [range_add_one,filter_insert,ite_eq_left good]
        rw [add,card_insert_of_notMem fresh]
      have high := scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2)
        top vx.le px.le paths ss ok
      apply (Nat.pow_le_pow_left high 96).trans
      rw [mul_pow]
      apply (Nat.mul_le_mul_left _ lower).trans
      rw [show (2*2:ℕ)^96 = 2^192 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have mono : (ray half k a b l).card ≤ (ray half k a b (l+1)).card :=
      card_le_card (filter_subset_filter _ (range_mono (by omega)))
    have small : 72*(∑ i, (paths i).length) ≤ 145*∑ i, (prev i).length := by
      by_contra! high
      exact good (box_of_growth two (by positivity) (by positivity) vx.le px.le top
        paths ss ok (le_of_not_ge thin) high.le)
    apply (Joint.step small).trans
    apply (Nat.mul_le_mul_left _ lower).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end OnlineReachabilityPreservers.BudgetGrid
