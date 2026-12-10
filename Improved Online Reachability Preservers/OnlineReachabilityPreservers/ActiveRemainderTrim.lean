import OnlineReachabilityPreservers.BalancedRegularization

/-! Refine the quadratic loss bound when few short pieces are present. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- Fewer short pieces improve the quadratic loss bound. Both the
unoccupied slots and the fraction of short pieces give bounds on the loss. -/
theorem trim_full_weight_blocks_quadratic_of_active_remainders {A : Type*}
    [DecidableEq A] [Fintype A] (weight : A → ℕ) (full : Finset A) {cap budget active : ℕ}
    (capPositive : 0 < cap) (activeFit : active ≤ budget)
    (filled : ∀ x ∈ full, cap ≤ weight x) (remainder : (univ \ full).card ≤ active)
    (space : (∑ x, weight x) ≤ cap * budget) :
    let K := ∑ x, weight x
    ∃ kept : Finset A, kept.card ≤ budget ∧
      4 * cap * active * (∑ x ∈ univ \ kept, weight x) ≤ (K - (budget - active) * cap) ^ 2 ∧
      4 * cap * budget ^ 2 * (∑ x ∈ univ \ kept, weight x) ≤ active * K ^ 2 := by
  classical
  by_cases all : (univ : Finset A).card ≤ budget
  · exact ⟨univ, all, by simp⟩
  let K := ∑ x, weight x
  let rest := univ \ full
  let R := ∑ x ∈ rest, weight x
  let f := full.card
  have fullWeight : f * cap ≤ ∑ x ∈ full, weight x := by
    rw [show f * cap = ∑ _ ∈ full, cap by simp [f]]
    exact sum_le_sum filled
  have total : f * cap + R ≤ K := by
    have eq : R + (∑ x ∈ full, weight x) = K := sum_sdiff (subset_univ full)
    omega
  have fFit : f ≤ budget := by
    apply Nat.le_of_mul_le_mul_right _ capPositive
    exact (Nat.le_add_right _ _).trans (total.trans (space.trans_eq (Nat.mul_comm _ _)))
  let slots := budget - f
  have cardEq : rest.card + f = (univ : Finset A).card :=
    card_sdiff_add_card_eq_card (subset_univ full)
  change rest.card ≤ active at remainder
  have tight : slots < active := by omega
  let cut := active - slots
  have partition : cut + (budget - active) = f := by omega
  obtain ⟨selected, selectedSub, selectedCount, chosenBound⟩ :=
    trim_weights_ratio rest weight (n := slots) (a := slots) (b := active) tight.le
      ((Nat.mul_le_mul_left slots remainder).trans_eq (Nat.mul_comm _ _))
  let kept := full ∪ selected
  let loss := ∑ x ∈ rest \ selected, weight x
  let chosenWeight := ∑ x ∈ selected, weight x
  have disjoint : Disjoint full selected := disjoint_left.mpr fun x xFull xSelected =>
    (mem_sdiff.mp (selectedSub xSelected)).2 xFull
  have keptCount : kept.card ≤ budget := by
    rw [show kept = full ∪ selected from rfl, card_union_of_disjoint disjoint]
    change f + selected.card ≤ budget
    omega
  have removedSet : univ \ kept = rest \ selected := by
    ext x
    simp [kept, rest, not_or]
  have split : loss + chosenWeight = R := sum_sdiff selectedSub
  change slots * R ≤ active * chosenWeight at chosenBound
  have shortLoss : active * loss ≤ cut * R := by
    have whole : active * loss + active * chosenWeight = active * R := by rw [← Nat.mul_add, split]
    have available : cut * R + slots * R = active * R := by
      rw [← Nat.add_mul, Nat.sub_add_cancel tight.le]
    omega
  let effective := cut * cap + R
  have effectiveRoom : effective + (budget - active) * cap ≤ K := by
    calc
      _ = (cut + (budget - active)) * cap + R := by dsimp [effective]; ring
      _ ≤ K := by rw [partition]; exact total
  have effectiveScaled : budget * effective ≤ active * K := by
    have budgetPaid := Nat.mul_le_mul_left budget effectiveRoom
    rw [Nat.mul_add] at budgetPaid
    have splitBudget : budget * K = active * K + (budget - active) * K := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' activeFit]
    have charge : (budget - active) * K ≤ budget * ((budget - active) * cap) := by
      calc
        _ ≤ (budget - active) * (cap * budget) := Nat.mul_le_mul_left _ space
        _ = _ := by ring
    omega
  have effectiveSquare : 4 * cap * (active * loss) ≤ effective ^ 2 := by
    calc
      _ ≤ 4 * cap * (cut * R) := Nat.mul_le_mul_left _ shortLoss
      _ = 4 * (cut * cap) * R := by ring
      _ ≤ effective ^ 2 := by
        have sq : 4 * ((cut * cap : ℕ) : ℤ) * (R : ℤ) ≤ (((cut * cap : ℕ) : ℤ) + R)^2 := by
          nlinarith only [sq_nonneg (((cut * cap : ℕ) : ℤ) - R)]
        exact_mod_cast sq
  refine ⟨kept, keptCount, ?_, ?_⟩
  · rw [removedSet]
    change 4 * cap * active * loss ≤ (K - (budget - active) * cap) ^ 2
    calc
      _ = 4 * cap * (active * loss) := by ring
      _ ≤ effective ^ 2 := effectiveSquare
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_sub_of_add_le effectiveRoom) 2
  · rw [removedSet]
    change 4 * cap * budget ^ 2 * loss ≤ active * K ^ 2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < active by omega)
    calc
      _ = budget ^ 2 * (4 * cap * (active * loss)) := by ring
      _ ≤ budget ^ 2 * effective ^ 2 := Nat.mul_le_mul_left _ effectiveSquare
      _ = (budget * effective) ^ 2 := by ring
      _ ≤ (active * K) ^ 2 := Nat.pow_le_pow_left effectiveScaled 2
      _ = _ := by ring

end OnlineReachabilityPreservers
