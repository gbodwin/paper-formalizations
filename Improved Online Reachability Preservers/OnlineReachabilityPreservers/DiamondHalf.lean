import OnlineReachabilityPreservers.HalfSixSqrt

/-! Select half the mass from at most twice the row budget, preserving order. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem half_selection {J : Type*} [Fintype J] [LinearOrder J] {n p : ℕ}
    (rows : J → List (Fin n)) (fit : Fintype.card J ≤ 2*p) :
    ∃ q ≤ p, ∃ e : Fin q ↪o J,
      (∑ i, (rows i).length) ≤ 2*∑ j, (rows (e j)).length ∧
      (∑ j, (rows (e j)).length) ≤ ∑ i, (rows i).length := by
  let f (i) := (rows i).length
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (min_le_right p (univ : Finset J).card)
  rw [card_univ] at size
  have pick : ∃ T : Finset J, T.card ≤ p ∧ (∑ i, f i) ≤ 2*∑ i ∈ T, f i := by
    have := sum_add_sum_compl S f
    by_cases large : (∑ i, f i) ≤ 2*∑ i ∈ S, f i
    · exact ⟨S,by omega,large⟩
    exact ⟨Sᶜ,by rw [card_compl]; omega,by omega⟩
  obtain ⟨T,h,big⟩ := pick
  have eq : (∑ i ∈ T, f i) = ∑ i, f (T.orderEmbOfFin rfl i) := by
    conv_lhs => rw [← T.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  have le := sum_le_sum_of_subset (f := f) (subset_univ T)
  rw [eq] at big le
  exact ⟨_,h,T.orderEmbOfFin rfl,big,le⟩

def diamondRootLoss (B : ℕ) := 25600 * halfSixSqrtLoss (51200*B) 1 1

theorem diamond_ratio {W q K M p B : ℕ} (cost : p*W ≤ B*M) (fit : q ≤ p)
    (mass : M ≤ 25600*K) :
    25600 * halfSixSqrtLoss W q K ≤ diamondRootLoss B := by
  have ratio : W/(K/q) ≤ 51200*B := by
    by_cases small : K/q = 0
    · simp [small]
    have pos : 0 < q := by by_contra! h; simp [show q = 0 by omega] at small
    have low := Nat.lt_mul_div_succ K pos
    rw [mul_add,mul_one] at low
    have high : q*1 ≤ q*(K/q) := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero small)
    rw [mul_one] at high
    have twice : K ≤ 2*(q*(K/q)) := by omega
    apply Nat.div_le_of_le_mul
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ p*W := Nat.mul_le_mul_right _ fit
      _ ≤ B*M := cost
      _ ≤ B*(25600*(2*(q*(K/q)))) :=
        Nat.mul_le_mul_left _ (mass.trans (Nat.mul_le_mul_left _ twice))
      _ = _ := by ring
  unfold diamondRootLoss halfSixSqrtLoss
  simp only [Nat.div_one]
  have := Nat.sqrt_le_sqrt (Nat.log_mono_right (b := 2) ratio)
  omega

end OnlineReachabilityPreservers.Detour
