import OnlineReachabilityPreservers.CrestLayers

/-! The loss for extracting equal prefixes is additive in the excess
row budget and the logarithm of the ratio of capacity to mass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset
variable {J : Type*} [Fintype J] {p c W b : ℕ}

def loss (c b : ℕ) := 2*(2*c+(Nat.log 2 b+2))

theorem threshold (f : J → ℕ) (pb : 0 < b) (slots : Fintype.card J ≤ c*p)
    (room : Fintype.card J*W ≤ b*(∑ j, f j)) (cap : ∀ j, f j ≤ W) :
    ∃ h, (∑ j, f j) ≤ loss c b * area p f h := by
  let S := ∑ j, f j
  let a := W/(2*b)
  let d := Nat.log 2 b + 2
  have big : W ≤ 2^d*(a+1)-1 := by
    have bound : 2*b ≤ 2^d := by
      unfold d
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le
    have h := (Nat.lt_mul_div_succ W (by omega : 0 < 2*b)).trans_le
      (Nat.mul_le_mul_right _ bound)
    unfold a
    omega
  have small : 2*(Fintype.card J*a) ≤ S := by
    apply Nat.le_of_mul_le_mul_left _ pb
    calc
      _ = Fintype.card J*(2*b*a) := by ring
      _ ≤ Fintype.card J*W := Nat.mul_le_mul_left _ (Nat.mul_div_le W (2*b))
      _ ≤ b*S := room
  obtain ⟨h,_,most⟩ := exists_max_image (range (W+1)) (area p f)
    ⟨0,mem_range.mpr (by omega)⟩
  have best (j) : area p f j ≤ area p f h := by
    by_cases le : j ≤ W
    · exact most j (mem_range.mpr (by omega))
    have none : above f j = ∅ := by
      ext x
      have := cap x
      simp [above,show ¬ j ≤ f x by omega]
    simp [area,none]
  have fit : volume f (2^d*(a+1)-1) = S :=
    sum_congr rfl fun j _ => min_eq_left ((cap j).trans big)
  have pay := doubling f slots best a d
  rw [fit] at pay
  refine ⟨h,?_⟩
  change S ≤ 2*(2*c+d)*area p f h
  rw [mul_assoc]
  omega

theorem sample [LinearOrder J] (f : J → ℕ) (pb : 0 < b) (slots : Fintype.card J ≤ c*p)
    (room : Fintype.card J*W ≤ b*(∑ j, f j)) (cap : ∀ j, f j ≤ W)
    (pos : 0 < ∑ j, f j) :
    ∃ q ≤ p, ∃ e : Fin q ↪o J, ∃ h : ℕ, 0 < q ∧ 0 < h ∧ (∀ i, h ≤ f (e i)) ∧
      (∑ j, f j) ≤ loss c b * (q*h) := by
  obtain ⟨h,pay⟩ := threshold f pb slots room cap
  let q := min p (above f h).card
  have hp : 0 < q*h := Nat.pos_of_mul_pos_left (pos.trans_le pay)
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (s := above f h) (show q ≤ _ from min_le_right ..)
  exact ⟨q,min_le_left ..,T.orderEmbOfFin eq,h,Nat.pos_of_mul_pos_right hp,
    Nat.pos_of_mul_pos_left hp,fun i => (mem_filter.mp (sub (T.orderEmbOfFin_mem eq i))).2,pay⟩

end OnlineReachabilityPreservers.Crest
