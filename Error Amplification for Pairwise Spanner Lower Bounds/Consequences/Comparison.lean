import Consequences.Band
open SimpleGraph Finset Amplification Extension
open scoped Classical
namespace Consequences
noncomputable section

theorem gain_rates {k : ℕ} (hk : 0 < k) {x : ℝ} (lo : 1 ≤ x)
    (hi : x ≤ 1 + 1/(100*(k:ℝ))) :
    max x (max (10/11 + x*((k:ℝ)+3)/(11*(k+1:ℝ)))
      (9/11 + x*(2*k+4)/(11*(k+1:ℝ)))) < alpha k ∧
    alpha k < 2/3 + x*((k:ℝ)+3)/(3*(k+1:ℝ)) := by
  have kp : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  unfold alpha
  refine ⟨max_lt (hi.trans_lt ?_) (max_lt ?_ ?_),?_⟩
  · field_simp; linarith
  · have aux : x*((k:ℝ)+3) ≤ (1+1/(100*k:ℝ))*(k+3) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    apply lt_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right aux
      (by positivity : (0:ℝ) ≤ 11*(k+1:ℝ))) _)
    field_simp
    nlinarith
  · have aux : x*(2*k+4:ℝ) ≤ (1+1/(100*k:ℝ))*(2*k+4) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    apply lt_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right aux
      (by positivity : (0:ℝ) ≤ 11*(k+1:ℝ))) _)
    field_simp
    nlinarith
  · apply lt_of_lt_of_le _ (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right lo (by positivity : (0:ℝ) ≤ (k:ℝ)+3))
      (by positivity : (0:ℝ) ≤ 3*(k+1:ℝ))) _)
    field_simp
    nlinarith

def pairCE (d z : ℝ) := (2*d + z*d*(d-1))/(d^2+1)

/-- Use only the worst-case terminal exponent min(1,z) when p = n^z.
This rules out a deduction at that exponent, not a better construction. -/
theorem subset_limit {d z : ℝ} (hd : 2 ≤ d) (hz : 0 ≤ z) (hz' : z ≤ 2) :
    let x := min 1 z
    pairCE d z ≤ max (2*x) (9/11 + (6/11)*x) := by
  unfold pairCE
  dsimp
  rcases le_total z 1 with l|l
  · rw [min_eq_right l]
    apply le_trans _ (le_max_right ..)
    apply (div_le_iff₀ (by positivity : 0 < d^2+1)).mpr
    have left : 2*d ≤ 9/11*(d^2+1) := by nlinarith [sq_nonneg (d-2)]
    have right : 2*d+d*(d-1) ≤ (9/11+6/11)*(d^2+1) := by nlinarith [sq_nonneg (d-2)]
    linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr l),
      mul_le_mul_of_nonneg_left right hz]
  · rw [min_eq_left l]
    apply le_trans _ (le_max_left ..)
    apply (div_le_iff₀ (by positivity : 0 < d^2+1)).mpr
    linarith [mul_le_mul_of_nonneg_right hz' (by nlinarith : 0 ≤ d*(d-1))]

theorem after_amplification {d z : ℝ} (hd : 2 ≤ d) (hz : 0 ≤ z) (hz' : z ≤ 2)
    {k : ℕ} (hk : 0 < k) :
    let x := min 1 z
    let u := (k-1:ℕ)
    let N := 1+u*x
    let S := (k:ℝ)*x
    pairCE d z + u*x ≤ max ((1+1/(k:ℝ))*S)
      (9/11*N + ((2*k+4)/(11*k:ℝ))*S) := by
  dsimp
  have h := add_le_add_left (subset_limit hd hz hz') (((k-1:ℕ):ℝ)*min 1 z)
  rw [← max_add_add_right] at h
  refine h.trans_eq ?_
  rw [Nat.cast_sub hk,Nat.cast_one]
  congr 1 <;> field_simp <;> ring

theorem terminal_min {V : Type} (P : Finset (V × V)) :
    P.card ≤ (terminals P).card^2 ∧
    (P.card = (terminals P).card^2 ↔ P = terminals P ×ˢ terminals P) := by
  have sub : P ⊆ terminals P ×ˢ terminals P := fun p hp =>
    mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ hp),
      mem_union_right _ (mem_image_of_mem _ hp)⟩
  have e : (terminals P ×ˢ terminals P).card = (terminals P).card^2 := by
    rw [card_product,sq]
  rw [← e]
  exact ⟨card_le_card sub, fun h => eq_of_subset_of_card_le sub h.ge,congrArg card⟩
end
end Consequences
