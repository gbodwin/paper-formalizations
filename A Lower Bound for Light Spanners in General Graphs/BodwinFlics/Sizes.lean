import BodwinFlics.Exponents
import Mathlib.Tactic.FieldSimp
/-! §2.4. Choose the largest integral parameter whose construction
fits inside N. The unused vertices extend the last spacer. -/
namespace BodwinFlics
open Finset
variable {L K N t₀ t k : ℕ}

theorem integral_bracket (hL : 1 ≤ L) (hK : 1 ≤ K) (ht : 1 ≤ t₀)
    (hN : K*t₀^L ≤ N) :
    ∃ t : ℕ, t₀ ≤ t ∧ K*t^L ≤ N ∧ N ≤ (K*2^L)*t^L := by
  have le_self (i : ℕ) (hi : 1 ≤ i) : i ≤ K*i^L :=
    calc
      i = i^1 := by simp
      _ ≤ i^L := Nat.pow_le_pow_right hi hL
      _ ≤ _ := Nat.le_mul_of_pos_left _ hK
  let S := (range (N+1)).filter (fun i => K*i^L ≤ N)
  have hmem : t₀ ∈ S := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((le_self t₀ ht).trans hN)),hN⟩
  obtain ⟨t,hmt,hmax⟩ := exists_max_image S id ⟨_,hmem⟩
  have hlo : t₀ ≤ t := hmax t₀ hmem
  have hhi : N < K*(t+1)^L := by
    by_contra! hn
    have hmem' : t+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((le_self _ (by omega)).trans hn)),hn⟩
    exact (Nat.not_succ_le_self t) (hmax (t+1) hmem')
  refine ⟨t,hlo,(mem_filter.mp hmt).2,hhi.le.trans ?_⟩
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem mul_exponents (hk : 2 ≤ k) (t : ℕ) :
    t^(2*k-1)*t = (t^2)^k := by
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*k),pow_mul]

theorem integral_scale {C U : ℝ} (hC : 1 ≤ C) (hpos : 0 < (t:ℝ))
    (hs : 2 < C*t) (hlo : (t:ℝ)^(2*k-1) ≤ N)
    (hhi : (N:ℝ) ≤ U * (t:ℝ)^(2*k-1)) :
    Scale k N (max (C^(2*k-1)) U) (C*t)⁻¹ := by
  have hc : 0 < C := by linarith
  have hct : 0 < C*t := by positivity
  let L := 2*k-1
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hs
  · rw [inv_pow,← div_eq_inv_mul,← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hct _)).mpr
    rw [one_mul,mul_pow]
    exact mul_le_mul (le_max_left _ _) hlo (by positivity)
      ((by positivity : 0 ≤ C^L).trans (le_max_left _ _))
  · rw [inv_pow,← div_eq_inv_mul]
    apply (div_le_iff₀ (pow_pos hct _)).mpr
    have hu : 0 ≤ U := nonneg_of_mul_nonneg_left
      ((Nat.cast_nonneg _).trans hhi) (pow_pos hpos _)
    rw [mul_pow]
    exact hhi.trans (mul_le_mul (le_max_right _ _)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
      (by positivity) (hu.trans (le_max_right _ _)))

theorem light_from_parameters (hk : 2 ≤ k) {C U R : ℝ} (hC : 1 ≤ C)
    (hU : 0 < U) (ht : 0 < (t:ℝ)) (hR : 0 ≤ R)
    (hN : (N:ℝ) ≤ U * (t:ℝ)^(2*k-1))
    (hL : ((t:ℝ)^2)^k * (C*t) ≤ 2*((N:ℝ)-1)*R) :
    (N:ℝ) ≤ (U*C*(2*U)^k)*(C*t)⁻¹ * R^k := by
  have hc : 0 < C := by linarith
  have hp : (t:ℝ)^(2*k-1)*t = ((t:ℝ)^2)^k := by exact_mod_cast mul_exponents hk t
  have hh : (t:ℝ)^2 ≤ (2*U)*R := by
    apply (mul_le_mul_iff_right₀ (pow_pos ht (2*k-1))).mp
    calc
      _ = ((t:ℝ)^2)^k * t := by rw [← hp]; ring
      _ ≤ ((t:ℝ)^2)^k * (C*t) := mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left ht.le hC) (by positivity)
      _ ≤ 2*((N:ℝ)-1)*R := hL
      _ ≤ 2*(U*(t:ℝ)^(2*k-1))*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hR
      _ = _ := by ring
  rw [mul_right_comm _ _ (R^k),← div_eq_mul_inv]
  apply (le_div_iff₀ (show 0 < C*t by positivity)).mpr
  calc
    _ ≤ (U*(t:ℝ)^(2*k-1))*(C*t) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = U*C*((t:ℝ)^2)^k := by rw [← hp]; ring
    _ ≤ U*C*((2*U)*R)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end BodwinFlics
