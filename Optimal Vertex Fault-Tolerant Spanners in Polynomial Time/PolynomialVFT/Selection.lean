import PolynomialVFT.ExactSize
import Mathlib.Analysis.Complex.Exponential

noncomputable section
namespace PolynomialVFT.Range52
open Finset
attribute [local instance] Classical.propDecidable
variable {A V : Type} [Fintype A] [Fintype V] {q D : ℕ}

theorem moment (P : A → Prop) (n t b : ℕ) :
    (1+t)^b * count (fun x : Fin n → A => b ≤ trials P x) ≤
      (Fintype.card A + t*count P)^n := by
  let g := fun (_ : Fin n) (x : A) => 1 + (if P x then t else 0 : ℕ)
  have hi (x : Fin n → A) : (1+t)^trials P x = ∏ i, g i (x i) := by
    have he : ∀ i, g i (x i) = if P (x i) then 1+t else 1 := by
      intro i
      unfold g
      split <;> simp_all
    simp_rw [he]
    rw [prod_ite]
    simp [trials,count]
  have hh : (∑ x : Fin n → A, (1+t)^trials P x) = (Fintype.card A + t*count P)^n := by
    simp_rw [hi]
    rw [← Fintype.prod_sum g]
    simp [g,sum_add_distrib,count,← sum_filter,mul_comm]
  rw [← hh,count_def,card_filter,mul_sum]
  apply sum_le_sum
  intro x _
  split
  · rw [mul_one]
    exact Nat.pow_le_pow_right (by omega) ‹_›
  · simp

theorem growth {N c : ℕ} (hq : 0 < q) (hc : q*c ≤ 2*N) :
    (N + D*c)^q ≤ 16^D * N^q := by
  have hex : Real.exp 1 ≤ 4 := by
    have h := Real.one_sub_le_exp_neg (1/2)
    rw [Real.exp_neg] at h
    have hh := (le_inv_comm₀ (by norm_num : (0:ℝ) < 1-1/2) (Real.exp_pos _)).mp h
    rw [show (1:ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
    norm_num at hh
    nlinarith only [hh,Real.exp_pos (1/2)]
  have hh : (q:ℝ)*c ≤ 2*N := by exact_mod_cast hc
  have hq' : (0:ℝ) < q := by positivity
  have hb : (N:ℝ)+D*c ≤ (1 - (-(2*D:ℝ))/q)*N := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) D)]
  have h1 : (1 - (-(2*D:ℝ))/q)^q ≤ 16^D := by
    apply le_trans (Real.one_sub_div_pow_le_exp_neg (by linarith : -(2*D:ℝ) ≤ q))
    rw [neg_neg,show (2*D:ℝ) = (D:ℝ)*(1+1) by ring,Real.exp_nat_mul,Real.exp_add]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hex,Real.exp_pos 1]) _
  have h2 := pow_le_pow_left₀ (by positivity) hb q
  rw [mul_pow] at h2
  exact_mod_cast (h2.trans (mul_le_mul_of_nonneg_right h1 (by positivity)))

theorem scale (hq : q ≤ D^3) (hd : 512 ≤ D) :
    2*q^2 * 16^12 ≤ (1+D)^12 := by
  have hh : 2 * 16^12 ≤ D^6 := le_trans (by decide) (Nat.pow_le_pow_left hd 6)
  apply le_trans _ (Nat.pow_le_pow_left (show D ≤ 1+D by omega) 12)
  calc
    _ = q^2*(2*16^12) := by ring
    _ ≤ (D^3)^2 * D^6 := Nat.mul_le_mul (Nat.pow_le_pow_left hq _) hh
    _ = _ := by ring

theorem few (P : A → Prop) (hq : 0 < q) (hs : q ≤ D^3) (hd : 512 ≤ D)
    (hp : q * count P ≤ 2 * Fintype.card A) :
    (2*q^2)^D * count (fun x : Fin (12*q) → A => 12*D ≤ trials P x) ≤
      Fintype.card (Fin (12*q) → A) := by
  have h := Nat.pow_le_pow_left (growth (D := D) hq hp) 12
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,mul_comm q 12,mul_comm D 12] at h
  have h' := Nat.pow_le_pow_left (scale hs hd) D
  rw [mul_pow,← pow_mul,← pow_mul] at h'
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^(12*D) by positivity)
  rw [← mul_assoc,mul_comm _ ((2*q^2)^D)]
  exact (Nat.mul_le_mul_right _ h').trans ((moment P _ _ _).trans h)

theorem select [Nonempty A] (h : A → V → ZMod q) (hq : 0 < q) (hs : q ≤ D^3)
    (hd : 512 ≤ D) (hn : Fintype.card V ≤ q^D)
    (hg : ∀ x y, x ≠ y → q * count (fun i => h i x = h i y) ≤ 2*Fintype.card A) :
    ∃ r : Fin (12*q) → A, ∀ x y, x ≠ y →
      count (fun i => h (r i) x = h (r i) y) < 12*D := by
  let U : Finset (V × V) := univ.filter (fun z => z.1 ≠ z.2)
  let P := fun (z : V × V) (r : Fin (12*q) → A) =>
    12*D ≤ trials (fun i => h i z.1 = h i z.2) r
  have hu : 2*U.card ≤ (2*q^2)^D := by
    rw [mul_pow,pow_right_comm]
    apply Nat.mul_le_mul (Nat.le_self_pow (by omega : D ≠ 0) 2)
    apply (card_le_univ U).trans
    rw [Fintype.card_prod,← pow_two]
    exact Nat.pow_le_pow_left hn 2
  have hb := union_bound U P 2 _ (by positivity) hu
    (fun z hz => few _ hq hs hd (hg _ _ (mem_filter.mp hz).2))
  by_contra! hf
  have hall : (fun r => ∃ z ∈ U, P z r) = fun _ => True := by
    funext r
    obtain ⟨x,y,hxy,h⟩ := hf r
    exact propext (iff_true_intro ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy⟩,h⟩)
  rw [hall] at hb
  rw [show count (fun _ : Fin (12*q) → A => True) = Fintype.card (Fin (12*q) → A) by simp [count]] at hb
  have := Fintype.card_pos (α := Fin (12*q) → A)
  omega
end PolynomialVFT.Range52
