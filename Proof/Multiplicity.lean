import Estimates
namespace LightEFTSpanners.NativeWeighted.Layers.Sampler
open Finset LightSpanners.FiniteSampling FiniteProbability
open scoped NNReal
variable {n m q b f a : ℕ}
variable {G : Graph (Fin n) (Fin m)} {w : Fin m → ℝ≥0} {t : ℝ≥0}
variable {A H : Ids m} {T : Fin (q+1) → Ids m} {es R : List (Fin m)} {e : Fin m}
attribute [local instance] Classical.propDecidable

variable {X : Type} [Fintype X]

theorem every (p : Law X) (P : X → Prop) (l : ℕ) :
    (productLaw (J:=Fin l) p).prob (fun z => ∀ i, P (z i)) = (p.prob P)^l := by
  let F := fun (_ : Fin l) y => if P y then p.mass y else 0
  have he : (∏ i, ∑ y, F i y) = (p.prob P)^l := by
    simp only [F,Law.prob,prod_const,card_univ,Fintype.card_fin]
  rw [← he,Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ i, P (z i)
  · rw [ite_eq_left h]
    simp [productLaw,F,h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (show F i (z i) = 0 from ite_eq_right hi)).symm

theorem suppressed {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (h : (n:ℝ) ≤ q*p) :
    (1-p)^q ≤ 1/(1+(n:ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  have hn : 0 ≤ 1-p := by linarith
  calc
    _ ≤ (1-p)^q*(1+p)^q := mul_le_mul_of_nonneg_left
      ((add_le_add_right h 1).trans (one_add_mul_le_pow (by linarith : -2 ≤ p) q))
      (by positivity)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith)

theorem vote_range (hf : 2 ≤ f) :
    (1:ℝ)/4 ≤ (1-1/(f:ℝ))^f ∧ (1-1/(f:ℝ))^f ≤ 1/2 := by
  have h : (2:ℝ) ≤ f := by exact_mod_cast hf
  refine ⟨CorrectedSampling.fault_power_lower f hf,?_⟩
  have hp : 1/(f:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)];linarith
  have hh : ((1:ℕ):ℝ) ≤ (f:ℝ)*(1/f) := by
    have h₀ : 0 < (f:ℝ) := by linarith
    field_simp
    norm_num
  have hw := suppressed (by positivity) hp hh
  norm_num at hw ⊢
  exact hw

/-- At fixed pre-insertion state assume the true miss probability lies in
[1/4,1/2]. Independent all-miss batches alone preclude simultaneous accuracy
when the number of hosts grows faster than the repetition schedule allows. -/
theorem simultaneous (p : Law X) (P : X → Prop) (ha : 0 < a)
    (hl : 1/4 ≤ p.prob P) (hu : p.prob P ≤ 1/2)
    (hc : n*4^a ≤ q) :
    let good := fun y : Fin a → X =>
      |(∑ j, if P (y j) then (1:ℝ) else 0)/(a:ℝ) - p.prob P| ≤ 1/16
    (productLaw (J:=Fin q) (productLaw p)).prob (fun z => ∀ i, good (z i)) ≤
      1/(1+(n:ℝ)) := by
  intro good
  let d := productLaw (J:=Fin a) p
  have hg : d.prob good ≤ 1-(1/4:ℝ)^a := by
    have h : (1/4:ℝ)^a ≤ d.prob (fun y => ¬good y) := by
      apply le_trans (pow_le_pow_left₀ (by norm_num) hl a)
      rw [← every]
      apply Law.prob_mono
      intro y hy hgood
      have hs : (∑ j, if P (y j) then (1:ℝ) else 0) = a := by simp [hy]
      unfold good at hgood
      rw [hs,div_self (by positivity)] at hgood
      linarith [abs_le.mp hgood |>.2]
    rw [Law.prob_not] at h
    linarith
  rw [every]
  refine (pow_le_pow_left₀ (d.prob_nonneg _) hg q).trans (suppressed (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) ?_)
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast hc

end LightEFTSpanners.NativeWeighted.Layers.Sampler
