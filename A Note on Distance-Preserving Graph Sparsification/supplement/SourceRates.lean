import SamplingCosts

/-! Parameter substitutions from arXiv:2001.07741v3. Length scales are
real here. The estimates only use neighborhood cardinalities, so ℓ need
not be rounded up when ℓ < 1. See the separate integer constructions. -/
noncomputable section
namespace SlackSparsification.Bernoulli
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable {n p : ℝ}

omit [DecidableEq V] in
/-- A nonempty set of ordered demands always has 1 ≤ p ≤ n². -/
theorem demand_range (P : Finset (V × V)) (h : P.Nonempty) :
    1 ≤ (P.card : ℝ) ∧ (P.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h₁ : 1 ≤ P.card := card_pos.mpr h
  have h₂ := card_le_univ P
  rw [Fintype.card_prod, ← sq] at h₂
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem scale_bounds (hn : 0 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n ^ 2)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    1 ≤ p ^ a ∧ p ^ a ≤ n := by
  refine ⟨Real.one_le_rpow hp ha, ?_⟩
  apply (Real.rpow_le_rpow_of_exponent_le hp ha').trans
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨hn,hpn⟩

theorem inverse_scale (hn : 0 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n ^ 2)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    1 ≤ n / p ^ a ∧ n / p ^ a ≤ n := by
  obtain ⟨h₁, h₂⟩ := scale_bounds hn hp hpn a ha ha'
  exact ⟨(one_le_div (by linarith)).mpr h₂, div_le_self hn h₁⟩

theorem cancel_exponents (hp : 1 ≤ p) (n a b : ℝ) :
    n / p ^ a * p ^ b = n / p ^ (a - b) := by
  have hp' : 0 < p := by linarith
  rw [Real.rpow_sub hp', div_div_eq_mul_div]
  ring

/-- Theorems 4, 5.1, 8, 11, 12 in source order. Each reciprocal sampling
scale is between one and n. Thus the mean is at least one and the probability
is at most one. No assumption ℓ ≥ 1 is needed for the additive constructions. -/
theorem all_scales (hn : 0 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n ^ 2) :
    let valid := fun a : ℝ => 1 ≤ a ∧ a ≤ n
    valid (n / p ^ (1/2 : ℝ)) ∧
    valid (n ^ (2/3 : ℝ) / p ^ (1/3 : ℝ)) ∧
    valid (n / p ^ (2/3 : ℝ) * p ^ (1/3 : ℝ)) ∧
    valid (n / p ^ (3/4 : ℝ) * p ^ (1/4 : ℝ)) ∧
    valid (n / p ^ (2/7 : ℝ)) ∧
    valid (n / p ^ (5/7 : ℝ) * p ^ (2/7 : ℝ)) := by
  have hnp : 1 ≤ n := by nlinarith
  have hpp : 0 < p := by linarith
  have reach : 1 ≤ n ^ (2/3 : ℝ) / p ^ (1/3 : ℝ) ∧ n ^ (2/3 : ℝ) / p ^ (1/3 : ℝ) ≤ n := by
    constructor
    · apply (one_le_div (by positivity)).mpr
      apply (Real.rpow_le_rpow hpp.le hpn (by norm_num : (0 : ℝ) ≤ 1/3)).trans
      rw [← Real.rpow_natCast_mul hn]
      norm_num
    · apply (div_le_self (by positivity) (Real.one_le_rpow hp (by norm_num : (0 : ℝ) ≤ 1/3))).trans
      simpa using Real.rpow_le_rpow_of_exponent_le hnp (show (2/3 : ℝ) ≤ 1 by norm_num)
  dsimp only
  rw [cancel_exponents hp, cancel_exponents hp, cancel_exponents hp]
  exact ⟨inverse_scale hn hp hpn _ (by norm_num) (by norm_num), reach,
    inverse_scale hn hp hpn _ (by norm_num) (by norm_num),
    inverse_scale hn hp hpn _ (by norm_num) (by norm_num),
    inverse_scale hn hp hpn _ (by norm_num) (by norm_num),
    inverse_scale hn hp hpn _ (by norm_num) (by norm_num)⟩

/-- Charging at most n/d² edges per sampled ordered pair gives at most
2 n p^(2/7) in expectation, including the Bernoulli diagonal term. -/
theorem theorem12_medium (P : Finset (V × V)) (hP : P.Nonempty)
    (F : Finset V → V × V → Finset E) :
    let N : ℝ := Fintype.card V
    let d := (P.card : ℝ) ^ (2/7 : ℝ)
    let ℓ := N / (P.card : ℝ) ^ (5/7 : ℝ)
    (∀ R, ∀ i ∈ R ×ˢ R, ((F R i).card : ℝ) ≤ N / d ^ 2) →
    avg (1 / (ℓ * d)) (fun R => (((R ×ˢ R).biUnion (F R)).card : ℝ)) ≤
      2 * N * d := by
  intro N d ℓ h
  obtain ⟨hp,hpn⟩ := demand_range P hP
  obtain ⟨ha,han⟩ := (all_scales (by positivity) hp hpn).2.2.2.2.2
  apply (medium_cost F ℓ d ha han h).trans
  have hn : 0 < N := by change ℓ * d ≤ N at han; change 1 ≤ ℓ * d at ha; linarith
  have hp' : 0 < (P.card : ℝ) := by linarith
  have he : d ^ 5 = ((P.card : ℝ) ^ (5/7 : ℝ)) ^ 2 := by
    unfold d
    rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_mul_natCast hp'.le]
    norm_num
  change 2 * N ^ 3 / (ℓ ^ 2 * d ^ 4) ≤ _
  have hd : 0 < d := by unfold d; positivity
  apply le_of_eq
  unfold ℓ
  field_simp
  nlinarith [he]

end SlackSparsification.Bernoulli
