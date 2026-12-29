import SourceRates

/-! Each hypothesis is a deterministic per-outcome budget or neighborhood bound. -/
noncomputable section
namespace SlackSparsification.Bernoulli
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem reciprocal_valid {s : ℝ} (hs : 1 ≤ s) : 0 ≤ 1/s ∧ 1/s ≤ 1 := by
  have hp : 0 < s := by linarith
  exact ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩

/-- Theorems 4 and 8. Use c=2, s=ℓ for in/out trees, and c=1,
s=ℓd for the undirected tree step. -/
theorem sampled_trees (s c : ℝ) (hs : 1 ≤ s) (F : Finset V → V → Finset E)
    (h : ∀ R, ∀ i ∈ R, ((F R i).card : ℝ) ≤ c * Fintype.card V) :
    avg (1/s) (fun R => ((R.biUnion (F R)).card : ℝ)) ≤
      c * (Fintype.card V : ℝ) ^ 2 / s := by
  obtain ⟨h₀,h₁⟩ := reciprocal_valid hs
  apply (root_cost h₀ h₁ F _ h).trans
  exact le_of_eq (by ring)

omit [DecidableEq E] in
/-- Theorem 5.1. The split demands can be correlated with the sample. -/
theorem theorem5_split (ℓ C : ℝ) (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C)
    (P : Finset (V × V)) (split : Finset V → Finset (V × V))
    (hsub : ∀ R, split R ⊆ P) (F : Finset V → Finset E) :
    let n : ℝ := Fintype.card V
    (∀ R, ((F R).card : ℝ) ≤ 2*C * (Real.sqrt (n * ((split R).card : ℝ) * R.card) + n)) →
    avg (1/ℓ) (fun R => ((F R).card : ℝ)) ≤ 2*C * (n * Real.sqrt (P.card / ℓ) + n) := by
  intro n h
  obtain ⟨h₀,h₁⟩ := reciprocal_valid hℓ
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs (R : Finset V) : ((F R).card : ℝ) ≤
      2*C * n + 2*C * Real.sqrt ((n * P.card) * R.card) := by
    apply (h R).trans
    rw [mul_add, add_comm]
    have ht : ((split R).card : ℝ) ≤ P.card := by exact_mod_cast card_le_card (hsub R)
    gcongr
  apply (sqrt_cost h₀ h₁ _ _ _ _ (by positivity) (by positivity) hs).trans
  have he : (n * P.card) * (Fintype.card V * (1 / ℓ)) = n ^ 2 * (P.card / ℓ) := by
    unfold n
    ring
  rw [he, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn]
  exact le_of_eq (by ring)

omit [DecidableEq E] in
/-- Theorem 11. Take C=16 from the accepted subset theorem. -/
theorem theorem11_subset (ℓ d C : ℝ) (hs : 1 ≤ ℓ * d) (hC : 0 ≤ C)
    (F : Finset V → Finset E)
    (h : ∀ R, ((F R).card : ℝ) ≤ C * Fintype.card V * Real.sqrt R.card) :
    avg (1 / (ℓ*d)) (fun R => ((F R).card : ℝ)) ≤
      C * Fintype.card V * Real.sqrt (Fintype.card V / (ℓ*d)) := by
  obtain ⟨h₀,h₁⟩ := reciprocal_valid hs
  have ht := sqrt_cost h₀ h₁ (fun R => ((F R).card : ℝ)) 0
    (C * Fintype.card V) 1 (by positivity) zero_le_one (fun R => by simpa using h R)
  simpa only [zero_add, one_mul, ← mul_div_assoc, mul_one] using ht

/-- Theorem 12 long pairs. Convert n/d to the actual rate d/n. -/
theorem theorem12_long (d : ℝ) (hd : 1 ≤ d) (hdn : d ≤ Fintype.card V)
    (A : Finset V) (ha : Fintype.card V / d ≤ 3 * (A.card : ℝ))
    (F : Finset V → V → Finset E)
    (h : ∀ R, ∀ i ∈ R, ((F R i).card : ℝ) ≤ Fintype.card V) :
    1/4 ≤ avg (d / Fintype.card V) (hit A) ∧
    avg (d / Fintype.card V) (fun R => ((R.biUnion (F R)).card : ℝ)) ≤
      Fintype.card V * d := by
  have hn : 0 < (Fintype.card V : ℝ) := by linarith
  have hdp : 0 < d := by linarith
  have hs := (one_le_div hdp).mpr hdn
  constructor
  · simpa only [one_div, inv_div] using (reciprocal_hits _ hs A A ha ha).1
  · have h₁ : d / Fintype.card V ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
    apply (root_cost (by positivity) h₁ F _ h).trans
    exact le_of_eq (by field_simp)

/-- With D = ceil d and m = floor ℓ, even an empty purchased prefix
can offer the needed neighbors. Use ℓ = n/d² for the long-pair cutoff. -/
theorem round_scale (ℓ d : ℝ) (hl : 0 ≤ ℓ)
    (k : ℕ) (hk : ⌈d⌉₊ * (⌊ℓ⌋₊ + 1) ≤ k) : ℓ*d ≤ k := by
  have h : (⌈d⌉₊ : ℝ) * ((⌊ℓ⌋₊ : ℝ) + 1) ≤ k := by exact_mod_cast hk
  rw [mul_comm]
  exact (mul_le_mul (Nat.le_ceil d) (Nat.lt_floor_add_one ℓ).le hl (by positivity)).trans h

theorem rounded_hits (ℓ d : ℝ) (hl : 0 ≤ ℓ) (hs : 1 ≤ ℓ * d)
    (A B : Finset V) (ha : ⌈d⌉₊ * (⌊ℓ⌋₊ + 1) ≤ A.card)
    (hb : ⌈d⌉₊ * (⌊ℓ⌋₊ + 1) ≤ B.card) :
    1/16 ≤ avg (1/(ℓ*d)) (fun R => hit A R * hit B R) := by
  exact (reciprocal_hits _ hs A B (by linarith [round_scale ℓ d hl _ ha])
    (by linarith [round_scale ℓ d hl _ hb])).2

omit [Fintype V] in
/-- Together with expected_coverage, these are the coverage hypotheses
of the frozen exists_joint_sample lemma. -/
theorem coverage_range {D : Type*} (P : Finset D) (A B : D → Finset V) (R : Finset V) :
    (∑ i ∈ P, hit (A i) R * hit (B i) R) ≤ (P.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ P, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      unfold hit
      split_ifs <;> norm_num
    _ = _ := by simp

theorem boundary_hits (A : Finset V) (ρ : ℝ) :
    avg ρ (hit (∅ : Finset V)) = 0 ∧ avg 0 (hit A) = 0 ∧
    (A.Nonempty → avg 1 (hit A) = 1) := by
  simp only [hit_exact]
  refine ⟨by simp, by simp, ?_⟩
  intro ha
  simp [ne_of_gt (card_pos.mpr ha)]

theorem empty_universe [IsEmpty V] (ρ : ℝ) :
    avg ρ (fun R : Finset V => (R.card : ℝ)) = 0 ∧
    avg ρ (fun R : Finset V => (R.card : ℝ)^2) = 0 := by
  simp [first_moment, second_moment]

theorem no_demands (A B : V × V → Finset V) (ρ : ℝ) :
    avg ρ (fun R => ∑ i ∈ (∅ : Finset (V × V)), hit (A i) R * hit (B i) R) = 0 := by
  simp [avg_const]

end SlackSparsification.Bernoulli
