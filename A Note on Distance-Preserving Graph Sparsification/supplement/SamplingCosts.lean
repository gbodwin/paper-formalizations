import Bernoulli

/-! Random edge budgets. E is an edge type, e.g. Sym2 V or V × V.
The budgets allow the actual purchases to depend on the whole sample. -/
noncomputable section
namespace SlackSparsification.Bernoulli
open Finset
variable {V E D : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] {ρ : ℝ}

/-- Count demands hit on both sides. Set the two maps equal for one-sided hits. -/
theorem expected_coverage (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (P : Finset D) (A B : D → Finset V)
    (ha : ∀ i ∈ P, 1 / 3 ≤ (A i).card * ρ) (hb : ∀ i ∈ P, 1 / 3 ≤ (B i).card * ρ) :
    P.card / (16 : ℝ) ≤ avg ρ (fun R => ∑ i ∈ P, hit (A i) R * hit (B i) R) := by
  rw [avg_sum ρ P (fun i R => hit (A i) R * hit (B i) R)]
  calc
    _ = ∑ _ ∈ P, (1 / 16 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun i hi => two_hits h₀ h₁ _ _ (ha i hi) (hb i hi)

/-- One template for the source rates 1/ℓ, 1/(ℓd), d/n. -/
theorem reciprocal_hits (a : ℝ) (ha : 1 ≤ a) (A B : Finset V)
    (hA : a ≤ 3 * (A.card : ℝ)) (hB : a ≤ 3 * (B.card : ℝ)) :
    1 / 4 ≤ avg (1/a) (hit A) ∧
    1 / 16 ≤ avg (1/a) (fun R => hit A R * hit B R) := by
  have hp : 0 < a := by linarith
  have h₀ : 0 ≤ 1/a := by positivity
  have h₁ : 1/a ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h (T : Finset V) (ht : a ≤ 3 * (T.card : ℝ)) : 1/3 ≤ T.card * (1/a) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
    linarith
  exact ⟨one_hit h₀ h₁ A (h A hA), two_hits h₀ h₁ A B (h A hA) (h B hB)⟩

theorem union_budget {I : Type*} (S : Finset I) (F : I → Finset E) (b : ℝ)
    (h : ∀ i ∈ S, ((F i).card : ℝ) ≤ b) :
    ((S.biUnion F).card : ℝ) ≤ b * S.card := by
  calc
    _ ≤ ∑ i ∈ S, ((F i).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := S) (t := F))
    _ ≤ ∑ _ ∈ S, b := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Theorems 4, 8 and 12. A pair of rooted trees costs at most 2n,
a single tree at most n. The empty sample contributes zero. -/
theorem root_cost (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (F : Finset V → V → Finset E) (b : ℝ)
    (h : ∀ R, ∀ i ∈ R, ((F R i).card : ℝ) ≤ b) :
    avg ρ (fun R => ((R.biUnion (F R)).card : ℝ)) ≤ b * (Fintype.card V * ρ) := by
  have t := avg_le h₀ h₁ (fun R => union_budget R (F R) b (h R))
  rw [avg_scale, first_moment] at t
  exact t

/-- Theorems 5.1 and 11. A square-root budget in the random sample size
can use the square root of the mean, including the zero-mean case. -/
theorem sqrt_cost (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (Y : Finset V → ℝ) (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ R, Y R ≤ a + b * Real.sqrt (c * R.card)) :
    avg ρ Y ≤ a + b * Real.sqrt (c * (Fintype.card V * ρ)) := by
  let f := fun R : Finset V => Real.sqrt (c * R.card)
  let m := avg ρ f
  have hvar : avg ρ (fun R => 2 * m * f R - m ^ 2) ≤
      avg ρ (fun R : Finset V => c * R.card) := by
    apply avg_le h₀ h₁
    intro R
    have he : f R ^ 2 = c * R.card := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (f R - m)]
  rw [avg_sub, avg_scale, avg_const, avg_scale, first_moment] at hvar
  have hm : m ≤ Real.sqrt (c * (Fintype.card V * ρ)) := by
    change 2 * m * m - m ^ 2 ≤ _ at hvar
    have hs := Real.sq_sqrt (show 0 ≤ c * (Fintype.card V * ρ) by positivity)
    nlinarith [Real.sqrt_nonneg (c * (Fintype.card V * ρ))]
  have ht := avg_le h₀ h₁ h
  rw [avg_add, avg_const, avg_scale] at ht
  exact ht.trans (by gcongr)

/-- Theorem 12, lines 382–389. Each ordered pair purchases at most K
new edges. This includes diagonal pairs, duplicates and empty purchases. -/
theorem pair_cost (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (F : Finset V → V × V → Finset E) (K : ℝ)
    (h : ∀ R, ∀ i ∈ R ×ˢ R, ((F R i).card : ℝ) ≤ K) :
    avg ρ (fun R => (((R ×ˢ R).biUnion (F R)).card : ℝ)) ≤
      K * ((Fintype.card V * ρ) ^ 2 + Fintype.card V * ρ * (1 - ρ)) := by
  have t : avg ρ (fun R => (((R ×ˢ R).biUnion (F R)).card : ℝ)) ≤
      avg ρ (fun R : Finset V => K * (R.card : ℝ) ^ 2) := by
    apply avg_le h₀ h₁
    intro R
    simpa only [card_product, Nat.cast_mul, sq] using union_budget (R ×ˢ R) (F R) K (h R)
  rw [avg_scale, second_moment] at t
  exact t

/-- Theorem 12 medium-pair estimate in the actual source variables.
The second moment can be charged at twice the squared mean when ℓd ≤ n. -/
theorem medium_cost (F : Finset V → V × V → Finset E) (ℓ d : ℝ)
    (ha : 1 ≤ ℓ * d) (han : ℓ * d ≤ Fintype.card V)
    (h : ∀ R, ∀ i ∈ R ×ˢ R, ((F R i).card : ℝ) ≤ Fintype.card V / d ^ 2) :
    avg (1 / (ℓ * d)) (fun R => (((R ×ˢ R).biUnion (F R)).card : ℝ)) ≤
      2 * (Fintype.card V : ℝ) ^ 3 / (ℓ ^ 2 * d ^ 4) := by
  have hap : 0 < ℓ * d := by linarith
  have h₀ : 0 ≤ 1 / (ℓ * d) := div_nonneg zero_le_one hap.le
  have h₁ : 1 / (ℓ * d) ≤ 1 := (div_le_iff₀ hap).mpr (by linarith)
  let μ : ℝ := Fintype.card V * (1 / (ℓ * d))
  have hm : 1 ≤ μ := by
    unfold μ
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hap, one_mul]
    exact han
  have hm' : μ ^ 2 + μ * (1 - 1/(ℓ*d)) ≤ 2 * μ ^ 2 := by nlinarith
  apply (pair_cost h₀ h₁ F _ h).trans
  apply (mul_le_mul_of_nonneg_left hm' (show 0 ≤ (Fintype.card V : ℝ) / d ^ 2 by positivity)).trans
  unfold μ
  have hl := left_ne_zero_of_mul hap.ne'
  have hd := right_ne_zero_of_mul hap.ne'
  apply le_of_eq
  field_simp
end SlackSparsification.Bernoulli
