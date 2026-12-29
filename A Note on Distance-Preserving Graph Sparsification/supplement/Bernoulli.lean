import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Independent vertex sampling for arXiv:2001.07741v3. The finite product
law assigns a mass to each subset. No lower bound on the universe size or
strict inequality on the Bernoulli parameter is needed for the identities. -/
noncomputable section
namespace SlackSparsification.Bernoulli
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {ρ : ℝ}

def mass (ρ : ℝ) (R : Finset V) : ℝ :=
  (∏ _ ∈ R, ρ) * ∏ _ ∈ Rᶜ, (1 - ρ)

def avg (ρ : ℝ) (f : Finset V → ℝ) : ℝ := ∑ R, mass ρ R * f R

def hit (A R : Finset V) : ℝ := if Disjoint R A then 0 else 1

theorem mass_nonneg (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (R : Finset V) :
    0 ≤ mass ρ R := by
  exact mul_nonneg (prod_nonneg fun _ _ => h₀) (prod_nonneg fun _ _ => sub_nonneg.mpr h₁)

theorem normalized (ρ : ℝ) : ∑ R : Finset V, mass ρ R = 1 := by
  unfold mass
  rw [← Fintype.prod_add (fun _ : V => ρ) (fun _ => 1 - ρ)]
  simp

theorem avg_const (ρ c : ℝ) : avg ρ (fun _ : Finset V => c) = c := by
  unfold avg
  rw [← sum_mul, normalized, one_mul]

theorem avg_le (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ R, f R ≤ g R) : avg ρ f ≤ avg ρ g :=
  sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (h R) (mass_nonneg h₀ h₁ R)

theorem avg_add (ρ : ℝ) (f g : Finset V → ℝ) :
    avg ρ (fun R => f R + g R) = avg ρ f + avg ρ g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (ρ : ℝ) (f g : Finset V → ℝ) :
    avg ρ (fun R => f R - g R) = avg ρ f - avg ρ g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_scale (ρ c : ℝ) (f : Finset V → ℝ) :
    avg ρ (fun R => c * f R) = c * avg ρ f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum {I : Type*} (ρ : ℝ) (s : Finset I) (f : I → Finset V → ℝ) :
    avg ρ (fun R => ∑ i ∈ s, f i R) = ∑ i ∈ s, avg ρ (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem miss_exact (ρ : ℝ) (A : Finset V) :
    avg ρ (fun R => 1 - hit A R) = (1 - ρ) ^ A.card := by
  let f := fun i : V => if i ∈ A then (0 : ℝ) else ρ
  calc
    _ = ∑ R : Finset V, (∏ i ∈ R, f i) * ∏ _ ∈ Rᶜ, (1 - ρ) := by
      apply sum_congr rfl
      intro R _
      by_cases h : Disjoint R A
      · have he : ∏ i ∈ R, f i = ∏ _ ∈ R, ρ :=
          prod_congr rfl fun i hi => ite_eq_right (disjoint_left.mp h hi)
        simp [hit, h, he, mass]
      · obtain ⟨i, hi, ha⟩ := not_disjoint_iff.mp h
        have he : ∏ j ∈ R, f j = 0 := prod_eq_zero hi (ite_eq_left ha)
        simp [hit, h, he]
    _ = ∏ i : V, (f i + (1 - ρ)) := (Fintype.prod_add f (fun _ => 1 - ρ)).symm
    _ = ∏ i : V, (if i ∈ A then 1 - ρ else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ A <;> simp [f, h]
    _ = _ := by rw [Fintype.prod_ite_mem A (fun _ => 1 - ρ), prod_const]

theorem hit_exact (ρ : ℝ) (A : Finset V) :
    avg ρ (hit A) = 1 - (1 - ρ) ^ A.card := by
  have h := miss_exact ρ A
  rw [avg_sub, avg_const] at h
  linarith

theorem both_exact (ρ : ℝ) (A B : Finset V) :
    avg ρ (fun R => hit A R * hit B R) =
      1 - (1 - ρ) ^ A.card - (1 - ρ) ^ B.card + (1 - ρ) ^ (A ∪ B).card := by
  have e : (fun R => hit A R * hit B R) =
      (fun R => hit A R + hit B R - hit (A ∪ B) R) := by
    funext R
    by_cases ha : Disjoint R A <;> by_cases hb : Disjoint R B <;>
      simp [hit, disjoint_union_right, ha, hb]
  rw [e, avg_sub, avg_add, hit_exact, hit_exact, hit_exact]
  ring

/-- A common sample hits both neighborhoods with at least the product
probability. Overlap can only help, even for identical neighborhoods. -/
theorem both_ge_product (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (A B : Finset V) :
    avg ρ (hit A) * avg ρ (hit B) ≤ avg ρ (fun R => hit A R * hit B R) := by
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr h₁) (sub_le_self 1 h₀) (card_union_le A B)
  rw [pow_add] at h
  rw [both_exact, hit_exact, hit_exact]
  linarith

/-- Lemma 6 supplies a factor 1/3. No independence across demands is used. -/
theorem one_hit (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (A : Finset V)
    (h : 1 / 3 ≤ A.card * ρ) : 1 / 4 ≤ avg ρ (hit A) := by
  have hq := sub_nonneg.mpr h₁
  have hpow : (1 + A.card * ρ) * (1 - ρ) ^ A.card ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ ρ)
      A.card) (pow_nonneg hq _))
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by positivity) hq) (by nlinarith [sq_nonneg ρ])
  rw [hit_exact]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg hq A.card)]

theorem two_hits (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (A B : Finset V)
    (ha : 1 / 3 ≤ A.card * ρ) (hb : 1 / 3 ≤ B.card * ρ) :
    1 / 16 ≤ avg ρ (fun R => hit A R * hit B R) := by
  have a := one_hit h₀ h₁ A ha
  have b := one_hit h₀ h₁ B hb
  exact le_trans (by norm_num : (1 : ℝ) / 16 ≤ (1 / 4) * (1 / 4))
    ((mul_le_mul a b (by norm_num) (by linarith)).trans (both_ge_product h₀ h₁ A B))

theorem sum_singleton (R : Finset V) :
    ∑ i : V, hit {i} R = (R.card : ℝ) := by
  have e : ∀ i : V, hit {i} R = if i ∈ R then (1 : ℝ) else 0 := by
    intro i
    by_cases h : i ∈ R <;> simp [hit, h]
  simp_rw [e]
  rw [Fintype.sum_ite_mem R (fun _ => (1 : ℝ))]
  simp

theorem first_moment (ρ : ℝ) :
    avg ρ (fun R : Finset V => (R.card : ℝ)) = Fintype.card V * ρ := by
  simp_rw [← sum_singleton]
  rw [avg_sum ρ univ (fun i : V => hit {i})]
  simp [hit_exact]

theorem joint_singletons (ρ : ℝ) (i j : V) :
    avg ρ (fun R => hit {i} R * hit {j} R) =
      ρ ^ 2 + if i = j then ρ * (1 - ρ) else 0 := by
  rw [both_exact]
  by_cases h : i = j
  · subst j
    simp
    ring
  · simp [h]
    ring

theorem second_moment (ρ : ℝ) :
    avg ρ (fun R : Finset V => (R.card : ℝ) ^ 2) =
      (Fintype.card V * ρ) ^ 2 + Fintype.card V * ρ * (1 - ρ) := by
  have e : ∀ R : Finset V, (R.card : ℝ) ^ 2 =
      ∑ i : V, ∑ j : V, hit {i} R * hit {j} R := by
    intro R
    rw [sq, ← sum_singleton, sum_mul]
    simp_rw [mul_sum]
  simp_rw [e]
  rw [avg_sum ρ univ (fun i R => ∑ j : V, hit {i} R * hit {j} R)]
  have row : ∀ i : V, avg ρ (fun R => ∑ j : V, hit {i} R * hit {j} R) =
      Fintype.card V * ρ ^ 2 + ρ * (1 - ρ) := by
    intro i
    rw [avg_sum ρ univ (fun j R => hit {i} R * hit {j} R)]
    simp only [joint_singletons, sum_add_distrib]
    simp
  simp_rw [row]
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end SlackSparsification.Bernoulli
