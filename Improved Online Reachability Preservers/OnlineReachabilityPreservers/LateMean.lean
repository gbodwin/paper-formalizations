import OnlineReachabilityPreservers.LatePayment

/-! Average the residual squared sums jointly over the base and middle
paths. The triangle inequality avoids a logarithmic loss. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Late
open Finset
private theorem sqrt_sum_sq_triangle {A B : Type*} (s : Finset A) (t : Finset B)
    (f : A → B → ℝ) :
    Real.sqrt (∑ a ∈ s, (∑ b ∈ t, f a b)^2) ≤
      ∑ b ∈ t, Real.sqrt (∑ a ∈ s, (f a b)^2) := by
  let norm (b : B) := Real.sqrt (∑ a ∈ s, (f a b)^2)
  have bound : (∑ a ∈ s, (∑ b ∈ t, f a b)^2) ≤ (∑ b ∈ t, norm b)^2 := calc
    _ = ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ t, f a b*f a c := by
      apply sum_congr rfl
      intro a _
      rw [pow_two, sum_mul]
      simp only [mul_sum]
    _ = ∑ b ∈ t, ∑ c ∈ t, ∑ a ∈ s, f a b*f a c := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      exact sum_comm
    _ ≤ ∑ b ∈ t, ∑ c ∈ t, norm b*norm c :=
      sum_le_sum fun b _ => sum_le_sum fun c _ =>
        Real.sum_mul_le_sqrt_mul_sqrt s (fun a => f a b) (fun a => f a c)
    _ = _ := by rw [pow_two, sum_mul]; simp only [mul_sum]
  exact (Real.sqrt_le_sqrt bound).trans_eq
    (Real.sqrt_sq (sum_nonneg (fun b _ => Real.sqrt_nonneg _) : 0 ≤ ∑ b ∈ t, norm b))

variable {I : Type*} [Fintype I]

theorem triangle (g : I → ℕ → I → ℕ) (D : ℕ) :
    Real.sqrt (uniformMean (fun b => ∑ i, (volume (g b) D i:ℝ)^2)) ≤
      2 * ∑ j ∈ bands D, (2:ℝ)^j * Real.sqrt (uniformMean fun b => ∑ i, (g b j i:ℝ)^2) := by
  let U (a : I × I) (j : ℕ) : ℝ := (2:ℝ)^j * (g a.1 j a.2:ℝ)
  let S (j : ℕ) := ∑ b : I, ∑ i, (g b j i:ℝ)^2
  let P : ℝ := Fintype.card I
  have norms (j : ℕ) : Real.sqrt (∑ a : I × I, (U a j)^2) =
      (2:ℝ)^j * Real.sqrt (S j) := by
    simp only [U,mul_pow,← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Fintype.sum_prod_type]
  have bound := sqrt_sum_sq_triangle (univ : Finset (I × I)) (bands D) U
  simp only [norms] at bound
  rw [Fintype.sum_prod_type] at bound
  have nonneg (j) : 0 ≤ S j := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have eq (b i : I) : (volume (g b) D i:ℝ) = ∑ j ∈ bands D, U (b,i) j := by
    simp only [volume,U,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [uniformMean,eq]
  rw [Real.sqrt_div (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  refine (div_le_div_of_nonneg_right bound (Real.sqrt_nonneg _)).trans ?_
  rw [sum_div]
  refine le_trans ?_ (le_mul_of_one_le_left (sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by norm_num : (1:ℝ) ≤ 2))
  apply sum_le_sum
  intro j _
  change (2:ℝ)^j * Real.sqrt (S j) / Real.sqrt P ≤ (2:ℝ)^j * Real.sqrt (S j / P)
  rw [Real.sqrt_div (nonneg j),mul_div_assoc]

private theorem uniformMean_add {I : Type*} [Fintype I] (f g : I → ℝ) :
    uniformMean (fun i => f i+g i) = uniformMean f+uniformMean g := by
  simp only [uniformMean, sum_add_distrib, add_div]

private theorem uniformMean_mul {I : Type*} [Fintype I] (f : I → ℝ) (C : ℝ) :
    uniformMean (fun i => C*f i) = C*uniformMean f := by
  simp only [uniformMean, ← mul_sum, mul_div_assoc]

private theorem uniformMean_const {I : Type*} [Fintype I] (hp : 0 < Fintype.card I) (C : ℝ) :
    uniformMean (fun _ : I => C) = C := by
  simp only [uniformMean, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hp).ne'

theorem mean_cost (g : I → ℕ → I → ℕ) (D : ℕ) (q : I → ℝ) (Y : ℝ)
    (hp : 0 < Fintype.card I)
    (bound : ∀ b, q b ≤ 4 * (∑ i, (volume (g b) D i:ℝ)^2) + Y) :
    uniformMean q ≤ 4 * uniformMean (fun b => ∑ i, (volume (g b) D i:ℝ)^2) + Y := by
  refine (uniformMean_mono bound).trans_eq ?_
  rw [uniformMean_add,uniformMean_mul,uniformMean_const hp]

theorem mean_moment (g : I → ℕ → I → ℕ) (size : ℕ → I → ℕ) (j : ℕ) (k l m b : ℝ)
    (bound : ∀ t, (∑ i, (g t j i:ℝ)^2) ≤ k * size j t + l * (size j t:ℝ)^(3/2:ℝ) +
      m * (size j t:ℝ)^(1/b)) :
    let P (r : ℝ) := uniformMean (fun t => (size j t:ℝ)^r)
    uniformMean (fun t => ∑ i, (g t j i:ℝ)^2) ≤ k*P 1 + l*P (3/2) + m*P (1/b) := by
  refine (uniformMean_mono bound).trans_eq ?_
  simp only [uniformMean_add,uniformMean_mul,Real.rpow_one]

end OnlineReachabilityPreservers.Late
