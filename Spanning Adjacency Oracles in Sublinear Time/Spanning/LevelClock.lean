import Spanning.LevelMaterial

namespace Spanning.Levels
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n k j : ℕ} {I : Input n} {b : Bias K}

theorem limit_simple (hn : 2 ≤ n) (k s : ℕ) :
    buildLimit n (k+1) s ≤ ((k+1)*n+s)*(260+50*height n) := by
  have a := Nat.mul_le_mul_left k hn
  have b := Nat.zero_le (k*n*height n)
  have c := Nat.zero_le (n*height n)
  unfold buildLimit
  linarith

def deterministicLimit (I : Input n) (k j : ℕ) (ρ : K) :=
  (((k:K)+1)*n+((k:K)+1)*(n+4*j*I.graph.card/ρ))*(260+50*height n)

theorem material_time [FloorSemiring K] {ρ : K} {a : Tape n k}
    (hn : 2 ≤ n) (hp : 1 ≤ ρ) (m : (paper b I k ρ j).mass a ≠ 0) (u : Requests n) :
    ((material (plan I a) u).steps:K) ≤ deterministicLimit I k j ρ := by
  have e : (material (plan I a) u).steps ≤ buildLimit n (k+1) (sampled I a) := by
    rw [← reads_total]
    exact material_steps _ _
  apply (Nat.cast_le.mpr (e.trans (limit_simple hn k _))).trans
  rw [deterministicLimit]
  push_cast
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (sampled_budget m hp)) (by positivity)

theorem Law.support_mono {A : Type} [Fintype A] (μ : Law K A) {P Q : A → Prop}
    (h : ∀ a, μ.mass a ≠ 0 → P a → Q a) : μ.prob P ≤ μ.prob Q := by
  classical
  unfold Law.prob Law.mean
  apply sum_le_sum
  intro a _
  by_cases m : μ.mass a = 0
  · simp [m]
  by_cases p : P a
  · simp [p,h a m p]
  · simp only [p,ite_false,mul_zero]
    split <;> simp [μ.positive a]

end Spanning.Levels
