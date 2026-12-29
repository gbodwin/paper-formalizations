import RuleCap
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.Rule
open GraphRegularity.Dynamic Algorithmic Algorithmic.Fast Algorithmic.Arithmetic Calibrated TableRun
variable {V : Type} [Fintype V] (rule : Rule V)
open Loops Algorithmic.Quad
variable [Nonempty V] {A : Mat V} {C ε : ℝ} {κ s a : ℕ} {Q : Mat V → Cut V}
theorem size_bound (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : Oracle.Guarantee Q κ) (bin : Binary A) (he : 0 < ε) (hu : ε ≤ 1)
    (hc : 0 ≤ C) (ha : 0 < a) (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) :
    if useDP A then
      Cap (initial rule A (tol κ (ε/2) (m A)) Q κ) (Fast.factor κ a) ⌈4/ε⌉₊
    else (pool A).card ≤ 2^⌈128*(2*C)^2⌉₊ * (Fintype.card V+1) := by
  have p := adjusted bin hc pr
  have scale := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hs
  have left := (le_max_left _ _).trans scale
  have right := (le_max_right _ _).trans scale
  split
  · rename_i h
    have den : 2/(ε/2) ≤ (⌈4/ε⌉₊:ℝ) := by rw [show 2/(ε/2) = 4/ε by ring]; exact Nat.le_ceil _
    have need : Calibrated.budget a ⌈4/ε⌉₊ ≤ s := by
      have le : (⌈4/ε⌉₊:ℝ) ≤ 5/ε := by
        apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4/ε)).le.trans
        field_simp; linarith
      have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2)
        (sq_nonneg (a:ℝ))
      have g : (a:ℝ)^2 * (5/ε)^2 ≤ s := by field_simp; linarith only [left]
      unfold Calibrated.budget
      rw [mul_pow]
      exact_mod_cast j.trans g
    exact cap rule vec hk hq h.1 (by positivity) ha factorA den need p
  · rename_i h
    apply (size A).trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    suffices hw : 2*m A ≤ 128*(2*C)^2 by
      exact_mod_cast ((few bin).trans hw).trans (Nat.le_ceil _)
    by_cases hp : 0 < m A
    · have heavy : m A < loops A := lt_of_not_ge (fun g => h ⟨hp,g⟩)
      have small : (s:ℝ)*ε^2 ≤ s := mul_le_of_le_one_right (Nat.cast_nonneg _)
        (pow_le_one₀ he.le hu)
      have room : 8*(2*C) ≤ Real.sqrt s :=
        Real.le_sqrt_of_sq_le (by linarith only [right,small,sq_nonneg C])
      have pos : 0 < s := Nat.cast_pos.mp
        (lt_of_lt_of_le (by positivity : (0:ℝ) < 25*(a:ℝ)^2) (left.trans small))
      linarith only [loop_bound bin (by positivity) pos room heavy p,sq_nonneg C]
    · linarith only [le_of_not_gt hp,sq_nonneg C]

end GraphRegularity.Rule
