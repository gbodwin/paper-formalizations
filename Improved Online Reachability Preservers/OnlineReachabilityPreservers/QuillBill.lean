import OnlineReachabilityPreservers.QuillChance

/-! Select a coloring meeting a weighted requirement on extra labels. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison.Quill
open Finset Corner
local notation "Before" => SourceAudit.BeforeIn
variable {n p k q B i j t C M : ℕ} {rows : Family n p} {S : Finset (Point n p)}
variable [NeZero q] {e : Point n p} {F : Finset (Mask n p)} {w : Mask n p → ℚ}

structure Cheap (e : Point n p) (q : ℕ) (F : Finset (Mask n p)) (w : Mask n p → ℚ) : Prop where
  off : ∀ T ∈ F, Away e T
  nonneg : ∀ T ∈ F, 0 ≤ w T
  low : 2 * cost q F w ≤ 1

theorem total (h : Cheap e q F w) :
    2 * (∑ f : Palette n p q, bill F w (boxOf e f)) ≤ Fintype.card (Palette n p q) := by
  have avg : ∑ f : Palette n p q, bill F w (boxOf e f) ≤
      Fintype.card (Palette n p q) * cost q F w := by
    unfold bill cost
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun T m => one (h.off T m) (h.nonneg T m)
  linarith only [avg, mul_le_mul_of_nonneg_left h.low
    (Nat.cast_nonneg (α := ℚ) (Fintype.card (Palette n p q)))]

theorem choice (h : Cheap e q F w) {A : Finset (Palette n p q)}
    (many : Fintype.card (Palette n p q) < 2*A.card) :
    ∃ f ∈ A, bill F w (boxOf e f) < 1 := by
  by_contra! all
  have le : (A.card : ℚ) ≤ ∑ f : Palette n p q, bill F w (boxOf e f) := by
    calc
      _ = ∑ _f ∈ A, (1:ℚ) := by simp
      _ ≤ ∑ f ∈ A, bill F w (boxOf e f) := sum_le_sum all
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ =>
        sum_nonneg fun T m => by split <;> first | exact h.nonneg T m | exact le_rfl
  have big : (Fintype.card (Palette n p q) : ℚ) < 2*A.card := by exact_mod_cast many
  linarith only [total h,le,big]

end OnlineReachabilityPreservers.Comparison.Quill
