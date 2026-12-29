import ShortcutComm.Prediction

/-! Bound the sum of all first-coordinate biases of a partition of the
Boolean cube by its label length. -/
namespace ShortcutComm.Info
open Finset
noncomputable section

def indicator {X : Type} [DecidableEq X] (a b : X) : ℝ := if a = b then 1 else 0

theorem indicator_nonneg {X : Type} [DecidableEq X] (a b : X) : 0 ≤ indicator a b := by
  unfold indicator
  split <;> norm_num

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ} {θ : ℝ}

def bias (f : Cube I → Label r) (i : I) (t : Label r) :=
  ∑ w, indicator (f w) t * sign (w i)

def signal (f : Cube I → Label r) (i : I) := ∑ t, |bias f i t|

def guess (f : Cube I → Label r) (t : Label r) (i : I) : Bool := decide (bias f i t < 0)

theorem best_sign (f : Cube I → Label r) (i : I) (t : Label r) :
    |bias f i t| = sign (guess f t i) * bias f i t := by
  by_cases h : bias f i t < 0
  · rw [abs_of_neg h]; simp [guess,h,sign]
  · rw [abs_of_nonneg (le_of_not_gt h)]; simp [guess,h,sign]

theorem coordinate (f : Cube I → Label r) (i : I) :
    signal f i = ∑ w, agree (guess f (f w) i) (w i) := by
  unfold signal
  simp only [best_sign f i]
  unfold bias
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_eq_single_of_mem (f w) (mem_univ _) (by
    intro t _ ht
    simp [indicator,Ne.symm ht])]
  simp [indicator,agree]

theorem total_signal (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (f : Cube I → Label r) :
    θ * (∑ i, signal f i) ≤ volume I * (r + Fintype.card I * (2*θ^2)) := by
  simp only [coordinate]
  rw [sum_comm]
  exact prediction h0 h1 f (guess f)

end
end ShortcutComm.Info
