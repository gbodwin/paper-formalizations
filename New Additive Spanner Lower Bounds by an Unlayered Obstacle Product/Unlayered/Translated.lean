import Unlayered.Neighbors
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
namespace Unlayered.LP
open Inner Finset
noncomputable section

abbrev Var := Bool × ℤ
def indices (c : ℤ) := Icc 1 c
def domain (c : ℤ) := (univ : Finset Bool) ×ˢ indices c
def qx (r c i : ℤ) (j : Var) := (if j.1 then X r c j.2 else -X r c j.2) - X r c i
def qy (c i : ℤ) (j : Var) := (if j.1 then Y c j.2 else -Y c j.2) - Y c i

variable {r c i : ℤ} {b : ℝ}
theorem domain_iff (j : Var) : j ∈ domain c ↔ Valid c j.2 := by
  simp [domain,indices,Valid]

theorem translated (j : Var) (hj : j ∈ domain c) :
    Step r c (qx r c i j + X r c i) (qy c i j + Y c i) := by
  refine ⟨j.2,(domain_iff j).mp hj,?_⟩
  unfold qx qy
  cases h : j.1 <;> simp

abbrev feasible (r c i : ℤ) (b : ℝ) :=
  Feasible (domain c) (fun j => (qx r c i j : ℝ)) b
abbrev optimal (r c i : ℤ) (b : ℝ) :=
  Opt (domain c) (fun j => (qx r c i j : ℝ)) (fun j => (qy c i j : ℝ)) b

theorem split (w f : Var → ℝ) :
    dot (domain c) w f =
      dot (indices c) (fun j => w (true,j)) (fun j => f (true,j)) +
      dot (indices c) (fun j => w (false,j)) (fun j => f (false,j)) := by
  simp only [dot,domain,sum_product,Fintype.sum_bool]

theorem sparse_solution (hr : 2*c ≤ r) (hi : Valid c i) (hf : ∃ w, feasible r c i b w) :
    ∃ w, optimal r c i b w ∧ ∀ j k, w j ≠ 0 → w k ≠ 0 → j = k :=
  lp1 hr hi translated hf

end
end Unlayered.LP
