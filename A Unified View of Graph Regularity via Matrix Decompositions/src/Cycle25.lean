import GraphRegularity.Appendix
noncomputable section
open Finset
namespace GraphRegularity.Cycle25
open Appendix
abbrev V := Fin 5
def edge (p : V × V) := p.1 + 1 = p.2 ∨ p.2 + 1 = p.1
instance dec (p : V × V) : Decidable (edge p) := by unfold edge; infer_instance
def G : Mat V := fun p => if edge p then 1 else 0
def R : Mat V := fun p => G p - 2/5
def d : V → ℝ := fun _ => 1
def count5 (S : V → Bool) : ℤ := ∑ i, if S i then 1 else 0
def grid (C : Cut V) := count5 C.1 * count5 C.2
def edges (C : Cut V) : ℤ :=
  ∑ p : V × V, if inside C p then (if edge p then 1 else 0) else 0

set_option maxHeartbeats 12000000 in
theorem enumeration : ∀ C : Cut V,
    (edges C)^2 ≤ 4 * grid C ∧
    (0 < grid C → (edges C)^2 = 4 * grid C → grid C = 25) ∧
    (5 * edges C - 2 * grid C)^2 ≤ 18 * grid C := by
  decide +kernel

theorem vol_eq (S : V → Bool) : vol d S = count5 S := by simp [vol,d,count5]
theorem grid_eq (C : Cut V) : vol d C.1 * vol d C.2 = grid C := by simp [grid,vol_eq]
theorem edges_eq (C : Cut V) : rect G C = edges C := by simp [G,rect,edges]
theorem res (C : Cut V) : rect R C = rect G C - 2/5 * grid C := by
  have h : (∑ p : V × V, if inside C p then (1:ℝ) else 0) = grid C := by
    rw [← grid_eq,vol,vol,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    cases h1 : C.1 i <;> cases h2 : C.2 j <;> simp [inside,d,h1,h2]
  rw [← h,rect,rect,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold R
  split <;> simp

theorem squared (C : Cut V) : (rect R C)^2 ≤ 18/25 * (vol d C.1 * vol d C.2) := by
  have h : (5*(edges C:ℝ)-2*grid C)^2 ≤ 18*grid C := by exact_mod_cast (enumeration C).2.2
  rw [res,edges_eq,grid_eq]
  linarith

theorem best : ∃ C : Cut V, vol d C.1 * vol d C.2 = 2 ∧ rect R C = 6/5 := by
  refine ⟨(fun i => decide (i = 0),fun j => decide (j = 1 ∨ j = 4)),?_⟩
  rw [res,edges_eq,grid_eq]
  have h : grid ((fun i => decide (i = 0)),fun j => decide (j = 1 ∨ j = 4)) = 2 ∧
      edges ((fun i => decide (i = 0)),fun j => decide (j = 1 ∨ j = 4)) = 2 := by decide +kernel
  rw [h.1,h.2]
  norm_num
end GraphRegularity.Cycle25
