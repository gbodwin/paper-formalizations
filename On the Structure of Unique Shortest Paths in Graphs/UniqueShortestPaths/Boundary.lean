import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! §2.1–2.2. Nonempty vertex sequences. Repeated vertices are allowed.
Only unequal ordered pairs index the two boundary maps. -/
noncomputable section
namespace UniqueShortestPaths
open Finset
open scoped Classical
variable {V : Type*}
abbrev Arc (V : Type*) := {p : V × V // p.1 ≠ p.2}
abbrev Vector (V : Type*) := Arc V → ℝ

inductive Path (V : Type*) where
  | last (v : V)
  | step (v : V) (tail : Path V)
  deriving DecidableEq

def Path.source : Path V → V
  | last v | step v _ => v

def Path.target : Path V → V
  | last v => v
  | step _ p => p.target

def Path.nodes : Path V → List V
  | last v => [v]
  | step v p => v :: p.nodes

def Path.Simple (p : Path V) := p.nodes.Nodup

def edge (a b : V) : Vector V :=
  if h : a ≠ b then Pi.single (⟨(a,b), h⟩ : Arc V) 1 else 0

def unitV (a : V) : V → ℝ := Pi.single a 1

def Path.flow : Path V → Vector V
  | last _ => 0
  | step a p => edge a p.source + p.flow

def Path.boundary (p : Path V) : Vector V := p.flow - edge p.source p.target

@[simp] theorem edge_diag (a : V) : edge a a = 0 := by simp [edge]

theorem edge_nonneg (a b : V) : 0 ≤ edge a b := by
  intro e
  by_cases h : a ≠ b
  · simp [edge, h, Pi.single_apply]
    split <;> simp
  · simp [edge, h]

theorem Path.nonneg (p : Path V) : 0 ≤ p.flow := by
  induction p with
  | last => exact le_rfl
  | step a p ih => exact fun e => add_nonneg (edge_nonneg a p.source e) (ih e)

variable [Fintype V]

def incidence : Vector V →ₗ[ℝ] (V → ℝ) where
  toFun x := ∑ e : Arc V, x e • (unitV e.val.2 - unitV e.val.1)
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [smul_sum, mul_smul]

@[simp] theorem incidence_edge (a b : V) :
    incidence (edge a b) = unitV b - unitV a := by
  by_cases h : a ≠ b
  · simp [incidence, edge, h, Pi.single_apply, ite_smul]
  · simp [not_ne_iff.mp h]

@[simp] theorem Path.incidence_flow (p : Path V) :
    incidence p.flow = unitV p.target - unitV p.source := by
  induction p with
  | last v => simp [flow, source, target]
  | step a p ih => simp [flow, source, target, ih, sub_add_sub_cancel']

/-- Fact 2.4 on the generating paths. -/
@[simp] theorem Path.incidence_boundary (p : Path V) : incidence p.boundary = 0 := by
  simp [boundary]

/-- Fact 2.4 on arbitrary finite formal combinations. -/
theorem boundary_squared {I : Type*} (s : Finset I) (a : I → ℝ) (p : I → Path V) :
    incidence (∑ i ∈ s, a i • (p i).boundary) = 0 := by simp [map_sum]

def Path.cost (w : Vector V) : Path V → ℝ
  | last _ => 0
  | step a p => (edge a p.source ⬝ᵥ w) + p.cost w

theorem Path.cost_flow (w : Vector V) (p : Path V) : p.cost w = p.flow ⬝ᵥ w := by
  induction p with
  | last v => simp [flow, cost]
  | step a p ih => simp [flow, cost, add_dotProduct, ih]

/-- Fact 2.5 with the diagonal ignored as in Def. 2.2. -/
theorem Path.cost_boundary (w : Vector V) (p : Path V) :
    p.cost w = (p.boundary + edge p.source p.target) ⬝ᵥ w := by
  simp [boundary, cost_flow]

end UniqueShortestPaths
