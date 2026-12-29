import PartLoops
noncomputable section
open scoped Classical RealInnerProductSpace
open Finset
namespace GraphRegularity.Gate.Intro
variable {V L : Type} [Fintype V] [Fintype L]
def piece (f : V → L) (C : Cut V) (b : L × L) : Cut V :=
  (fun i => C.1 i && decide (f i = b.1),fun i => C.2 i && decide (f i = b.2))
omit [Fintype V] [Fintype L] in
theorem splits (f : V → L) (C : Cut V) : GraphRegularity.Within f (piece f C) := by
  intro b p h
  simp [inside,piece] at h
  exact Prod.ext h.1.2 h.2.2
theorem compare (A : Mat V) (f : V → L) (C : Cut V) :
    |rect A C| ≤ tests A (piece f C) := by
  apply le_trans _ (abs_sum_le_sum_abs _ _)
  apply le_of_eq
  congr 1
  unfold rect
  rw [sum_comm (s:=univ (α:=L × L))]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_eq_single (f p.1,f p.2)]
  · simp [piece,inside]
  · intro b h
    exact ite_eq_right (fun e => h (splits f C _ _ e).symm)
theorem trivial (A : Mat V) (h : ∀ p, |A p| ≤ 1) {f : V → L} {C : L × L → Cut V}
    (u : GraphRegularity.Within f C) : tests A C ≤ (Fintype.card V:ℝ)^2 := by
  apply (tests_le A u).trans
  simpa [sq] using sum_le_sum (s:=univ) (fun p _ => h p)
end GraphRegularity.Gate.Intro
