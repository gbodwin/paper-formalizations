import ReachabilityPreservers.DirectPrices
namespace ReachabilityPreservers.Network.Layer
open ReachabilityPreservers.Short

inductive Branch where
  | infeasible
  | direct
  | verified
  | fallback
  deriving DecidableEq, Repr

def Branch.calls : Branch → ℕ
  | .infeasible | .direct => 0
  | .verified | .fallback => 1

theorem Branch.bound (s : Branch) : s.calls ≤ 1 := by cases s <;> decide

variable {V : Type} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {f : Oracle}

def empty (V : Type) : Rounding.LP V := ⟨1,0,0,0,0⟩

def solve (f : Oracle) (G Q : Graph V) (d : ℕ) : Branch × Rounding.LP V :=
  if Direct.good G Q d then (.direct,Direct.send G Q)
  else if 2*(Density.closePairs G Q d).card < Q.card then (.infeasible,empty V)
  else
    let y := (matrix G Q d).ask f
    if test (matrix G Q d).system none y then (.verified,result (Short.clear y))
    else (.fallback,(produce G Q d).1)

theorem infeasible (f : Oracle) (G Q : Graph V) (d : ℕ) :
    (solve f G Q d).1 = .infeasible ↔ ¬ ∃ y : Rounding.LP V, y.Feasible G Q d := by
  unfold solve
  split
  next h => simp [show ∃ y : Rounding.LP V, y.Feasible G Q d from ⟨_,Direct.feasible h⟩]
  rw [Cert.can_flow,not_le]
  split
  next h => simp [h]
  next h =>
    dsimp only
    split <;> simp [h]

theorem solved (f : Oracle) (h : ∃ y : Rounding.LP V, y.Feasible G Q d) :
    (solve f G Q d).2.Optimal G Q d := by
  unfold solve
  split
  next g => exact (Direct.exact_cost g).1
  rw [ite_eq_right (not_lt.mpr (Cert.can_flow.mp h))]
  dsimp only
  split
  next m => exact (optimum (Short.LP.accepted m)).1
  exact Cert.flow_sound (passes G Q d) h

theorem bypass (h : Correct f) (G Q : Graph V) (d : ℕ) :
    (solve f G Q d).1 ≠ .fallback := by
  unfold solve
  split
  · simp
  split
  · simp
  next n =>
    have g := Short.LP.good h ((possible G Q d).mpr (le_of_not_gt n)) nonnegative
    simp [g]

theorem oracle_size {b : ℕ}
    (w : ∀ i, (((matrix G Q d).ask f) i).den ≤ 2^b ∧
        (((matrix G Q d).ask f) i).num.natAbs ≤ 2^b)
    (e : (solve f G Q d).1 = .verified) :
    Small (solve f G Q d).2
      (b*(Fintype.card (Short.LP.Col (Column G Q d) (Index G Q d))+1)) := by
  revert e
  unfold solve
  split
  · simp
  split
  · simp
  dsimp only
  split
  · exact fun _ => fields (Short.clear_bound w)
  simp

def tables (f : Oracle) (G : Graph V) : Rounding.Tables V :=
  fun Q => (solve f G Q (Density.depth (Fintype.card V))).2

theorem refines (f : Oracle) (G P : Graph V) : Rounding.Optimizer G P (tables f G) :=
  fun _ _ _ => solved f

def native (G Q : Graph V) (d : ℕ) := solve (fun _ _ _ _ _ _ => 0) G Q d

theorem native_optimal (h : ∃ y : Rounding.LP V, y.Feasible G Q d) :
    (native G Q d).2.Optimal G Q d := solved _ h
end ReachabilityPreservers.Network.Layer
