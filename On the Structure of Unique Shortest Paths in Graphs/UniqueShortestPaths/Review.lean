import UniqueShortestPaths.Gordan
import UniqueShortestPaths.Rigidity

/-! Minimal evidence for two wording questions. These are diagnostics, not
assumptions used by the proof. -/
noncomputable section
namespace UniqueShortestPaths
variable {V : Type*}

theorem diagonal_cycle (v : V) :
    (Path.step v (.last v)).boundary = 0 := by
  simp [Path.boundary, Path.flow, Path.source, Path.target]

theorem zero_row_infeasible {I E : Type*} [Fintype E] (A : I → E → ℝ)
    (i : I) (h : A i = 0) : ¬ StrictlyFeasible A := by
  rintro ⟨w,hw⟩
  simpa [h] using hw i

theorem reverse_boundary_ne {a b : V} (hab : a ≠ b) :
    unitV b - unitV a ≠ unitV a - unitV b := by
  classical
  intro h
  have hx := congrFun h a
  simp [unitV, hab] at hx
  linarith

/-- In particular, identifying opposite arcs cannot preserve Definition 2.3. -/
theorem no_undirected_incidence {U : Type*} (arc : V → V → U) (d : U → V → ℝ)
    {a b : V} (hab : a ≠ b) (eq : arc a b = arc b a)
    (h : ∀ x y, x ≠ y → d (arc x y) = unitV y - unitV x) : False :=
  reverse_boundary_ne hab ((h a b hab).symm.trans ((congrArg d eq).trans (h b a hab.symm)))

end UniqueShortestPaths
