import Consequences
import Approved
import FigureOne
import Clusters

namespace MLWAS.Continuous.Original.Flow
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {G : Graph V} {S : ℕ → Finset V} {β : V → V → ℝ}

/-- For fixed binary installations the original flow constraints are
    equivalent to the availability of path certificates. Pruning an
    actual certificate family is provided by prune_all. -/
theorem path_optimum (h : Antitone S) (p : ∀ x y, 0 ≤ β x y) (L : ℕ) :
    (∃ R Q, Pruned G S β L R Q ∧ objective G L R = Opt (system G S h β p) L) ∧
    ∀ R, Multi G S β L R → Opt (system G S h β p) L ≤ objective G L R := by
  obtain ⟨⟨R,m,e⟩,b⟩ := binary_optimum (G:=G) h p L
  obtain ⟨Q,q⟩ := path_iff.mpr m
  exact ⟨⟨R,Q,q,e⟩,b⟩
end
end MLWAS.Continuous.Original.Flow
