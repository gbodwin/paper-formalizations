import Spanning.GeneralReady

namespace Spanning.Stage
open Finset GeneralRead Multi Scan
variable {n l r j : ℕ} {I : Input n} {m : Mode}

theorem run_valid (lp : 0 < l) (le : l ≤ n) (z : SeedAt I l r j) (a : Layer n)
    (eq : (run I m lp r j z).val = some a) : Valid a := by
  unfold run at eq
  dsimp only at eq
  split at eq
  · contradiction
  · cases eq
    refine ⟨?_,?_,Nat.mul_le_mul_left 2 le⟩
    · exact (Prepare.assemble_ready _ _ _ _ rfl).1
    · exact (Prepare.assemble_ready _ _ _ _ rfl).2

theorem loop_answers (I : Input n) (hn : 2 ≤ n) (m : Mode) (r : ℕ) (z : Seeds I m r) :
    ∃ H ⊆ I.graph, Checks m I (loop I hn m r z).val H := by
  apply checks_any
  intro c eq
  unfold loop at eq
  dsimp only at eq
  split at eq
  · contradiction
  · cases eq
    constructor
    · apply (List.length_filterMap_le _ _).trans
      simpa using axis_count I.graph (base m n)
    · intro a ha
      obtain ⟨i,_,h⟩ := List.mem_filterMap.mp ha
      exact run_valid (scale_pos hn i) (bounded i) (z i) a h

end Spanning.Stage
