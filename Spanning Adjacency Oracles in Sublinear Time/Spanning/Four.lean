import Spanning.Cuts
import Mathlib.Data.Fintype.Pi

/-! Printed p. 9. Repeated maximal forests need not minimize size.
The vertices numbered 1 through 4 in the explanation are 0 through 3 here. -/
namespace Spanning.Four
def first : Graph (Fin 4) := {(0,1),(1,2),(2,3)}
def second : Graph (Fin 4) := {(0,2),(0,3),(1,3)}
def clique := first ∪ second
def cycle : Graph (Fin 4) := insert (0,3) first

theorem cycle_cert : Certificate clique cycle 2 := by
  apply of_cut
  · decide
  · decide

theorem repeated : Layers clique 2 clique := by
  have a : Spans clique first := by
    apply certificate_one.mp
    apply of_cut <;> decide
  have b : Spans (clique \ first) second := by
    apply certificate_one.mp
    apply of_cut <;> decide
  have h := Layers.step a (Layers.step b (.zero _))
  simpa [clique] using h

theorem sizes : first.card = 3 ∧ second.card = 3 ∧ clique.card = 6 ∧
    cycle.card = 4 ∧ cycle.card < clique.card := by decide

end Spanning.Four
