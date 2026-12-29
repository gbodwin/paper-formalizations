import PathDiscrepancy.Ladder

/-! Diagnostic for the unnumbered statement on p. 40. In the first
displayed Hadamard row all eight vertical edges are selected. The two
routes here have identical endpoints, so a shorter exhibited competitor
suffices to refute stretch at most two. -/
namespace PathDiscrepancy.Diagnostics
open Finset Ordered Ladder

def unitWeight (_ _ : Ladder.V) : ℤ := 1

theorem eight_switches :
    let p := path (range 8) true 8
    let q := path ∅ true 8
    p.Nodup ∧ q.Nodup ∧ (∀ u ∈ p, u.1 < 8) ∧ (∀ u ∈ q, u.1 < 8) ∧
      route grid (7,true) (0,true) p ∧ route grid (7,true) (0,true) q ∧
      cost unitWeight p = 15 ∧ cost unitWeight q = 7 ∧
      2 * cost unitWeight q < cost unitWeight p := by
  dsimp only
  exact ⟨(simple _ _ _).1,(simple _ _ _).1,(simple _ _ _).2,(simple _ _ _).2,
    ⟨by decide,by decide,walk _ _ _⟩,⟨by decide,by decide,walk _ _ _⟩,
    by decide,by decide,by decide⟩

end PathDiscrepancy.Diagnostics
