import Spanning.Lower
import Mathlib.Data.Fintype.Perm

namespace Spanning.Lower
open Finset
variable {n t : ℕ} {A : Type}

theorem observed_run (I J : Input n) (T : Tree n A t)
    (same : ∀ p : Probe n, p.touches I ⊆ T.observed I → J.reply p = I.reply p) :
    T.run J = T.run I := by
  induction T with
  | done => rfl
  | call p next ih =>
    have a : J.reply p = I.reply p := same p (subset_union_left)
    have b := ih (I.reply p) (fun q h => same q (Subset.trans h subset_union_right))
    simp only [Tree.run,a,b]

theorem observed_answer (I J : Input n) (T : Program n t 0)
    (same : ∀ p : Probe n, p.touches I ⊆ T.observed I → J.reply p = I.reply p) :
    respond J T = respond I T := by
  funext x y
  rw [respond,respond,observed_run I J T same,query_zero J I]

theorem entry_fixed (I : Input n) (u : Vertex n) (j : ℕ)
    (f : Vertex n → Vertex n)
    (fix : ∀ v ∈ (Probe.entry u j).touches I, f v = v) :
    (I.entry u j).map f = I.entry u j := by
  cases h : I.entry u j with
  | none => rfl
  | some v =>
    have m : v ∈ (Probe.entry u j).touches I := by simp [Probe.touches,h]
    exact congrArg some (fix v m)

end Spanning.Lower
