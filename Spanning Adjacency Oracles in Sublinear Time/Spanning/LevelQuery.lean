import Spanning.LevelBuild

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

/-- Only the earlier endpoint's finalization round is consulted. Both
labels are read at the start of that round. -/
def side (v w : Vertex n) :=
  let a := start p (stop p v)
  let c := (a w).getD w
  !(decide (a v = some c) || (witness p v c).isSome)

theorem side_eq {v w : Vertex n} (h : stop p v ≤ stop p w) :
    side p v w = (build p).test v w := by
  obtain ⟨c,e⟩ := (stage_iff p).mpr h
  have q : known p v (cluster p (stop p v) w) = (witness p v c).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [known_iff p e,Option.isSome_iff_ne_none]
  change side p v w = !(decide (v ∈ cluster p (stop p v) w) ||
    known p v (cluster p (stop p v) w))
  rw [q,cluster_eq p e]
  simp [side,e,mem_group]

def lookup (e : Edge n) :=
  decide (e ∈ saved p) ||
    if stop p e.1 ≤ stop p e.2 then side p e.1 e.2 else side p e.2 e.1

theorem lookup_eq (e : Edge n) : lookup p e = (build p).reply e := by
  unfold lookup History.reply
  change _ = (decide (e ∈ saved p) ||
    if stop p e.1 ≤ stop p e.2 then (build p).test e.1 e.2 else (build p).test e.2 e.1)
  by_cases yes : stop p e.1 ≤ stop p e.2
  · rw [ite_eq_left yes,ite_eq_left yes,side_eq p yes]
  · rw [ite_eq_right yes,ite_eq_right yes,side_eq p (Nat.le_of_not_ge yes)]

def answers (v w : Vertex n) := lookup p (key v w)

theorem lemma_six :
    let H := I.graph.filter fun e => lookup p e
    Spanner I.graph H (2*p.rounds-1) ∧
    ∀ u v, answers p u v = answers p v u ∧
      ((I.adj u v && answers p u v) = true ↔ key u v ∈ H) ∧
      (key u v ∈ I.graph → (answers p u v = true ↔ key u v ∈ H)) := by
  intro H
  refine ⟨?_,?_⟩
  · have e : H = (build p).graph := by
      ext x
      simp [H,History.graph,lookup_eq]
    rw [e]
    exact from_schedule p
  · intro u v
    refine ⟨by unfold answers; rw [key_swap],?_,?_⟩
    · simp [Input.adj,answers,H]
    · intro e
      simp [answers,H,e]

end Spanning.Levels
