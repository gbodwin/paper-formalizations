import Spanning.LevelGrow

namespace Spanning.Levels
open Finset
variable {n : ℕ} {I : Input n} (p : Schedule I)

def known (v : Vertex n) (S : Finset (Vertex n)) := decide
  (∃ c, S = group (start p (stop p v)) c ∧ witness p v c ≠ none)

theorem known_sound (v : Vertex n) (S : Finset (Vertex n)) (q : known p v S = true) :
    ∃ w ∈ S, Link (saved p) v w := by
  obtain ⟨c,rfl,w⟩ := of_decide_eq_true q
  cases h : witness p v c with
  | none => contradiction
  | some y =>
    exact ⟨y,mem_group.mpr (witness_ok p h).2.2,recorded_link p (.inr ⟨c,h⟩)⟩

def build : History I.graph p.rounds where
  saved := saved p
  sub := saved_sub p
  stop := stop p
  limit := stop_lt p
  cluster := cluster p
  valid := fun _ _ e => cluster_valid p e
  known := known p
  recorded := known_sound p

theorem known_iff {v w c : Vertex n} (e : start p (stop p v) w = some c) :
    known p v (cluster p (stop p v) w) = true ↔ witness p v c ≠ none := by
  rw [cluster_eq p e,known,decide_eq_true_eq]
  constructor
  · rintro ⟨d,k,h⟩
    have a : w ∈ group (start p (stop p v)) d := k ▸ (mem_group.mpr e)
    have u := Option.some.inj (e.symm.trans (mem_group.mp a))
    exact u.symm ▸ h
  · exact fun h => ⟨c,rfl,h⟩

theorem from_schedule : Spanner I.graph (build p).graph (2*p.rounds-1) :=
  (build p).lemma_6_1

end Spanning.Levels
