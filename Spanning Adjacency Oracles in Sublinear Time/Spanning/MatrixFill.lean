import Spanning.Decoder

/-! Printed p. 1. A matrix slot is a single bit written by one instruction.
The buffer is initially arbitrary. The trace may depend on its initial contents. -/
namespace Spanning.MatrixFill
open Finset
variable {n : ℕ}

abbrev Buffer (n : ℕ) := Edge n → Bool
abbrev Write (n : ℕ) := Edge n × Bool

def applyTrace (m : Buffer n) (ws : List (Write n)) :=
  ws.foldl (fun b w => Function.update b w.1 w.2) m

theorem untouched (ws : List (Write n)) (m : Buffer n) (e : Edge n)
    (miss : e ∉ ws.map Prod.fst) : applyTrace m ws e = m e := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    exact (ih (Function.update m w.1 w.2) miss.2).trans (Function.update_of_ne miss.1 ..)

theorem worst_case (target : Buffer n) (algorithm : Buffer n → List (Write n))
    (ok : ∀ m, applyTrace m (algorithm m) = target) :
    ∃ m, n^2 ≤ (algorithm m).length := by
  let m := fun e => !(target e)
  let ws := algorithm m
  have all : univ ⊆ (ws.map Prod.fst).toFinset := by
    intro e _
    rw [List.mem_toFinset]
    by_contra bad
    have h := untouched ws m e bad
    change applyTrace m (algorithm m) e = !(target e) at h
    rw [ok] at h
    cases b : target e <;> simp [b] at h
  refine ⟨m,?_⟩
  simpa [Edge,Vertex,ws,pow_two] using (card_le_card all).trans (List.toFinset_card_le _)

end Spanning.MatrixFill
