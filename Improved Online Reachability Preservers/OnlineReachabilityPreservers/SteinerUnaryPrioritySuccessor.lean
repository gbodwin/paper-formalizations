import OnlineReachabilityPreservers.DeterministicListWork
import Mathlib.Data.List.Sort

/-! The ascending unary vertex order realizes the paper's feasible old-edge priority. -/

namespace OnlineReachabilityPreservers

open Finset

private theorem priorityLeast_eq_find {V : Type} [LinearOrder V]
    (candidates : List V) (ascending : candidates.Pairwise (· ≤ ·)) (eligible : V → Prop)
    [DecidablePred eligible] :
    least? (candidates.toFinset.filter eligible) = candidates.find? (fun v => decide (eligible v)) := by
  induction candidates with
  | nil => simp [least?]
  | cons head rest ih =>
    obtain ⟨before,remaining⟩ := List.pairwise_cons.mp ascending
    by_cases accept : eligible head
    · have available : head ∈ (head::rest).toFinset.filter eligible := by simp [accept]
      obtain ⟨first,found⟩ := least?_some ⟨head,available⟩
      have least := least?_le found available
      have present : first ∈ head::rest :=
        List.mem_toFinset.mp (Finset.mem_filter.mp (least?_mem found)).1
      have beforeFirst : head ≤ first := by
        rcases List.mem_cons.mp present with rfl | later
        · exact le_rfl
        · exact before first later
      rw [found,le_antisymm least beforeFirst]
      simp [accept]
    · have same : (head::rest).toFinset.filter eligible = rest.toFinset.filter eligible := by
        ext v
        simp only [List.toFinset_cons,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨rfl | inRest,allowed⟩
          · exact (accept allowed).elim
          · exact ⟨inRest,allowed⟩
        · exact fun ⟨inRest,allowed⟩ => ⟨Or.inr inRest,allowed⟩
      rw [same,ih remaining]
      simp [accept]

/-- Scan the ascending vertex names for the first eligible successor of the current vertex. -/
def steinerUnaryLeastSuccessor {n : ℕ} (arcs : Arcs (Fin n)) (eligible : Finset (Fin n)) (u : Fin n) :
    Option (Fin n) :=
  (List.finRange n).find? fun v => decide (v ∈ eligible ∧ Edge arcs u v)

/-- The first successful candidate has the minimum eligible vertex rank. -/
theorem steinerUnaryLeastSuccessor_eq {n : ℕ} (arcs : Arcs (Fin n)) (eligible : Finset (Fin n)) (u : Fin n) :
    steinerUnaryLeastSuccessor arcs eligible u = least? (eligible.filter (Edge arcs u)) := by
  have same : (List.finRange n).toFinset.filter (fun v => v ∈ eligible ∧ Edge arcs u v) =
      eligible.filter (Edge arcs u) := by ext v; simp
  rw [steinerUnaryLeastSuccessor,← priorityLeast_eq_find _ (List.pairwise_le_finRange n),same]

/-- Try every eligible old successor before falling back to the full graph. -/
def steinerUnaryPrioritySuccessor {n : ℕ} (G H : Arcs (Fin n)) (eligible : Finset (Fin n)) (u : Fin n) :
    Option (Fin n) :=
  (steinerUnaryLeastSuccessor H eligible u).or (steinerUnaryLeastSuccessor G eligible u)

/-- The two ascending scans return exactly the formal priority successor. -/
theorem steinerUnaryPrioritySuccessor_eq {n : ℕ} (G H : Arcs (Fin n)) (eligible : Finset (Fin n)) (u : Fin n) :
    steinerUnaryPrioritySuccessor G H eligible u = nextVertex G H eligible u := by
  simp only [steinerUnaryPrioritySuccessor,steinerUnaryLeastSuccessor_eq,nextVertex]

end OnlineReachabilityPreservers
