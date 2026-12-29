import GreedyShortcuts.ChainCoverPreparedCertificate
import GreedyShortcuts.NormalizedReachability

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open DirectedPaths CanonicalSegments NormalizedReachability

/-- A finite strict input DAG supplies the rank used on the proof side
of the native topological worklist. The host does not read this function. -/
theorem originalEdges_strictRank (n : ℕ) (records : List (ℕ × ℕ))
    (hRange : ∀ e ∈ records, e.1 < n ∧ e.2 < n)
    (hDag : Acyclic (edgeGraph (originalEdges n records))) :
    ∃ rank : ℕ → ℕ, ∀ e ∈ records, e.1 ≠ e.2 → rank e.1 < rank e.2 := by
  classical
  let G := edgeGraph (originalEdges n records)
  refine ⟨fun v => if hv : v < n then (ancestors G ⟨v,hv⟩).card else 0,?_⟩
  intro e he hne
  obtain ⟨hu,hv⟩ := hRange e he
  let u : Fin n := ⟨e.1,hu⟩
  let v : Fin n := ⟨e.2,hv⟩
  have hDistinct : u ≠ v := fun h => hne (congrArg Fin.val h)
  have hEdge : G u v := mem_originalEdges.mpr ⟨he,hDistinct⟩
  simp only [dite_eq_left hu,dite_eq_left hv]
  exact ancestor_card_lt hDag (reachable_edge hEdge) hDistinct

end GreedyShortcuts.ChainCoverFlow.SparseInput
