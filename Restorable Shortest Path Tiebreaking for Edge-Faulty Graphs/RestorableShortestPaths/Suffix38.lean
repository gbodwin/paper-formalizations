import RestorableShortestPaths.AppendixRank

/-! Appendix B, Lemma 38(2) of arXiv:2102.10174v4, PDF p. 24.
The source uses i ≥ j in its first union and k ≥ j in its second.
Here j,i stay fixed. The two ranges are k = j with ℓ ≥ i, and k > j
with arbitrary ℓ. This is an external check of the existing tree model
only. It makes no choice of widths or new convention for terminal labels. -/

namespace RestorableShortestPaths.AppendixTree.Suffix38
open Comb
variable {ds : List ℕ} {d : ℕ}

def leaves : (ws : List ℕ) → List (Leaf ws)
  | [] => [.stop]
  | w :: ws => (List.finRange w).flatMap fun k => (leaves ws).map (Leaf.branch k)

theorem complete (p : Leaf ds) : p ∈ leaves ds := by
  induction p with
  | stop => simp [leaves]
  | branch k p ih =>
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨p, ih, rfl⟩⟩

def suffix (q : Leaf ds) := (leaves ds).filter fun p => decide (q.rank ≤ p.rank)

theorem member (q p : Leaf ds) : p ∈ suffix q ↔ ¬p.before q := by
  simp only [suffix, List.mem_filter, complete, true_and, decide_eq_true_eq, rank_before,
    Nat.not_lt]

/-- Ranks start at zero. Adding one to both indices preserves the paper's comparisons. -/
theorem corrected_indices (j k : Fin d) (i ℓ : Leaf ds) :
    Leaf.branch k ℓ ∈ suffix (.branch j i) ↔ j < k ∨ (k = j ∧ i.rank ≤ ℓ.rank) := by
  rw [member]
  change ¬ (k < j ∨ (k = j ∧ ℓ.before i)) ↔ _
  rw [rank_before]
  omega

/-- The entire union is deleted at once, including the target's own label. -/
theorem corrected_walk (q : Leaf ds) :
    Walk ((restricted ds).without ((suffix q).flatMap Leaf.faults)) [] q.word.reverse q.path :=
  (lex_union q _).mpr fun p hp => (member q p).mp hp

theorem corrected_finite (q : Leaf ds) :
    let F := ((suffix q).flatMap Leaf.faults).map (promote q)
    Valid (finite ds) F ∧ Reach ((finite ds).without F) (bound q []) (bound q q.word.reverse) :=
  ⟨(physical_finite q (suffix q)).2.1,
    (physical_finite q (suffix q)).2.2.mpr fun p hp => (member q p).mp hp⟩

#print axioms complete
#print axioms member
#print axioms corrected_indices
#print axioms corrected_walk
#print axioms corrected_finite
end RestorableShortestPaths.AppendixTree.Suffix38
