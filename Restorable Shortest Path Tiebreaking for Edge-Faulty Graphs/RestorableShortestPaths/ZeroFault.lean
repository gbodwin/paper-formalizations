import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Domain diagnostic for Lemma 32. At demand-set size one the empty graph
preserves the sole (diagonal) distance. If f=0, both other edge-budget terms
also vanish, but no connected complete graph on at least two vertices has
an all-pairs additive spanner with zero edges. -/
namespace RestorableShortestPaths.ZeroFault
open SimpleGraph

theorem singleton_exact {V : Type*} (G : SimpleGraph V) (s : V) :
    ∀ u ∈ ({s} : Set V), ∀ v ∈ ({s} : Set V),
       (⊥ : SimpleGraph V).edist u v = G.edist u v := by
  intro u hu v hv
  simp only [Set.mem_singleton_iff] at hu hv
  simp [hu,hv]

theorem empty_fails_additive {V : Type*} (u v : V) (hne : u ≠ v) (k : ℕ) :
    ¬ (⊥ : SimpleGraph V).edist u v ≤ (⊤ : SimpleGraph V).edist u v + k := by
  have hn : ¬ (⊥ : SimpleGraph V).Reachable u v := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hne rfl
    | cons h _ => exact h
  have hab : (⊤ : SimpleGraph V).Adj u v := hne
  rw [edist_eq_top_of_not_reachable hn,edist_eq_one_iff_adj.mpr hab]
  simp

/-- At every n≥2, no fixed multiplicative constant in the printed size bound
can repair a zero budget at zero faults, one source and g=0. -/
theorem lemma32_zero_fault (n C : ℕ) (H : SimpleGraph (Fin (n+2))) [Fintype H.edgeSet]
    (hs : H.edgeFinset.card ≤ C*(0+(n+2)*0+(n+2)^2*0/1)) :
    ¬ ∀ u v, H.edist u v ≤ (⊤ : SimpleGraph (Fin (n+2))).edist u v + 4 := by
  have hz : H.edgeFinset = ∅ := Finset.card_eq_zero.mp (by simpa using hs)
  have he := H.edgeFinset_eq_empty.mp hz
  intro ha
  exact empty_fails_additive (0 : Fin (n+2)) (1 : Fin (n+2)) (by
    intro h; have hh := congrArg Fin.val h; simp at hh) 4 (he ▸ ha _ _)

end RestorableShortestPaths.ZeroFault
