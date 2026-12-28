import SparseV1.Hitting
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! The paper's Lemma 6 with actual unweighted graph distances and explicit
constant 1/3. Missing path edges are indexed in source-to-target order, so
one source endpoint is counted per missing edge, without duplicates. -/
namespace SlackSparsification
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] in
/-- Subpaths of an actual shortest walk realize the index difference. -/
theorem shortest_index_distance (G : SimpleGraph V) {s t : V}
    (p : G.Walk s t) (hp : p.length = G.dist s t)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hsub := ((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)
  have h := SimpleGraph.length_eq_dist_of_subwalk hp hsub
  simpa only [Walk.take_length, Walk.drop_length, Walk.drop_getVert,
    Nat.add_sub_of_le hij, Nat.min_eq_left (show j - i ≤ p.length - i by omega)] using h.symm

theorem card_le_three_of_span (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → j - i ≤ 2) : S.card ≤ 3 := by
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hsub : S ⊆ Icc m (m + 2) := by
      intro j hj
      have hm : m ≤ j := min'_le S j hj
      have hd := h m (min'_mem S hs) j hj hm
      exact mem_Icc.mpr ⟨hm, by omega⟩
    have hc := card_le_card hsub
    simp at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

end SlackSparsification
