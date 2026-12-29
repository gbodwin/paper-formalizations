import Spanning.AdjacentRead

namespace Spanning.Adjacency
open Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ε : K}

def noEdges (n : ℕ) : Reader n Unit where
  ordinary _ _ _ _ := ⟨false,1⟩
  promised _ _ _ := ⟨false,1⟩

theorem tiny_graph (I : Input n) (h : n < 2) : I.graph = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e g
  have a := I.simple e g
  have b := e.2.isLt
  omega

theorem no_edges_poly : Polylog noEdges (fun _ _ => True) :=
  ⟨1,0,fun _ _ _ _ _ => by simp [noEdges,time]⟩

/-- Below two vertices the algorithm has a constant answer and needs
no input probes, preprocessing storage or randomness. -/
theorem tiny (I : Input n) (h : n < 2) (ep : 0 < ε) (k stretch : ℕ) :
    Polylog noEdges (fun _ _ => True) ∧
      Answers (noEdges n) () I ∅ ∧ Spans I.graph ∅ ∧ Certificate I.graph ∅ k ∧
      Spanner I.graph ∅ stretch ∧ (((∅ : Graph (Vertex n)).card:K) ≤ (1+ε)*n) := by
  refine ⟨no_edges_poly,?_,?_,?_,?_,?_⟩
  · simp [Answers,noEdges,tiny_graph I h]
  · rw [tiny_graph I h]
    exact ⟨Subset.rfl,fun _ _ => Iff.rfl⟩
  · rw [tiny_graph I h]
    exact ⟨Subset.rfl,fun _ _ _ => ⟨Subset.rfl,fun _ _ => Iff.rfl⟩⟩
  · exact spanner_of_edges (empty_subset _) (by simp [tiny_graph I h])
  · rw [card_empty,Nat.cast_zero]
    positivity

end Spanning.Adjacency
