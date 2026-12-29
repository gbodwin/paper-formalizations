import GreedyShortcuts.ChainCoverFlowCompetitor
import GreedyShortcuts.ChainCoverFlowDecomposition

/-! The modular correctness of the flow reduction. The solver and the
efficient extractor are explicit interfaces. The reduction proves the
extractor's unit-path hypothesis and the returned cover guarantee. -/
namespace GreedyShortcuts.ChainCoverFlow

open DirectedPaths CanonicalSegments ChainUnion ChainCover Finset SimpleGraph
open LinearDistancePreservers.ConsistentTiebreaking

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {k : ℕ}

/-- The output guarantee of extraction on the positive-flow support.
Empty chains can fill unused slots. -/
structure Extraction (f : Flow G k k) where
  family : Fin k → Chain f.supportEdge
  disjoint : Pairwise (fun i j => Disjoint (family i).support (family j).support)
  covers : ∀ x, x ∈ coveredVertices family ↔ f.supportVertex x

def markedVertices {f : Flow G k k} (C : Chain f.supportEdge) : List V :=
  (List.ofFn C.node).filterMap Vertex.asMark

private theorem markedVertices_pairwise {f : Flow G k k} (C : Chain f.supportEdge) :
    (markedVertices C).Pairwise (fun u v => u ≠ v ∧ Reachable G u v) := by
  unfold markedVertices
  rw [List.pairwise_filterMap,List.pairwise_iff_getElem]
  intro i j hi hj hij u hu v hv
  let x : Fin C.length := ⟨i,by simpa only [List.length_ofFn] using hi⟩
  let y : Fin C.length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
  have hx : C.node x = Vertex.mark u := by
    simpa only [List.getElem_ofFn,Vertex.asMark_eq_some] using hu
  have hy : C.node y = Vertex.mark v := by
    simpa only [List.getElem_ofFn,Vertex.asMark_eq_some] using hv
  have hlt : x < y := hij
  constructor
  · intro he
    subst v
    exact (ne_of_lt hlt) (C.injective (hx.trans hy.symm))
  · have hr := reachable_mono (fun _ _ => f.edge_of_positive) (C.forward x y hlt)
    rw [hx,hy] at hr
    exact reachable_projects hr

def projectedChain {f : Flow G k k} (C : Chain f.supportEdge) : Chain G where
  length := (markedVertices C).length
  node := (markedVertices C).get
  injective := by
    have hn : (markedVertices C).Nodup := (markedVertices_pairwise C).imp (fun h => h.1)
    exact hn.injective_get
  forward i j hij := ((List.pairwise_iff_getElem.mp (markedVertices_pairwise C))
    i.val j.val i.isLt j.isLt hij).2

@[simp] theorem mem_projectedChain {f : Flow G k k} (C : Chain f.supportEdge) (v : V) :
    v ∈ (projectedChain C).support ↔ Vertex.mark v ∈ C.support := by
  simp only [Chain.support,mem_image,mem_univ,true_and]
  change (∃ i, (markedVertices C).get i = v) ↔ ∃ i, C.node i = Vertex.mark v
  rw [← List.mem_iff_get]
  simp only [markedVertices,List.mem_filterMap,Vertex.asMark_eq_some,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨i,hi⟩,rfl⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨Vertex.mark v,⟨i,hi⟩,rfl⟩

namespace Extraction

variable {f : Flow G k k} (X : Extraction f)

def output (i : Fin k) : Chain G := projectedChain (X.family i)

theorem output_disjoint : Pairwise (fun i j => Disjoint (X.output i).support (X.output j).support) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact Finset.disjoint_left.mp (X.disjoint hij) ((mem_projectedChain _ v).mp hi)
    ((mem_projectedChain _ v).mp hj)

theorem output_covered : coveredVertices X.output = f.marked := by
  ext v
  calc
    _ ↔ Vertex.mark v ∈ coveredVertices X.family := by
      simp only [coveredVertices,mem_biUnion,output,mem_projectedChain]
    _ ↔ f.supportVertex (Vertex.mark v) := X.covers _
    _ ↔ _ := f.mark_support v

end Extraction

private theorem covered_card {C : Fin k → Chain G}
    (hC : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    (coveredVertices C).card = ∑ i,(C i).length := by
  rw [coveredVertices,Finset.card_biUnion]
  · simp only [Chain.support_card]
  · intro i _ j _ hij
    exact hC hij

theorem optimal_extraction (hG : Acyclic G) {f : Flow G k k} (hf : f.IsMinCost)
    (X : Extraction f) (C : Fin k → Chain G)
    (hC : Pairwise (fun i j => Disjoint (C i).support (C j).support)) :
    (∑ i,(C i).length) ≤ ∑ i,(X.output i).length := by
  obtain ⟨g,hg⟩ := exists_flow_of_disjoint_chains hG C hC
  have hc := hf g
  rw [f.totalCost_eq_neg_marked,g.totalCost_eq_neg_marked,hg,← X.output_covered,
    covered_card hC,covered_card X.output_disjoint] at hc
  omega

theorem optimum_cover (hG : Acyclic G) (hk : 0<k) {f : Flow G k k} (hf : f.IsMinCost)
    (X : Extraction f) {s t : V} (p : DWalk s t) (hp : Allowed G p) :
    (p.support.toFinset \ coveredVertices X.output).card ≤ Fintype.card V / k := by
  have h := uncovered_bound_of_optimal X.output ⟨⟨0,hk⟩⟩ X.output_disjoint
    (optimal_extraction hG hf X) p hp (ChainDistance.Context.allowed_isPath hG p hp)
  simpa only [Fintype.card_fin] using h

/-- Corollary 6's extractor is used on a supplied integral optimum. Its
mathematical input condition is constructive unit-path encoding. This
theorem assumes the two external subroutines as function contracts. -/
theorem cover_from_subroutines (G : V → V → Prop) (hG : Acyclic G) (k : ℕ) (hk : 0<k)
    (solve : ∃ f : Flow G k k, f.IsMinCost)
    (extract : ∀ f : Flow G k k, Acyclic f.supportEdge → f.EncodesUnitPaths → Nonempty (Extraction f)) :
    ∃ C : Fin k → Chain G, Pairwise (fun i j => Disjoint (C i).support (C j).support) ∧
      ∀ (s t : V) (p : DWalk s t), Allowed G p →
        (p.support.toFinset \ coveredVertices C).card ≤ Fintype.card V / k := by
  obtain ⟨f,hf⟩ := solve
  have hg : Acyclic f.supportEdge := by
    intro x p hp
    exact split_acyclic hG x p (allowed_mono (fun _ _ => f.edge_of_positive) hp)
  obtain ⟨X⟩ := extract f hg (f.encodesUnitPaths hG)
  exact ⟨X.output,X.output_disjoint,fun _ _ p hp => optimum_cover hG hk hf X p hp⟩

end GreedyShortcuts.ChainCoverFlow
