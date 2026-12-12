import LightEFTSpanners.CorrectedOrderedOutput
import LightEFTSpanners.CorrectedVotingConstructedWeight

/-! The semantics of a supplied forest producer. Its component hosts are
derived, including their multiplicities. The construction cost is open. -/
namespace LightEFTSpanners.CorrectedVoting
open SimpleGraph Finset LightSpanners HostCounting ParallelSubdivision EvenSplitting
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

structure Packing (G Q : SimpleGraph V) {q : ℕ} (F : Fin (q+1) → SimpleGraph V) : Prop where
  forest : ∀ i, F i ≤ Q ∧ (F i).IsAcyclic
  connects : ∀ a b, G.Adj a b → ¬ Q.Adj a b → ∀ i, (F i).Reachable a b
  load : ∀ d, (hosts univ (fun i => (F i).edgeFinset) d).card ≤ 2

variable {G Q : SimpleGraph V} {q : ℕ} {F : Fin (q+1) → SimpleGraph V}

theorem Packing.count (hp : Packing G Q F) (e : Sym2 V) (he : e ∈ G.edgeFinset \ Q.edgeFinset) :
    q+1 ≤ (componentEligible univ F e).card := by
  obtain ⟨a,b⟩ := e
  obtain ⟨hg,hn⟩ := mem_sdiff.mp he
  have hall := hp.connects a b (mem_edgeFinset.mp hg) (fun h => hn (mem_edgeFinset.mpr h))
  have h := forest_component_endpoint_count (univ : Finset (Fin (q+1))) F a b
  simpa [componentEligible,hall] using h

theorem Packing.congestion (hp : Packing G Q F) (e d : Sym2 V) :
    (hosts (componentEligible univ F e) (componentHost F) d).card ≤ 2 := by
  apply le_trans (card_le_card ?_) ((forest_component_congestion univ F d).trans (hp.load d))
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hd⟩

/-- This witnesses consistency of the combinatorial interface. There is
no executable search over choices in this theorem. -/
theorem packing_exists (hQ : IsFTConnectivityPreserver G Q q) :
    ∃ F : Fin (q+1) → SimpleGraph V, Packing G Q F := by
  obtain ⟨T,hT,hd,hc⟩ := exists_simple_eulerian_forest_packing
      (graph (I:=Fin 2) Q) (q+1) (doubled_even_degrees Q)
  obtain ⟨F,hF,hr,hcong⟩ := ParallelSubdivision.exists_projected_forest_family Q
    (univ : Finset (Fin (q+1))) T (fun i _ => (hT i).1)
    (fun i _ j _ hij => hd hij)
  refine ⟨F,fun i => hF i (mem_univ _),?_,?_⟩
  · intro a b he hn i
    apply hr i (mem_univ _) a b
    apply hc i
    simpa [mul_comm] using ParallelSubdivision.core_edge_connectivity (I:=Fin 2) Q
      (hQ.missing_edge_edgeReachable he hn)
  · intro d
    simpa only [hosts,mem_edgeFinset,Fintype.card_fin] using hcong d

theorem ordered_good {f h : ℕ} (hQ : IsFTConnectivityPreserver G Q q)
    (hp : Packing G Q F) (hbudget : 2*f+h≤q+1)
    (w : Sym2 V → ℝ) (eps : ℝ) (k : ℕ) (hf : 2≤f) (hh : 0<h) (hk : 0<k) (heps : 0<eps)
    (hw : ∀ e,0≤w e) (hwpos : ∀ e∈G.edgeSet,0<w e)
    {l : List (Sym2 V)} (hl : Raw.Schedule G Q w l)
    (tape : Tape V (ForestComponentIndex F))
    (hacc : AccurateTrace Q.edgeFinset w ((1+eps)*(2*k-1)) f
      (componentEligible univ F) (componentHost F) tape h l) :
    let H := orderedOutput l Q w ((1+eps)*(2*k-1)) (componentEligible univ F)
      (componentHost F) tape h
    IsEFTSpanner G H w ((1+eps)*(2*k-1)) f ∧
    totalWeight H w ≤
      (1+128*(f:ℝ)*extremalLightness (Fintype.card V) ((1+eps)*(2*k-1)+1)/h)*totalWeight Q w := by
  have ht : 1≤(1+eps)*(2*(k:ℝ)-1) := by
    have := actual_threshold_gt_two heps hk
    linarith
  constructor
  · apply ordered_correct G Q hQ.1 w ((1+eps)*(2*k-1)) f h
      (componentEligible univ F) (componentHost F) tape hl hf ht hw
      (fun _ _ p _ => edgeFinset_mono
        ((component_tree_le (F p.1) p.2).trans (hp.forest p.1).1))
      (fun e he => hbudget.trans (hp.count e he)) (fun e _ => hp.congestion e) hacc
  · let A : ForestComponentIndex F → Type _ := fun p => p.2
    let j : ∀ p,A p ↪ V := fun p => componentEmbedding (F p.1) p.2
    let T : ∀ p,SimpleGraph (A p) := fun p => p.2.toSimpleGraph
    apply ordered_weight G Q hQ.1 w eps k f h hk heps hf hh
      (forestComponentIndices univ F) j T (componentEligible univ F) tape
      (fun p _ => component_isTree (hp.forest p.1).2 p.2)
      (fun p _ => (component_tree_le (F p.1) p.2).trans (hp.forest p.1).1)
      (fun _ _ => filter_subset _ _) (fun _ _ p h => (mem_filter.mp h).2)
      (fun d _ => (forest_component_congestion univ F d).trans (hp.load d)) hl hwpos hacc

end LightEFTSpanners.CorrectedVoting
