import DirectedFlowCutGap.EdgeFactorSearchDomain
import DirectedFlowCutGap.FiniteGraphRelabeling
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting the vertices by outdegree restricts the executable search to
representatives that suffice for every original edge rounding instance. -/
namespace DirectedFlowCutGap.EdgeFactorDegreeOrder

open scoped NNReal ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeFactorRegions (Edge)

def relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) : Adjacency n :=
  Vector.ofFn fun a => Vector.ofFn fun b => A[(e a).val][(e b).val]

theorem relabel_adj {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) (a b : Fin n) :
    (graph (relabel e A)).Adj a b ↔ (graph A).Adj (e a) (e b) := by
  change (relabel e A)[a.val][b.val] = true ↔ A[(e a).val][(e b).val] = true
  simp only [relabel,Vector.getElem_ofFn,Fin.eta]

theorem graph_injective {n : ℕ} : Function.Injective (graph (n:=n)) := by
  intro A B same
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  apply Bool.eq_iff_iff.mpr
  change (graph A).Adj ⟨i,hi⟩ ⟨j,hj⟩ ↔ (graph B).Adj ⟨i,hi⟩ ⟨j,hj⟩
  rw [same]

def outDegree {n : ℕ} (A : Adjacency n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun b : Fin n => A[a.val][b.val]).card

theorem degree_relabel {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) (a : Fin n) :
    outDegree (relabel e A) a = outDegree A (e a) := by
  unfold outDegree
  apply Finset.card_bij (fun b _ => e b)
  · intro b present
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at present ⊢
    exact (relabel_adj e A a b).mp present
  · intro b _ c _ same
    exact e.injective same
  · intro b present
    refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at present ⊢
    change (graph A).Adj (e a) b at present
    exact (relabel_adj e A a (e.symm b)).mpr (by rwa [e.apply_symm_apply])

def degreeOrdered {n : ℕ} (A : Adjacency n) : Bool :=
  let degrees : Vector ℕ n := Vector.ofFn (outDegree A)
  (List.finRange n).all fun a => (List.finRange n).all fun b =>
    decide (a ≤ b → degrees[a.val] ≤ degrees[b.val])

theorem degreeOrdered_iff {n : ℕ} (A : Adjacency n) :
    degreeOrdered A = true ↔ Monotone (outDegree A) := by
  simp only [degreeOrdered,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq,
    Vector.getElem_ofFn,Fin.eta,Monotone]

theorem exists_degree_ordered_relabel {n : ℕ} (A : Adjacency n) :
    ∃ e : Equiv.Perm (Fin n), degreeOrdered (relabel e A) = true := by
  let e := Tuple.sort (outDegree A)
  refine ⟨e,(degreeOrdered_iff _).mpr ?_⟩
  intro a b ordered
  simp only [degree_relabel]
  exact Tuple.monotone_sort (outDegree A) ordered

theorem relabel_edges {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) :
    (graphEdges (graph (relabel e A))).map (Equiv.prodCongr e e).toEmbedding = graphEdges (graph A) := by
  ext p
  rw [Finset.mem_map_equiv,mem_graphEdges,mem_graphEdges,relabel_adj]
  change (graph A).Adj (e (e.symm p.1)) (e (e.symm p.2)) ↔ _
  rw [e.apply_symm_apply,e.apply_symm_apply]

theorem relabel_total {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) (w : Edge n → ℝ≥0) :
    totalEdgeWeight (graph (relabel e A)) (fun p => w ((Equiv.prodCongr e e) p)) =
      totalEdgeWeight (graph A) w := by
  unfold totalEdgeWeight
  rw [← relabel_edges e A, Finset.sum_map]
  rfl

private theorem mapPath_edges {n : ℕ} {G H : Digraph (Fin n)} (e : Equiv.Perm (Fin n))
    (adj : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) {s t : Fin n} (p : SimplePath G s t) :
    (FiniteGraphRelabeling.mapPath e adj p).edges = p.edges.map (Equiv.prodCongr e e).toEmbedding := by
  let pairs := Equiv.prodCongr e e
  ext f
  rw [SimplePath.mem_edges,Finset.mem_map_equiv,SimplePath.mem_edges]
  change (∃ i, pairs (p.edgeAt i) = f) ↔ (∃ i, p.edgeAt i = pairs.symm f)
  constructor
  · rintro ⟨i,matched⟩
    exact ⟨i,by rw [← matched,Equiv.symm_apply_apply]⟩
  · rintro ⟨i,matched⟩
    exact ⟨i,by rw [matched,Equiv.apply_symm_apply]⟩

private theorem mapPath_weight {n : ℕ} {G H : Digraph (Fin n)} (e : Equiv.Perm (Fin n))
    (adj : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) {s t : Fin n} (p : SimplePath G s t)
    (w : Edge n → ℝ≥0) :
    (FiniteGraphRelabeling.mapPath e adj p).edgeWeight w =
      p.edgeWeight (fun f => w ((Equiv.prodCongr e e) f)) := by
  unfold SimplePath.edgeWeight
  rw [mapPath_edges,Finset.sum_map]
  rfl

private theorem cutCost_eq_sum {n : ℕ} (G : Digraph (Fin n)) {X : Finset (Edge n)}
    (subset : X ⊆ graphEdges G) (c : Edge n → ℝ≥0) :
    edgeCutCost G c X = ∑ e ∈ X, c e := by
  classical
  unfold edgeCutCost
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  exact Finset.filter_eq_self.mpr fun e present => (mem_graphEdges G e).mp (subset present)

theorem transfer_cut {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n) (w : Edge n → ℝ≥0)
    {X : Finset (Edge n)}
    (valid : IsIntegralEdgeCut (graph (relabel e A)) X
      (edgeThresholdDemands (graph (relabel e A)) (fun f => w (Equiv.prodCongr e e f)))) :
    IsIntegralEdgeCut (graph A) (X.map (Equiv.prodCongr e e).toEmbedding) (edgeThresholdDemands (graph A) w) := by
  let E := Equiv.prodCongr e e
  let G := graph A
  let H := graph (relabel e A)
  let adj : ∀ a b, H.Adj a b ↔ G.Adj (e a) (e b) := relabel_adj e A
  let inv := FiniteGraphRelabeling.inverse_adj e adj
  intro s t far p
  have remote : (e.symm s,e.symm t) ∈ edgeThresholdDemands H (fun f => w (E f)) := by
    change (1 : ℝ≥0∞) ≤ edgeDistance H (fun f => w (E f)) (e.symm s) (e.symm t)
    change (1 : ℝ≥0∞) ≤ edgeDistance G w s t at far
    rw [le_edgeDistance_iff] at far ⊢
    intro q
    have anyPath : ∀ path : SimplePath G (e (e.symm s)) (e (e.symm t)),
        (1 : ℝ≥0∞) ≤ (path.edgeWeight w : ℝ≥0∞) := by
      rwa [e.apply_symm_apply,e.apply_symm_apply]
    simpa only [mapPath_weight] using anyPath (FiniteGraphRelabeling.mapPath e adj q)
  obtain ⟨f,onPath,selected⟩ := valid (e.symm s) (e.symm t) remote
    (FiniteGraphRelabeling.mapPath e.symm inv p)
  rw [mapPath_edges,Finset.mem_map_equiv] at onPath
  exact ⟨E f,onPath,Finset.mem_map_of_mem _ selected⟩

theorem transfer_factor {n : ℕ} (e : Equiv.Perm (Fin n)) (A : Adjacency n)
    (w : Edge n → ℝ≥0) {α : ℝ}
    (bound : HasEdgeRoundingFactor (graph (relabel e A)) (fun p => w ((Equiv.prodCongr e e) p)) α) :
    HasEdgeRoundingFactor (graph A) w α := by
  classical
  let E := Equiv.prodCongr e e
  let G := graph A
  let H := graph (relabel e A)
  refine ⟨bound.nonneg,fun c => ?_⟩
  obtain ⟨X,subset,valid,cheap⟩ := bound.round (fun p => c (E p))
  have original : X.map E.toEmbedding ⊆ graphEdges G := by
    intro p selected
    rw [← relabel_edges e A,Finset.mem_map_equiv]
    exact subset (Finset.mem_map_equiv.mp selected)
  refine ⟨X.map E.toEmbedding,original,?_,?_⟩
  · exact transfer_cut e A w valid
  · have cost : edgeCutCost G c (X.map E.toEmbedding) = edgeCutCost H (fun f => c (E f)) X := by
      rw [cutCost_eq_sum G original,cutCost_eq_sum H subset,Finset.sum_map]
      rfl
    have fractional : weightedEdgeCost H (fun f => c (E f)) (fun f => w (E f)) =
        weightedEdgeCost G c w := relabel_total e A (fun f => c f*w f)
    rw [cost,← fractional]
    exact cheap

end DirectedFlowCutGap.EdgeFactorDegreeOrder
