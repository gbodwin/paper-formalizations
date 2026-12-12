import DirectedFlowCutGap.CappedThinningFamily
import DirectedFlowCutGap.TunedResidualThinningFamily

/-! A threshold-demand instance where the capped test pays for the exact
budget excess and the generic count-based quota bound fails. -/
namespace DirectedFlowCutGap.CappedThinningPathExample

open scoped BigOperators NNReal
open ExactFlowCutGap WeakDecomposition

set_option maxRecDepth 4096

private abbrev V := Fin 20000
private abbrev E := V × V
private abbrev Segment := Fin 100 ⊕ Fin 19800

private def graph : Digraph V where
  Adj s t := s.val < 19900 ∧ t.val = s.val + 1

private def index : Segment → Nat
  | .inl i => i.val
  | .inr i => 100 + i.val

private theorem index_bound (i : Segment) : index i < 19900 := by
  cases i with
  | inl i => exact i.isLt.trans (by norm_num)
  | inr i => exact Nat.add_lt_add_left i.isLt 100

private theorem index_inj : Function.Injective index := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j =>
      change i.val = 100 + j.val at h
      have hi := i.isLt
      omega
  | inr i =>
    cases j with
    | inl j =>
      change 100 + i.val = j.val at h
      have hj := j.isLt
      omega
    | inr j => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel h))

private def edge : Segment ↪ E where
  toFun i := (⟨index i, (index_bound i).trans (by norm_num)⟩,
    ⟨index i + 1, (Nat.succ_le_of_lt (index_bound i)).trans_lt (by norm_num)⟩)
  inj' := fun i j h => index_inj (congrArg (fun p : E => p.1.val) h)

private theorem graph_edges : graphEdges graph = Finset.univ.map edge := by
  classical
  ext e
  rcases e with ⟨s, t⟩
  rw [mem_graphEdges, Finset.mem_map]
  change (s.val < 19900 ∧ t.val = s.val + 1) ↔
    ∃ i : Segment, i ∈ Finset.univ ∧ edge i = (s, t)
  constructor
  · rintro ⟨bound, next⟩
    obtain ⟨i, hi⟩ : ∃ i, index i = s.val := by
      by_cases first : s.val < 100
      · exact ⟨Sum.inl ⟨s.val, first⟩, rfl⟩
      · exact ⟨Sum.inr ⟨s.val - 100, by omega⟩, by change 100 + (s.val - 100) = s.val; omega⟩
    exact ⟨i, Finset.mem_univ _, Prod.ext (Fin.ext hi) (Fin.ext (by rw [next, ← hi]; rfl))⟩
  · rintro ⟨i, _, he⟩
    have hs := congrArg (fun e : E => e.1.val) he
    have ht := congrArg (fun e : E => e.2.val) he
    exact ⟨hs ▸ index_bound i, ht.symm.trans (congrArg (· + 1) hs)⟩

private noncomputable def weight (e : E) : ℝ≥0 :=
  if e.1.val < 100 then 101 / 20000 else 1 / 40000

private theorem graph_sum {R : Type} [AddCommMonoid R] (f : E → R) :
    (∑ e ∈ graphEdges graph, f e) =
      (∑ i : Fin 100, f (edge (.inl i))) + ∑ i : Fin 19800, f (edge (.inr i)) := by
  rw [graph_edges, Finset.sum_map, Fintype.sum_sum_type]

private theorem weight_left (i : Fin 100) : weight (edge (.inl i)) = 101 / 20000 :=
  ite_eq_left i.isLt

private theorem weight_right (i : Fin 19800) : weight (edge (.inr i)) = 1 / 40000 :=
  ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right 100 i.val))

private theorem total_weight : totalEdgeWeight graph weight = 1 := by
  rw [totalEdgeWeight, graph_sum]
  norm_num [weight_left, weight_right, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

private theorem threshold_demand : (0, (19900 : V)) ∈ edgeThresholdDemands graph weight := by
  apply (coe_le_edgeDistance_iff graph weight (0 : V) (19900 : V) 1).mpr
  intro p
  have position (i : Fin (p.edgeLength + 1)) : (p.vertex i).val = i.val := by
    induction i using Fin.induction with
    | zero => simp [p.source_eq]
    | succ i ih => exact (p.adjacent i).2.trans (congrArg (· + 1) ih)
  have length : p.edgeLength = 19900 := by
    have last := position (Fin.last p.edgeLength)
    rw [p.target_eq] at last
    exact last.symm
  have matchEdges : p.edges = graphEdges graph := by
    apply Finset.eq_of_subset_of_card_le p.edges_subset_graphEdges
    rw [graph_edges, Finset.card_map, p.card_edges, length, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [SimplePath.edgeWeight, matchEdges]
  exact le_of_eq total_weight.symm

private def chain : SimplePath graph (0 : V) (19900 : V) where
  edgeLength := 19900
  vertex i := ⟨i.val, i.isLt.trans (by norm_num)⟩
  source_eq := rfl
  target_eq := rfl
  injective i j eq := Fin.ext (congrArg (fun v : V => v.val) eq)
  adjacent i := ⟨i.isLt, rfl⟩

private theorem retain_all_of_path {n : Nat} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) {s t : Fin n} (path : SimplePath G s t)
    (demand : (s, t) ∈ edgeThresholdDemands G w)
    (covers : path.edges = graphEdges G)
    (paid_empty : heavyEdges G w (40 * (efg n (totalEdgeWeight G w) : ℝ)) = ∅) :
    tunedDemandResidual G w = G := by
  classical
  let paid := heavyEdges G w (40 * (efg n (totalEdgeWeight G w) : ℝ))
  have avoids : path.EdgeAvoids paid := by simp [SimplePath.EdgeAvoids, paid, paid_empty]
  let residualPath := path.liftEdgeAvoiding paid avoids
  have retained := ExactFlowCutGap.SimplePath.edges_subset_demandPathEdges residualPath demand
  ext u v
  change ((G.Adj u v ∧ (u, v) ∉ paid) ∧
    (u, v) ∈ demandPathEdges (edgeDeletedGraph G paid) (edgeThresholdDemands G w)) ↔ G.Adj u v
  constructor
  · exact fun h => h.1.1
  · intro adjacent
    refine ⟨⟨adjacent, by simp [paid, paid_empty]⟩, ?_⟩
    apply retained
    change (u, v) ∈ path.edges
    rw [covers]
    exact (mem_graphEdges G (u, v)).mpr adjacent

private theorem retained_graph : tunedDemandResidual graph weight = graph := by
  classical
  apply retain_all_of_path graph weight chain threshold_demand
  · apply Finset.eq_of_subset_of_card_le chain.edges_subset_graphEdges
    rw [graph_edges, Finset.card_map, chain.card_edges, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rfl
  · unfold heavyEdges
    apply Finset.filter_false_of_mem
    rw [graph_edges, Finset.forall_mem_map]
    intro i _
    rw [total_weight, efg_one_budget_eq_one (by norm_num : 2 ≤ (20000 : Nat))]
    cases i with
    | inl i => norm_num [weight_left]
    | inr i => norm_num [weight_right]

private noncomputable def q := budgetReweight 1 weight

private theorem q_left (i : Fin 100) : q (edge (.inl i)) = 101 / 10000 := by
  unfold q budgetReweight
  rw [weight_left, ite_eq_right (by norm_num)]
  norm_num [budgetScale]

private theorem q_right (i : Fin 19800) : q (edge (.inr i)) = 0 := by
  unfold q budgetReweight
  rw [weight_right, ite_eq_left (by norm_num)]

private theorem reweighted_total : totalEdgeWeight graph q = 101 / 100 := by
  rw [totalEdgeWeight, graph_sum]
  norm_num [q_left, q_right, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

private theorem capped_mass :
    (∑ e ∈ graphEdges graph, (q e : ℝ) * CappedQuotaThinning.share 2 (q e : ℝ)) = 10201 / 500000 := by
  rw [graph_sum]
  norm_num [q_left, q_right, CappedQuotaThinning.share, min_def,
    Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

private theorem cap_bound : ∀ e ∈ graphEdges graph,
    CappedQuotaThinning.share 2 (q e : ℝ) ≤ 101 / 5000 := by
  rw [graph_edges, Finset.forall_mem_map]
  intro i _
  cases i with
  | inl i => norm_num [q_left, CappedQuotaThinning.share, min_def]
  | inr i => norm_num [q_right, CappedQuotaThinning.share, min_def]

private theorem active_count : (positiveArcs graph q).card = 100 := by
  classical
  have description : positiveArcs graph q =
      Finset.univ.map ((Function.Embedding.inl : Fin 100 ↪ Segment).trans edge) := by
    ext e
    simp only [positiveArcs, Finset.mem_filter, graph_edges, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.trans_apply]
    constructor
    · rintro ⟨⟨i, rfl⟩, pos⟩
      cases i with
      | inl i => exact ⟨i, rfl⟩
      | inr i => simp [q_right] at pos
    · rintro ⟨i, rfl⟩
      exact ⟨⟨.inl i, rfl⟩, by norm_num [q_left]⟩
  simp [description]

/-- The test is realized at the exact original-budget factor, with an
original threshold demand. The comparison fails even at the exact
positive reweighted arc count. -/
theorem exists_graph_with_different_quota_tests :
    ∃ (G : Digraph V) (w : E → ℝ≥0),
      totalEdgeWeight G w = 1 ∧ (0, (19900 : V)) ∈ edgeThresholdDemands G w ∧
      Nonempty (SimplePath G (0 : V) (19900 : V)) ∧ tunedDemandResidual G w = G ∧
      let a := efg 20000 (totalEdgeWeight G w)
      let q := budgetReweight (a * 1) w
      let U := totalEdgeWeight G q
      let b : ℝ := 101 / 5000
      1 < U ∧
      (∀ e ∈ graphEdges G, CappedQuotaThinning.share (2 * a) (q e : ℝ) ≤ b) ∧
      ((U : ℝ) - 1 + b / (2 * a) ≤
        ∑ e ∈ graphEdges G, (q e : ℝ) * CappedQuotaThinning.share (2 * a) (q e : ℝ)) ∧
      ¬ (((U : ℝ) - 1) * (4 * (positiveArcs G q).card + 2 * (2 * a) * (U : ℝ)) ≤
        (2 * a) * (U : ℝ)^2) := by
  refine ⟨graph, weight, total_weight, threshold_demand, ⟨chain⟩, retained_graph, ?_⟩
  rw [total_weight, efg_one_budget_eq_one (by norm_num : 2 ≤ (20000 : Nat))]
  simp only [Nat.cast_one, mul_one]
  change 1 < totalEdgeWeight graph q ∧
    (∀ e ∈ graphEdges graph, CappedQuotaThinning.share 2 (q e : ℝ) ≤ 101 / 5000) ∧
    ((totalEdgeWeight graph q : ℝ) - 1 + (101 / 5000) / 2 ≤
      ∑ e ∈ graphEdges graph, (q e : ℝ) * CappedQuotaThinning.share 2 (q e : ℝ)) ∧
    ¬ (((totalEdgeWeight graph q : ℝ) - 1) *
      (4 * (positiveArcs graph q).card + 2 * 2 * (totalEdgeWeight graph q : ℝ)) ≤
        2 * (totalEdgeWeight graph q : ℝ)^2)
  rw [reweighted_total]
  refine ⟨by norm_num, cap_bound, ?_, ?_⟩
  · rw [capped_mass]
    norm_num
  · rw [active_count]
    norm_num

end DirectedFlowCutGap.CappedThinningPathExample
