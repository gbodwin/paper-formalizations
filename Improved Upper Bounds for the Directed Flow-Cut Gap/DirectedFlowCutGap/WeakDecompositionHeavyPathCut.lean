import DirectedFlowCutGap.WeakDecompositionHeavyEdgeHorizon

/-! A uniform family can consist of the heavy-edge cut alone when the
allowed loss bounds the length of each demand path avoiding those edges. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped NNReal ENNReal BigOperators
open WeakDecomposition

theorem heavyEdges_avoiding_path_card_gt {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (nonnegative : 0 ≤ loss) {s t : Fin n}
    (p : SimplePath G s t) (long : 1 ≤ p.edgeWeight w) (avoids : p.EdgeAvoids (heavyEdges G w loss)) :
    loss < (p.edges.card : ℝ) := by
  classical
  have hasEdge : p.edges.Nonempty := by
    by_contra absent
    rw [Finset.not_nonempty_iff_eq_empty] at absent
    simp [SimplePath.edgeWeight,absent] at long
  have light (e : Fin n × Fin n) (member : e ∈ p.edges) : loss*(w e : ℝ) < 1 := by
    apply lt_of_not_ge
    intro heavy
    exact avoids e member ((mem_heavyEdges G w loss e).mpr ⟨p.edges_subset_graphEdges member,heavy⟩)
  obtain ⟨e,member⟩ := hasEdge
  have strict : (∑ e ∈ p.edges, loss*(w e : ℝ)) < ∑ _e ∈ p.edges, (1 : ℝ) :=
    Finset.sum_lt_sum (fun a included => (light a included).le) ⟨e,member,light e member⟩
  have scaled : loss ≤ loss*(p.edgeWeight w : ℝ) := by
    have atLeastOne : (1 : ℝ) ≤ (p.edgeWeight w : ℝ) := by exact_mod_cast long
    simpa only [mul_one] using mul_le_mul_of_nonneg_left atLeastOne nonnegative
  have total : (∑ e ∈ p.edges, loss*(w e : ℝ)) = loss*(p.edgeWeight w : ℝ) := by
    simp only [SimplePath.edgeWeight,NNReal.coe_sum,Finset.mul_sum]
  rw [total] at strict
  have small : loss*(p.edgeWeight w : ℝ) < (p.edges.card : ℝ) := by simpa using strict
  exact scaled.trans_lt small

theorem heavyEdges_cut_of_avoiding_path_bound {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (nonnegative : 0 ≤ loss)
    (bound : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → ∀ p : SimplePath G s t,
      p.EdgeAvoids (heavyEdges G w loss) → (p.edges.card : ℝ) ≤ loss) :
    IsIntegralEdgeCut G (heavyEdges G w loss) (edgeThresholdDemands G w) := by
  classical
  intro s t demand p
  by_contra miss
  have avoids : p.EdgeAvoids (heavyEdges G w loss) := fun e member chosen => miss ⟨e,member,chosen⟩
  have long : 1 ≤ p.edgeWeight w := (coe_le_edgeDistance_iff G w s t 1).mp demand p
  exact (not_lt_of_ge (bound s t demand p avoids))
    (heavyEdges_avoiding_path_card_gt G w loss nonnegative p long avoids)

/-- Every weight-one path in a paid residual label block needs more edges
than the paid marginal loss. Small blocks therefore have no reachable
original-weight threshold demand. -/
theorem paid_residual_threshold_path_label_large {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (nonnegative : 0 ≤ loss)
    {ι : Type*} [DecidableEq ι] (label : Fin n → ι)
    (same : ∀ ⦃s t⦄, (edgeDeletedGraph G (heavyEdges G w loss)).Adj s t → label s = label t)
    (i : ι) {s t : Fin n}
    (p : SimplePath (restrictEdges (edgeDeletedGraph G (heavyEdges G w loss))
      (Finset.univ.filter (fun e => label e.1 = i))) s t) (long : 1 ≤ p.edgeWeight w) :
    loss < (((Finset.univ.filter fun v => label v = i).card - 1 : ℕ) : ℝ) := by
  classical
  have pathLong : loss < (p.edges.card : ℝ) :=
    heavyEdges_avoiding_path_card_gt G w loss nonnegative p.forgetRestriction.forgetEdgeDeletion
      long p.forgetRestriction.forgetEdgeDeletion_avoids
  have positive : 0 < p.edgeLength := by
    by_contra! zero
    have empty : p.edges = ∅ := Finset.card_eq_zero.mp (p.card_edges.trans (Nat.eq_zero_of_le_zero zero))
    simp [SimplePath.edgeWeight, empty] at long
  let first : Fin p.edgeLength := ⟨0, positive⟩
  have source : p.vertex first.castSucc = s := p.source_eq
  have sourceLabel : label s = i := by
    have belongs := (Finset.mem_filter.mp (p.adjacent first).2).2
    exact (congrArg label source).symm.trans belongs
  have labelAt (j : Fin (p.edgeLength + 1)) : label (p.vertex j) = i := by
    induction j using Fin.induction with
    | zero => simpa only [p.source_eq] using sourceLabel
    | succ j earlier => exact (same (p.adjacent j).1).symm.trans earlier
  let embed (j : Fin (p.edgeLength + 1)) : {v : Fin n // label v = i} :=
    ⟨p.vertex j, labelAt j⟩
  have embInj : Function.Injective embed := fun _ _ equal => p.injective (congrArg Subtype.val equal)
  have cardinal : p.edgeLength + 1 ≤ (Finset.univ.filter fun v => label v = i).card := by
    simpa only [Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective embed embInj
  have edgeCount : p.edges.card ≤ (Finset.univ.filter fun v => label v = i).card - 1 := by
    rw [p.card_edges]
    omega
  exact pathLong.trans_le (by exact_mod_cast edgeCount)

/-- Only residual label blocks with more than the paid-loss path bound
need to pass the transformed budget check. -/
theorem edge_uniform_factor_scaled_of_large_paid_component_budgets {n multiplier : ℕ}
    (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (label : Fin n → ι)
    (same : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ ⦃s t⦄, H.Adj s t → label s = label t)
    (budgets : let W := totalEdgeWeight G w
      let a := efg n W
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ i, 8 * (a : ℝ) < (((Finset.univ.filter fun v => label v = i).card - 1 : ℕ) : ℝ) →
        totalEdgeWeight (restrictEdges H (Finset.univ.filter (fun e => label e.1 = i)))
          (budgetReweight (a * multiplier) w) ≤ W) :
    let W := totalEdgeWeight G w
    let a := efg n W
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤ 8 * (a : ℝ) * (w e : ℝ) := by
  let W := totalEdgeWeight G w
  let a := efg n W
  let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
  let B (i : ι) := restrictEdges H (Finset.univ.filter (fun e => label e.1 = i))
  let q := budgetReweight (a * multiplier) w
  have guarded := edge_uniform_factor_scaled_of_certified_paid_components
    (slack := 1) vertices positive Nat.one_pos G w unit label
  simp only [Nat.cast_one, mul_one, Nat.one_mul] at guarded
  apply guarded same
  intro i reachable
  obtain ⟨s,t,far,⟨path⟩⟩ := reachable
  have long : 1 ≤ path.edgeWeight w := (coe_le_edgeDistance_iff (B i) w s t 1).mp far path
  have large :=
    paid_residual_threshold_path_label_large G w (8 * (a : ℝ)) (by positivity) label same i path long
  have weight : totalEdgeWeight (B i) q ≤ W := budgets i large
  exact efg_round_atMost (by omega) (B i) q weight

theorem edge_uniform_single_cut_of_large_factor {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (large : ((n-1 : ℕ) : ℝ) ≤ 16*(efg n (totalEdgeWeight G w) : ℝ)) :
    let α : ℝ := efg n (totalEdgeWeight G w)
    ∃ X : Fin 1 → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ X i).card ≤ 16*α*(w e : ℝ) := by
  classical
  let α : ℝ := efg n (totalEdgeWeight G w)
  let H := heavyEdges G w (16*α)
  have nonnegative : 0 ≤ 16*α := by positivity
  refine ⟨fun _ => H,fun _ => ⟨fun e selected => ((mem_heavyEdges G w (16*α) e).mp selected).1,?_⟩,?_⟩
  · apply heavyEdges_cut_of_avoiding_path_bound G w (16*α) nonnegative
    intro s t _ p _
    have length := p.edgeLength_lt_card
    rw [Fintype.card_fin] at length
    have count : p.edges.card ≤ n-1 := by rw [p.card_edges]; omega
    exact (show (p.edges.card : ℝ) ≤ ((n-1 : ℕ) : ℝ) by exact_mod_cast count).trans large
  · intro e
    by_cases selected : e ∈ H
    · have allowed := ((mem_heavyEdges G w (16*α) e).mp selected).2
      simpa [selected] using allowed
    · simpa [selected] using mul_nonneg nonnegative (w e).coe_nonneg

/-- A demand is already cut by the paid arcs if every reachable residual
pair has at least one short path. Other paths for the pair may be long. -/
theorem heavyEdges_cut_of_short_residual_paths {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0) (loss : ℝ) (nonnegative : 0 ≤ loss)
    (short : let H := edgeDeletedGraph G (heavyEdges G w loss)
      ∀ s t, Nonempty (SimplePath H s t) → ∃ p : SimplePath H s t, (p.edges.card : ℝ) ≤ loss) :
    IsIntegralEdgeCut G (heavyEdges G w loss) (edgeThresholdDemands G w) := by
  classical
  intro s t far p
  by_contra missing
  have avoids : p.EdgeAvoids (heavyEdges G w loss) :=
    fun e included paid => missing ⟨e,included,paid⟩
  obtain ⟨q,bound⟩ := short s t ⟨p.liftEdgeAvoiding (heavyEdges G w loss) avoids⟩
  have weighted := (coe_le_edgeDistance_iff G w s t 1).mp far q.forgetEdgeDeletion
  have larger :=
    heavyEdges_avoiding_path_card_gt G w loss nonnegative q.forgetEdgeDeletion weighted q.forgetEdgeDeletion_avoids
  exact (not_lt_of_ge bound) larger

theorem edge_uniform_single_paid_cut_of_short_residual_paths {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0)
    (short : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ s t, Nonempty (SimplePath H s t) →
        ∃ p : SimplePath H s t, (p.edges.card : ℝ) ≤ 8 * (a : ℝ)) :
    let a := efg n (totalEdgeWeight G w)
    ∃ X : Fin 1 → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ X i).card ≤ 8 * (a : ℝ) * (w e : ℝ) := by
  classical
  let a := efg n (totalEdgeWeight G w)
  let loss : ℝ := 8 * (a : ℝ)
  let paid := heavyEdges G w loss
  have nonnegative : 0 ≤ loss := by dsimp only [loss]; positivity
  refine ⟨fun _ => paid, fun _ => ⟨fun e selected => ((mem_heavyEdges G w loss e).mp selected).1,
    heavyEdges_cut_of_short_residual_paths G w loss nonnegative short⟩, ?_⟩
  intro e
  by_cases selected : e ∈ paid
  · simpa [selected] using ((mem_heavyEdges G w loss e).mp selected).2
  · simpa [selected] using mul_nonneg nonnegative (w e).coe_nonneg

/-- A direct arc or a two-hop route gives a simple path of length at most two,
including witnesses that coincide with an endpoint. -/
theorem exists_simple_path_of_two_hops {n : ℕ} (H : Digraph (Fin n)) {s t : Fin n}
    (near : H.Adj s t ∨ ∃ u, H.Adj s u ∧ H.Adj u t) :
    ∃ p : SimplePath H s t, p.edges.card ≤ 2 := by
  classical
  by_cases distinct : s = t
  · subst t
    exact ⟨SimplePath.refl H s, by simp⟩
  have direct (st : H.Adj s t) : ∃ p : SimplePath H s t, p.edges.card ≤ 2 :=
    ⟨SimplePath.edge st distinct, by simp⟩
  rcases near with st | ⟨u, su, ut⟩
  · exact direct st
  by_cases atSource : s = u
  · exact direct (atSource ▸ ut : H.Adj s t)
  by_cases atTarget : u = t
  · exact direct (atTarget ▸ su : H.Adj s t)
  let path : SimplePath H s t :=
    { edgeLength := 2
      vertex := ![s,u,t]
      source_eq := rfl
      target_eq := rfl
      injective := by
        intro i j equal
        fin_cases i <;> fin_cases j <;>
          simp_all [Ne.symm atSource, Ne.symm atTarget, Ne.symm distinct]
      adjacent := by
        intro i
        fin_cases i
        · exact su
        · exact ut }
  exact ⟨path, by rw [path.card_edges]⟩

/-- Intersect the certified out-neighbor and in-neighbor sets to get a
two-hop route. A direct arc also suffices. -/
private theorem short_path_of_neighbor_cover {n : ℕ} (H : Digraph (Fin n)) {s t : Fin n}
    (near : H.Adj s t ∨ ∃ out incoming : Finset (Fin n),
      (∀ u ∈ out, H.Adj s u) ∧ (∀ u ∈ incoming, H.Adj u t) ∧ n < out.card + incoming.card) :
    ∃ p : SimplePath H s t, p.edges.card ≤ 2 := by
  classical
  apply exists_simple_path_of_two_hops H
  rcases near with st | ⟨out, incoming, forward, backward, count⟩
  · exact Or.inl st
  have together := Finset.card_union_add_card_inter out incoming
  have fits : (out ∪ incoming).card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (out ∪ incoming)
  have common : (out ∩ incoming).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, both⟩ := common
  obtain ⟨inOut,inIncoming⟩ := Finset.mem_inter.mp both
  exact Or.inr ⟨u, forward u inOut, backward u inIncoming⟩

/-- Dense residual graphs with a direct arc or enough common-neighbor
capacity for each reachable pair admit a single paid cut at the original
factor. The condition applies after deleting the paid arcs. -/
theorem edge_uniform_single_paid_cut_of_residual_neighbor_cover {n : ℕ} (vertices : 2 ≤ n)
    (G : Digraph (Fin n)) (w : Fin n × Fin n → ℝ≥0) (unit : 1 ≤ totalEdgeWeight G w)
    (near : let a := efg n (totalEdgeWeight G w)
      let H := edgeDeletedGraph G (heavyEdges G w (8 * (a : ℝ)))
      ∀ s t, Nonempty (SimplePath H s t) → H.Adj s t ∨ ∃ out incoming : Finset (Fin n),
        (∀ u ∈ out, H.Adj s u) ∧ (∀ u ∈ incoming, H.Adj u t) ∧ n < out.card + incoming.card) :
    let a := efg n (totalEdgeWeight G w)
    ∃ X : Fin 1 → Finset (Fin n × Fin n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G w)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ X i).card ≤ 8 * (a : ℝ) * (w e : ℝ) := by
  let a := efg n (totalEdgeWeight G w)
  have active : 0 < a := efg_pos_of_big_budget vertices unit
  have lossEnough : (2 : ℝ) ≤ 8 * (a : ℝ) := by
    have one : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast active
    linarith
  apply edge_uniform_single_paid_cut_of_short_residual_paths G w
  dsimp only
  intro s t reached
  obtain ⟨path,bound⟩ := short_path_of_neighbor_cover _ (near s t reached)
  exact ⟨path, (by exact_mod_cast bound : (path.edges.card : ℝ) ≤ 2).trans lossEnough⟩

end DirectedFlowCutGap.ExactFlowCutGap
