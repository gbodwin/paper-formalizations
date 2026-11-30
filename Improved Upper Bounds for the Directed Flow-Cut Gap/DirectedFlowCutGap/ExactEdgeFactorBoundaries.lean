import DirectedFlowCutGap.WeakCutExactMarginal

/-! Closed exact boundary cases for the universal edge factor. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal ENNReal

private theorem factor_zero_of_no_path {n : ℕ} (G : Digraph (Fin n))
    (w : Fin n × Fin n → ℝ≥0)
    (no_path : ∀ s t, (s,t) ∈ edgeThresholdDemands G w → IsEmpty (SimplePath G s t)) :
    HasEdgeRoundingFactor G w 0 := by
  refine ⟨le_rfl,fun c => ⟨∅,Finset.empty_subset _,?_,?_⟩⟩
  · intro s t far p
    exact ((no_path s t far).false p).elim
  · simp [edgeCutCost]

theorem efg_zero_of_small_budget {n : ℕ} {W : ℝ≥0} (small : W < 1) : efg n W = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply efg_le
  intro G w total
  have zero := factor_zero_of_no_path G w fun s t demand => ⟨fun p => by
    have enough := (coe_le_edgeDistance_iff G w s t 1).mp demand p
    have bound := p.edgeWeight_le_total w
    exact (not_le_of_gt small) (enough.trans (bound.trans_eq total))⟩
  simpa using zero

theorem efg_zero_of_card_le_one {n : ℕ} (few : n ≤ 1) (W : ℝ≥0) : efg n W = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply efg_le
  intro G w _
  have none := factor_zero_of_no_path G w fun s t demand => by
    have same : s=t := Fin.ext (by have a := s.isLt; have b := t.isLt; omega)
    subst t
    have bad : (1 : ℝ≥0∞) ≤ 0 := by
      simpa only [edgeThresholdDemands,Set.mem_ofPred_eq,edgeDistance_self] using demand
    exact (not_le_of_gt zero_lt_one bad).elim
  simpa using none

private theorem path_length_positive {n : ℕ} {G : Digraph (Fin n)} {s t : Fin n}
    (p : SimplePath G s t) (different : s ≠ t) : 0 < p.edgeLength := by
  apply Nat.pos_of_ne_zero
  intro zero
  have ends : (0 : Fin (p.edgeLength+1))=Fin.last p.edgeLength := Fin.ext zero.symm
  exact different (p.source_eq.symm.trans ((congrArg p.vertex ends).trans p.target_eq))

theorem efg_pos_of_big_budget {n : ℕ} (enoughVertices : 2 ≤ n) {W : ℝ≥0} (enoughWeight : 1 ≤ W) :
    0 < efg n W := by
  classical
  let s : Fin n := ⟨0,by omega⟩
  let t : Fin n := ⟨1,by omega⟩
  have distinct : s≠t := by
    intro eq
    have values := congrArg Fin.val eq
    exact (by decide : (0 : ℕ) ≠ 1) values
  let G : Digraph (Fin n) := ⟨fun u v => u=s ∧ v=t⟩
  have edge : G.Adj s t := ⟨rfl,rfl⟩
  let w : Fin n × Fin n → ℝ≥0 := fun e => if e=(s,t) then W else 0
  have singleton : graphEdges G = {(s,t)} := by
    ext e
    obtain ⟨u,v⟩ := e
    rw [mem_graphEdges,Finset.mem_singleton]
    change u=s ∧ v=t ↔ (u,v)=(s,t)
    simp
  have total : totalEdgeWeight G w=W := by simp [totalEdgeWeight,singleton,w]
  have far : (s,t) ∈ edgeThresholdDemands G w := by
    apply (coe_le_edgeDistance_iff G w s t 1).mpr
    intro p
    let i : Fin p.edgeLength := ⟨0,path_length_positive p distinct⟩
    have on_path := p.edgeAt_mem_edges i
    have arc := p.edges_subset_graphEdges on_path
    rw [singleton,Finset.mem_singleton] at arc
    rw [arc] at on_path
    have pay : w (s,t) ≤ p.edgeWeight w :=
      Finset.single_le_sum (fun e _ => show 0 ≤ w e from zero_le) on_path
    exact enoughWeight.trans (by simpa only [w,ite_true] using pay)
  by_contra! zero
  have k : efg n W = 0 := Nat.eq_zero_of_le_zero zero
  obtain ⟨X,valid,charge⟩ := (efg_bound n W G w total).real_cost_round (fun _ => 1) (fun _ => zero_le_one)
  have x : (s,t) ∈ X := by
    obtain ⟨e,he,hX⟩ := valid.2 s t far (SimplePath.edge edge distinct)
    rw [SimplePath.edge_edges,Finset.mem_singleton] at he
    exact he ▸ hX
  norm_num [k] at charge
  rw [charge] at x
  exact Finset.notMem_empty _ x

theorem efg_two_le_one (W : ℝ≥0) : efg 2 W ≤ 1 := by
  classical
  apply efg_le
  intro G w _
  let X := (graphEdges G).filter fun e => 1 ≤ w e
  have arcs : X ⊆ graphEdges G := Finset.filter_subset _ _
  have cut : IsIntegralEdgeCut G X (edgeThresholdDemands G w) := by
    intro s t far p
    have bound := p.edgeLength_lt_card
    simp only [Fintype.card_fin] at bound
    have enough := (coe_le_edgeDistance_iff G w s t 1).mp far p
    by_cases zero : p.edgeLength=0
    · have empty : p.edges=∅ := Finset.card_eq_zero.mp (p.card_edges.trans zero)
      simp [SimplePath.edgeWeight,empty] at enough
    · have one : p.edges.card=1 := p.card_edges.trans (by omega)
      obtain ⟨e,only⟩ := Finset.card_eq_one.mp one
      refine ⟨e,by simp [only],Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges (by simp [only]),?_⟩⟩
      simpa only [SimplePath.edgeWeight,only,Finset.sum_singleton] using enough
  refine ⟨by norm_num,fun c => ⟨X,arcs,cut,?_⟩⟩
  rw [Nat.cast_one,one_mul,edgeCutCost_eq_sum_of_subset G c arcs]
  apply NNReal.coe_le_coe.mpr
  calc
    _ ≤ ∑ e ∈ X, c e*w e := Finset.sum_le_sum fun e included =>
      le_mul_of_one_le_right' (Finset.mem_filter.mp included).2
    _ ≤ _ := Finset.sum_le_sum_of_subset arcs

theorem efg_two_eq_one {W : ℝ≥0} (large : 1 ≤ W) : efg 2 W = 1 :=
  le_antisymm (efg_two_le_one W) (efg_pos_of_big_budget le_rfl large)

/-- At total weight one, every reachable threshold path uses every
actual positive-weight arc. A cheapest such arc gives factor one. -/
theorem efg_one_budget_le_one (n : ℕ) : efg n 1 ≤ 1 := by
  classical
  apply efg_le
  intro G w total
  let positive := (graphEdges G).filter fun e => 0 < w e
  have mass : ∑ e ∈ positive, w e = 1 := by
    calc
      _ = totalEdgeWeight G w := by
        unfold positive totalEdgeWeight
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases pos : 0 < w e
        · simp only [pos,ite_true]
        · simp [le_antisymm (le_of_not_gt pos) (zero_le : 0≤w e)]
      _ = 1 := total
  have nonempty : positive.Nonempty := by
    by_contra! missing
    simp [missing] at mass
  refine ⟨by norm_num,fun c => ?_⟩
  obtain ⟨e,positive_e,cheap⟩ := Finset.exists_min_image positive c nonempty
  obtain ⟨edge,pos⟩ := Finset.mem_filter.mp positive_e
  have actual : {(e)} ⊆ graphEdges G := Finset.singleton_subset_iff.mpr edge
  refine ⟨{e},actual,?_,?_⟩
  · intro s t demand p
    have enough := (coe_le_edgeDistance_iff G w s t 1).mp demand p
    refine ⟨e,?_,Finset.mem_singleton_self _⟩
    by_contra missing
    have fits : insert e p.edges ⊆ graphEdges G :=
      Finset.insert_subset_iff.mpr ⟨edge,p.edges_subset_graphEdges⟩
    have too_much : w e + p.edgeWeight w ≤ totalEdgeWeight G w := by
      have bound := Finset.sum_le_sum_of_subset (f := w) fits
      simpa only [SimplePath.edgeWeight,totalEdgeWeight,Finset.sum_insert missing] using bound
    rw [total] at too_much
    exact (not_lt_of_ge too_much) (lt_of_le_of_lt enough (lt_add_of_pos_left _ pos))
  · rw [Nat.cast_one,one_mul,edgeCutCost_eq_sum_of_subset G c actual,Finset.sum_singleton]
    apply NNReal.coe_le_coe.mpr
    calc
      _ = c e*(∑ f ∈ positive, w f) := by rw [mass,mul_one]
      _ = ∑ f ∈ positive, c e*w f := Finset.mul_sum ..
      _ ≤ ∑ f ∈ positive, c f*w f := Finset.sum_le_sum fun f mem =>
        mul_le_mul_of_nonneg_right (cheap f mem) zero_le
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem efg_one_budget_eq_one {n : ℕ} (large : 2 ≤ n) : efg n 1 = 1 :=
  le_antisymm (efg_one_budget_le_one n) (efg_pos_of_big_budget large le_rfl)

end DirectedFlowCutGap.ExactFlowCutGap
