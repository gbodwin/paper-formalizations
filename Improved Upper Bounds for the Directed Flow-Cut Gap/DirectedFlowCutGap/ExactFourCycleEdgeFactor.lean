import DirectedFlowCutGap.ExactSmallEdgeFactors
import DirectedFlowCutGap.ExactEdgeFactorVertexCount

/-! A four-cycle with one heavy edge gives a strict gap-one obstruction
at every total weight above one. -/
namespace DirectedFlowCutGap.ExactFlowCutGap

open scoped BigOperators NNReal

noncomputable section

private def fourCycle : Digraph (Fin 4) where
  Adj s t := t = s+1

private def fourCycleArcs : Finset (Fin 4 × Fin 4) :=
  {(0,1),(1,2),(2,3),(3,0)}

private theorem fourCycle_edges : graphEdges fourCycle = fourCycleArcs := by
  ext e
  rw [mem_graphEdges]
  obtain ⟨s,t⟩ := e
  fin_cases s <;> fin_cases t <;> unfold fourCycle fourCycleArcs <;> decide

private def cyclePath (s : Fin 4) : SimplePath fourCycle s (s+3) where
  edgeLength := 3
  vertex i := s+i
  source_eq := add_zero s
  target_eq := rfl
  injective := fun _ _ h => add_left_cancel h
  adjacent := by
    intro i
    change s+i.succ = (s+i.castSucc)+1
    rw [add_assoc]
    congr 1
    fin_cases i <;> decide

private theorem cyclePath_edges (s : Fin 4) :
    (cyclePath s).edges = {(s,s+1),(s+1,s+2),(s+2,s+3)} := by
  ext e
  simp only [SimplePath.mem_edges, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl (by simp [SimplePath.edgeAt, cyclePath])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), by simp [SimplePath.edgeAt, cyclePath]⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

private theorem cycleVertex {s t : Fin 4} (p : SimplePath fourCycle s t)
    (k : ℕ) (bound : k ≤ p.edgeLength) :
    p.vertex ⟨k, Nat.lt_succ_of_le bound⟩ = s+Fin.ofNat 4 k := by
  induction k with
  | zero =>
    have start : (⟨0,Nat.lt_succ_of_le bound⟩ : Fin (p.edgeLength+1)) = 0 := Fin.ext (by simp)
    rw [start, Fin.ofNat_zero, add_zero, p.source_eq]
  | succ k ih =>
    have left : k < p.edgeLength := by omega
    have step := p.adjacent ⟨k,left⟩
    change p.vertex ⟨k+1, Nat.lt_succ_of_le bound⟩ =
      p.vertex ⟨k, Nat.lt_succ_of_le left.le⟩+1 at step
    have next : Fin.ofNat 4 k + 1 = Fin.ofNat 4 (k+1) := Fin.ofNat_add k 1
    rw [step, ih left.le, add_assoc, next]

private theorem cycleEdge {s t : Fin 4} (p : SimplePath fourCycle s t) (i : Fin p.edgeLength) :
    p.edgeAt i = (s+Fin.ofNat 4 i.val, s+Fin.ofNat 4 (i.val+1)) := by
  change (p.vertex ⟨i.val, _⟩, p.vertex ⟨i.val+1, _⟩) = _
  exact Prod.ext (cycleVertex p i.val i.isLt.le) (cycleVertex p (i.val+1) i.isLt)

private theorem cyclePath_unique_edges (s : Fin 4) (p : SimplePath fourCycle s (s+3)) :
    p.edges = (cyclePath s).edges := by
  have end' := cycleVertex p p.edgeLength le_rfl
  change p.vertex (Fin.last p.edgeLength) = _ at end'
  rw [p.target_eq] at end'
  have last : Fin.ofNat 4 p.edgeLength = 3 := (add_left_cancel end').symm
  have short : p.edgeLength < 4 := p.edgeLength_lt_card.trans_eq (Fintype.card_fin 4)
  have val := congrArg Fin.val last
  have length : p.edgeLength = 3 := by
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt short, show (3 : Fin 4).val = 3 from rfl] using val
  ext e
  simp only [SimplePath.mem_edges, cycleEdge]
  change (∃ i : Fin p.edgeLength, (s+Fin.ofNat 4 i.val, s+Fin.ofNat 4 (i.val+1)) = e) ↔
    (∃ i : Fin 3, (s+Fin.ofNat 4 i.val, s+Fin.ofNat 4 (i.val+1)) = e)
  rw [length]

private def cycleWeight (ε : ℝ≥0) (e : Fin 4 × Fin 4) : ℝ≥0 :=
  if e = (0,1) then 1-2*ε else ε

private def cyclePrice (e : Fin 4 × Fin 4) : ℝ≥0 :=
  if e = (0,1) then 2 else 1

private theorem cycleDemand (ε : ℝ≥0) (fit : 2*ε ≤ 1) (s : Fin 4)
    (reached : s = 0 ∨ s = 2 ∨ s = 3) :
    (s,s+3) ∈ edgeThresholdDemands fourCycle (cycleWeight ε) := by
  apply (coe_le_edgeDistance_iff fourCycle (cycleWeight ε) s (s+3) 1).mpr
  intro p
  rw [SimplePath.edgeWeight, cyclePath_unique_edges s p, cyclePath_edges]
  rcases reached with rfl | rfl | rfl <;>
    norm_num [cycleWeight, Finset.sum_insert, NNReal.coe_sub fit, ← NNReal.coe_le_coe] <;>
    linarith [NNReal.coe_sub fit]

private theorem cycleCut_price (ε : ℝ≥0) (fit : 2*ε ≤ 1) {X : Finset (Fin 4 × Fin 4)}
    (arcs : X ⊆ graphEdges fourCycle) (cut : IsIntegralEdgeCut fourCycle X
      (edgeThresholdDemands fourCycle (cycleWeight ε))) :
    2 ≤ edgeCutCost fourCycle cyclePrice X := by
  rw [edgeCutCost_eq_sum_of_subset fourCycle cyclePrice arcs]
  by_cases heavy : (0,1) ∈ X
  · change (cyclePrice (0,1)) ≤ _
    exact Finset.single_le_sum (fun _ _ => bot_le) heavy
  have hits (s : Fin 4) (hs : s = 0 ∨ s = 2 ∨ s = 3) :
      ∃ e ∈ X, e ∈ (cyclePath s).edges := by
    obtain ⟨e,inPath,selected⟩ := cut s (s+3) (cycleDemand ε fit s hs) (cyclePath s)
    exact ⟨e,selected,inPath⟩
  have hit0 := hits 0 (Or.inl rfl)
  have hit2 := hits 2 (Or.inr (Or.inl rfl))
  have hit3 := hits 3 (Or.inr (Or.inr rfl))
  have two : 2 ≤ X.card := by
    by_contra! small
    have positive := Finset.card_pos.mpr (show X.Nonempty from
      let ⟨e, included, _⟩ := hit0
      ⟨e,included⟩)
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
    have member : e ∈ (cyclePath 0).edges ∧ e ∈ (cyclePath 2).edges ∧ e ∈ (cyclePath 3).edges := by
      simpa only [Finset.mem_singleton, exists_eq_left] using And.intro hit0 (And.intro hit2 hit3)
    obtain ⟨a,b⟩ := e
    fin_cases a <;> fin_cases b <;> norm_num [cyclePath_edges] at member
    simp at heavy
  have lower (e : Fin 4 × Fin 4) : 1 ≤ cyclePrice e := by
    unfold cyclePrice
    split <;> norm_num
  calc
    (2 : ℝ≥0) ≤ (X.card : ℝ≥0) := by exact_mod_cast two
    _ = ∑ _e ∈ X, (1 : ℝ≥0) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun e _ => lower e)

/-- Any total budget strictly above one admits a four-vertex example whose
minimum cut cost is strictly larger than its fractional comparator. -/
theorem two_le_efg_four_of_one_lt {W : ℝ≥0} (large : 1 < W) : 2 ≤ efg 4 W := by
  let ε := min (W-1) (1/4)
  have positive : 0 < ε := lt_min (tsub_pos_of_lt large) (by norm_num)
  have fit : 2*ε ≤ 1 := by
    have cap : ε ≤ 1/4 := min_le_right _ _
    linarith
  have heavy : (1-2*ε : ℝ≥0) + 2*ε = 1 := tsub_add_cancel_of_le fit
  have mass : totalEdgeWeight fourCycle (cycleWeight ε) ≤ W := by
    rw [totalEdgeWeight, fourCycle_edges]
    have sum : (∑ e ∈ fourCycleArcs, cycleWeight ε e) = 1+ε := by
      norm_num [fourCycleArcs, cycleWeight, Finset.sum_insert]
      linarith
    rw [sum]
    calc
      1+ε ≤ 1+(W-1) := add_le_add_right (min_le_left _ _) _
      _ = W := add_tsub_cancel_of_le large.le
  have price : (weightedEdgeCost fourCycle cyclePrice (cycleWeight ε) : ℝ) < 2 := by
    rw [weightedEdgeCost, fourCycle_edges]
    norm_num [fourCycleArcs, cyclePrice, cycleWeight, Finset.sum_insert, NNReal.coe_sub fit]
    have p : (0 : ℝ) < ε := by exact_mod_cast positive
    linarith
  obtain ⟨X, arcs, cut, paid⟩ := (efg_round_atMost (by decide) fourCycle (cycleWeight ε) mass).round cyclePrice
  have cost := cycleCut_price ε fit arcs cut
  by_contra! tooSmall
  have factor : (efg 4 W : ℝ) ≤ 1 := by exact_mod_cast (show efg 4 W ≤ 1 by omega)
  have cost' : (2 : ℝ) ≤ (edgeCutCost fourCycle cyclePrice X : ℝ) := by exact_mod_cast cost
  have one := mul_le_mul_of_nonneg_right factor (weightedEdgeCost fourCycle cyclePrice (cycleWeight ε)).coe_nonneg
  rw [one_mul] at one
  exact (not_lt_of_ge cost') ((paid.trans one).trans_lt price)

theorem two_le_efg_of_four_le_of_one_lt {n : ℕ} {W : ℝ≥0} (vertices : 4 ≤ n) (large : 1 < W) :
    2 ≤ efg n W :=
  (two_le_efg_four_of_one_lt large).trans (efg_mono_vertex_count vertices W)

end
end DirectedFlowCutGap.ExactFlowCutGap
