import DirectedFlowCutGap.HalfConflictFactor
import DirectedFlowCutGap.PaidOriginalDemandFactor

/-! Pair conflicts for half-weight arcs joined by arbitrary zero-weight walks. -/
namespace DirectedFlowCutGap.ZeroConnectorConflicts

open scoped BigOperators NNReal ENNReal
open HalfConflictFactor (Arc Conflict)

variable {V : Type*} [Fintype V] [DecidableEq V]

def zeroGraph (G : Digraph V) (w : Arc V → ℝ≥0) : Digraph V where
  Adj s t := G.Adj s t ∧ w (s,t) = 0

noncomputable def halfArcs (G : Digraph V) (w : Arc V → ℝ≥0) : Finset (Arc V) :=
  (graphEdges G).filter fun e => w e = 1 / 2

omit [DecidableEq V] in
theorem mem_halfArcs {G : Digraph V} {w : Arc V → ℝ≥0} {e : Arc V} :
    e ∈ halfArcs G w ↔ G.Adj e.1 e.2 ∧ w e = 1 / 2 := by
  simp [halfArcs, mem_graphEdges]

noncomputable def pairs (G : Digraph V) (w : Arc V → ℝ≥0) : Finset (Conflict V) := by
  classical
  exact (halfArcs G w ×ˢ halfArcs G w).filter fun p =>
    Nonempty (DirectedWalk (zeroGraph G w) p.1.2 p.2.1)

omit [DecidableEq V] in
theorem mem_pairs {G : Digraph V} {w : Arc V → ℝ≥0} {p : Conflict V} :
    p ∈ pairs G w ↔ p.1 ∈ halfArcs G w ∧ p.2 ∈ halfArcs G w ∧
      Nonempty (DirectedWalk (zeroGraph G w) p.1.2 p.2.1) := by
  classical
  simp [pairs, and_assoc]

omit [Fintype V] [DecidableEq V] in
private theorem first_half {G H : Digraph V} {w : Arc V → ℝ≥0}
    (within : ∀ a b, H.Adj a b → G.Adj a b)
    (binary : ∀ a b, H.Adj a b → w (a,b) = 0 ∨ w (a,b) = 1/2)
    {s t : V} (q : DirectedWalk H s t) (positive : 0 < q.edgeWeight w) :
    ∃ a b, H.Adj a b ∧ w (a,b) = 1/2 ∧ Nonempty (DirectedWalk (zeroGraph G w) s a) := by
  induction q with
  | refl => simp [DirectedWalk.edgeWeight] at positive
  | @cons s u t edge tail ih =>
    rcases binary s u edge with zero | half
    · obtain ⟨a,b,arc,weight,⟨initial⟩⟩ := ih (by simpa [DirectedWalk.edgeWeight,zero] using positive)
      exact ⟨a,b,arc,weight,⟨.cons ⟨within s u edge,zero⟩ initial⟩⟩
    · exact ⟨s,u,edge,half,⟨.refl s⟩⟩

omit [DecidableEq V] in
private theorem consecutive_halves {G H : Digraph V} {w : Arc V → ℝ≥0}
    (within : ∀ a b, H.Adj a b → G.Adj a b)
    (binary : ∀ a b, H.Adj a b → w (a,b) = 0 ∨ w (a,b) = 1/2)
    {s t : V} (q : DirectedWalk H s t) (long : 1 ≤ q.edgeWeight w) :
    ∃ p ∈ pairs G w, H.Adj p.1.1 p.1.2 ∧ H.Adj p.2.1 p.2.2 := by
  induction q with
  | refl => norm_num [DirectedWalk.edgeWeight] at long
  | @cons s u t edge tail ih =>
    rcases binary s u edge with zero | half
    · exact ih (by simpa [DirectedWalk.edgeWeight,zero] using long)
    · have positive : 0 < tail.edgeWeight w := by
        rw [DirectedWalk.edgeWeight, half] at long
        by_contra! h
        have hz : tail.edgeWeight w = 0 := le_antisymm h zero_le
        exact (not_le_of_gt (show (1/2 : ℝ≥0) < 1 by norm_num)) (by simpa only [hz,add_zero] using long)
      obtain ⟨a,b,arc,weight,initial⟩ := first_half within binary tail positive
      exact ⟨((s,u),(a,b)), mem_pairs.mpr
        ⟨mem_halfArcs.mpr ⟨within s u edge,half⟩,mem_halfArcs.mpr ⟨within a b arc,weight⟩,initial⟩,edge,arc⟩

omit [Fintype V] [DecidableEq V] in
private theorem changeGraph_weight {G H : Digraph V}
    (within : ∀ a b, H.Adj a b → G.Adj a b) (w : Arc V → ℝ≥0)
    {s t : V} (q : DirectedWalk H s t) :
    (q.changeGraph within).edgeWeight w = q.edgeWeight w := by
  induction q with
  | refl => rfl
  | cons edge tail ih => simp only [DirectedWalk.changeGraph,DirectedWalk.edgeWeight,ih]

/-- Hitting every consecutive half pair suffices for all original demands.
The paired arcs may have arbitrarily many zero-weight arcs between them. -/
theorem valid_of_hits (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1 / 2)
    (X : Finset (Arc V)) (hits : ∀ p ∈ pairs G w, p.1 ∈ X ∨ p.2 ∈ X) :
    IsIntegralEdgeCut G X (edgeThresholdDemands G w) := by
  intro s t demand
  apply (edgeCutsPair_iff_no_deleted_walk G X s t).mpr
  rintro ⟨q⟩
  let within (a b : V) (h : (edgeDeletedGraph G X).Adj a b) : G.Adj a b := h.1
  have large := (le_edgeDistance_iff_all_walks G w s t 1).mp demand (q.changeGraph within)
  rw [changeGraph_weight] at large
  have long : 1 ≤ q.edgeWeight w := by exact_mod_cast large
  obtain ⟨p,present,first,second⟩ := consecutive_halves within
    (fun a b h => binary (a,b) ((mem_graphEdges G _).mpr h.1)) q long
  exact (hits p present).elim first.2 second.2

/-- When all pairs give original demands, validity on the half support
forces each pair to be hit. Zero-weight connectors stay available. -/
theorem hits_of_valid (G : Digraph V) (w : Arc V → ℝ≥0)
    (demandPairs : ∀ p ∈ pairs G w, (p.1.1,p.2.2) ∈ edgeThresholdDemands G w)
    {X : Finset (Arc V)} (supported : X ⊆ halfArcs G w)
    (valid : IsIntegralEdgeCut G X (edgeThresholdDemands G w)) :
    ∀ p ∈ pairs G w, p.1 ∈ X ∨ p.2 ∈ X := by
  intro p present
  obtain ⟨first,second,⟨connector⟩⟩ := mem_pairs.mp present
  by_contra! misses
  let within (a b : V) (h : (zeroGraph G w).Adj a b) : (edgeDeletedGraph G X).Adj a b := by
    refine ⟨h.1,fun inside => ?_⟩
    have half := (mem_halfArcs.mp (supported inside)).2
    rw [h.2] at half
    norm_num at half
  let tail : DirectedWalk (edgeDeletedGraph G X) p.2.1 p.2.2 :=
    .cons ⟨(mem_halfArcs.mp second).1,misses.2⟩ (.refl p.2.2)
  exact (edgeCutsPair_iff_no_deleted_walk G X p.1.1 p.2.2).mp
    (valid p.1.1 p.2.2 (demandPairs p present))
    ⟨.cons ⟨(mem_halfArcs.mp first).1,misses.1⟩ ((connector.changeGraph within).append tail)⟩

omit [DecidableEq V] in
theorem half_subset (G : Digraph V) (w : Arc V → ℝ≥0) : halfArcs G w ⊆ graphEdges G :=
  fun e member => (mem_graphEdges G e).mpr (mem_halfArcs.mp member).1

private def incidence (p : Conflict V) (e : Arc V) : ℝ :=
  (if e = p.1 then 1 else 0) + (if e = p.2 then 1 else 0)

private def score (X : Finset (Arc V)) (p : Conflict V) : ℝ :=
  (if p.1 ∈ X then 1 else 0) + (if p.2 ∈ X then 1 else 0)

omit [Fintype V] in
private theorem incidence_sum (X : Finset (Arc V)) (p : Conflict V) :
    (∑ e ∈ X, incidence p e) = score X p := by
  simp [incidence,score,Finset.sum_add_distrib]

private theorem split_of_factor_one (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1/2)
    (demandPairs : ∀ p ∈ pairs G w, (p.1.1,p.2.2) ∈ edgeThresholdDemands G w)
    (factor : HasEdgeRoundingFactor G w 1) :
    ∃ X ⊆ halfArcs G w, ∀ p ∈ pairs G w, p.1 ∈ X ↔ p.2 ∉ X := by
  classical
  let price (e : Arc V) : ℝ := ∑ p ∈ pairs G w, incidence p e
  have nonneg (e : Arc V) : 0 ≤ price e := by
    unfold price
    apply Finset.sum_nonneg
    intro p _
    unfold incidence
    split_ifs <;> norm_num
  obtain ⟨X,valid,positive,bound⟩ := mw_oracle_avoids_zero
    (fun e => (actualEdgeWeight G w e : ℝ)) 1
    (fun Y => Y ⊆ graphEdges G ∧ IsIntegralEdgeCut G Y (edgeThresholdDemands G w))
    (fun _ => NNReal.coe_nonneg _) zero_le_one factor.real_cost_round price nonneg
  have supported : X ⊆ halfArcs G w := by
    intro e member
    have arc := (mem_graphEdges G e).mp (valid.1 member)
    refine mem_halfArcs.mpr ⟨arc,?_⟩
    rcases binary e (valid.1 member) with zero | half
    · have weight := positive e member
      rw [actualEdgeWeight_of_adj G w arc,zero,NNReal.coe_zero] at weight
      exact (lt_irrefl 0 weight).elim
    · exact half
  have price_on_pairs (p : Conflict V) (present : p ∈ pairs G w) :
      (∑ e : Arc V, incidence p e * (actualEdgeWeight G w e : ℝ)) = 1 := by
    obtain ⟨first,second,_⟩ := mem_pairs.mp present
    obtain ⟨firstArc,firstHalf⟩ := mem_halfArcs.mp first
    obtain ⟨secondArc,secondHalf⟩ := mem_halfArcs.mp second
    norm_num [incidence,add_mul,Finset.sum_add_distrib,ite_mul,actualEdgeWeight_of_adj G w firstArc,
      actualEdgeWeight_of_adj G w secondArc,firstHalf,secondHalf]
  have budget : mwPotential (fun e => (actualEdgeWeight G w e : ℝ)) price = ∑ p ∈ pairs G w, 1 := by
    unfold mwPotential price
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl price_on_pairs
  have cost : (∑ e ∈ X, price e) = ∑ p ∈ pairs G w, score X p := by
    unfold price
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => incidence_sum X p
  rw [one_mul,cost,budget] at bound
  have score_ge (p : Conflict V) (present : p ∈ pairs G w) : 1 ≤ score X p := by
    rcases hits_of_valid G w demandPairs supported valid.2 p present with first | second
    · simp only [score,ite_eq_left first]
      split_ifs <;> norm_num
    · simp only [score,ite_eq_left second]
      split_ifs <;> norm_num
  refine ⟨X,supported,fun p present => ?_⟩
  have score_eq : score X p = 1 := by
    apply le_antisymm _ (score_ge p present)
    by_contra! larger
    exact (not_lt_of_ge bound) (Finset.sum_lt_sum score_ge ⟨p,present,larger⟩)
  by_cases first : p.1 ∈ X <;> by_cases second : p.2 ∈ X
  · norm_num [score,first,second] at score_eq
  · simp [first,second]
  · simp [first,second]
  · norm_num [score,first,second] at score_eq

private theorem factor_one_of_split (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1/2)
    (X : Finset (Arc V)) (supported : X ⊆ halfArcs G w)
    (split : ∀ p ∈ pairs G w, p.1 ∈ X ↔ p.2 ∉ X) :
    HasEdgeRoundingFactor G w 1 := by
  classical
  let H := halfArcs G w
  let Y := H \ X
  have withinY : Y ⊆ H := Finset.sdiff_subset
  have actualX := supported.trans (half_subset G w)
  have actualY := withinY.trans (half_subset G w)
  have vx : IsIntegralEdgeCut G X (edgeThresholdDemands G w) := by
    apply valid_of_hits G w binary
    intro p member
    by_cases second : p.2 ∈ X
    · exact Or.inr second
    · exact Or.inl ((split p member).mpr second)
  have vy : IsIntegralEdgeCut G Y (edgeThresholdDemands G w) := by
    apply valid_of_hits G w binary
    intro p member
    obtain ⟨first,second,_⟩ := mem_pairs.mp member
    by_cases inside : p.1 ∈ X
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨second,(split p member).mp inside⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨first,inside⟩)
  refine ⟨zero_le_one,fun c => ?_⟩
  have capacity : weightedEdgeCost G c w = (∑ e ∈ H, c e) * (1 / 2) := by
    unfold weightedEdgeCost
    rw [Finset.sum_mul, ← Finset.sum_subset (half_subset G w) (f := fun e => c e * w e) (fun e actual excluded => ?_)]
    · exact Finset.sum_congr rfl fun e member => by rw [(mem_halfArcs.mp member).2]
    · rcases binary e actual with zero | half
      · simp [zero]
      · exact (excluded (mem_halfArcs.mpr ⟨(mem_graphEdges G e).mp actual,half⟩)).elim
  have sum_eq : (∑ e ∈ X, c e) + ∑ e ∈ Y, c e = ∑ e ∈ H, c e := by
    rw [add_comm]
    exact Finset.sum_sdiff supported
  have total : (edgeCutCost G c X : ℝ) + (edgeCutCost G c Y : ℝ) =
      2 * (weightedEdgeCost G c w : ℝ) := by
    rw [edgeCutCost_eq_sum_of_subset _ _ actualX,edgeCutCost_eq_sum_of_subset _ _ actualY,capacity]
    have summands : (↑(∑ e ∈ X, c e) : ℝ) + ↑(∑ e ∈ Y, c e) = ↑(∑ e ∈ H, c e) := by
      exact_mod_cast sum_eq
    rw [summands]
    norm_num [NNReal.coe_div]
    ring
  by_cases useX : (edgeCutCost G c X : ℝ) ≤ weightedEdgeCost G c w
  · exact ⟨X,actualX,vx,by simpa only [one_mul] using useX⟩
  · have useY : (edgeCutCost G c Y : ℝ) ≤ weightedEdgeCost G c w := by linarith
    exact ⟨Y,actualY,vy,by simpa only [one_mul] using useY⟩

/-- On the guarded zero-and-half-weight class, factor one is equivalent
to a proper two-coloring of the consecutive half-arc conflicts. -/
theorem factor_one_iff_split (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1/2)
    (demandPairs : ∀ p ∈ pairs G w, (p.1.1,p.2.2) ∈ edgeThresholdDemands G w) :
    HasEdgeRoundingFactor G w 1 ↔
      ∃ X ⊆ halfArcs G w, ∀ p ∈ pairs G w, p.1 ∈ X ↔ p.2 ∉ X := by
  refine ⟨split_of_factor_one G w binary demandPairs,?_⟩
  rintro ⟨X,within,split⟩
  exact factor_one_of_split G w binary X within split

/-- All positive half arcs together always cut the original demands. -/
theorem factor_two (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1/2) :
    HasEdgeRoundingFactor G w 2 := by
  let H := halfArcs G w
  have actual : H ⊆ graphEdges G := half_subset G w
  have valid : IsIntegralEdgeCut G H (edgeThresholdDemands G w) :=
    valid_of_hits G w binary H (fun _ present => Or.inl (mem_pairs.mp present).1)
  refine ⟨by norm_num,fun c => ⟨H,actual,valid,?_⟩⟩
  have cost : (∑ e ∈ H, c e) ≤ ∑ e ∈ graphEdges G, 2 * (c e * w e) := by
    calc
      _ = ∑ e ∈ H, 2 * (c e * w e) := by
        apply Finset.sum_congr rfl
        intro e member
        rw [(mem_halfArcs.mp member).2, ← mul_assoc, mul_comm (2 : ℝ≥0) (c e),mul_assoc]
        norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset actual
  rw [edgeCutCost_eq_sum_of_subset G c actual]
  unfold weightedEdgeCost
  rw [← Finset.mul_sum] at cost
  exact_mod_cast cost

theorem empty_valid_iff (G : Digraph V) (w : Arc V → ℝ≥0)
    (binary : ∀ e ∈ graphEdges G, w e = 0 ∨ w e = 1/2)
    (demandPairs : ∀ p ∈ pairs G w, (p.1.1,p.2.2) ∈ edgeThresholdDemands G w) :
    IsIntegralEdgeCut G ∅ (edgeThresholdDemands G w) ↔ pairs G w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun valid p member => ?_,fun empty => valid_of_hits G w binary ∅ (fun p m => (empty p m).elim)⟩
  simpa using hits_of_valid G w demandPairs (Finset.empty_subset _) valid p member

end DirectedFlowCutGap.ZeroConnectorConflicts
