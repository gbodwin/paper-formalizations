import OnlineReachabilityPreservers.HalfSixGroupedOriginAlignment

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- A graph records required origin differences for same-group
reversals whose two spans are strictly shorter than the width. -/
structure HalfSixShortGroupOriginData {n r c : ℕ} (rows : Fin r → List (Fin n))
    (group : Fin r → Fin c) (L : ℕ) [NeZero L] where
  graph : SimpleGraph (Fin r)
  weight : graph.Dart → Fin L
  edgeMatches : ∀ i j x y, HalfSixWithinGroupOppositePair rows group i j x y →
    (rows i).idxOf y-(rows i).idxOf x < L → (rows j).idxOf x-(rows j).idxOf y < L →
    ∃ edge : graph.Adj i j,
      weight ⟨(i,j),edge⟩ =
        halfSixStartResidue ((rows i).idxOf x)-halfSixStartResidue ((rows j).idxOf y)

theorem HalfSixShortGroupOriginData.aligned_of_origin {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c}
    (data : HalfSixShortGroupOriginData rows group L) (fixed : Fin r → Fin L)
    (origin : ∀ edge : data.graph.Dart, fixed edge.fst+data.weight edge = fixed edge.snd) :
    HalfSixShortOppositeStartsAligned rows fixed group := by
  intro i j x y paired shortForward shortReverse
  obtain ⟨edge,matching⟩ := data.edgeMatches i j x y paired shortForward shortReverse
  have step := origin ⟨(i,j),edge⟩
  rw [matching] at step
  exact translatedStartResidues_eq_of_origin_difference step

theorem HalfSixShortGroupOriginData.exists_aligned_of_closed_walk_zero {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c}
    (data : HalfSixShortGroupOriginData rows group L)
    (closed : ∀ u (walk : data.graph.Walk u u), phaseWalkWeight data.weight walk = 0) :
    ∃ fixed : Fin r → Fin L, HalfSixShortOppositeStartsAligned rows fixed group := by
  obtain ⟨fixed,origin⟩ := (exists_phase_origin_iff_closed_walk_weight_zero data.weight).mpr closed
  exact ⟨fixed,data.aligned_of_origin fixed origin⟩

theorem HalfSixShortGroupOriginData.exists_aligned_of_acyclic {n r c L : ℕ} [NeZero L]
    {rows : Fin r → List (Fin n)} {group : Fin r → Fin c}
    (data : HalfSixShortGroupOriginData rows group L)
    (acyclic : data.graph.IsAcyclic) (skew : ∀ edge, data.weight edge.symm = -data.weight edge) :
    ∃ fixed : Fin r → Fin L, HalfSixShortOppositeStartsAligned rows fixed group := by
  obtain ⟨fixed,origin⟩ := exists_phase_origin_of_acyclic data.weight acyclic skew
  exact ⟨fixed,data.aligned_of_origin fixed origin⟩

/-- If the short same-group pairs can be aligned, the optimal rank-pair
debit for that grouping suffices for the rounded cleaning result. -/
theorem regularization_list_output_average_half_six_of_grouped_span_difference_debit
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (group : Fin r → Fin c)
    (aligned : ∃ fixed : Fin r → Fin L, HalfSixShortOppositeStartsAligned rows fixed group)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      let fees := L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
        ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1)
      L*(L*M)+retention*(halfSixGroupedSpanDifferenceDebit rows group L+L*fees) ≤ retention*(L*(L*M))) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨fixed,alignment⟩ := aligned
  apply regularization_list_output_average_half_six_of_grouped_rank_charge
    rows simple half positive fixed group rowSupport width degree
  dsimp only [halfSixGroupedRankRoundedDebit]
  rw [halfSixGroupedRankPairDebit_eq_span_difference_of_short_alignment rows fixed group positive alignment]
  exact debit

end OnlineReachabilityPreservers
