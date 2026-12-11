import DirectedFlowCutGap.RationalCheckedTwoSideOracle
import DirectedFlowCutGap.RationalOriginalEdgeFamily

/-! Reuse one finite checked level family for every priced-cut call. -/
namespace DirectedFlowCutGap.CheckedTwoSidePricedFamily

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalOriginalEdgeFamily (floor light lightMass buildUsing_spec lawUsing_spec)
open RationalCheckedTwoSideOracle (CheckedLevels prepareChecked prepareChecked_fields prepareChecked_factor)
open RationalTwoSideOracle (cut representative_cut)

private theorem checkedLevel_paid {n : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (c : Edge n → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ X ∈ entry.cuts, (∑ e ∈ X, c e) ≤ mwPotential (fun e => (originalWeight A w e : ℝ)) c := by
  let prices (e : Edge n) : ℝ≥0 := ⟨c e, hc e⟩
  obtain ⟨d, hd, paid⟩ := TwoSideEdgeFactor.exists_level_cost (graph A) (weights w) prices side
  obtain ⟨q, listed, same⟩ := representative_cut A w side hd
  refine ⟨cut A w side q, ?_, ?_⟩
  · rw [(prepareChecked_fields A w side entry accepted).1]
    exact List.mem_map_of_mem listed
  · rw [← same, edgeCutCost_eq_sum_of_subset _ _ (by
      rw [same]
      exact TwoSideEdgeFactor.levelCut_actual _ _ _ _), coe_weightedEdgeCost_eq_mwPotential] at paid
    have sum_cast : ((∑ e ∈ cut A w side q, prices e : ℝ≥0) : ℝ) =
        ∑ e ∈ cut A w side q, c e := by
      rw [NNReal.coe_sum]
      rfl
    have weight_cast (e : Edge n) : (originalWeight A w e : ℝ) =
        (actualEdgeWeight (graph A) (weights w) e : ℝ) :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq A w e)
    rw [sum_cast] at paid
    simpa only [weight_cast, show (fun e => (prices e : ℝ)) = c from rfl] using paid

def select {n : Nat} (entry : CheckedLevels n) (avoid : Finset (Edge n))
    (c : Edge n → ℚ≥0) : Finset (Edge n) :=
  ((entry.cuts.filter (fun X => decide (Disjoint X avoid))).minOn? (fun X => ∑ e ∈ X, c e)).getD ∅

theorem select_spec {n k : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1/4) (c : Edge n → ℚ≥0) :
    let X := select entry (light A w 1 k) c
    (Good A w X ∧ Disjoint X (light A w 1 k)) ∧
      (∑ e ∈ X, c e) ≤ (2 * (1 : ℚ≥0)) * ∑ e, c e * max (floor k 1) (originalWeight A w e) := by
  let S := light A w 1 k
  let original (e : Edge n) := (originalWeight A w e : ℝ)
  have mass : (1 : ℝ) * ∑ e ∈ S, original e ≤ 1 / 4 := by
    simpa only [S, original, lightMass, one_mul, NNRat.cast_sum, NNRat.cast_div, NNRat.cast_one,
      NNRat.cast_ofNat] using (NNRat.cast_le (K := ℝ)).mpr small
  have positive (e : Edge n) (outside : e ∉ S) : 0 < original e := by
    have atLeast : floor k 1 ≤ originalWeight A w e := by
      apply le_of_not_gt
      simpa only [S, light, Finset.mem_filter, Finset.mem_univ, true_and] using outside
    exact NNRat.cast_pos.mpr ((show 0 < floor k 1 by unfold floor; positivity).trans_le atLeast)
  obtain ⟨Y, listed, apart, price⟩ := BoundedSampling.oracle_avoids_small_mass original 1
    (fun X => X ∈ entry.cuts) S (fun _ => NNRat.cast_nonneg _) zero_lt_one mass positive
    (fun objective nonnegative => by
      simpa only [one_mul, original] using checkedLevel_paid A w side entry accepted objective nonnegative)
    (fun e => (c e : ℝ)) (fun _ => NNRat.cast_nonneg _)
  let possible := entry.cuts.filter (fun X => decide (Disjoint X S))
  have memberY : Y ∈ possible := List.mem_filter.mpr ⟨listed, decide_eq_true apart⟩
  let nonempty := List.ne_nil_of_mem memberY
  let fee (X : Finset (Edge n)) : ℚ≥0 := ∑ e ∈ X, c e
  let X := possible.minOn fee nonempty
  have selected : select entry S c = X := by
    change (possible.minOn? fee).getD ∅ = X
    rw [List.minOn?_eq_some_minOn nonempty]
    rfl
  have memberX : X ∈ possible := List.minOn_mem
  obtain ⟨inFamily, staysOff⟩ := List.mem_filter.mp memberX
  obtain ⟨family, all, _⟩ := prepareChecked_fields A w side entry accepted
  have supports : X ⊆ graphEdges (graph A) := by
    rw [family] at inFamily
    obtain ⟨q, _, chosen⟩ := List.mem_map.mp inFamily
    rw [← chosen]
    simpa only [cut, RationalExactEdgeOracle.arcSet_value] using Finset.filter_subset _ _
  change (Good A w (select entry S c) ∧ Disjoint (select entry S c) S) ∧ _
  rw [selected]
  refine ⟨⟨⟨supports, fun s t far => all X (List.mem_filter.mp memberX).1 s t
    ((RationalEdgeThresholds.demands_iff A w _).mp far)⟩, of_decide_eq_true staysOff⟩, ?_⟩
  have minimal : fee X ≤ fee Y := List.apply_minOn_le_of_mem (f := fee) memberY
  apply minimal.trans
  apply (NNRat.cast_le (K := ℝ)).mp
  simp only [fee, NNRat.cast_sum, NNRat.cast_mul, NNRat.cast_ofNat, mul_one]
  simp only [mul_one] at price
  apply price.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro e _
  split_ifs
  · positivity
  · exact mul_le_mul_of_nonneg_left ((NNRat.cast_le (K := ℝ)).mpr (le_max_right _ _))
      (NNRat.cast_nonneg _)

theorem law_spec {n k : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry)
    (hk : 0 < k) (small : lightMass A w 1 k ≤ 1/4) :
    let law := RationalOriginalEdgeFamily.lawUsing A w 1 k (select entry (light A w 1 k))
    (∀ X ∈ law.support, Good A w X ∧ Disjoint X (light A w 1 k)) ∧
      ∀ e, (law.toOuterMeasure {X | e ∈ X}).toReal ≤ 8 * (originalWeight A w e : ℝ) := by
  simpa only [NNRat.cast_one, mul_one] using lawUsing_spec A w 1 hk one_pos small
    (by simpa only [NNRat.cast_one] using prepareChecked_factor A w side entry accepted)
    (select entry (light A w 1 k)) (select_spec A w side entry accepted hk small)

end DirectedFlowCutGap.CheckedTwoSidePricedFamily
