import DirectedFlowCutGap.MeasuredCorridorFamilyCertificate
import DirectedFlowCutGap.MeasuredCertifiedPaidFactor
import DirectedFlowCutGap.RationalFactorTunedResidual

namespace DirectedFlowCutGap.CertifiedPaidCorridorMask

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open StoredCorridorCutMask (Mask toCut)

private def flattenWithWork {n : ℕ} (flags : Adjacency n) : Mask n × ℕ :=
  EncodedRoundingInput.tabulate fun j =>
    let e := (finProdFinEquiv : Edge n ≃ Fin (n*n)).symm j
    let row := EncodedArrayStorage.readCallback flags e.1
    let cell := EncodedArrayStorage.readCallback row.1 e.2
    (cell.1, row.2 + cell.2)

private def flatten {n : ℕ} (flags : Adjacency n) : Mask n := (flattenWithWork flags).1

/-- Propose the already metered paid-arc mask at a certified lower factor.
Confirm all original demands and marginals before accepting a singleton. -/
def tryMask {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Mask n) × ℕ :=
  let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor
  let mask := flatten paid.1.1
  let checked := MeasuredCorridorFamilyCertificate.check A w factor 1 [mask]
  (if checked.1 then some mask else none, paid.2 + (flattenWithWork paid.1.1).2 + checked.2)

theorem tryMask_sound {n : ℕ} (A : Adjacency n) (w : Weights n) {mask : Mask n}
    (accepted : (tryMask A w).1 = some mask) :
    Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  unfold tryMask at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checked
    cases accepted
    obtain ⟨_, _, valid, marginal⟩ := MeasuredCorridorFamilyCertificate.check_original A w 1 [_] checked
    refine ⟨valid _ (List.mem_singleton_self _), fun e selected => ?_⟩
    simpa [selected] using marginal e
  · simp at accepted

private theorem flatten_cut {n : ℕ} (flags : Adjacency n) :
    toCut (flatten flags) = MeasuredCommonArcs.maskSupport flags := by
  ext edge
  simp only [StoredCorridorCutMask.mem_toCut, MeasuredCommonArcs.mem_maskSupport,
    StoredCorridorCutMask.read, EncodedArrayStorage.readCallback, flatten, flattenWithWork,
    EncodedRoundingInput.tabulate_get]
  let peek (e : Edge n) := (flags.get e.1).get e.2
  change peek ((finProdFinEquiv : Edge n ≃ Fin (n*n)).symm (finProdFinEquiv edge)) = true ↔ peek edge = true
  rw [Equiv.symm_apply_apply]

private theorem paidEdges_eq_heavy {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) :
    RationalFactorTunedResidual.paidEdges A w factor =
      ExactFlowCutGap.heavyEdges (graph A) (weights w) (8 * (factor : ℝ)) := by
  ext edge
  rw [RationalFactorTunedResidual.paidEdges, Finset.mem_filter, RationalExactEdgeOracle.arcSet_value,
    ExactFlowCutGap.mem_heavyEdges]
  refine and_congr_right fun actual => ?_
  have original := (RationalEdgeDecomposition.originalWeight_eq A w edge).trans
    (actualEdgeWeight_of_adj (graph A) (weights w) ((mem_graphEdges _ _).mp actual))
  have originalReal := congrArg (fun q : ℝ≥0 => (q : ℝ)) original
  change (↑(originalWeight A w edge) : ℝ) = (weights w edge : ℝ) at originalReal
  rw [← originalReal]
  simpa only [NNRat.cast_one, NNRat.cast_mul, NNRat.cast_natCast, NNRat.cast_ofNat] using
    (NNRat.cast_le (K := ℝ) (p := 1) (q := 8 * (factor : ℚ≥0) * originalWeight A w edge)).symm

theorem paidEdges_good_of_size {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (small : n-1 ≤ 8 * factor) : Good A w (RationalFactorTunedResidual.paidEdges A w factor) := by
  rw [paidEdges_eq_heavy]
  refine ⟨fun e member => ((ExactFlowCutGap.mem_heavyEdges _ _ _ _).mp member).1,
    fun s t far => ?_⟩
  have hit := ExactFlowCutGap.heavyEdges_cut_of_avoiding_path_bound (graph A) (weights w) (8 * (factor : ℝ))
    (by positivity) (fun u v _ path _ => ?_)
  · exact hit s t ((RationalEdgeThresholds.demands_iff A w (s,t)).mp far)
  · have length := path.edgeLength_lt_card
    rw [Fintype.card_fin] at length
    have count : path.edges.card ≤ n-1 := by rw [path.card_edges]; omega
    exact_mod_cast count.trans small

private theorem tryMask_complete_of_good {n : ℕ} (A : Adjacency n) (w : Weights n)
    (good : Good A w (RationalFactorTunedResidual.paidEdges A w
      (RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)))) :
    (tryMask A w).1.isSome = true := by
  let width := (Finset.univ : Finset (Edge n)).sup (fun e =>
    max (w[e.1.val][e.2.val]).num.length (w[e.1.val][e.2.val]).den.length)
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] width := by
    have bound : max (w[s.val][t.val]).num.length (w[s.val][t.val]).den.length ≤ width :=
      Finset.le_sup (f := fun e : Edge n => max (w[e.1.val][e.2.val]).num.length (w[e.1.val][e.2.val]).den.length)
        (Finset.mem_univ (s,t))
    exact ⟨(le_max_left _ _).trans bound, (le_max_right _ _).trans bound⟩
  let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
  have factorFits : factor ≤ n := (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  let mask := flatten (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
  have decoded : toCut mask = RationalFactorTunedResidual.paidEdges A w factor :=
    (flatten_cut _).trans (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fit).1
  have valid : Good A w (toCut mask) := by
    rw [decoded]
    exact good
  have verified : (MeasuredCorridorFamilyCertificate.check A w factor 1 [mask]).1 = true := by
    apply MeasuredCorridorFamilyCertificate.check_complete A w factor 1 [mask] (by simp) (by simp)
    · intro X member
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at member
      exact member.symm ▸ valid
    · intro edge
      by_cases selected : edge ∈ toCut mask
      · have original : (1 : ℝ) ≤ 8 * (factor : ℝ) * (originalWeight A w edge : ℝ) := by
          rw [decoded] at selected
          exact_mod_cast (Finset.mem_filter.mp selected).2
        have scaled : (1 : ℝ) ≤ 16 * (originalWeight A w edge : ℝ) * (factor : ℝ) := by
          refine original.trans ?_
          rw [mul_right_comm 8]
          gcongr
          norm_num
        simpa [selected] using scaled
      · have nonnegative : (0 : ℝ) ≤ 16 * (originalWeight A w edge : ℝ) * (factor : ℝ) := by positivity
        simpa [selected] using nonnegative
  unfold tryMask
  change (if (MeasuredCorridorFamilyCertificate.check A w factor 1 [mask]).1 then some mask else none).isSome = true
  simp [verified]

/-- Every graph in the dimension bound certifies, independently of its density. -/
theorem tryMask_complete_of_size {n : ℕ} (A : Adjacency n) (w : Weights n)
    (small : n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    (tryMask A w).1.isSome = true :=
  tryMask_complete_of_good A w (paidEdges_good_of_size A w _ small)

theorem tryMask_complete_of_small_budget {n : ℕ} (A : Adjacency n) (w : Weights n)
    (small : originalTotal A w < 1) : (tryMask A w).1.isSome = true := by
  apply tryMask_complete_of_good
  have above : ¬ (4 ≤ n ∧ 1 < originalTotal A w) := fun ready => (not_le_of_gt small) ready.2.le
  have enough : ¬ (2 ≤ n ∧ 1 ≤ originalTotal A w) := fun ready => (not_le_of_gt small) ready.2
  have zero : RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w) = 0 := by
    simp only [RationalCheckedCorridorFamily.lowerFactor, ite_eq_right above, ite_eq_right enough]
  rw [zero, show RationalFactorTunedResidual.paidEdges A w 0 = ∅ by simp [RationalFactorTunedResidual.paidEdges]]
  have budget : totalEdgeWeight (graph A) (weights w) < 1 := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact_mod_cast small
  exact ⟨Finset.empty_subset _, fun s t far =>
    TinyEdgePreprocessing.empty_cut_of_total_lt_one (graph A) (weights w) budget s t
      ((RationalEdgeThresholds.demands_iff A w (s,t)).mp far)⟩

theorem tryMask_complete_of_above_unit {n : ℕ} (A : Adjacency n) (w : Weights n)
    (small : n ≤ 17) (above : 1 < originalTotal A w) : (tryMask A w).1.isSome = true := by
  apply tryMask_complete_of_size
  by_cases four : 4 ≤ n
  · simp only [RationalCheckedCorridorFamily.lowerFactor, ite_eq_left (And.intro four above)]
    omega
  · by_cases two : 2 ≤ n
    · have excludes : ¬ (4 ≤ n ∧ 1 < originalTotal A w) := fun ready => four ready.1
      simp only [RationalCheckedCorridorFamily.lowerFactor, ite_eq_right excludes, ite_eq_left (And.intro two above.le)]
      omega
    · have zero : n-1 = 0 := by omega
      rw [zero]
      exact Nat.zero_le _

theorem tryMask_complete_of_short_paths {n : ℕ} (A : Adjacency n) (w : Weights n)
    (short : let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
      let H := edgeDeletedGraph (graph A) (ExactFlowCutGap.heavyEdges (graph A) (weights w) (8 * (factor : ℝ)))
      ∀ s t, Nonempty (SimplePath H s t) → ∃ p : SimplePath H s t, (p.edges.card : ℝ) ≤ 8 * (factor : ℝ)) :
    (tryMask A w).1.isSome = true := by
  apply tryMask_complete_of_good
  rw [paidEdges_eq_heavy]
  refine ⟨fun e member => ((ExactFlowCutGap.mem_heavyEdges _ _ _ _).mp member).1,
    fun s t far => ?_⟩
  exact ExactFlowCutGap.heavyEdges_cut_of_short_residual_paths (graph A) (weights w) _ (by positivity) short s t
    ((RationalEdgeThresholds.demands_iff A w (s,t)).mp far)

private def tryWithFactor {n : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ) (shortcut : Bool) :
    Option (Mask n) × ℕ :=
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor
  let flat := flattenWithWork paid.1.1
  let setup := paid.2 + flat.2
  if shortcut then
    (some flat.1, setup)
  else
    let checked := MeasuredCorridorFamilyCertificate.check A w factor 1 [flat.1]
    (if checked.1 then some flat.1 else none, setup + checked.2)

/-- The two closed cases bypass demand and marginal checks. Otherwise use
the same measured certificate and return the same optional mask. -/
def tryMaskFast {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Mask n) × ℕ :=
  let W := originalTotal A w
  let factor := RationalCheckedCorridorFamily.lowerFactor n W
  tryWithFactor A w factor (decide (W < 1 ∨ n-1 ≤ 8 * factor))

theorem tryMaskFast_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (tryMaskFast A w).1 = (tryMask A w).1 := by
  simp only [tryMaskFast, tryWithFactor, decide_eq_true_eq]
  split
  · rename_i shortcut
    let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
    let mask := flatten (RationalFactorTunedResidual.paidMaskWork A w factor).1.1
    let checked := MeasuredCorridorFamilyCertificate.check A w factor 1 [mask]
    have succeeds : (tryMask A w).1.isSome = true :=
      shortcut.elim (tryMask_complete_of_small_budget A w) (tryMask_complete_of_size A w)
    change (if checked.1 then some mask else none).isSome = true at succeeds
    change some mask = if checked.1 then some mask else none
    split at succeeds
    · rename_i accepted
      exact (ite_eq_left accepted).symm
    · contradiction
  · rfl

theorem tryMaskFast_paid_le {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (tryMaskFast A w).2 ≤ (tryMask A w).2 := by
  simp only [tryMaskFast, tryWithFactor, tryMask, decide_eq_true_eq]
  split
  · exact Nat.le_add_right _ _
  · exact le_rfl

def budget (n demands width : ℕ) : ℕ :=
  RationalFactorTunedResidual.paidMaskWorkBudget n width + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) +
    MeasuredCorridorFamilyCertificate.budget n 1 demands width

theorem tryMask_paid {n : ℕ} (A : Adjacency n) (w : Weights n) {width : ℕ} (positive : 1 ≤ width)
    (allowance : (16 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)).size ≤ width)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (tryMask A w).2 ≤ budget n (RationalEdgeThresholds.demands A w).length width := by
  let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
  have factorFits : factor ≤ n := (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor
  have scan : paid.2 ≤ RationalFactorTunedResidual.paidMaskWorkBudget n width :=
    (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fit).2.2
  have layout : (flattenWithWork paid.1.1).2 ≤ n*n*14 + EncodedRoundingInput.arrayBound (n*n) :=
    EncodedRoundingInput.tabulate_bound _ 14 (fun _ => le_rfl)
  have checked := MeasuredCorridorFamilyCertificate.check_paid A w factor 1 [flatten paid.1.1] positive
    (by simpa using positive) (by simpa only [List.length_singleton, Nat.mul_one] using allowance) fit
  exact Nat.add_le_add (Nat.add_le_add scan layout) checked

/-- Compute the same factor and shortcut with metered binary comparisons. -/
def tryMaskBinary {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Mask n) × ℕ :=
  let prepared := MeasuredCertifiedPaidFactor.prepare A w
  let result := tryWithFactor A w prepared.1.1 prepared.1.2
  (result.1, prepared.2 + result.2)

theorem tryMaskBinary_refines {n : ℕ} (A : Adjacency n) (w : Weights n) :
    tryMaskBinary A w = ((tryMaskFast A w).1, (MeasuredCertifiedPaidFactor.prepare A w).2 + (tryMaskFast A w).2) := by
  simp only [tryMaskBinary, MeasuredCertifiedPaidFactor.prepare_value, tryMaskFast]

theorem tryMaskBinary_shortcut_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    (guaranteed : originalTotal A w < 1 ∨ n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    (tryMaskBinary A w).2 ≤ MeasuredCertifiedPaidFactor.budget n width +
      (RationalFactorTunedResidual.paidMaskWorkBudget n width + (n*n*14 + EncodedRoundingInput.arrayBound (n*n))) := by
  let factor := RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)
  have factorFits : factor ≤ n := (RationalCheckedCorridorFamily.lowerFactor_le n (originalTotal A w)).trans
    ((ExactFlowCutGap.efg_le_path_length n (originalTotal A w : ℝ≥0)).trans (Nat.sub_le n 1))
  let paid := RationalFactorTunedResidual.paidMaskWork A w factor
  have scan : paid.2 ≤ RationalFactorTunedResidual.paidMaskWorkBudget n width :=
    (RationalFactorTunedResidual.paidMaskWork_spec A w factorFits fit).2.2
  have layout : (flattenWithWork paid.1.1).2 ≤ n*n*14 + EncodedRoundingInput.arrayBound (n*n) :=
    EncodedRoundingInput.tabulate_bound _ 14 (fun _ => le_rfl)
  simp only [tryMaskBinary_refines, tryMaskFast, tryWithFactor, decide_eq_true_eq, ite_eq_left guaranteed]
  exact Nat.add_le_add (MeasuredCertifiedPaidFactor.prepare_paid A w positive fit) (Nat.add_le_add scan layout)

end DirectedFlowCutGap.CertifiedPaidCorridorMask
