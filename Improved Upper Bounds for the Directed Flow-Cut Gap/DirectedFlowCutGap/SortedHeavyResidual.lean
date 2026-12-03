import DirectedFlowCutGap.AutomaticSortedGuarantees
import DirectedFlowCutGap.HeavyResidualSurplusQuota

/-! Lift a sorted residual family through a paid original cut, using the
factor at the original budget. A certified factor of at least two permits
paying every original arc of length at least one sixteenth. -/
namespace DirectedFlowCutGap.SortedHeavyResidual

open scoped NNReal ENNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalTotal)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open ExactFlowCutGap (efg)
open HeavyResidualSurplusQuota (remove remove_total_le join_good)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open WeakDecomposition (familyLaw familyLaw_marginal)
open AutomaticMeteredLabels (labels)
open LabelledSurplusDraw (build observedCut)

private theorem supported_index {T n : Nat} (positive : 0 < T)
    (family : Fin T → Finset (Edge n)) (i : Fin T) :
    family i ∈ (familyLaw positive family).support := by
  unfold familyLaw
  apply (PMF.mem_support_map_iff _ _ _).mpr
  exact ⟨i, (PMF.mem_support_uniformOfFinset_iff _ i).mpr (Finset.mem_univ _), rfl⟩

theorem lift_family {T n : Nat} (positive : 0 < T) (nodes : 0 < n)
    (A : Adjacency n) (w : Weights n) (H : Finset (Edge n))
    (actual : H ⊆ graphEdges (graph A))
    (paid : ∀ e ∈ H, (1 : ℝ) ≤
      8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ))
    (family : Fin T → Finset (Edge n))
    (valid : ∀ X ∈ (familyLaw positive family).support,
      X ⊆ graphEdges (graph (remove A H)) ∧
      IsIntegralEdgeCut (graph (remove A H)) X (edgeThresholdDemands (graph (remove A H)) (weights w)))
    (marginal : ∀ e, ((familyLaw positive family).toOuterMeasure {X | e ∈ X}).toReal ≤
      8 * (efg n (totalEdgeWeight (graph (remove A H)) (weights w)) : ℝ) * (weights w e : ℝ)) :
    let lifted := familyLaw positive (fun i => family i ∪ H)
    (∀ X ∈ lifted.support, X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (lifted.toOuterMeasure {X | e ∈ X}).toReal ≤
      8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
  have ordered := ExactFlowCutGap.efg_mono_weight nodes (remove_total_le A w H)
  refine ⟨?_, ?_⟩
  · apply WeakDecomposition.familyLaw_support positive _
    intro i
    have ok := valid (family i) (supported_index positive family i)
    have joined := join_good A w H (family i) actual
      ⟨ok.1, fun s t demand => ok.2 s t ((demands_iff (remove A H) w (s,t)).mp demand)⟩
    exact ⟨joined.1, fun s t demand => joined.2 s t ((demands_iff A w (s,t)).mpr demand)⟩
  · intro e
    rw [familyLaw_marginal]
    by_cases selected : e ∈ H
    · have all : (Finset.univ.filter fun i => e ∈ family i ∪ H) = (Finset.univ : Finset (Fin T)) := by
        ext i
        simp [selected]
      rw [all, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr positive.ne')]
      exact paid e selected
    · have cap := marginal e
      rw [familyLaw_marginal] at cap
      simp only [Finset.mem_union, selected, or_false]
      exact cap.trans (by gcongr)

def paidArcs {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => (1/16 : ℚ≥0) ≤ originalWeight A w e

def residual {n : Nat} (A : Adjacency n) (w : Weights n) : Adjacency n :=
  remove A (paidArcs A w)

def accepted {n : Nat} (A : Adjacency n) (w : Weights n) : Bool :=
  decide (4 ≤ n ∧ 1 < originalTotal A w) &&
    LocalSpanDraw.checkSorted (residual A w) w (labels (residual A w))

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) (i : Fin (2*n)) : Finset (Edge n) :=
  build (residual A w) w (labels (residual A w)) i ∪ paidArcs A w

theorem cuts_spec {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (checked : accepted A w = true) :
    let law := familyLaw (by omega : 0 < 2*n) (cuts A w)
    (∀ X ∈ law.support, X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {X | e ∈ X}).toReal ≤
      8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
  rw [accepted, Bool.and_eq_true, decide_eq_true_eq] at checked
  have above : 1 < totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w]
    exact_mod_cast checked.1.2
  have factor : (2 : ℝ) ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
    exact_mod_cast ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt checked.1.1 above
  have actual : paidArcs A w ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have paid e (member : e ∈ paidArcs A w) : (1 : ℝ) ≤
      8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
    have low := (Finset.mem_filter.mp member).2
    have adjacent := (mem_graphEdges (graph A) e).mp (actual member)
    have below : (1/16 : ℝ) ≤ (originalWeight A w e : ℝ) := by
      have casted := (NNRat.cast_le (K := ℝ)).mpr low
      simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using casted
    have weight : (1/16 : ℝ) ≤ (weights w e : ℝ) := by
      have coe := (RationalEdgeDecomposition.originalWeight_eq A w e).trans
        (actualEdgeWeight_of_adj _ _ adjacent)
      have castEq : ((originalWeight A w e : ℝ≥0) : ℝ) = (originalWeight A w e : ℝ) :=
        Nonneg.coe_nnratCast _
      exact below.trans_eq (castEq.symm.trans (congrArg (fun q : ℝ≥0 => (q : ℝ)) coe))
    calc
      (1 : ℝ) = 8 * 2 * (1/16) := by norm_num
      _ ≤ _ := by gcongr
  have prior := LocalSpanDraw.build_spec_sorted positive (residual A w) w (labels (residual A w)) checked.2
  exact lift_family (by omega) positive A w (paidArcs A w) actual paid _ prior.1 prior.2

def draw {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits) : Option (Draw n) :=
  if accepted A w then some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (cuts A w) trials) tape)
  else none

theorem literal {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits)
    (checked : accepted A w = true) (enough : trials * FairBitWords.width (2*n) ≤ tape.length) :
    ∃ observed used, draw A w trials tape = some (some (observed, (tape.drop used, used))) ∧
      used ≤ trials * FairBitWords.width (2*n) := by
  let family := List.ofFn (cuts A w)
  have size : family.length = 2*n := by simp [family]
  have within : FiniteDrawTrees.Within (trials * FairBitWords.width (2*n))
      (BinaryFamilySampler.choose family trials) := by
    rw [← size]
    exact BinaryFamilySampler.choose_within family trials
  obtain ⟨observed, used, result, paid⟩ := EncodedSolverBits.complete within
    (BinaryFamilySampler.choose_binary family trials) tape enough
  exact ⟨observed, used, by
    rw [draw, ite_eq_left checked, BinaryFamilySampler.chooseAt_eq]
    exact congrArg some result, paid⟩

theorem valid {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    {trials fee used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (found : draw A w trials tape = some (some ((some cut, fee), (rest, used)))) :
    cut ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  by_cases checked : accepted A w = true
  · let family := List.ofFn (cuts A w)
    rw [draw, ite_eq_left checked, BinaryFamilySampler.chooseAt_eq] at found
    change some (EncodedSolverBits.run (BinaryFamilySampler.choose family trials) tape) = _ at found
    have result := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary family trials)
      (Option.some.inj found)
    have present := (BinaryFamilySampler.choose_supported family trials result).1 cut (by simp)
    obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp present
    exact (cuts_spec positive A w checked).1 _ (supported_index (by omega) (cuts A w) slot)
  · simp only [draw, ite_eq_right checked, reduceCtorEq] at found

theorem fair {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n) (trials : Nat)
    (checked : accepted A w = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map (fun tape => observedCut (draw A w trials tape))
    law none = BoundedBitRejection.law (2*n) trials none ∧
    ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
      8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
  have sampled := SortedTapeLaw.fair positive (cuts A w) trials (draw A w trials)
    (fun tape => by simp only [draw, ite_eq_left checked])
  exact ⟨sampled.1, fun e => (sampled.2 e).trans ((cuts_spec positive A w checked).2 e)⟩

def original (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ m, Draw m) :=
  (MeasuredRescaleWire.unpack source).bind fun ⟨m, A, w⟩ =>
    (draw A w trials tape).map fun result => ⟨m, result⟩

theorem original_encode {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits) :
    original (MeasuredRescaleWire.encode A w) trials tape =
      (draw A w trials tape).map (fun result => ⟨n, result⟩) := by
  simp [original, MeasuredRescaleWire.unpack_encode]

theorem original_fair {n : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (trials : Nat) (checked : accepted A w = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map fun tape =>
      observedCut (AutomaticSortedGuarantees.atOrder n (original (MeasuredRescaleWire.encode A w) trials tape))
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8 * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) * (weights w e : ℝ) := by
  have atOrder (tape : Bits) : AutomaticSortedGuarantees.atOrder n
      (original (MeasuredRescaleWire.encode A w) trials tape) = draw A w trials tape := by
    rw [original_encode]
    cases draw A w trials tape <;> simp [AutomaticSortedGuarantees.atOrder]
  simpa only [atOrder] using fair positive A w trials checked

end DirectedFlowCutGap.SortedHeavyResidual
