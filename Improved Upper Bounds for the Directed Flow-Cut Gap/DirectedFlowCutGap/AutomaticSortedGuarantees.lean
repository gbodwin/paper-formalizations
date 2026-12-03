import DirectedFlowCutGap.AutomaticSortedLabels
import DirectedFlowCutGap.SortedTapeLaw

namespace DirectedFlowCutGap.AutomaticSortedGuarantees

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (StoredBounded)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeWire (Draw)
open AutomaticMeteredLabels (labels)
open AutomaticSortedLabels (typedDraw typed_spec)
open LabelledSurplusDraw (build observedCut)
open WeakDecomposition (familyLaw)

theorem original_encode {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat) (tape : Bits) :
    (AutomaticSortedLabels.draw (MeasuredRescaleWire.encode A w) trials tape).1 =
      (LocalSpanDraw.drawSorted A w (labels A) trials tape).map (fun cut => ⟨n,cut⟩) := by
  rw [(AutomaticSortedLabels.draw_spec (MeasuredRescaleWire.encode A w) trials tape).1]
  simp [AutomaticSortedLabels.reference, MeasuredRescaleWire.unpack_encode]

private theorem accepted_draw {n : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : LocalSpanDraw.checkSorted A w (labels A) = true)
    (trials : Nat) (tape : Bits) :
    LocalSpanDraw.drawSorted A w (labels A) trials tape =
      some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (build A w (labels A)) trials) tape) := by
  simp only [LocalSpanDraw.drawSorted, ite_eq_left accepted]

theorem typed_fair {n width : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (nonempty : 0 < n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (accepted : LocalSpanDraw.checkSorted A w (labels A) = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map (fun tape =>
      observedCut (typedDraw A w trials tape positive fits).1)
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  have fair := SortedTapeLaw.fair nonempty (build A w (labels A)) trials
    (fun tape => (typedDraw A w trials tape positive fits).1) (fun tape =>
      (typed_spec A w trials tape positive dimension fits).1.trans (accepted_draw A w accepted trials tape))
  exact ⟨fair.1,fun e => (fair.2 e).trans ((LocalSpanDraw.build_spec_sorted nonempty A w (labels A) accepted).2 e)⟩

theorem typed_valid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (nonempty : 0 < n) (positive : 1 ≤ width) (dimension : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    {trials fee used : Nat} {tape rest : Bits} {cut : Finset (Edge n)}
    (found : (typedDraw A w trials tape positive fits).1 = some (some ((some cut,fee),(rest,used)))) :
    cut ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) cut (edgeThresholdDemands (graph A) (weights w)) := by
  have result := (typed_spec A w trials tape positive dimension fits).1.symm.trans found
  by_cases accepted : LocalSpanDraw.checkSorted A w (labels A) = true
  · let L := List.ofFn (build A w (labels A))
    rw [accepted_draw A w accepted, BinaryFamilySampler.chooseAt_eq] at result
    have observed := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials)
      (Option.some.inj result)
    have included := (BinaryFamilySampler.choose_supported L trials observed).1 cut (by simp)
    obtain ⟨slot, mapped⟩ := List.mem_ofFn.mp included
    have supported : cut ∈ (familyLaw (by omega : 0 < 2*n) (build A w (labels A))).support := by
      unfold familyLaw
      apply (PMF.mem_support_map_iff _ _ _).mpr
      exact ⟨slot, (PMF.mem_support_uniformOfFinset_iff _ slot).mpr (Finset.mem_univ _), mapped⟩
    exact (LocalSpanDraw.build_spec_sorted nonempty A w (labels A) accepted).1 cut supported
  · simp only [LocalSpanDraw.drawSorted, ite_eq_right accepted, reduceCtorEq] at result


/-- Recover the draw at a known original order from an original-wire result. -/
def atOrder (n : Nat) (result : Option (Σ m, Draw m)) : Option (Draw n) :=
  result.bind fun ⟨m, cut⟩ => if equal : m = n then some (equal ▸ cut) else none

private theorem atOrder_map {n : Nat} (out : Option (Draw n)) :
    atOrder n (out.map fun cut => (⟨n,cut⟩ : Σ m, Draw m)) = out := by
  cases out <;> simp [atOrder]

theorem original_fair {n : Nat} (A : Adjacency n) (w : Weights n) (trials : Nat)
    (nonempty : 0 < n) (accepted : LocalSpanDraw.checkSorted A w (labels A) = true) :
    let q := trials * FairBitWords.width (2*n)
    let law := (EncodedSolverBits.fairTape q).map (fun tape =>
      observedCut (atOrder n (AutomaticSortedLabels.draw (MeasuredRescaleWire.encode A w) trials tape).1))
    law none = BoundedBitRejection.law (2*n) trials none ∧
      ∀ e, FiniteAmplification.probability law (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(weights w e : ℝ) := by
  let source := MeasuredRescaleWire.encode A w
  obtain ⟨size, fits⟩ := MeasuredRescaleWire.unpack_fields (MeasuredRescaleWire.unpack_encode A w)
  have dimension : n.size ≤ source.length + 1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (size.trans (Nat.le_succ _))
  have stored (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono (fits e.1 e.2) (Nat.le_succ _)
  have exactWire (tape : Bits) :
      atOrder n (AutomaticSortedLabels.draw source trials tape).1 =
        (typedDraw A w trials tape (Nat.succ_pos source.length) stored).1 := by
    rw [original_encode, atOrder_map, (typed_spec A w trials tape (Nat.succ_pos _) dimension stored).1]
  simpa only [source, exactWire] using
    typed_fair A w trials nonempty (Nat.succ_pos _) dimension stored accepted

end DirectedFlowCutGap.AutomaticSortedGuarantees
