import DirectedFlowCutGap.MeasuredLooplessSingletonWire
import DirectedFlowCutGap.MeasuredFallbackSourceBudget
import DirectedFlowCutGap.ChargedEdgeThresholdDemands
import DirectedFlowCutGap.StoredCorridorMaskEvaluation

/-! Test the maximal certified paid cut against the original threshold
demands when the subunit residual test does not suffice. -/
namespace DirectedFlowCutGap.MeasuredPaidSingletonClosure

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge arcSet_value corridorFeasible_iff)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open RationalLooplessResidualSingleton (cut singleton_marginal)
open BinaryRational (StoredBounded)
open StoredCorridorCutMask (Mask toCut)
open AddressedResidualDefaultSampler (BitFrame)
open ExactFlowCutGap (efg)

private theorem paid_subset {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    cut A w lower ⊆ graphEdges (graph A) := by
  intro e member
  rw [← arcSet_value]
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).1

def check {n : Nat} (A : Adjacency n) (w : Weights n) : Mask n × Bool × Nat :=
  let certified := MeasuredFallbackLooplessResidual.run A w
  let flat := MeasuredResidualClusterWire.flatten certified.flags
  if certified.small then (flat.1,true,certified.work+flat.2+1) else
    let required := ChargedEdgeThresholdDemands.demands A w
    let closed := StoredCorridorMaskEvaluation.check A required.1 flat.1
    (flat.1,closed.1,certified.work+flat.2+required.2+closed.2+1)

theorem check_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let out := check A w
    let X := cut A w (certifiedLower A w)
    toCut out.1 = X ∧ (out.2.1 = true ↔ Good A w X) := by
  let certified := MeasuredFallbackLooplessResidual.run A w
  let flat := MeasuredResidualClusterWire.flatten certified.flags
  have cert := MeasuredFallbackLooplessResidual.run_spec A w fit
  have shape : toCut flat.1 = cut A w (certifiedLower A w) :=
    (MeasuredResidualClusterWire.flatten_value certified.flags).trans cert.2.1
  by_cases small : RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w) < 1
  · have found : certified.small = true := cert.2.2.2.2.trans (decide_eq_true small)
    simpa only [check,show (MeasuredFallbackLooplessResidual.run A w).small = true from found,
      ite_true, true_iff] using And.intro shape
        (RationalLooplessResidualSingleton.cut_valid A w _ small)
  · have refused : certified.small = false := cert.2.2.2.2.trans (decide_eq_false small)
    simp only [check,show (MeasuredFallbackLooplessResidual.run A w).small = false from refused,
      Bool.false_eq_true,ite_false]
    refine ⟨shape,?_⟩
    rw [ChargedEdgeThresholdDemands.demands_value,StoredCorridorMaskEvaluation.check_value,
      corridorFeasible_iff,shape]
    exact ⟨fun valid => ⟨paid_subset A w _,valid⟩,And.right⟩

theorem check_complete {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (check A w).2.1 = true ↔ ∃ X ⊆ cut A w (certifiedLower A w), Good A w X := by
  rw [(check_spec A w fit).2]
  exact ⟨fun valid => ⟨_,Finset.Subset.refl _,valid⟩,fun ⟨_,subset,valid⟩ =>
    ⟨paid_subset A w _,fun s t demand => edgeCutsPair_mono subset (valid.2 s t demand)⟩⟩

private theorem demand_count {n : Nat} (A : Adjacency n) (w : Weights n) :
    (demands A w).length ≤ n*n := by
  unfold demands
  exact (List.length_filter_le ..).trans_eq (by simp [List.length_flatMap])

def validationBudget (n width : Nat) : Nat :=
  ChargedEdgeThresholdDemands.demandBudget n width+StoredCorridorMaskEvaluation.checkBudget n (n*n)+1

private theorem validation_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (mask : Mask n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let required := ChargedEdgeThresholdDemands.demands A w
    required.2+(StoredCorridorMaskEvaluation.check A required.1 mask).2+1 ≤ validationBudget n width := by
  let required := ChargedEdgeThresholdDemands.demands A w
  have cost := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have count : required.1.length ≤ n*n := by
    rw [show required.1 = demands A w from ChargedEdgeThresholdDemands.demands_value A w]
    exact demand_count A w
  have closure := StoredCorridorMaskEvaluation.check_paid A required.1 mask
  have resize : StoredCorridorMaskEvaluation.checkBudget n required.1.length ≤
      StoredCorridorMaskEvaluation.checkBudget n (n*n) := by
    unfold StoredCorridorMaskEvaluation.checkBudget
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (MeasuredDirectDemandClosure.packedChecksBudget_mono (Nat.le_refl n) count) _) _
  exact Nat.add_le_add_right (Nat.add_le_add cost (closure.trans resize)) 1

def draw (source tape : Bits) : Option (Σ _ : Nat, BitFrame) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,A,w⟩ =>
    let checked := check A w
    if checked.2.1 then
      let wrote := (MeasuredCorridorMaskOutput.write checked.1).map fun (bits,fee) =>
        ⟨n,⟨bits,false,fee,(tape,0)⟩⟩
      (wrote,parsed.2+checked.2.2)
    else (none,parsed.2+checked.2.2)

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    draw source tape = (none,(MeasuredRescaleWire.unpackPaid source).2) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,invalid]

set_option maxHeartbeats 1000000 in
theorem draw_accepted {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (accepted : ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    ∃ mask : Mask n, ∃ writerFee,
      (draw source tape).1 = some ⟨n,⟨mask.toList,false,writerFee,(tape,0)⟩⟩ ∧
      MeasuredCorridorMaskOutput.read n mask.toList = some mask ∧
      toCut mask = cut A w (certifiedLower A w) ∧ Good A w (toCut mask) ∧
      ∀ e, (if e ∈ toCut mask then (1 : ℝ) else 0) ≤
        2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let mask := (check A w).1
  have fields := (MeasuredRescaleWire.unpack_fields decoded).2
  have fit (e : Edge n) := fields e.1 e.2
  obtain ⟨shape,sound⟩ := check_spec A w fit
  have found := (check_complete A w fit).mpr accepted
  obtain ⟨writerFee,_,wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  refine ⟨mask,writerFee,?_,MeasuredCorridorMaskOutput.read_write mask _ _ wrote,shape,?_,?_⟩
  · change MeasuredCorridorMaskOutput.write (check A w).1 = some (mask.toList,writerFee) at wrote
    simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,found,ite_true,wrote,Option.map_some]
  · rw [shape]
    exact sound.mp found
  · rw [shape]
    exact singleton_marginal A w (certifiedLower_le A w)

theorem draw_refused {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (exhausted : ¬ ∃ X ⊆ cut A w (certifiedLower A w), Good A w X) :
    (draw source tape).1 = none := by
  have fields := (MeasuredRescaleWire.unpack_fields decoded).2
  have refused := not_congr (check_complete A w (fun e => fields e.1 e.2)) |>.mpr exhausted
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,refused,Bool.false_eq_true,ite_false]

private theorem check_extra_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (check A w).2.2 ≤ (MeasuredFallbackLooplessResidual.run A w).work +
      (n*n*14+EncodedRoundingInput.arrayBound (n*n))+validationBudget n width := by
  let certified := MeasuredFallbackLooplessResidual.run A w
  let flat := MeasuredResidualClusterWire.flatten certified.flags
  have flatPaid : flat.2 ≤ n*n*14+EncodedRoundingInput.arrayBound (n*n) :=
    MeasuredResidualClusterWire.flatten_paid certified.flags
  cases small : certified.small
  · simp only [check,show (MeasuredFallbackLooplessResidual.run A w).small = false from small,
      Bool.false_eq_true,ite_false]
    have validated := validation_paid A w flat.1 fit
    change certified.work+flat.2+(ChargedEdgeThresholdDemands.demands A w).2+
      (StoredCorridorMaskEvaluation.check A (ChargedEdgeThresholdDemands.demands A w).1 flat.1).2+1 ≤
      certified.work+(n*n*14+EncodedRoundingInput.arrayBound (n*n))+validationBudget n width
    omega
  · simp only [check,show (MeasuredFallbackLooplessResidual.run A w).small = true from small,ite_true]
    change certified.work+flat.2+1 ≤
      certified.work+(n*n*14+EncodedRoundingInput.arrayBound (n*n))+validationBudget n width
    unfold validationBudget
    omega

def sourceBudget (length : Nat) : Nat :=
  MeasuredLooplessSingletonWire.sourceBudget length+
    MeasuredFallbackSourceBudget.tableEnvelope length (length+1) validationBudget

set_option maxHeartbeats 1500000 in
theorem draw_paid (source tape : Bits) :
    MeasuredLooplessSingletonWire.recordedTotal (draw source tape) ≤ sourceBudget source.length := by
  have prior := MeasuredLooplessLiteralBudget.drawSource_paid source tape
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [MeasuredFallbackLooplessResidual.drawWithParsingFee_invalid decoded] at prior
    simpa only [MeasuredLooplessSingletonWire.recordedTotal,draw_invalid decoded,
      Option.map_none,Option.getD_none,Nat.add_zero] using
      (show (MeasuredRescaleWire.unpackPaid source).2 ≤ sourceBudget source.length from
        prior.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)))
  | some input =>
    rcases input with ⟨n,A,w⟩
    obtain ⟨vertices,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
    have fits (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
      BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
    have same : (MeasuredFallbackLooplessResidual.drawSource source tape).2 =
        (MeasuredFallbackLooplessResidual.run A w).work := by
      rw [MeasuredFallbackLooplessResidual.drawSource,decoded]
      rfl
    rw [MeasuredFallbackLooplessResidual.drawWithParsingFee_refines,same] at prior
    change (MeasuredRescaleWire.unpackPaid source).2+(MeasuredFallbackLooplessResidual.run A w).work ≤
      MeasuredLooplessLiteralBudget.sourceBudget source.length at prior
    have checked := check_extra_paid A w fits
    obtain ⟨fee,feePaid,written⟩ := MeasuredCorridorMaskOutput.write_spec (check A w).1
    have output := MeasuredLooplessSingletonWire.outputBudget_mono vertices
    have validation := MeasuredFallbackSourceBudget.tableEnvelope_le vertices
      (Nat.le_refl (source.length+1)) validationBudget
    have base : (MeasuredRescaleWire.unpackPaid source).2+(check A w).2.2+fee ≤
        sourceBudget source.length := by
      unfold sourceBudget MeasuredLooplessSingletonWire.sourceBudget
      calc
        _ ≤ MeasuredLooplessLiteralBudget.sourceBudget source.length+
            MeasuredLooplessSingletonWire.outputBudget n+validationBudget n (source.length+1) := by
          unfold MeasuredLooplessSingletonWire.outputBudget
          omega
        _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left output _) validation
    cases approved : (check A w).2.1
    · simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,approved,
        Bool.false_eq_true,ite_false,MeasuredLooplessSingletonWire.recordedTotal,
        Option.map_none,Option.getD_none,Nat.add_zero]
      exact (Nat.le_add_right _ _).trans base
    · simpa only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,approved,ite_true,
        written,Option.map_some,Option.getD_some,MeasuredLooplessSingletonWire.recordedTotal] using base

end DirectedFlowCutGap.MeasuredPaidSingletonClosure
