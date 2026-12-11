import DirectedFlowCutGap.MeasuredLooplessLiteralBudget
import DirectedFlowCutGap.MeasuredResidualClusterWire
import DirectedFlowCutGap.AddressedResidualDefaultSampler

/-! Write the original-order mask directly from the certified flags.
A deterministic selection has no tape reads. -/
namespace DirectedFlowCutGap.MeasuredLooplessSingletonWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower certifiedLower_le)
open StoredCorridorCutMask (Mask toCut)
open AddressedResidualDefaultSampler (BitFrame)
open ExactFlowCutGap (efg)

def draw (source tape : Bits) : Option (Σ _ : Nat, BitFrame) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,A,w⟩ =>
    let checked := MeasuredFallbackLooplessResidual.run A w
    if checked.small then
      let flat := MeasuredResidualClusterWire.flatten checked.flags
      let wrote := (MeasuredCorridorMaskOutput.write flat.1).map fun (bits,fee) =>
        ⟨n,⟨bits,false,fee,(tape,0)⟩⟩
      (wrote,parsed.2+checked.work+flat.2)
    else (none,parsed.2+checked.work)

def outputBudget (n : Nat) : Nat :=
  n*n*14+EncodedRoundingInput.arrayBound (n*n)+MeasuredCorridorMaskOutput.budget n

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    draw source tape = (none,(MeasuredRescaleWire.unpackPaid source).2) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,invalid]

private theorem decoded_fee {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    (MeasuredRescaleWire.unpackPaid source).2+(MeasuredFallbackLooplessResidual.run A w).work ≤
      MeasuredLooplessLiteralBudget.sourceBudget source.length := by
  have prior := MeasuredLooplessLiteralBudget.drawSource_paid source tape
  have same : (MeasuredFallbackLooplessResidual.drawSource source tape).2 =
      (MeasuredFallbackLooplessResidual.run A w).work := by
    rw [MeasuredFallbackLooplessResidual.drawSource,decoded]
    rfl
  rw [MeasuredFallbackLooplessResidual.drawWithParsingFee_refines,same] at prior
  exact prior

theorem draw_accepted {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (small : RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w) < 1) :
    ∃ mask : Mask n, ∃ writerFee,
      (draw source tape).1 = some ⟨n,⟨mask.toList,false,writerFee,(tape,0)⟩⟩ ∧
      MeasuredCorridorMaskOutput.read n mask.toList = some mask ∧
      (draw source tape).2+writerFee ≤ MeasuredLooplessLiteralBudget.sourceBudget source.length+outputBudget n ∧
      Good A w (toCut mask) ∧ ∀ e, (if e ∈ toCut mask then (1 : ℝ) else 0) ≤
        2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let checked := MeasuredFallbackLooplessResidual.run A w
  let flat := MeasuredResidualClusterWire.flatten checked.flags
  have fields := (MeasuredRescaleWire.unpack_fields decoded).2
  obtain ⟨_,flags,_,_,smallTest⟩ := MeasuredFallbackLooplessResidual.run_spec A w (fun e => fields e.1 e.2)
  have accept : checked.small = true := smallTest.trans (decide_eq_true small)
  obtain ⟨writerFee,paid,wrote⟩ := MeasuredCorridorMaskOutput.write_spec flat.1
  have found : draw source tape =
      (some ⟨n,⟨flat.1.toList,false,writerFee,(tape,0)⟩⟩,
        (MeasuredRescaleWire.unpackPaid source).2+checked.work+flat.2) := by
    simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,show
      (MeasuredFallbackLooplessResidual.run A w).small = true from accept,ite_true]
    rw [show MeasuredCorridorMaskOutput.write (MeasuredResidualClusterWire.flatten checked.flags).1 =
      some (flat.1.toList,writerFee) from wrote]
    rfl
  have flatFee : flat.2 ≤ n*n*14 + EncodedRoundingInput.arrayBound (n*n) :=
    MeasuredResidualClusterWire.flatten_paid checked.flags
  have work := decoded_fee (tape := tape) decoded
  change (MeasuredRescaleWire.unpackPaid source).2+checked.work ≤ _ at work
  have recovered := MeasuredCorridorMaskOutput.read_write flat.1 flat.1.toList writerFee wrote
  have selected : toCut flat.1 = RationalLooplessResidualSingleton.cut A w (certifiedLower A w) :=
    (MeasuredResidualClusterWire.flatten_value checked.flags).trans flags
  refine ⟨flat.1,writerFee,congrArg Prod.fst found,recovered,?_ ,?_⟩
  · rw [found]
    change (MeasuredRescaleWire.unpackPaid source).2+checked.work+flat.2+writerFee ≤ _
    unfold outputBudget
    omega
  · rw [selected]
    exact ⟨RationalLooplessResidualSingleton.cut_valid A w _ small,
      RationalLooplessResidualSingleton.singleton_marginal A w (certifiedLower_le A w)⟩

theorem outputBudget_mono {n m : Nat} (vertices : n ≤ m) : outputBudget n ≤ outputBudget m := by
  unfold outputBudget MeasuredCorridorMaskOutput.budget EncodedRoundingInput.arrayBound
    AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

def recordedTotal (out : Option (Σ _ : Nat, BitFrame) × Nat) : Nat :=
  out.2+(out.1.map (fun frame => frame.2.writerWork)).getD 0

def sourceBudget (length : Nat) : Nat :=
  MeasuredLooplessLiteralBudget.sourceBudget length+outputBudget length

theorem draw_paid (source tape : Bits) : recordedTotal (draw source tape) ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    have prior := MeasuredLooplessLiteralBudget.drawSource_paid source tape
    rw [MeasuredFallbackLooplessResidual.drawWithParsingFee_invalid decoded] at prior
    simpa only [recordedTotal,draw_invalid decoded,Option.map_none,Option.getD_none,Nat.add_zero]
      using (show (MeasuredRescaleWire.unpackPaid source).2 ≤ sourceBudget source.length from
        prior.trans (Nat.le_add_right _ _))
  | some input =>
    rcases input with ⟨n,A,w⟩
    have dims := (MeasuredRescaleWire.unpack_fields decoded).1
    by_cases subunit : RationalLooplessResidualBudget.residualTotal A w (certifiedLower A w) < 1
    · obtain ⟨mask,fee,found,_,bound,_,_⟩ := draw_accepted (tape := tape) decoded subunit
      simp only [recordedTotal,found,Option.map_some,Option.getD_some]
      exact bound.trans (Nat.add_le_add_left (outputBudget_mono dims) _)
    · have inputWidth := (MeasuredRescaleWire.unpack_fields decoded).2
      have checked := (MeasuredFallbackLooplessResidual.run_spec A w (fun e => inputWidth e.1 e.2)).2.2.2.2
      have refused : (MeasuredFallbackLooplessResidual.run A w).small = false :=
        checked.trans (decide_eq_false subunit)
      simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,refused,Bool.false_eq_true,
        ite_false,recordedTotal,Option.map_none,Option.getD_none,Nat.add_zero,sourceBudget]
      exact (decoded_fee (tape := tape) decoded).trans (Nat.le_add_right _ _)

end DirectedFlowCutGap.MeasuredLooplessSingletonWire
