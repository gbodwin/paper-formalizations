import DirectedFlowCutGap.MeasuredCertifiedAllPaidCut
import DirectedFlowCutGap.MeasuredResidualClusterWire
import DirectedFlowCutGap.AddressedResidualDefaultSampler

/-! Serialize the all-paid mask from the measured binary certificate.
The entry has no tape reads and accounts for the work it actually records. -/
namespace DirectedFlowCutGap.MeasuredCertifiedAllPaidWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open RationalExactEdgeOracle (Edge)
open BinaryRational (StoredBounded)
open AddressedResidualDefaultSampler (BitFrame)
open StoredCorridorCutMask (Mask toCut)
open MeasuredCertifiedAllPaidCut (prepare)

def draw (source tape : Bits) : Option (Σ _ : Nat, BitFrame) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2)
  | some ⟨n,A,w⟩ =>
    let checked := prepare A w
    match checked.1 with
    | none => (none,parsed.2+checked.2)
    | some flags =>
      let flat := MeasuredResidualClusterWire.flatten flags
      let output := (MeasuredCorridorMaskOutput.write flat.1).map fun (bits,paid) =>
        ⟨n,⟨bits,false,paid,(tape,0)⟩⟩
      (output,parsed.2+checked.2+flat.2)

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    draw source tape = (none,(MeasuredRescaleWire.unpackPaid source).2) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,invalid]

theorem draw_accepted {source tape : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    {flags : Adjacency n} (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (certified : (prepare A w).1 = some flags) :
    ∃ mask : Mask n, ∃ writerFee : Nat,
      (draw source tape).1 = some ⟨n,⟨mask.toList,false,writerFee,(tape,0)⟩⟩ ∧
      MeasuredCorridorMaskOutput.read n mask.toList = some mask ∧
      toCut mask = RationalShortUniformSearch.eligible A w ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        2*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(originalWeight A w e : ℝ) := by
  let flat := MeasuredResidualClusterWire.flatten flags
  have fields := (MeasuredRescaleWire.unpack_fields decoded).2
  have sound := MeasuredCertifiedAllPaidCut.prepare_sound A w (fun e => fields e.1 e.2) certified
  obtain ⟨writerFee,_,wrote⟩ := MeasuredCorridorMaskOutput.write_spec flat.1
  have exactCut : toCut flat.1 = MeasuredCommonArcs.maskSupport flags := MeasuredResidualClusterWire.flatten_value flags
  refine ⟨flat.1,writerFee,?_,MeasuredCorridorMaskOutput.read_write flat.1 _ _ wrote,exactCut.trans sound.1,
    exactCut.symm ▸ sound.2.1,?_⟩
  · change MeasuredCorridorMaskOutput.write (MeasuredResidualClusterWire.flatten flags).1 =
      some (flat.1.toList,writerFee) at wrote
    simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,certified,wrote,Option.map_some]
  · rw [exactCut]
    exact sound.2.2

private theorem parser_mono {n m L : Nat} (vertices : n ≤ m) :
    MeasuredRescaleWire.unpackBudget n L ≤ MeasuredRescaleWire.unpackBudget m L := by
  change ChargedSourceAssembly.parseBudget L+(20*n*n+12*n+8)+5 ≤
    ChargedSourceAssembly.parseBudget L+(20*m*m+12*m+8)+5
  gcongr

private def computeBudget (n width : Nat) : Nat :=
  MeasuredCertifiedAllPaidCut.budget n width + n*n*14 + EncodedRoundingInput.arrayBound (n*n) +
    MeasuredCorridorMaskOutput.budget n

private theorem compute_mono {n m width : Nat} (vertices : n ≤ m) :
    computeBudget n width ≤ computeBudget m width := by
  have scan := MeasuredHeavyMask.budgetAt_mono vertices (Nat.le_refl width) (Nat.add_le_add_right vertices 1)
  unfold computeBudget MeasuredCertifiedAllPaidCut.budget MeasuredCertifiedPaidFactor.budget
    BinaryFractionalRows.sumBound MeasuredDirectDemandMask.tableBudget MeasuredDirectDemandMask.comparisonCap
    BinaryArrayBatch.childCeiling MeasuredCorridorMaskOutput.budget EncodedRoundingInput.arrayBound
    AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

def sourceBudget (length : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget length length+computeBudget length (length+1)

def recordedTotal (out : Option (Σ _ : Nat, BitFrame) × Nat) : Nat :=
  out.2+(out.1.map (fun frame => frame.2.writerWork)).getD 0

theorem draw_paid (source tape : Bits) : recordedTotal (draw source tape) ≤ sourceBudget source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  rw [MeasuredRescaleWire.unpackPaid_value] at parser
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [decoded,Option.map_none,Option.getD_none] at parser
    have bound := parser.trans (parser_mono (Nat.zero_le source.length))
    simpa only [recordedTotal,draw_invalid decoded,Option.map_none,Option.getD_none,Nat.add_zero,sourceBudget]
      using bound.trans (Nat.le_add_right _ (computeBudget source.length (source.length+1)))
  | some input =>
    rcases input with ⟨n,A,w⟩
    obtain ⟨vertices,fields⟩ := MeasuredRescaleWire.unpack_fields decoded
    have fit (e : Edge n) : StoredBounded w[e.1.val][e.2.val] (source.length+1) :=
      BinaryFractionalWalkBounds.stored_mono (fields e.1 e.2) (Nat.le_succ _)
    rw [decoded,Option.map_some,Option.getD_some] at parser
    have parserBound := parser.trans (parser_mono vertices)
    have checked : (prepare A w).2 ≤ MeasuredCertifiedAllPaidCut.budget n (source.length+1) :=
      MeasuredCertifiedAllPaidCut.prepare_paid A w (Nat.succ_le_succ (Nat.zero_le source.length)) fit
    have combined := compute_mono (width := source.length+1) vertices
    unfold computeBudget at combined
    cases certified : (prepare A w).1 with
    | none =>
      simp only [recordedTotal,draw,MeasuredRescaleWire.unpackPaid_value,decoded,certified,
        Option.map_none,Option.getD_none,Nat.add_zero,sourceBudget,computeBudget]
      omega
    | some flags =>
      obtain ⟨fee,paid,wrote⟩ := MeasuredCorridorMaskOutput.write_spec (MeasuredResidualClusterWire.flatten flags).1
      have flatten := MeasuredResidualClusterWire.flatten_paid flags
      simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,certified,wrote,Option.map_some,
        Option.getD_some,recordedTotal,sourceBudget,computeBudget]
      omega

end DirectedFlowCutGap.MeasuredCertifiedAllPaidWire
