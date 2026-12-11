import DirectedFlowCutGap.AddressedRationalCycleWire
import DirectedFlowCutGap.MachineCheckedInventoryFallback

/-! Prefer the proved short cycle family for an ordered rational cycle.
Other decoded graphs use the original guarded sampler. -/
namespace DirectedFlowCutGap.AddressedCycleOrFallbackDraw

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def rows {n : ℕ} (packed : StoredCorridorCutMask.Mask n) : Adjacency n × ℕ :=
  MeasuredDirectDemandMask.table fun s t => MachineRowMajorMaskRead.read packed (s,t)

private theorem rows_value {n : ℕ} (packed : StoredCorridorCutMask.Mask n) :
    (rows packed).1 = DirectDemandWire.mask (StoredCorridorCutMask.toCut packed) := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rw [rows,MeasuredDirectDemandMask.table_cell _ ⟨i,hi⟩ ⟨j,hj⟩,MachineRowMajorMaskRead.read_value]
  simp only [DirectDemandWire.mask,Vector.getElem_ofFn,StoredCorridorCutMask.mem_toCut]
  cases StoredCorridorCutMask.read packed (⟨i,hi⟩,⟨j,hj⟩) with
  | mk bit paid => cases bit <;> rfl

private def unpackCharge (n : ℕ) : ℕ := 4*(n*n+1)+EncodedRoundingInput.arrayBound (n*n)+2

/-- Convert the exact fallback's flat mask and suffix into the paired wire. -/
def pairFrame (n : ℕ) (frame : AddressedResidualDefaultSampler.BitFrame) : Option Bits × ℕ :=
  let limited := frame.bits.take (n*n+1)
  match MeasuredCorridorMaskOutput.read n limited with
  | none => (none,unpackCharge n)
  | some packed =>
    let prepared := rows packed
    let encoded := MeasuredPairedOutputCodec.edge ⟨n,.cut prepared.1,frame.remaining.1⟩
    (some encoded.1,unpackCharge n+prepared.2+encoded.2+2)

theorem pairFrame_roundtrip {n : ℕ} (frame : AddressedResidualDefaultSampler.BitFrame)
    (packed : StoredCorridorCutMask.Mask n) (read : MeasuredCorridorMaskOutput.read n frame.bits = some packed)
    (size : frame.bits.length = n*n) : (pairFrame n frame).1.bind MeasuredPairedOutputCodec.readEdge =
      some ⟨n,.cut (DirectDemandWire.mask (StoredCorridorCutMask.toCut packed)),frame.remaining.1⟩ := by
  have full : frame.bits.take (n*n+1) = frame.bits := List.take_of_length_le (by rw [size]; exact Nat.le_succ _)
  simp only [pairFrame,full,read,Option.bind_some,MeasuredPairedOutputCodec.edge_spec,rows_value]

private def writingBudget (n : ℕ) : ℕ :=
  unpackCharge n+MeasuredDirectDemandMask.tableBudget n (MachineRowMajorMaskRead.budget n.size)+
    MeasuredPairedOutputCodec.budget n+2

private theorem pairFrame_paid (n : ℕ) (frame : AddressedResidualDefaultSampler.BitFrame) :
    (pairFrame n frame).2 ≤ writingBudget n := by
  simp only [pairFrame,writingBudget]
  split
  · dsimp only
    omega
  · rename_i packed _
    have rowPaid : (rows packed).2 ≤ MeasuredDirectDemandMask.tableBudget n (MachineRowMajorMaskRead.budget n.size) :=
      MeasuredDirectDemandMask.table_paid _ (fun s t => MachineRowMajorMaskRead.read_paid packed (s,t) le_rfl)
    have encoded := MeasuredPairedOutputCodec.edge_paid ⟨n,.cut (rows packed).1,frame.remaining.1⟩
    dsimp only at encoded ⊢
    omega

private def written (n : ℕ) (view : Option (Σ _ : ℕ, MeasuredLiteralDefaultSampler.Run)) : Option Bits × ℕ :=
  match view.bind (fun ⟨_,reached⟩ => reached.frame) with
  | none => (none,1)
  | some frame => pairFrame n frame

private theorem written_paid (n : ℕ) (view : Option (Σ _ : ℕ, MeasuredLiteralDefaultSampler.Run)) :
    (written n view).2 ≤ writingBudget n := by
  unfold written
  split
  · unfold writingBudget unpackCharge
    dsimp only
    omega
  · exact pairFrame_paid n _

def draw (source tape : Bits) : Option Bits × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+1)
  | some ⟨n,A,w⟩ =>
    let checked := AddressedRationalCycleWire.build n A w
    match checked.1 with
    | some cuts =>
      let sampled := AddressedRationalCycleWire.drawCuts cuts tape
      (sampled.1,parsed.2+checked.2+sampled.2+1)
    | none =>
      let fallback := MachineCheckedInventoryFallback.drawSource source tape
      let paired := written n fallback.1.1
      (paired.1,parsed.2+checked.2+1+MeasuredLiteralDefaultSampler.recordedTotal fallback.1+fallback.2+paired.2)

theorem draw_cycle {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    {cuts : List (Finset (Fin n × Fin n))}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (cycle : (AddressedRationalCycleWire.build n A w).1 = some cuts) :
    draw source tape = AddressedRationalCycleWire.draw source tape := by
  simp only [draw,AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,decoded,cycle]

theorem draw_fallback {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (miss : (AddressedRationalCycleWire.build n A w).1 = none) :
    (draw source tape).1 = (written n (MeasuredGuardedAlignedDraw.drawSource source tape).1).1 := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,decoded,miss,MachineCheckedInventoryFallback.drawSource_value]

theorem draw_fallback_readback {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (miss : (AddressedRationalCycleWire.build n A w).1 = none) :
    (draw source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (GuardedAlignedDefaultDraw.draw source tape).bind (fun ⟨m,picked⟩ =>
        picked.map fun ((cut,_),remaining) => ⟨m,.cut (DirectDemandWire.mask cut),remaining.1⟩) := by
  have flat := congrArg (fun tagged : Option (Σ _ : ℕ, Option AddressedResidualDefaultSampler.BitFrame) =>
    tagged.bind Sigma.snd) (MeasuredGuardedAlignedDraw.drawSource_value source tape)
  simp only [Option.bind_map,Function.comp_def] at flat
  rw [draw_fallback decoded miss]
  simp only [written,flat,GuardedAlignedDefaultDraw.drawBits,GuardedAlignedDefaultDraw.draw,decoded,Option.map_some,
    Option.bind_some]
  cases picked : DefaultFamilySampler.draw (GuardedAlignedEdgeFamily.cuts A w)
    (GuardedAlignedEdgeFamily.cuts_spec A w).1 tape with
  | none => simp only [Option.bind_none,Option.map_none]
  | some result =>
    obtain ⟨⟨cut,defaulted⟩,remaining⟩ := result
    let packed := StoredCorridorMaskBitDraw.encodeCut cut
    obtain ⟨fee,_,wrote⟩ := MeasuredCorridorMaskOutput.write_spec packed
    have writtenMask : MeasuredCorridorMaskOutput.write (StoredCorridorMaskBitDraw.encodeCut cut) =
        some (packed.toList,fee) := wrote
    simp only [Option.bind_some,writtenMask,Option.map_some]
    have read := MeasuredCorridorMaskOutput.read_write packed _ _ wrote
    have size : packed.toList.length = n*n := Vector.length_toList
    have paired := pairFrame_roundtrip ⟨packed.toList,defaulted,fee,remaining⟩ packed read size
    simpa only [packed,StoredCorridorMaskBitDraw.encodeCut_value] using paired

theorem draw_fallback_enough {n : ℕ} {source tape : Bits} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩)
    (miss : (AddressedRationalCycleWire.build n A w).1 = none)
    (enough : AddressedResidualDefaultTapeBudget.tapeBudget source.length ≤ tape.length) :
    ∃ cut used, (draw source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      some ⟨n,.cut (DirectDemandWire.mask cut),tape.drop used⟩ ∧
      RationalEdgeDecomposition.Good A w cut ∧ used ≤ AddressedResidualDefaultTapeBudget.tapeBudget source.length := by
  obtain ⟨cut,_,used,found,valid,spent⟩ := GuardedAlignedDefaultDraw.draw_enough decoded tape enough
  refine ⟨cut,used,?_,valid,spent⟩
  simp only [draw_fallback_readback decoded miss,found,Option.bind_some,Option.map_some]

theorem draw_invalid {source tape : Bits} (invalid : MeasuredRescaleWire.unpack source = none) :
    draw source tape = (none,(MeasuredRescaleWire.unpackPaid source).2+1) := by
  simp only [draw,MeasuredRescaleWire.unpackPaid_value,invalid]

def budget (source : Bits) : ℕ :=
  let n := ((MeasuredRescaleWire.unpack source).map Sigma.fst).getD 0
  AddressedRationalCycleWire.budget n source.length+
    MeasuredGuardedAlignedDraw.sourceBudget source.length+MachineCheckedInventoryFallback.sourceBudget source+writingBudget n

theorem draw_paid (source tape : Bits) : (draw source tape).2 ≤ budget source := by
  have cyclePaid := AddressedRationalCycleWire.draw_paid source tape
  have fallbackPaid := MachineCheckedInventoryFallback.drawSource_paid source tape
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    have same : draw source tape = AddressedRationalCycleWire.draw source tape := by
      simp only [draw,AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,parsed]
    rw [same]
    exact cyclePaid.trans (by unfold budget; dsimp only; omega)
  | some frame =>
    obtain ⟨n,A,w⟩ := frame
    cases checked : (AddressedRationalCycleWire.build n A w).1 with
    | some cuts =>
      rw [draw_cycle (tape := tape) parsed checked]
      exact cyclePaid.trans (by unfold budget; dsimp only; omega)
    | none =>
      have checkFee : (AddressedRationalCycleWire.draw source tape).2 =
          (MeasuredRescaleWire.unpackPaid source).2+(AddressedRationalCycleWire.build n A w).2+1 := by
        simp only [AddressedRationalCycleWire.draw,MeasuredRescaleWire.unpackPaid_value,parsed,checked]
      simp only [draw,MeasuredRescaleWire.unpackPaid_value,parsed,checked,budget]
      rw [← checkFee]
      rw [parsed] at cyclePaid
      have output := written_paid n (MachineCheckedInventoryFallback.drawSource source tape).1.1
      simp only [Option.map_some,Option.getD_some] at cyclePaid ⊢
      omega

end DirectedFlowCutGap.AddressedCycleOrFallbackDraw
