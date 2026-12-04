import DirectedFlowCutGap.CertifiedPaidCorridorMask
import DirectedFlowCutGap.StoredCorridorMaskBitDraw

namespace DirectedFlowCutGap.CertifiedPaidCorridorWire

open scoped NNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open CertifiedPaidCorridorMask (tryMaskFast tryMaskFast_value)
open ExactFlowCutGap (efg)

private def emit {n : ℕ} (tape : Bits) (tried : Option (Mask n) × ℕ) : Option Output × ℕ :=
  ((tried.1.bind fun mask =>
      (MeasuredCorridorMaskOutput.write mask).map (fun (bits, paid) => ⟨some bits, 0, paid, (tape, 0)⟩)),
    tried.2)

/-- Emit the certified singleton mask without drawing any random bits. -/
def drawOnGraph {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  emit tape (tryMaskFast A w)

theorem drawOnGraph_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) {mask : Mask n}
    (chosen : (tryMaskFast A w).1 = some mask) :
    ∃ paid, drawOnGraph A w tape = (some ⟨some mask.toList, 0, paid, (tape, 0)⟩, (tryMaskFast A w).2) ∧
      paid ≤ MeasuredCorridorMaskOutput.budget n ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨paid, within, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  have accepted := (tryMaskFast_value A w).symm.trans chosen
  obtain ⟨valid, marginal⟩ := CertifiedPaidCorridorMask.tryMask_sound A w accepted
  exact ⟨paid, by simp only [drawOnGraph, emit, chosen, Option.bind_some, wrote, Option.map_some],
    within, valid, marginal⟩

def drawOnSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ => ⟨n, drawOnGraph A w tape⟩), parsed.2)

theorem drawOnSource_decoded {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (tape : Bits) :
    (drawOnSource source tape).1 = some ⟨n, drawOnGraph A w tape⟩ := by
  simp only [drawOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]

theorem drawOnSource_complete {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (tape : Bits)
    (guaranteed : originalTotal A w < 1 ∨ n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    ∃ mask paid, (drawOnSource source tape).1 =
      some ⟨n, (some ⟨some mask.toList, 0, paid, (tape, 0)⟩, (tryMaskFast A w).2)⟩ ∧
      paid ≤ MeasuredCorridorMaskOutput.budget n ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have chosen : (tryMaskFast A w).1.isSome = true := by
    rw [tryMaskFast_value]
    exact guaranteed.elim (CertifiedPaidCorridorMask.tryMask_complete_of_small_budget A w)
      (CertifiedPaidCorridorMask.tryMask_complete_of_size A w)
  cases output : (tryMaskFast A w).1 with
  | none => simp [output] at chosen
  | some mask =>
    obtain ⟨paid, returned, within, valid, marginal⟩ := drawOnGraph_spec A w tape output
    exact ⟨mask, paid, by rw [drawOnSource_decoded decoded, returned], within, valid, marginal⟩

/-- Meter the binary factor and shortcut classification before writing. -/
def drawBinaryOnSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n, A, w⟩ => ⟨n, emit tape (CertifiedPaidCorridorMask.tryMaskBinary A w)⟩), parsed.2)

def shortcutBudget (n sourceLength width : ℕ) : ℕ :=
  MeasuredRescaleWire.unpackBudget n sourceLength +
    (MeasuredCertifiedPaidFactor.budget n width +
      (RationalFactorTunedResidual.paidMaskWorkBudget n width + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)))) +
    MeasuredCorridorMaskOutput.budget n

theorem drawBinaryOnSource_shortcut {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (tape : Bits)
    (guaranteed : originalTotal A w < 1 ∨ n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    ∃ mask paid, (drawBinaryOnSource source tape).1 =
      some ⟨n, (some ⟨some mask.toList, 0, paid, (tape, 0)⟩, (CertifiedPaidCorridorMask.tryMaskBinary A w).2)⟩ ∧
      (drawBinaryOnSource source tape).2 + (CertifiedPaidCorridorMask.tryMaskBinary A w).2 + paid ≤
        shortcutBudget n source.length (source.length+1) ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask, paid, written, within, valid, marginal⟩ := drawOnSource_complete decoded tape guaranteed
  have selected : (drawOnGraph A w tape).1 = some ⟨some mask.toList, 0, paid, (tape, 0)⟩ := by
    rw [drawOnSource_decoded decoded] at written
    exact congrArg (fun result : Σ _ : ℕ, Option Output × ℕ => result.2.1) (Option.some.inj written)
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  have worked := CertifiedPaidCorridorMask.tryMaskBinary_shortcut_paid A w (by omega) fit guaranteed
  have parsed := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parsed
  refine ⟨mask, paid, ?_, Nat.add_le_add (Nat.add_le_add parsed worked) within, valid, marginal⟩
  simp only [drawBinaryOnSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
  have same : (emit tape (CertifiedPaidCorridorMask.tryMaskBinary A w)).1 =
      (drawOnGraph A w tape).1 := by
    rw [CertifiedPaidCorridorMask.tryMaskBinary_refines]
    rfl
  change some (⟨n, (emit tape (CertifiedPaidCorridorMask.tryMaskBinary A w)).1,
    (CertifiedPaidCorridorMask.tryMaskBinary A w).2⟩ : Σ _ : ℕ, Option Output × ℕ) = _
  rw [same, selected]

end DirectedFlowCutGap.CertifiedPaidCorridorWire
