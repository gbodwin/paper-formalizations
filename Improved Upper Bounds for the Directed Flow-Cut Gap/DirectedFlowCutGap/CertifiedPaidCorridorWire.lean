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

theorem shortcutBudget_mono {n m : ℕ} (dimension : n ≤ m) (sourceLength width : ℕ) :
    shortcutBudget n sourceLength width ≤ shortcutBudget m sourceLength width := by
  have parser : MeasuredRescaleWire.unpackBudget n sourceLength ≤ MeasuredRescaleWire.unpackBudget m sourceLength := by
    change ChargedSourceAssembly.parseBudget sourceLength + (20*n*n+12*n+8) + 5 ≤
      ChargedSourceAssembly.parseBudget sourceLength + (20*m*m+12*m+8) + 5
    gcongr
  have classified : MeasuredCertifiedPaidFactor.budget n width ≤ MeasuredCertifiedPaidFactor.budget m width := by
    unfold MeasuredCertifiedPaidFactor.budget BinaryFractionalRows.sumBound
    gcongr
  have heavy : MeasuredHeavyMask.budgetAt n width (n+3) ≤ MeasuredHeavyMask.budgetAt m width (m+3) := by
    change n*n*(2048*(width+(n+3)+1)^2+5)+(28*n*n+16*n+10) ≤
      m*m*(2048*(width+(m+3)+1)^2+5)+(28*m*m+16*m+10)
    gcongr
  have scanned : RationalFactorTunedResidual.paidMaskWorkBudget n width ≤
      RationalFactorTunedResidual.paidMaskWorkBudget m width := by
    unfold RationalFactorTunedResidual.paidMaskWorkBudget
    gcongr
  have flattened : n*n*14 + EncodedRoundingInput.arrayBound (n*n) ≤
      m*m*14 + EncodedRoundingInput.arrayBound (m*m) := by
    unfold EncodedRoundingInput.arrayBound
    gcongr
  have written : MeasuredCorridorMaskOutput.budget n ≤ MeasuredCorridorMaskOutput.budget m := by
    unfold MeasuredCorridorMaskOutput.budget EncodedRoundingInput.arrayBound AddressedVectorSetup.readManyBudget
      AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget AddressedVectorRead.budget
      AddressedVectorRead.keyBudget
    dsimp only
    gcongr
  exact Nat.add_le_add (Nat.add_le_add parser (Nat.add_le_add classified (Nat.add_le_add scanned flattened))) written

/-- Give the recorded shortcut bound using only the literal source length. -/
theorem drawBinaryOnSource_size_shortcut {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (tape : Bits)
    (guaranteed : originalTotal A w < 1 ∨ n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    ∃ mask paid, (drawBinaryOnSource source tape).1 =
      some ⟨n, (some ⟨some mask.toList, 0, paid, (tape, 0)⟩, (CertifiedPaidCorridorMask.tryMaskBinary A w).2)⟩ ∧
      (drawBinaryOnSource source tape).2 + (CertifiedPaidCorridorMask.tryMaskBinary A w).2 + paid ≤
        shortcutBudget source.length source.length (source.length+1) ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨mask, paid, chosen, bounded, valid, marginal⟩ := drawBinaryOnSource_shortcut decoded tape guaranteed
  exact ⟨mask, paid, chosen, bounded.trans (shortcutBudget_mono (MeasuredRescaleWire.unpack_fields decoded).1 _ _),
    valid, marginal⟩

open Polynomial in
/-- A one-variable polynomial for the recorded shortcut work. -/
noncomputable def sourceShortcutPolynomial : Polynomial ℕ :=
  let length : Polynomial ℕ := X
  let cells := length * length
  let width := length + 1
  let parser := ChargedSourceAssembly.parsePolynomial + (20*length*length+12*length+8) + 5
  let mass := cells * (2048*((cells+1)*(width+1)+1)^2+4)+1
  let classifier := mass + 4096*(cells*(width+1)+2)^2 + 20*length*length + 12*length + 12
  let scan := cells*(2048*(width+(length+3)+1)^2+5)+(28*length*length+16*length+10)
  let paid := 16*(length+1)^2+8+scan+4+(6*length*length+8)
  let table := cells^2 + 15*cells + 2
  let writer := cells*9+table + AddressedVectorSetup.readManyBudget cells cells (cells+2) 1 + (2*cells+1)
  parser + (classifier + (paid + (cells*14+table))) + writer

open Polynomial in
theorem sourceShortcutPolynomial_eval (length : ℕ) :
    sourceShortcutPolynomial.eval length = shortcutBudget length length (length+1) := by
  simp only [sourceShortcutPolynomial, AddressedVectorSetup.readManyBudget_eval, eval_add, eval_mul, eval_pow,
    eval_ofNat, eval_X, eval_one, ChargedSourceAssembly.parsePolynomial_eval]
  rfl

theorem drawBinaryOnSource_polynomial_shortcut {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n, A, w⟩) (tape : Bits)
    (guaranteed : originalTotal A w < 1 ∨ n-1 ≤ 8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) :
    ∃ mask paid, (drawBinaryOnSource source tape).1 =
      some ⟨n, (some ⟨some mask.toList, 0, paid, (tape, 0)⟩, (CertifiedPaidCorridorMask.tryMaskBinary A w).2)⟩ ∧
      (drawBinaryOnSource source tape).2 + (CertifiedPaidCorridorMask.tryMaskBinary A w).2 + paid ≤
        sourceShortcutPolynomial.eval source.length ∧ Good A w (toCut mask) ∧
      ∀ e ∈ toCut mask, (1 : ℝ) ≤
        16 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  rw [sourceShortcutPolynomial_eval]
  exact drawBinaryOnSource_size_shortcut decoded tape guaranteed

end DirectedFlowCutGap.CertifiedPaidCorridorWire
