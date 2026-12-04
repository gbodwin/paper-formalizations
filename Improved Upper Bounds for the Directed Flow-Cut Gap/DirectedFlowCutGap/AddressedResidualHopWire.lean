import DirectedFlowCutGap.AddressedPaidResidualHop
import DirectedFlowCutGap.CertifiedResidualHopWire

/-! Literal input and original-order output using the addressed residual check. -/
namespace DirectedFlowCutGap.AddressedResidualHopWire

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open ExactFlowCutGap (efg)

def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  CertifiedResidualHopWire.emit (AddressedPaidResidualHop.prepare A w) tape

theorem draw_refines {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) :
    (draw A w tape).1 = (CertifiedResidualHopWire.draw A w tape).1 :=
  CertifiedResidualHopWire.emit_value (AddressedPaidResidualHop.prepare_refines A w) tape

def budget (n width limit : ℕ) : ℕ :=
  AddressedPaidResidualHop.budget n width limit + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) +
    MeasuredCorridorMaskOutput.budget n

theorem draw_accepted {n width : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    {paid : Adjacency n} (selected : (AddressedPaidResidualHop.prepare A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written,
      (draw A w tape).1 = some ⟨some mask.toList, 0, written, (tape, 0)⟩ ∧
      (draw A w tape).2 + written ≤
        budget n width (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let mask := (MeasuredResidualClusterWire.flatten paid).1
  obtain ⟨written, within, wrote⟩ := CertifiedResidualHopWire.emit_accepted selected tape
  refine ⟨mask, written, ?_, ?_, ?_⟩
  · simp only [draw, wrote, mask]
  · simp only [draw, wrote]
    exact Nat.add_le_add (Nat.add_le_add (AddressedPaidResidualHop.prepare_paid A w positive fits)
      (MeasuredResidualClusterWire.flatten_paid paid)) within
  · rw [show toCut mask = _ from MeasuredResidualClusterWire.flatten_value paid]
    exact AddressedPaidResidualHop.prepare_sound A w fits selected

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩), parsed.2)

theorem drawSource_accepted {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    {paid : Adjacency n} (selected : (AddressedPaidResidualHop.prepare A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      (drawSource source tape).2 + prep + written ≤ MeasuredRescaleWire.unpackBudget n source.length +
        budget n (source.length+1) (8 * RationalCheckedCorridorFamily.lowerFactor n (originalTotal A w)) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  obtain ⟨mask,written,out,work,valid,marginal⟩ := draw_accepted A w tape (by omega) fit selected
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, Option.getD_some] at parser
  refine ⟨mask,written,(draw A w tape).2,?_,?_,valid,marginal⟩
  · simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some]
    rw [← Prod.eta (draw A w tape), out]
  · change (MeasuredRescaleWire.unpackPaid source).2 + (draw A w tape).2 + written ≤ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add parser work

theorem drawSource_refused {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    (refused : (AddressedPaidResidualHop.prepare A w).1 = none) :
    (drawSource source tape).1 = some ⟨n, (none,(AddressedPaidResidualHop.prepare A w).2)⟩ := by
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw,
    CertifiedResidualHopWire.emit, refused]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) (tape : Bits) :
    (drawSource source tape).1 = none ∧
      (drawSource source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have paid := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at paid
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], paid⟩

end DirectedFlowCutGap.AddressedResidualHopWire
