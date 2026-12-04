import DirectedFlowCutGap.CertifiedResidualHopGuard
import DirectedFlowCutGap.MeasuredResidualClusterWire

/-! Original-order output for the checked residual hop shortcut. -/
namespace DirectedFlowCutGap.CertifiedResidualHopWire

open scoped NNReal ENNReal
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorMaskBitDraw (Output)
open ExactFlowCutGap (efg)

/-- The optional shortcut leaves the tape alone and writes a mask only on acceptance. -/
def draw {n : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits) : Option Output × ℕ :=
  let reached := CertifiedResidualHopGuard.tryMaskWithWork A w
  match reached.1 with
  | none => (none, reached.2)
  | some paid =>
    let flat := MeasuredResidualClusterWire.flatten paid
    let wrote := (MeasuredCorridorMaskOutput.write flat.1).map fun (bits, fee) =>
      ⟨some bits, 0, fee, (tape, 0)⟩
    (wrote, reached.2 + flat.2)

def budget (n width : ℕ) : ℕ :=
  CertifiedResidualHopGuard.budget n width + (n*n*14 + EncodedRoundingInput.arrayBound (n*n)) +
    MeasuredCorridorMaskOutput.budget n

theorem draw_accepted {n width : ℕ} (A : Adjacency n) (w : Weights n) (tape : Bits)
    (positive : 1 ≤ width) (fits : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width)
    {paid : Adjacency n} (accepted : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written,
      (draw A w tape).1 = some ⟨some mask.toList, 0, written, (tape, 0)⟩ ∧
      (draw A w tape).2 + written ≤ budget n width ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let mask := (MeasuredResidualClusterWire.flatten paid).1
  obtain ⟨valid, marginal⟩ := CertifiedResidualHopGuard.tryMaskWithWork_sound A w fits accepted
  obtain ⟨written, within, wrote⟩ := MeasuredCorridorMaskOutput.write_spec mask
  refine ⟨mask, written, ?_, ?_, ?_⟩
  · simp only [draw, accepted]
    change (MeasuredCorridorMaskOutput.write mask).map _ = _
    simp only [wrote, Option.map_some]
  · simp only [draw, accepted]
    exact Nat.add_le_add (Nat.add_le_add (CertifiedResidualHopGuard.tryMaskWithWork_paid A w positive fits)
      (MeasuredResidualClusterWire.flatten_paid paid)) within
  · rw [show toCut mask = _ from MeasuredResidualClusterWire.flatten_value paid]
    exact ⟨valid, marginal⟩

def drawSource (source tape : Bits) : Option (Σ _ : ℕ, Option Output × ℕ) × ℕ :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  (parsed.1.map (fun ⟨n,A,w⟩ => ⟨n,draw A w tape⟩), parsed.2)

theorem drawSource_accepted {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) (tape : Bits)
    {paid : Adjacency n} (accepted : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = some paid) :
    ∃ mask : Mask n, ∃ written prep,
      (drawSource source tape).1 = some ⟨n, (some ⟨some mask.toList, 0, written, (tape, 0)⟩, prep)⟩ ∧
      (drawSource source tape).2 + prep + written ≤ MeasuredRescaleWire.unpackBudget n source.length +
        budget n (source.length+1) ∧
      Good A w (toCut mask) ∧ ∀ e ∈ toCut mask, (1 : ℝ) ≤
        8 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have fit (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (source.length+1) :=
    BinaryFractionalWalkBounds.stored_mono ((MeasuredRescaleWire.unpack_fields decoded).2 s t) (Nat.le_succ _)
  obtain ⟨mask,written,out,work,valid,marginal⟩ := draw_accepted A w tape (by omega) fit accepted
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
    (refused : (CertifiedResidualHopGuard.tryMaskWithWork A w).1 = none) :
    (drawSource source tape).1 = some ⟨n, (none, (CertifiedResidualHopGuard.tryMaskWithWork A w).2)⟩ := by
  simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, decoded, Option.map_some, draw, refused]

theorem drawSource_invalid {source : Bits} (invalid : MeasuredRescaleWire.unpack source = none) (tape : Bits) :
    (drawSource source tape).1 = none ∧
      (drawSource source tape).2 ≤ MeasuredRescaleWire.unpackBudget 0 source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  simp only [MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none, Option.getD_none] at parser
  exact ⟨by simp only [drawSource, MeasuredRescaleWire.unpackPaid_value, invalid, Option.map_none], parser⟩

end DirectedFlowCutGap.CertifiedResidualHopWire
