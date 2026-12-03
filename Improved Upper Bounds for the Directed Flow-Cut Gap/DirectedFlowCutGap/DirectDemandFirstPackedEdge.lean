import DirectedFlowCutGap.DirectDemandFirstEdge
import DirectedFlowCutGap.ReservedPackedEdge

/-! The least-cut shortcut can fall back to the binary-counter packed
entry without changing the observable frame or fair-tape law. -/
namespace DirectedFlowCutGap.DirectDemandFirstPackedEdge

open scoped NNReal
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open RationalExactEdgeOracle (Edge)
open Polynomial FiniteAmplification
open PhysicalIntegerRoundingCost (eval_mono)

def run (confidence : Nat) (source tape : Bits) : Read Bits :=
  let shortcut := MeasuredDirectDemandWire.packedRun source tape
  match shortcut.1 with
  | some frame => (some frame,shortcut.2+4)
  | none =>
    let fallback := ReservedPackedEdge.edgeWithBinaryCounters confidence source tape
    (fallback.1,shortcut.2+fallback.2+4)

private theorem fallback_matches (confidence : Nat) (source tape : Bits) :
    (ReservedPackedEdge.edgeWithBinaryCounters confidence source tape).1 =
      (SerializedOriginalOutput.edgeBinaryPlan confidence source tape).1 := by
  rw [ReservedPackedEdge.edgeWithBinaryCounters_bits,ReservedPackedEdge.edgeWithFuelReservation_bits,
    ReservedPackedEdge.edge_bits,PaidIndexedPackedRom.edge_eq,PackedCanonicalOriginalOutput.edge_bits,
    SerializedOriginalOutput.edgeBinaryPlan_bits,SerializedOriginalOutput.edgeStreamed_bits]

theorem run_value (confidence : Nat) (source tape : Bits) :
    (run confidence source tape).1 = (DirectDemandFirstEdge.run confidence source tape).1 := by
  unfold run DirectDemandFirstEdge.run
  dsimp only
  cases (MeasuredDirectDemandWire.packedRun source tape).1 with
  | none => exact fallback_matches confidence source tape
  | some frame => rfl

theorem run_paid :
    ∃ p : Polynomial Nat, ∀ confidence source tape, (run confidence source tape).2 ≤ p.eval (source.length+confidence) := by
  obtain ⟨p,paid⟩ := ReservedPackedEdge.edgeWithBinaryCounters_paid
  let direct := ChargedSourceAssembly.parsePolynomial+MeasuredDirectDemandWire.packedBudgetForInput X
  refine ⟨direct+p+4,?_⟩
  intro confidence source tape
  have tested := (MeasuredDirectDemandWire.packedRun_paid source tape).trans
    (eval_mono direct (Nat.le_add_right _ _ : source.length ≤ source.length+confidence))
  have fallback := paid confidence source tape
  simp only [eval_add,eval_ofNat]
  change _ ≤ direct.eval (source.length+confidence)+p.eval (source.length+confidence)+4
  unfold run
  dsimp only
  split <;> dsimp only <;> omega

theorem complete {n : Nat} (confidence : Nat) (D : EncodedEdgeInput.Input n) (source tape : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget confidence (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ frame out used, (run confidence source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readEdge frame = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget confidence (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  rw [run_value]
  exact DirectDemandFirstEdge.complete confidence D source tape parsed enough

def tapeOutput (n confidence : Nat) (source tape : Bits) : Option (EncodedEdgeSolver.Output n) :=
  (((run confidence source tape).1.bind MeasuredPairedOutputCodec.readEdge).bind
    (MeasuredPairedCutSearch.unpack n)).map Prod.fst

theorem tapeOutput_value (n confidence : Nat) (source : Bits) :
    tapeOutput n confidence source = DirectDemandFirstEdge.tapeOutput n confidence source := by
  funext tape
  simp only [tapeOutput, DirectDemandFirstEdge.tapeOutput,run_value]

theorem approximation_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (n confidence : Nat) (D : EncodedEdgeInput.Input n) (source : Bits) (w : Edge n → ℝ≥0),
        EncodedEdgeInput.parse source = some ⟨n,D⟩ →
        let G := EncodedEdgeInput.decodeInput D
        IsFractionalEdgeCut G.graph w {d | d ∈ G.demands} →
        probability ((EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget confidence G)).map
          (tapeOutput n confidence source))
          (fun out => out.elim False (fun cut =>
            C*min ((n : ℝ)^ε*(totalEdgeWeight G.graph w : ℝ)^(1/2 : ℝ)) ((n : ℝ)^(1/3+ε))*
              (weightedEdgeCost G.graph G.cost w : ℝ) < EncodedEdgeSolver.outputPrice G cut)) ≤
          ((max 1 n : Nat) : ℝ)^(-(confidence : ℝ)) := by
  simp only [tapeOutput_value]
  exact DirectDemandFirstEdge.approximation_uniform

end DirectedFlowCutGap.DirectDemandFirstPackedEdge
