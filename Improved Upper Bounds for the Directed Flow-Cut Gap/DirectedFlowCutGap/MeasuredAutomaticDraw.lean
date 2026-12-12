import DirectedFlowCutGap.MeasuredAutomaticScan

/-! Preserve the full optional output on every source and tape while
charging mass, support and multiplier arithmetic once per parsed graph. -/
namespace DirectedFlowCutGap.MeasuredAutomaticDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open MeasuredAutomaticScan (solve solve_value solve_eq parameterPolynomial parameterCharge parameter_paid)
open AddressedRationalCycleWire (drawCuts)
open FiniteAmplification (probability)
open ExactFlowCutGap (efg)

def bitsNeeded (source : Bits) : ℕ :=
  match (solve source).1 with
  | none => 0
  | some ⟨_,_,L⟩ => DefaultFamilySampler.tapeBudget L.length

def draw (source tape : Bits) : Option Bits × ℕ :=
  let built := solve source
  match built.1 with
  | none => (none,built.2+1)
  | some ⟨_,_,L⟩ =>
    let out := drawCuts L tape
    (out.1,built.2+out.2+1)

theorem bits_eq (source : Bits) : bitsNeeded source = AutomaticBinaryDraw.bitsNeeded source := by
  simp only [bitsNeeded,solve_value,AutomaticBinaryDraw.bitsNeeded]
  cases (AutomaticBinaryScan.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (AutomaticBinaryDraw.draw source tape).1 := by
  simp only [draw,solve_value,AutomaticBinaryDraw.draw]
  cases (AutomaticBinaryScan.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq,bits_eq]
  exact AutomaticBinaryDraw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [bits_eq] at enough
  rw [draw_eq,bits_eq]
  exact AutomaticBinaryDraw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [bits_eq,draw_eq]
  exact AutomaticBinaryDraw.fair_marginal parsed e

theorem draw_charge (source tape : Bits) :
    (draw source tape).2 = (AutomaticBinaryDraw.draw source tape).2 + parameterCharge source := by
  simp only [draw,solve_eq,AutomaticBinaryDraw.draw]
  cases (AutomaticBinaryScan.solve source).1 with
  | none => dsimp only; omega
  | some result =>
    obtain ⟨n,a,L⟩ := result
    dsimp only
    omega

noncomputable def chargePolynomial : Polynomial ℕ :=
  AutomaticBinaryDraw.chargePolynomial + parameterPolynomial

theorem draw_paid (source tape : Bits) :
    (draw source tape).2 ≤ chargePolynomial.eval source.length := by
  rw [draw_charge,chargePolynomial,Polynomial.eval_add]
  exact Nat.add_le_add (AutomaticBinaryDraw.draw_paid source tape) (parameter_paid source)

end DirectedFlowCutGap.MeasuredAutomaticDraw
