import DirectedFlowCutGap.AutomaticBinaryScan

/-! Preserve the full optional output on every source and tape while
charging binary price maintenance inside the factor scan. -/
namespace DirectedFlowCutGap.AutomaticBinaryDraw

open scoped NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open MeasuredRescaleWire (unpack)
open AutomaticBinaryScan (solve solve_value solve_paid extraPolynomial)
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

theorem bits_eq (source : Bits) : bitsNeeded source = AutomaticCheckedDraw.bitsNeeded source := by
  simp only [bitsNeeded,solve_value,AutomaticCheckedDraw.bitsNeeded]
  cases (AutomaticCheckedFamily.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem draw_eq (source tape : Bits) :
    (draw source tape).1 = (AutomaticCheckedDraw.draw source tape).1 := by
  simp only [draw,solve_value,AutomaticCheckedDraw.draw]
  cases (AutomaticCheckedFamily.solve source).1 with
  | none => rfl
  | some result =>
    obtain ⟨n,a,L⟩ := result
    rfl

theorem malformed {source : Bits} (bad : unpack source = none) (tape : Bits) :
    (draw source tape).1 = none ∧ bitsNeeded source = 0 := by
  rw [draw_eq,bits_eq]
  exact AutomaticCheckedDraw.malformed bad tape

theorem draw_enough {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (tape : Bits) (enough : bitsNeeded source ≤ tape.length) :
    ∃ (X : Finset (Edge n)) (encoded : Bits) (consumed : ℕ), (draw source tape).1 = some encoded ∧
      MeasuredPairedOutputCodec.readEdge encoded =
        some ⟨n,.cut (DirectDemandWire.mask X),tape.drop consumed⟩ ∧
      consumed ≤ bitsNeeded source ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) := by
  rw [bits_eq] at enough
  rw [draw_eq,bits_eq]
  exact AutomaticCheckedDraw.draw_enough parsed tape enough

theorem fair_marginal {source : Bits} {n : ℕ} {A : Adjacency n} {w : Weights n}
    (parsed : unpack source = some ⟨n,(A,w)⟩) (e : Edge n) :
    let f := efg n (totalEdgeWeight (graph A) (weights w))
    probability ((EncodedSolverBits.fairTape (bitsNeeded source)).map
      (fun tape => ComputedPotentialWire.selectedEdges n (draw source tape).1))
        (fun out => out.elim False (fun X => e ∈ X)) ≤ 80*(f : ℝ)*(weights w e : ℝ) := by
  simp only [bits_eq,draw_eq]
  exact AutomaticCheckedDraw.fair_marginal parsed e

noncomputable def chargePolynomial : Polynomial ℕ :=
  AutomaticCheckedDraw.chargePolynomial + extraPolynomial

theorem draw_paid (source tape : Bits) :
    (draw source tape).2 ≤ chargePolynomial.eval source.length := by
  rw [chargePolynomial,Polynomial.eval_add]
  refine le_trans ?_ (Nat.add_le_add_right (AutomaticCheckedDraw.draw_paid source tape) _)
  have paid := solve_paid source
  simp only [draw,solve_value,AutomaticCheckedDraw.draw]
  cases (AutomaticCheckedFamily.solve source).1 with
  | none => dsimp only; omega
  | some result =>
    obtain ⟨n,a,L⟩ := result
    dsimp only
    omega

end DirectedFlowCutGap.AutomaticBinaryDraw
