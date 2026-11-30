import DirectedFlowCutGap.AddressedVertexRounding
import DirectedFlowCutGap.PaidFramedVertexWire
import DirectedFlowCutGap.PaidVertexAmplificationCost

/-! Use the addressed rounding runner to amplify a plan already decoded
from the fractional-cover computation. -/
namespace DirectedFlowCutGap.AddressedPlanAmplification

open BinaryArithmetic BinaryRational Polynomial EncodedVertexAmplification
open PhysicalCoverAccess (Read)
open AddressedVertexRounding (Runner)
open PhysicalAmplifiedVertexSolver (Result)
open PhysicalSolverCostEnvelope (vertexSize trialEnvelope trialLimit_le drawPolynomial drawPolynomial_eval exponent_le)
open ChargedPhysicalVertexSolver (trialLimit)
open PhysicalIntegerRoundingCost (eval_mono)

private theorem addressed_observe (round : Runner) (sound : Runner.Sound round) {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ)
    (D : EncodedUnitCostReplication.Input n) (tape : Bits) :
    (round mode T D tape).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (ChargedVertexModes.round n mode D) tape := by
  rw [sound,PaidVertexRounding.runner_value]
  exact PhysicalAmplifiedBinaryVertex.runner_observe mode T D tape

/-- Reusing the decoded plan is equivalent to taking it from the original
dispatch. Per-phase diagnostics can be accounted for at the caller. -/
theorem canonical_plan_observe {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (round : PaidVertexSampling.Runner n) (draw extra confidence : ℕ) (tape : Bits) :
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (PaidVertexAmplification.runWithPlan D round draw extra confidence plan 0 0 tape).1.map Result.observe =
      (PhysicalAmplifiedVertexSolver.run D (fun T input bits => (round T input bits).1)
        draw extra confidence tape).map Result.observe := by
  dsimp only
  obtain ⟨dispatch,reader,_,parsed,_,_⟩ := PhysicalSourceReadback.terminal_headers D
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  have same := PaidVertexAmplification.runWithPlan_headers D round draw extra confidence
    plan dispatch reader 0 0 tape
  simp only [PhysicalAmplifiedVertexSolver.run,parsed,Option.bind_some]
  rw [← PaidVertexAmplification.runWithPlan_value D round draw extra confidence plan dispatch reader tape]
  exact congrArg Prod.fst same

theorem canonical_plan_congr {n : ℕ} (D : BinaryFractionalGuesses.Input n)
    (left right : PaidVertexSampling.Runner n) (model : EncodedVertexSolver.Rounding n)
    (draw extra confidence : ℕ) (tape : Bits)
    (sameLeft : ∀ T input bits, (left T input bits).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (model input) bits)
    (sameRight : ∀ T input bits, (right T input bits).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (model input) bits) :
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (PaidVertexAmplification.runWithPlan D left draw extra confidence plan 0 0 tape).1.map Result.observe =
      (PaidVertexAmplification.runWithPlan D right draw extra confidence plan 0 0 tape).1.map Result.observe := by
  dsimp only
  rw [canonical_plan_observe,canonical_plan_observe]
  exact (PhysicalAmplifiedVertexSolver.run_observe D _ model draw extra confidence tape sameLeft).trans
    (PhysicalAmplifiedVertexSolver.run_observe D _ model draw extra confidence tape sameRight).symm

def vertexWithRounding (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithPlanFrameStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1,controls.paid+(r.1.2+r.2))

def vertexWithPlan {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  vertexWithRounding AddressedVertexRounding.run κ mode D plan tape

theorem vertexWithRounding_observe (round : Runner) (sound : Runner.Sound round) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (tape : Bits) :
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithRounding round κ mode D plan tape).1.map Result.observe = (PaidFramedVertexWire.run κ mode D tape).1.map Result.observe := by
  dsimp only
  let controls := BinarySolverOuterControls.vertex n κ
  have before : ∀ T input bits,
      (PaidVertexRounding.runner mode T input bits).1.map PhysicalIntegerRounding.Result.observe =
        LiteralTapeComposition.execute T (ChargedVertexModes.round n mode input) bits := by
    intro T input bits
    rw [PaidVertexRounding.runner_value]
    exact PhysicalAmplifiedBinaryVertex.runner_observe mode T input bits
  have compare := canonical_plan_congr D (round mode) (PaidVertexRounding.runner mode)
    (ChargedVertexModes.round n mode) controls.draws controls.extra controls.confidence tape
    (addressed_observe round sound mode) before
  have original := (PaidFramedVertexWire.continueWithPlan_comparison κ mode D tape).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let baseline := PaidVertexAmplification.runWithPlan D (PaidVertexRounding.runner mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  have unchanged :
      (PaidFramedVertexWire.continueWithPlan κ mode D plan tape).1.map Result.observe = baseline.1.map Result.observe := by
    change (baseline.1.map fun r => {r with roundingAndSelection := r.roundingAndSelection+controls.paid}).map
      Result.observe = baseline.1.map Result.observe
    rw [Option.map_map]
    rfl
  simp only [vertexWithRounding,PaidVertexAmplification.runWithPlanFrameStackWork_value]
  exact compare.trans (unchanged.symm.trans original)

attribute [local irreducible] vertexWithRounding

set_option maxHeartbeats 1400000 in
theorem vertexWithRounding_paid (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithRounding round κ mode D plan tape).2 ≤ p.eval (vertexSize D κ) := by
  obtain ⟨q,hq⟩ := bounded
  obtain ⟨p,hp⟩ := PaidVertexAmplification.frame_stack_polynomial_on_rows q
  let wire : Polynomial ℕ := 2*(X+X*X+X*(X+X))+3*(X+X+X)+3
  let exponent : Polynomial ℕ := (X+2)*X+1
  let pad := X+wire+exponent+drawPolynomial X
  refine ⟨p.comp pad+BinarySolverOuterControls.budget X X,?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let x := pad.eval y
  let z := trialEnvelope.eval x+x
  let e := confidenceExponent n κ
  let B := ChargedVertexModes.priceWidth D
  let T := trialLimit (BinaryFractionalGuesses.decodeInput D) (roundDrawBound n) e (e+1)
  have hy : y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
  have hx : x ≤ z := Nat.le_add_left _ _
  have hn : n ≤ y := by dsimp only [y,vertexSize]; omega
  have hb : B ≤ y := by dsimp only [B,y,vertexSize]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y,vertexSize]; omega
  have confidence : κ ≤ y := by dsimp only [y,vertexSize]; omega
  have he : e+1 ≤ x := by
    have h := Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) confidence)) 1
    have next : exponent.eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    simp only [exponent,eval_add,eval_mul,eval_ofNat,eval_X,eval_one] at next
    exact h.trans next
  have draw : roundDrawBound n ≤ x := by
    have bound : (drawPolynomial X).eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    rw [drawPolynomial_eval,eval_X] at bound
    unfold roundDrawBound EncodedUniformRounding.drawBound at bound ⊢
    exact (show ((6*(4*n^2))^3+2)*(2*(6*(4*n^2))*(6*(4*n^2))) ≤
      ((6*(4*y^2))^3+2)*(2*(6*(4*y^2))*(6*(4*y^2))) by gcongr).trans bound
  have source : (PhysicalSourceDispatch.input D).length ≤ x := by
    have bound : wire.eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    apply (PhysicalSourceSizeBounds.source_size_le D).trans
    apply le_trans ?_ bound
    simp only [wire,eval_add,eval_mul,eval_ofNat,eval_X,PhysicalSourceSizeBounds.sourceSizeBound]
    have stored : LambdaRowProgram.rowBits D.costs.toList ≤ y := (Nat.le_add_right _ 1).trans hb
    gcongr
  have positive := ChargedVertexModes.priceWidth_positive D
  have fits := ChargedVertexModes.priceWidth_bounds D
  have eBound : e ≤ x := (Nat.le_succ _).trans he
  have ht : T ≤ z := (trialLimit_le D (roundDrawBound n) e (e+1) (hn.trans hy) (hb.trans hy)
    draw eBound he fits).trans (Nat.le_add_right _ _)
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  have work := hp D (round mode) (roundDrawBound n) e (e+1) plan 0 0 tape
    (hn.trans hy) (hb.trans hy) draw eBound he positive fits (ChargedPhysicalVertexSolver.rowsCount_le D)
    (fun rows stored row member bits => by
      apply hq ((hn.trans hy).trans hx) ht _ mode _ (VertexReductionWidths.fractional_input D stored member) bits
      have H := eval_mono PhysicalSourceDispatch.instructionPolynomial (source.trans hx)
      have price := (hb.trans hy).trans hx
      exact max_le (by omega) (by omega))
    (fun trials input bits _ seen => accounted mode trials input bits seen)
  have meter := (BinarySolverOuterControls.vertex_paid n κ).trans (BinarySolverOuterControls.budget_mono hn confidence)
  simp only [vertexWithRounding,BinarySolverOuterControls.vertex_draws,BinarySolverOuterControls.vertex_extra,
    BinarySolverOuterControls.vertex_confidence,eval_add,eval_comp,BinarySolverOuterControls.budget_eval,eval_X]
  exact (Nat.add_le_add meter work).trans_eq (Nat.add_comm _ _)

theorem vertex_observe {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (tape : Bits) :
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithPlan κ mode D plan tape).1.map Result.observe = (PaidFramedVertexWire.run κ mode D tape).1.map Result.observe :=
  vertexWithRounding_observe AddressedVertexRounding.run AddressedVertexRounding.run_observe κ mode D tape

theorem vertex_paid : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithPlan κ mode D plan tape).2 ≤ p.eval (vertexSize D κ) :=
  vertexWithRounding_paid AddressedVertexRounding.run AddressedVertexRounding.result_paid AddressedVertexRounding.polynomial_bound

end DirectedFlowCutGap.AddressedPlanAmplification
