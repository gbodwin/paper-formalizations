import DirectedFlowCutGap.MachineSolverClampedControls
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

/-- Charge the addressed row frames inside each reached cover sample. -/
def vertexWithAddressedFrames (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1300000 in
/-- On the canonical plan, the addressed frames preserve the entire optional
result and add only polynomial recorded work. Every visited tape is covered
by the original solver's uniform bound on its first cover sample. -/
theorem vertexWithAddressedFrames_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ q : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithRounding round κ mode D plan tape
    let actual := vertexWithAddressedFrames round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+q.eval (vertexSize D κ) := by
  obtain ⟨p, paid⟩ := vertexWithRounding_paid round accounted bounded
  refine ⟨((X+2)*X+1)*BinaryRowFrameCodec.runBudget X (4*X+3) p, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let setup := BinaryAmplificationPreparation.prepare D.costs controls.draws controls.extra controls.confidence
  let before := PaidVertexAmplification.runWithPlanFrameStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have width (bits : Bits) :
      (PaidVertexSampling.fromPlanWithFrameStack D setup.costs (round mode) setup.trials plan bits).1.2.size ≤
        p.eval y := by
    have first := PaidVertexAmplification.firstFrameSample_paid D (round mode) controls.draws
      controls.extra controls.confidence plan 0 0 bits
    change (PaidVertexSampling.fromPlanWithFrameStack D setup.costs (round mode) setup.trials plan bits).1.2 ≤
      (before bits).1.2 at first
    have original : controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y := by
      simpa only [vertexWithRounding] using paid κ mode D bits
    exact (BinaryNaturalOperations.size_le_self _).trans (first.trans (by omega))
  have compared := PaidVertexAmplification.runWithPlanAddressedStackWork_refines
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun _ _ row _ bits _ seen => accounted mode setup.trials ⟨D.adjacency, row, setup.costs⟩ bits seen) width
  change (after tape).1 = (before tape).1 ∧ (after tape).2 ≤ (before tape).2+
    (controls.extra+1)*BinaryRowFrameCodec.runBudget n (ChargedPhysicalVertexSolver.rowsCount plan) (p.eval y)
    at compared
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have hw : ChargedVertexModes.priceWidth D ≤ y := by dsimp only [y, vertexSize]; omega
  have rows : ChargedPhysicalVertexSolver.rowsCount plan ≤ 4*y+3 := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
    apply (PhysicalSolverCostEnvelope.rowLimit_le D (ChargedVertexModes.priceWidth_bounds D)).trans
    unfold PhysicalSolverCostEnvelope.rowEnvelope
    omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have added := compared.2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul extra (BinaryRowFrameCodec.runBudget_mono hn rows le_rfl)) _)
  simp only [vertexWithAddressedFrames, vertexWithRounding, eval_mul, eval_add, eval_X, eval_one, eval_ofNat,
    BinaryRowFrameCodec.runBudget_eval]
  change (after tape).1.1 = (before tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((before tape).1.2+(before tape).2)+
        ((y+2)*y+1)*BinaryRowFrameCodec.runBudget y (4*y+3) (p.eval y)
  rw [compared.1]
  exact ⟨rfl, by omega⟩

/-- Charge addressed storage for both the reached cover rows and the saved
sample results. -/
def vertexWithAddressedSampleFrames (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithAddressedSampleFrames D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithAddressedSampleFrames_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithAddressedFrames round κ mode D plan tape
    let actual := vertexWithAddressedSampleFrames round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, framedPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨AddressedSampleFrameCodec.budget X ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithAddressedSampleFrames D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have bind := (framedPaid κ mode D bits).2
    have envelope := Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y)
    have total := bind.trans envelope
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  obtain ⟨work, measured, restored⟩ := PaidVertexAmplification.runWithAddressedSampleFrames_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  change (after tape) = ((before tape).1, (before tape).2+work) at restored
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := measured.trans (AddressedSampleFrameCodec.budget_mono hn extra (le_rfl : amount.eval y ≤ amount.eval y))
  simp only [vertexWithAddressedSampleFrames, vertexWithAddressedFrames, AddressedSampleFrameCodec.budget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (before tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((before tape).1.2+(before tape).2)+
        AddressedSampleFrameCodec.budget y ((y+2)*y+1) (amount.eval y)
  rw [restored]
  dsimp only
  exact ⟨rfl, by omega⟩

/-- Save each reached sample directly in the addressed store. -/
def vertexWithDirectSampleStorage (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithDirectSampleStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithDirectSampleStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithAddressedSampleFrames round κ mode D plan tape
    let actual := vertexWithDirectSampleStorage round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.directSampleStorageBudget X ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithAddressedSampleFrames D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithDirectSampleStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y))
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  have compared := PaidVertexAmplification.runWithDirectSampleStorage_frames_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2 +
      PaidVertexAmplification.directSampleStorageBudget n (controls.extra+1) (amount.eval y) := compared.2
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := PaidVertexAmplification.directSampleStorageBudget_mono hn extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [vertexWithDirectSampleStorage, vertexWithAddressedSampleFrames,
    PaidVertexAmplification.directSampleStorageBudget_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (stored tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((stored tape).1.2+(stored tape).2)+
        PaidVertexAmplification.directSampleStorageBudget y ((y+2)*y+1) (amount.eval y)
  rw [equal]
  exact ⟨rfl, by omega⟩

/-- Save each reached sample directly in the addressed store. -/
def vertexWithLiveSampleStorage (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithLiveSampleStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithLiveSampleStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithAddressedSampleFrames round κ mode D plan tape
    let actual := vertexWithLiveSampleStorage round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.liveSampleStorageBudget X ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithAddressedSampleFrames D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithLiveSampleStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y))
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  have compared := PaidVertexAmplification.runWithLiveSampleStorage_frames_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2 +
      PaidVertexAmplification.liveSampleStorageBudget n (controls.extra+1) (amount.eval y) := compared.2
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := PaidVertexAmplification.liveSampleStorageBudget_mono hn extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [vertexWithLiveSampleStorage, vertexWithAddressedSampleFrames,
    PaidVertexAmplification.liveSampleStorageBudget_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (stored tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((stored tape).1.2+(stored tape).2)+
        PaidVertexAmplification.liveSampleStorageBudget y ((y+2)*y+1) (amount.eval y)
  rw [equal]
  exact ⟨rfl, by omega⟩

def vertexWithSharedLiveStorage (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithSharedLiveStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithSharedLiveStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithLiveSampleStorage round κ mode D plan tape
    let actual := vertexWithSharedLiveStorage round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.sharedLiveStorageBudget X (4*X+3) ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithLiveSampleStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithSharedLiveStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y))
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  have compared := PaidVertexAmplification.runWithSharedLiveStorage_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2 +
      PaidVertexAmplification.sharedLiveStorageBudget n (ChargedPhysicalVertexSolver.rowsCount plan)
        (controls.extra+1) (amount.eval y) := compared.2
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have hw : ChargedVertexModes.priceWidth D ≤ y := by dsimp only [y, vertexSize]; omega
  have rows : ChargedPhysicalVertexSolver.rowsCount plan ≤ 4*y+3 := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
    apply (PhysicalSolverCostEnvelope.rowLimit_le D (ChargedVertexModes.priceWidth_bounds D)).trans
    unfold PhysicalSolverCostEnvelope.rowEnvelope
    omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := PaidVertexAmplification.sharedLiveStorageBudget_mono hn rows extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [vertexWithSharedLiveStorage, vertexWithLiveSampleStorage,
    PaidVertexAmplification.sharedLiveStorageBudget_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (stored tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((stored tape).1.2+(stored tape).2)+
        PaidVertexAmplification.sharedLiveStorageBudget y (4*y+3) ((y+2)*y+1) (amount.eval y)
  rw [equal]
  exact ⟨rfl, by omega⟩

/-- A uniform bound for the reverse sample address work of either original
entry, using a number at least as large as its dimension and confidence. -/
noncomputable def sampleReadbackEnvelope : Polynomial ℕ :=
  let count := (X+2)*X+1
  count*PaidVertexAmplification.sampleReadbackBudget count

theorem sampleReadbackEnvelope_le {n κ size : ℕ} (dimension : n ≤ size) (confidence : κ ≤ size) :
    (confidenceExponent n κ+1)*PaidVertexAmplification.sampleReadbackBudget (confidenceExponent n κ+1) ≤
      sampleReadbackEnvelope.eval size := by
  have count : confidenceExponent n κ+1 ≤ (size+2)*size+1 :=
    Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right dimension 2) confidence)) 1
  simp [sampleReadbackEnvelope,PaidVertexAmplification.sampleReadbackBudget_eval]
  exact Nat.mul_le_mul count (PaidVertexAmplification.sampleReadbackBudget_mono count)

def vertexWithChargedSampleReadback (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithChargedSampleReadback D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1000000 in
theorem vertexWithChargedSampleReadback_refines (round : Runner) {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    let prior := vertexWithSharedLiveStorage round κ mode D plan tape
    let actual := vertexWithChargedSampleReadback round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+sampleReadbackEnvelope.eval (n+κ) := by
  let controls := BinarySolverOuterControls.vertex n κ
  let prior := PaidVertexAmplification.runWithSharedLiveStorage D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let actual := PaidVertexAmplification.runWithChargedSampleReadback D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  obtain ⟨work,paid,equal⟩ := PaidVertexAmplification.runWithChargedSampleReadback_refines
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
  have total : work ≤ sampleReadbackEnvelope.eval (n+κ) := paid.trans (by
    simpa only [controls,BinarySolverOuterControls.vertex_extra] using
      sampleReadbackEnvelope_le (n := n) (κ := κ) (Nat.le_add_right n κ) (Nat.le_add_left κ n))
  change actual = (prior.1,prior.2+work) at equal
  change actual.1.1 = prior.1.1 ∧ controls.paid+(actual.1.2+actual.2) ≤
    controls.paid+(prior.1.2+prior.2)+sampleReadbackEnvelope.eval (n+κ)
  rw [equal]
  exact ⟨rfl,by dsimp only; omega⟩

def vertexWithFixedSampleLookup (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithFixedSampleLookup D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithFixedSampleLookup_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithChargedSampleReadback round κ mode D plan tape
    let actual := vertexWithFixedSampleLookup round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.fixedSampleLookupBudget X (4*X+3) ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithChargedSampleReadback D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithFixedSampleLookup D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y))
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  have compared := PaidVertexAmplification.runWithFixedSampleLookup_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2 +
      PaidVertexAmplification.fixedSampleLookupBudget n (ChargedPhysicalVertexSolver.rowsCount plan)
        (controls.extra+1) (amount.eval y) := compared.2
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have hw : ChargedVertexModes.priceWidth D ≤ y := by dsimp only [y, vertexSize]; omega
  have rows : ChargedPhysicalVertexSolver.rowsCount plan ≤ 4*y+3 := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
    apply (PhysicalSolverCostEnvelope.rowLimit_le D (ChargedVertexModes.priceWidth_bounds D)).trans
    unfold PhysicalSolverCostEnvelope.rowEnvelope
    omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := PaidVertexAmplification.fixedSampleLookupBudget_mono hn rows extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [vertexWithFixedSampleLookup, vertexWithChargedSampleReadback,
    PaidVertexAmplification.fixedSampleLookupBudget_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (stored tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((stored tape).1.2+(stored tape).2)+
        PaidVertexAmplification.fixedSampleLookupBudget y (4*y+3) ((y+2)*y+1) (amount.eval y)
  rw [equal]
  exact ⟨rfl, by omega⟩

def vertexWithStreamedSampleRestoration (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits) : Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithStreamedSampleRestoration D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1, controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithStreamedSampleRestoration_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    let prior := vertexWithChargedSampleReadback round κ mode D plan tape
    let actual := vertexWithStreamedSampleRestoration round κ mode D plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (vertexSize D κ) := by
  obtain ⟨p, originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.streamedSampleRestorationBudget X (4*X+3) ((X+2)*X+1) amount, ?_⟩
  intro n κ mode D tape
  let y := vertexSize D κ
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithChargedSampleReadback D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithStreamedSampleRestoration D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  have priorPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval y))
    change controls.paid+((before bits).1.2+(before bits).2) ≤ p.eval y+q.eval y at total
    change (before bits).1.2+(before bits).2 ≤ (p+q).eval y
    rw [eval_add]
    omega
  have compared := PaidVertexAmplification.runWithStreamedSampleRestoration_refines_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2 +
      PaidVertexAmplification.streamedSampleRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan)
        (controls.extra+1) (amount.eval y) := compared.2
  have hn : n ≤ y := by dsimp only [y, vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y, vertexSize]; omega
  have hw : ChargedVertexModes.priceWidth D ≤ y := by dsimp only [y, vertexSize]; omega
  have rows : ChargedPhysicalVertexSolver.rowsCount plan ≤ 4*y+3 := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
    apply (PhysicalSolverCostEnvelope.rowLimit_le D (ChargedVertexModes.priceWidth_bounds D)).trans
    unfold PhysicalSolverCostEnvelope.rowEnvelope
    omega
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.vertex_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)) 1
  have fee := PaidVertexAmplification.streamedSampleRestorationBudget_mono hn rows extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [vertexWithStreamedSampleRestoration, vertexWithChargedSampleReadback,
    PaidVertexAmplification.streamedSampleRestorationBudget_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  change (after tape).1.1 = (stored tape).1.1 ∧
    controls.paid+((after tape).1.2+(after tape).2) ≤
      controls.paid+((stored tape).1.2+(stored tape).2)+
        PaidVertexAmplification.streamedSampleRestorationBudget y (4*y+3) ((y+2)*y+1) (amount.eval y)
  rw [equal]
  exact ⟨rfl, by omega⟩

/-- Use the framed machine to price each sample restored by the existing
addressed selection run. -/
def vertexWithMachinePriceSums (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (width : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithMachinePriceSums D width (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  (r.1.1,controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithMachinePriceSums_observe (round : Runner) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    (vertexWithMachinePriceSums round κ mode D width plan tape).1.map PhysicalAmplifiedVertexSolver.Result.observe =
      (vertexWithStreamedSampleRestoration round κ mode D plan tape).1.map PhysicalAmplifiedVertexSolver.Result.observe := by
  let controls := BinarySolverOuterControls.vertex n κ
  simpa only [vertexWithMachinePriceSums, vertexWithStreamedSampleRestoration] using
    PaidVertexAmplification.runWithMachinePriceSums_observe D (round mode) controls.draws
      controls.extra controls.confidence plan 0 0 tape positive fields

set_option maxHeartbeats 1800000 in
theorem vertexWithMachinePriceSums_work_le (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (width : ℕ) (tape : Bits),
    1 ≤ width → (∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) →
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithMachinePriceSums round κ mode D width plan tape).2 ≤
      (vertexWithStreamedSampleRestoration round κ mode D plan tape).2+r.eval (vertexSize D κ+width) := by
  obtain ⟨p,originalPaid⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q,rowPaid⟩ := vertexWithAddressedFrames_refines round accounted bounded
  let amount := p+q
  refine ⟨PaidVertexAmplification.scoredRestorationBudget X (4*X+3) X ((X+2)*X) amount,?_⟩
  intro n κ mode D width tape positive fields
  let y := vertexSize D κ+width
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
  let controls := BinarySolverOuterControls.vertex n κ
  let stack := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let before := PaidVertexAmplification.runWithStreamedSampleRestoration D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachinePriceSums D width (round mode) controls.draws controls.extra
    controls.confidence plan 0 0 tape
  have priorPaid (bits : Bits) : (stack bits).1.2+(stack bits).2 ≤ amount.eval y := by
    have total := (rowPaid κ mode D bits).2.trans
      (Nat.add_le_add_right (originalPaid κ mode D bits) (q.eval (vertexSize D κ)))
    change controls.paid+((stack bits).1.2+(stack bits).2) ≤ p.eval (vertexSize D κ)+q.eval (vertexSize D κ) at total
    apply (Nat.le_trans _ (eval_mono amount (Nat.le_add_right (vertexSize D κ) width)))
    change (stack bits).1.2+(stack bits).2 ≤ (p+q).eval (vertexSize D κ)
    rw [eval_add]
    omega
  obtain ⟨fees,work⟩ := PaidVertexAmplification.runWithMachinePriceSums_paid_of_paid
    D (round mode) controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => accounted mode T input bits seen) priorPaid positive fields
  have hn : n ≤ y := by dsimp only [y,vertexSize]; omega
  have hκ : κ ≤ y := by dsimp only [y,vertexSize]; omega
  have hw : ChargedVertexModes.priceWidth D ≤ y := by dsimp only [y,vertexSize]; omega
  have rows : ChargedPhysicalVertexSolver.rowsCount plan ≤ 4*y+3 := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le D).trans
    apply (PhysicalSolverCostEnvelope.rowLimit_le D (ChargedVertexModes.priceWidth_bounds D)).trans
    unfold PhysicalSolverCostEnvelope.rowEnvelope
    omega
  have extra : controls.extra ≤ (y+2)*y := by
    simp only [controls,BinarySolverOuterControls.vertex_extra]
    exact (exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hκ)
  have width_le : width ≤ y := Nat.le_add_left width (vertexSize D κ)
  have allowance := PaidVertexAmplification.scoredRestorationBudget_mono hn rows width_le extra
    (le_rfl : amount.eval y ≤ amount.eval y)
  change after.1.2 ≤ before.1.2+_ at fees
  change after.2 ≤ before.2+_+_ at work
  have total : after.1.2+after.2 ≤ before.1.2+before.2+
      PaidVertexAmplification.scoredRestorationBudget n (ChargedPhysicalVertexSolver.rowsCount plan)
        width controls.extra (amount.eval y) := by
    unfold PaidVertexAmplification.scoredRestorationBudget
    omega
  simp only [PaidVertexAmplification.scoredRestorationBudget_eval,eval_X,eval_mul,eval_add,eval_ofNat]
  change controls.paid+(after.1.2+after.2) ≤ controls.paid+(before.1.2+before.2)+
    PaidVertexAmplification.scoredRestorationBudget y (4*y+3) y ((y+2)*y) (amount.eval y)
  have bounded := total.trans (Nat.add_le_add_left allowance _)
  simpa only [Nat.add_assoc] using Nat.add_le_add_left bounded controls.paid

def vertexWithMachineSampleOrder (round : Runner) {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (width : ℕ) (plan : PhysicalCoverReader.Plan n) (tape : Bits) :
    Read (Result n) :=
  let controls := BinarySolverOuterControls.vertex n κ
  let r := PaidVertexAmplification.runWithMachinePricesAndComparisons D width (round mode) controls.draws
    controls.extra controls.confidence plan 0 0 tape
  (r.1.1,controls.paid+(r.1.2+r.2))

set_option maxHeartbeats 1400000 in
theorem vertexWithMachineSampleOrder_refines (round : Runner) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let before := vertexWithMachinePriceSums round κ mode D width plan tape
    let after := vertexWithMachineSampleOrder round κ mode D width plan tape
    after.1.map Result.observe = before.1.map Result.observe ∧
    after.2 ≤ before.2+PaidVertexAmplification.machineSampleComparisonBudget n width
      (BinarySolverOuterControls.vertex n κ).extra before.2 := by
  let controls := BinarySolverOuterControls.vertex n κ
  let before := PaidVertexAmplification.runWithMachinePriceSums D width (round mode) controls.draws
    controls.extra controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachinePricesAndComparisons D width (round mode) controls.draws
    controls.extra controls.confidence plan 0 0 tape
  have same : after.1.1.map Result.observe = before.1.1.map Result.observe :=
    PaidVertexAmplification.runWithMachinePricesAndComparisons_observe D (round mode) controls.draws
      controls.extra controls.confidence plan 0 0 tape positive fields
  obtain ⟨fee,work⟩ := PaidVertexAmplification.runWithMachinePricesAndComparisons_paid D (round mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
  change after.1.2 ≤ before.1.2 at fee
  change after.2 ≤ before.2+PaidVertexAmplification.machineSampleComparisonBudget n width controls.extra before.1.2 at work
  let prior := controls.paid+(before.1.2+before.2)
  have included : before.1.2 ≤ prior := by dsimp only [prior]; omega
  have allowance := PaidVertexAmplification.machineSampleComparisonBudget_mono
    (le_rfl : n ≤ n) (le_rfl : width ≤ width) (le_rfl : controls.extra ≤ controls.extra) included
  change (after.1.1.map Result.observe = before.1.1.map Result.observe) ∧
    controls.paid+(after.1.2+after.2) ≤ prior+PaidVertexAmplification.machineSampleComparisonBudget n width controls.extra prior
  exact ⟨same,by dsimp only [prior] at allowance ⊢; omega⟩

private def coverRowsUsing (controls : BinarySolverOuterControls.Controls) (round : Runner)
    {n width : ℕ} (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    Read (Result n) :=
  let chosen := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons D (round mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
  (chosen.1.1,controls.paid+(chosen.1.2+chosen.2))

/-- Use the framed comparison both within a cover and across the samples. -/
def vertexWithMachineCoverRows (round : Runner) {n width : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    Read (Result n) :=
  coverRowsUsing (BinarySolverOuterControls.vertex n κ) round mode D plan tape positive fields

theorem vertexWithAddressedFrames_polynomial (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n) (tape : Bits),
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1
    (vertexWithAddressedFrames round κ mode D plan tape).2 ≤ p.eval (vertexSize D κ) := by
  obtain ⟨p,base⟩ := vertexWithRounding_paid round accounted bounded
  obtain ⟨q,addressed⟩ := vertexWithAddressedFrames_refines round accounted bounded
  exact ⟨p+q,fun κ mode D tape => by
    rw [eval_add]
    exact (addressed κ mode D tape).2.trans (Nat.add_le_add_right (base κ mode D tape) _)⟩

set_option maxHeartbeats 1400000 in
theorem vertexWithMachineCoverRows_refines (round : Runner) {n width B : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width)
    (accounted : Runner.Accounted round)
    (paid : ∀ bits, (vertexWithAddressedFrames round κ mode D plan bits).2 ≤ B) :
    let before := vertexWithMachineSampleOrder round κ mode D width plan tape
    let after := vertexWithMachineCoverRows round κ mode D plan tape positive fields
    after.1.map Result.observe = before.1.map Result.observe ∧
    after.2 ≤ before.2+PaidVertexAmplification.machineCoverRowsAndComparisonsBudget n width
      (ChargedPhysicalVertexSolver.rowsCount plan) ((BinarySolverOuterControls.vertex n κ).extra+1) B := by
  let controls := BinarySolverOuterControls.vertex n κ
  let stack := PaidVertexAmplification.runWithPlanAddressedStackWork D (round mode) controls.draws controls.extra
    controls.confidence plan 0 0
  let before := PaidVertexAmplification.runWithMachinePricesAndComparisons D width (round mode) controls.draws
    controls.extra controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons D (round mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
  have earlier (bits : Bits) : (stack bits).1.2+(stack bits).2 ≤ B := by
    have bound := paid bits
    change controls.paid+((stack bits).1.2+(stack bits).2) ≤ B at bound
    exact (Nat.le_add_left _ _).trans bound
  have equal : after.1.1.map Result.observe = before.1.1.map Result.observe :=
    PaidVertexAmplification.runWithMachineCoverRowsAndComparisons_observe_of_paid D (round mode)
      controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
      (fun T input bits _ seen => accounted mode T input bits seen) earlier
  have work := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons_paid D (round mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
    (fun T input bits _ seen => accounted mode T input bits seen) earlier
  change after.1.2+after.2 ≤ _ at work
  change (_ = _) ∧ controls.paid+(after.1.2+after.2) ≤ controls.paid+(before.1.2+before.2)+
    PaidVertexAmplification.machineCoverRowsAndComparisonsBudget n width
      (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B
  exact ⟨equal,by omega⟩

/-- Feed the addressed draw-count program into the row and sample amplifier. -/
def vertexWithMachineCoverDraws (round : Runner) {n width : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    Read (Result n) :=
  coverRowsUsing (BinarySolverOuterControls.vertexWithMachineDraws n κ) round mode D plan tape positive fields

set_option maxRecDepth 4096 in
set_option maxHeartbeats 850000 in
private theorem coverRowsUsing_refines (round : Runner) {n width cap : ℕ} (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width)
    {prev next : BinarySolverOuterControls.Controls}
    (draw : next.draws = prev.draws) (extra : next.extra = prev.extra)
    (confidence : next.confidence = prev.confidence) (paid : next.paid ≤ prev.paid+cap) :
    let previous := coverRowsUsing prev round mode D plan tape positive fields
    let current := coverRowsUsing next round mode D plan tape positive fields
    current.1 = previous.1 ∧ current.2 ≤ previous.2+cap := by
  let chosen :=
    PaidVertexAmplification.runWithMachineCoverRowsAndComparisons D (round mode)
      prev.draws prev.extra prev.confidence plan 0 0 tape positive fields
  simp only [coverRowsUsing,draw,extra,confidence,true_and]
  change next.paid+(chosen.1.2+chosen.2) ≤ prev.paid+(chosen.1.2+chosen.2)+cap
  exact (Nat.add_le_add_right paid (chosen.1.2+chosen.2)).trans_eq (Nat.add_right_comm _ _ _)

attribute [local irreducible] BinarySolverOuterControls.vertexWithMachineDraws

theorem vertexWithMachineCoverDraws_refines (round : Runner) {n width : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let previous := vertexWithMachineCoverRows round κ mode D plan tape positive fields
    let current := vertexWithMachineCoverDraws round κ mode D plan tape positive fields
    current.1 = previous.1 ∧ current.2 ≤ previous.2+BinarySolverOuterControls.machineDrawsExtra n := by
  obtain ⟨draw,extra,confidence⟩ := BinarySolverOuterControls.vertexWithMachineDraws_values n κ
  unfold vertexWithMachineCoverRows vertexWithMachineCoverDraws
  exact coverRowsUsing_refines round mode D plan tape positive fields draw extra confidence
    (BinarySolverOuterControls.vertexWithMachineDraws_paid n κ)

/-- Use the fixed scalar arithmetic before the addressed row and sample run. -/
def vertexWithMachineCoverArithmetic (round : Runner) {n width : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : BinaryFractionalGuesses.Input n) (plan : PhysicalCoverReader.Plan n) (tape : Bits)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    Read (Result n) :=
  coverRowsUsing (BinarySolverOuterControls.vertexWithMachineArithmetic n κ) round mode D plan tape positive fields

attribute [local irreducible] BinarySolverOuterControls.vertexWithMachineArithmetic in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem vertexWithMachineCoverArithmetic_refines (round : Runner) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let previous := vertexWithMachineCoverDraws round κ mode D plan tape positive fields
    let current := vertexWithMachineCoverArithmetic round κ mode D plan tape positive fields
    current.1 = previous.1 ∧ current.2 ≤ previous.2+BinarySolverOuterControls.machineArithmeticExtra n κ := by
  obtain ⟨draw,extra,confidence,paid⟩ := BinarySolverOuterControls.vertexWithMachineArithmetic_refines n κ
  unfold vertexWithMachineCoverDraws vertexWithMachineCoverArithmetic
  exact coverRowsUsing_refines round mode D plan tape positive fields draw extra confidence paid


/-- Use the addressed width clamp for the decoded vertex plan. -/
def vertexWithClampedSetup (round : Runner) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) : Read (Result n) :=
  coverRowsUsing (MachineSolverClampedControls.vertex n κ) round mode D plan tape positive fields

private theorem coverRowsUsing_addFee (control : BinarySolverOuterControls.Controls) (fee : ℕ)
    (round : Runner) {n width : ℕ}
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let old := coverRowsUsing control round mode D plan tape positive fields
    let reached := coverRowsUsing {control with paid := control.paid+fee} round mode D plan tape positive fields
    reached.1 = old.1 ∧ reached.2 = old.2+fee := by
  simp only [coverRowsUsing,true_and]
  exact Nat.add_right_comm _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem vertexWithClampedSetup_spec (round : Runner) {n width : ℕ} (κ : ℕ)
    (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (plan : PhysicalCoverReader.Plan n) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, StoredBounded (BinaryFractionalRows.get D.costs i) width) :
    let old := vertexWithMachineCoverArithmetic round κ mode D plan tape positive fields
    let reached := vertexWithClampedSetup round κ mode D plan tape positive fields
    reached.1 = old.1 ∧ reached.2 = old.2+(MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2 := by
  simpa only [vertexWithClampedSetup,vertexWithMachineCoverArithmetic,MachineSolverClampedControls.vertex_value] using
    coverRowsUsing_addFee (BinarySolverOuterControls.vertexWithMachineArithmetic n κ)
      (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2 round mode D plan tape positive fields

end DirectedFlowCutGap.AddressedPlanAmplification
