import DirectedFlowCutGap.AddressedPlanAmplification
import DirectedFlowCutGap.PaidFramedEdgeCost

/-! Run the addressed vertex rounding through the existing edge gadget,
line-plan sampling, and original edge-mask pullback. -/
namespace DirectedFlowCutGap.AddressedEdgeAmplification

open BinaryArithmetic BinaryRational RawNonnegativeRational Polynomial
open EncodedEdgeLineInput EncodedVertexAmplification PhysicalSolverCostEnvelope
open PhysicalCoverAccess (Read)
open AddressedVertexRounding (Runner)
open PhysicalAmplifiedEdgeSolver (EdgeResult model)
open PhysicalIntegerRoundingCost (eval_mono)
open PhysicalBinaryEdgeCost (roundPolynomial widthPolynomial)
open PhysicalAmplifiedBinaryEdge (lineWithCost line_value)
open BinaryEdgeProjection (outputBudget outputControlBudget)
open PaidDirectEdgeWire (roundUsing roundUsing_paid roundUsingWithControl roundUsingWithControl_paid
  roundControlBudget roundControlBudget_eval roundControlBudget_mono row_fits)

private theorem round_observe {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (PaidDirectEdgeWire.round D mode T r tape).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (EncodedEdgeSolver.round D (model mode) r) tape := by
  have same := congrFun (congrFun (congrFun (PaidDirectEdgeWire.round_value D mode) T) r) tape
  rw [same]
  exact PhysicalAmplifiedBinaryEdge.round_observe D mode T r tape

def edgeWithRounding (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithControl round κ D mode line plan tape

def edgeWithPlan {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) : Read (EdgeResult n) :=
  edgeWithRounding AddressedVertexRounding.run κ D mode line plan tape

theorem edgeWithRounding_observe (round : Runner) (sound : Runner.Sound round) {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let line := (lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    (edgeWithRounding round κ D mode line plan tape).1.map EdgeResult.observe =
      (PaidDirectEdgeWire.run κ D mode tape).1.map EdgeResult.observe := by
  dsimp only
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  let newer := roundUsing round D mode
  let before := roundUsing PaidVertexRounding.runner D mode
  have sameNew : ∀ T input bits, (newer T input bits).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (EncodedEdgeSolver.round D (model mode) input) bits := by
    intro T input bits
    exact (PaidDirectEdgeWire.roundUsing_observe round sound
      D mode T input bits).trans (round_observe D mode T input bits)
  have sameOld : ∀ T input bits, (before T input bits).1.map PhysicalIntegerRounding.Result.observe =
      LiteralTapeComposition.execute T (EncodedEdgeSolver.round D (model mode) input) bits :=
    round_observe D mode
  have chosen := AddressedPlanAmplification.canonical_plan_congr line newer before
    (EncodedEdgeSolver.round D (model mode)) controls.draws controls.extra controls.confidence tape sameNew sameOld
  have observed := congrArg (Option.map (fun (out,rest) => ((BinaryEdgeProjection.output D out).1,rest))) chosen
  have old := (PaidDirectEdgeWire.continueWithPlan_comparison κ D mode tape).1
  have kept :
      (edgeWithRounding round κ D mode line plan tape).1.map EdgeResult.observe =
        (PaidDirectEdgeWire.continueWithPlanUsing PaidVertexRounding.runner κ D mode line plan tape).1.map EdgeResult.observe := by
    rw [edgeWithRounding,PaidDirectEdgeWire.continueWithPlanWithControl_value,
      PaidDirectEdgeWire.continueWithPlanUsing_observe,PaidDirectEdgeWire.continueWithPlanUsing_observe]
    exact observed
  rw [PaidDirectEdgeWire.continueWithPlanUsing_reference] at kept
  exact kept.trans old

attribute [local irreducible] lineWithCost BinaryFractionalGuesses.solveInput
  PaidVertexAmplification.runWithPlanFrameStackWork PaidDirectEdgeWire.roundUsing

set_option maxHeartbeats 2300000 in
theorem edgeWithRounding_paid (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      (edgeWithRounding round κ D mode line plan tape).2 ≤ p.eval (n+D.demands.length+B+κ) := by
  obtain ⟨q,hq⟩ := bounded
  let rowWork := roundPolynomial q+(roundControlBudget X+BinaryEdgeGadget.controlBudget X widthPolynomial)
  obtain ⟨p,hp⟩ := PaidVertexAmplification.frame_stack_polynomial_on_rows rowWork
  let line : Polynomial ℕ := X*2+X^2
  let costs := line+X+line*(2*X)+1
  let sourceSize := 2*(costs+line*line+X*(line+line))+3*(line+line+X)+3
  let vertices := BinaryEdgeGadget.dimension (X : Polynomial ℕ)
  let exponent : Polynomial ℕ := (X+2)*X+1
  let pad := X+line+(costs+1)+sourceSize+vertices+exponent+drawPolynomial vertices
  refine ⟨p.comp pad+outputBudget X+outputControlBudget X+BinarySolverOuterControls.budget X X,?_⟩
  intro n B κ D mode tape positive fits
  let y := n+D.demands.length+B+κ
  let x := pad.eval y
  let z := trialEnvelope.eval x+x
  let binary := (lineWithCost D).1
  let W := ChargedVertexModes.priceWidth binary
  let e := confidenceExponent n κ
  let draw := EncodedEdgeSolver.drawBound n
  let T := ChargedPhysicalVertexSolver.trialLimit (BinaryFractionalGuesses.decodeInput binary) draw e (e+1)
  let cover := BinaryFractionalGuesses.solveInput binary
  let plan := PhysicalCoverReader.plan cover.1
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have yx : y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
  have xz : x ≤ z := Nat.le_add_left _ _
  have hline : lineSize n ≤ line.eval y := by
    simp only [line,eval_add,eval_mul,eval_ofNat,eval_X,lineSize,pow_two]
    gcongr
  have hs : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costs.eval y := by
    simp only [costs,eval_add,eval_mul,eval_ofNat,eval_X,eval_one,PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have hl : lineSize n ≤ x := by
    apply hline.trans
    simp only [x,pad,eval_add,eval_X]
    omega
  have store := PhysicalEdgeSolver.line_size_le D positive fits
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize binary.costs binary.demands ≤ _ at store
  have hW : W ≤ x := by
    have lim := store.trans hs
    unfold OriginalStoreInitial.inputSize at lim
    simp only [x,pad,eval_add,eval_one,W,ChargedVertexModes.priceWidth,eval_X]
    omega
  have he : e+1 ≤ x := by
    have h := Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
    have next : exponent.eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    simp only [exponent,eval_add,eval_mul,eval_ofNat,eval_X,eval_one] at next
    exact h.trans next
  have dim : BinaryEdgeGadget.dimension n ≤ vertices.eval y := by
    simp only [vertices,BinaryEdgeGadget.dimension,eval_add,eval_mul,eval_ofNat,eval_X]
    gcongr
  have vsize : BinaryEdgeGadget.dimension n ≤ z := by
    apply dim.trans
    simp only [x,z,pad,eval_add,eval_X]
    omega
  have draws : draw ≤ x := by
    have h : (drawPolynomial vertices).eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    rw [drawPolynomial_eval] at h
    apply le_trans ?_ h
    have hdim : 2*n*(Nat.log2 n+4) ≤ vertices.eval y :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) 4)).trans dim
    unfold draw EncodedEdgeSolver.drawBound roundDrawBound EncodedUniformRounding.drawBound
    gcongr
  have source : (PhysicalSourceDispatch.input binary).length ≤ x := by
    have h : sourceSize.eval y ≤ x := by simp only [x,pad,eval_add,eval_X]; omega
    apply le_trans ?_ h
    change (PhysicalSourceDispatch.input (lineWithCost D).1).length ≤ _
    rw [line_value]
    apply (PhysicalSourceSizeBounds.line_source_size_le D positive fits).trans
    simp only [PhysicalSourceSizeBounds.lineSourceSizeBound,PhysicalSourceSizeBounds.sourceSizeBound,sourceSize,
      eval_add,eval_mul,eval_ofNat,eval_X]
    gcongr
  have eBound : e ≤ x := (Nat.le_succ _).trans he
  have good := ChargedVertexModes.priceWidth_bounds binary
  have trials : T ≤ z :=
    (trialLimit_le binary draw e (e+1) hl hW draws eBound he good).trans (Nat.le_add_right _ _)
  have rounds : ∀ rows, plan=.covers rows → ∀ row ∈ rows, ∀ bits,
      (roundUsingWithControl round D mode T
        (EncodedVertexSolver.roundingInput (BinaryFractionalGuesses.decodeInput binary) row) bits).2
        ≤ rowWork.eval z := by
    intro rows stored row mem bits
    let b := widthPolynomial.eval z
    have bsize : b=z+1+PhysicalSourceDispatch.instructionPolynomial.eval z := by
      simp only [b,widthPolynomial,eval_add,eval_X,eval_one]
    have H := eval_mono PhysicalSourceDispatch.instructionPolynomial (source.trans xz)
    have orig : B ≤ z := (hb.trans yx).trans xz
    have field := PhysicalCoverWidthEnvelope.rows_width binary rows stored row mem
    have actual : BinaryEdgeGadget.InputFits (roundingInput D row) b :=
      row_fits D row (fun i => Code.bounded_mono (field i) (by omega))
        (fun u v => ⟨(fits u v).1.trans (by omega),(fits u v).2.trans (by omega)⟩)
    let input := EncodedVertexSolver.roundingInput (BinaryFractionalGuesses.decodeInput binary) row
    have nLe := (hn.trans yx).trans xz
    have original := roundUsing_paid round q hq D mode vsize nLe trials input bits actual le_rfl
    have controlled := roundUsingWithControl_paid round D mode T input bits actual
    have added := Nat.add_le_add (roundControlBudget_mono nLe) (BinaryEdgeGadget.controlBudget_mono nLe (le_refl b))
    simp only [rowWork,eval_add,eval_X,roundControlBudget_eval,BinaryEdgeGadget.controlBudget_eval]
    exact controlled.trans (Nat.add_le_add original added)
  have work := hp binary (roundUsingWithControl round D mode) draw e (e+1) plan 0 0 tape
    hl hW draws eBound he (ChargedVertexModes.priceWidth_positive binary) good
    (ChargedPhysicalVertexSolver.rowsCount_le binary) rounds
    (fun T input bits _ seen => PaidDirectEdgeWire.roundUsingWithControl_result_paid round
      (fun mode trials D bits _ ok => accounted mode trials D bits ok)
      D mode T input bits seen)
  have liftOutput : outputBudget n ≤ (outputBudget (X : Polynomial ℕ)).eval y := by
    simp only [outputBudget,BinaryEdgeProjection.readbackBudget,BinaryLineLabels.budget_eval,
      eval_add,eval_mul,eval_ofNat,eval_X,eval_pow]
    unfold BinaryLineLabels.budget
    gcongr
  have liftControl : outputControlBudget n ≤ (outputControlBudget (X : Polynomial ℕ)).eval y := by
    simp only [BinaryEdgeProjection.outputControlBudget_eval,eval_X]
    unfold outputControlBudget BinaryEdgeProjection.gridControlBudget BinaryLineLabels.labelControlBudget
      BinaryArrayBatch.childCeiling BinaryVectorAccess.budget
    dsimp only
    gcongr
  have meter := (BinarySolverOuterControls.edge_paid n κ).trans (BinarySolverOuterControls.budget_mono hn hk)
  have total := PaidDirectEdgeWire.continueWithPlanWithControl_paid round κ D mode binary plan tape
  dsimp only at total
  rw [BinarySolverOuterControls.edge_draws,BinarySolverOuterControls.edge_extra,BinarySolverOuterControls.edge_confidence] at total
  change (PaidDirectEdgeWire.continueWithPlanWithControl round κ D mode binary plan tape).2 ≤ _
  apply total.trans
  simp only [eval_add,eval_comp,BinarySolverOuterControls.budget_eval,eval_X]
  let outer := BinarySolverOuterControls.budget y y
  let projection := (outputBudget (X : Polynomial ℕ)).eval y
  let control := (outputControlBudget (X : Polynomial ℕ)).eval y
  change _ ≤ ((p.eval x+projection)+control)+outer
  have arrange (a b c d : ℕ) : ((a+b)+c)+d = ((b+c)+d)+a := by omega
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add meter work) liftOutput) liftControl).trans_eq
    (arrange outer (p.eval x) projection control)

theorem edge_observe {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let line := (lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    (edgeWithPlan κ D mode line plan tape).1.map EdgeResult.observe =
      (PaidDirectEdgeWire.run κ D mode tape).1.map EdgeResult.observe :=
  edgeWithRounding_observe AddressedVertexRounding.run AddressedVertexRounding.run_observe κ D mode tape

theorem edge_paid : ∃ p : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      (edgeWithPlan κ D mode line plan tape).2 ≤ p.eval (n+D.demands.length+B+κ) :=
  edgeWithRounding_paid AddressedVertexRounding.run AddressedVertexRounding.result_paid AddressedVertexRounding.polynomial_bound

/-- Use the addressed row codec while sampling the original edge line cover. -/
def edgeWithAddressedFrames (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan tape

set_option maxHeartbeats 1200000 in
theorem edgeWithAddressedFrames_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ q : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithRounding round κ D mode line plan tape
      let actual := edgeWithAddressedFrames round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+q.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, paid⟩ := edgeWithRounding_paid round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let costPoly := linePoly+X+linePoly*(2*X)+1
  let rowPoly := 2*(costPoly+1)+2*linePoly+3
  refine ⟨((X+2)*X+1)*BinaryRowFrameCodec.runBudget linePoly rowPoly p, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) : (PaidDirectEdgeWire.continueWithPlanWithControl round κ D mode line plan bits).2 ≤ p.eval y :=
    paid κ D mode bits positive fields
  have compared := PaidDirectEdgeWire.continueWithPlanWithAddressedFrames_refines
    round κ D mode line plan tape (fun mode T data bits _ seen => accounted mode T data bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have store := PhysicalEdgeSolver.line_size_le D positive fields
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize line.costs line.demands ≤ _ at store
  have cost : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costPoly.eval y := by
    simp only [costPoly, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have fieldWidth : ChargedVertexModes.priceWidth line ≤ costPoly.eval y+1 := by
    have bound := store.trans cost
    unfold OriginalStoreInitial.inputSize at bound
    unfold ChargedVertexModes.priceWidth
    omega
  have count : ChargedPhysicalVertexSolver.rowsCount plan ≤ rowPoly.eval y := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le line).trans
    apply (rowLimit_le line (ChargedVertexModes.priceWidth_bounds line)).trans
    simp only [rowEnvelope, rowPoly, eval_add, eval_mul, eval_ofNat, eval_one]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  simp only [edgeWithAddressedFrames, edgeWithRounding, eval_mul, eval_add, eval_X, eval_one, eval_ofNat,
    BinaryRowFrameCodec.runBudget_eval]
  have rows := BinaryRowFrameCodec.runBudget_mono dimension count (le_rfl : p.eval y ≤ p.eval y)
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left (Nat.mul_le_mul extra rows) _)⟩

def edgeWithAddressedSampleFrames (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithSampleFrames round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithAddressedSampleFrames_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithAddressedFrames round κ D mode line plan tape
      let actual := edgeWithAddressedSampleFrames round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let amount := p+q
  refine ⟨AddressedSampleFrameCodec.budget linePoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithSampleFrames_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := AddressedSampleFrameCodec.budget_mono dimension extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithAddressedSampleFrames, edgeWithAddressedFrames, AddressedSampleFrameCodec.budget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithDirectSampleStorage (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithDirectSampleStorage round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithDirectSampleStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithAddressedSampleFrames round κ D mode line plan tape
      let actual := edgeWithDirectSampleStorage round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let amount := p+q
  refine ⟨PaidVertexAmplification.directSampleStorageBudget linePoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithDirectSampleStorage_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := PaidVertexAmplification.directSampleStorageBudget_mono dimension extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithDirectSampleStorage, edgeWithAddressedSampleFrames, PaidVertexAmplification.directSampleStorageBudget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithLiveSampleStorage (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithLiveSampleStorage round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithLiveSampleStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithAddressedSampleFrames round κ D mode line plan tape
      let actual := edgeWithLiveSampleStorage round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let amount := p+q
  refine ⟨PaidVertexAmplification.liveSampleStorageBudget linePoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithLiveSampleStorage_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := PaidVertexAmplification.liveSampleStorageBudget_mono dimension extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithLiveSampleStorage, edgeWithAddressedSampleFrames, PaidVertexAmplification.liveSampleStorageBudget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithSharedLiveStorage (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithSharedLiveStorage round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithSharedLiveStorage_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithLiveSampleStorage round κ D mode line plan tape
      let actual := edgeWithSharedLiveStorage round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let costPoly := linePoly+X+linePoly*(2*X)+1
  let rowPoly := 2*(costPoly+1)+2*linePoly+3
  let amount := p+q
  refine ⟨PaidVertexAmplification.sharedLiveStorageBudget linePoly rowPoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithSharedLiveStorage_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have store := PhysicalEdgeSolver.line_size_le D positive fields
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize line.costs line.demands ≤ _ at store
  have cost : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costPoly.eval y := by
    simp only [costPoly, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have fieldWidth : ChargedVertexModes.priceWidth line ≤ costPoly.eval y+1 := by
    have bound := store.trans cost
    unfold OriginalStoreInitial.inputSize at bound
    unfold ChargedVertexModes.priceWidth
    omega
  have count : ChargedPhysicalVertexSolver.rowsCount plan ≤ rowPoly.eval y := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le line).trans
    apply (rowLimit_le line (ChargedVertexModes.priceWidth_bounds line)).trans
    simp only [rowEnvelope, rowPoly, eval_add, eval_mul, eval_ofNat, eval_one]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := PaidVertexAmplification.sharedLiveStorageBudget_mono dimension count extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithSharedLiveStorage, edgeWithLiveSampleStorage, PaidVertexAmplification.sharedLiveStorageBudget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithChargedSampleReadback (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithChargedSampleReadback round κ D mode line plan tape

theorem edgeWithChargedSampleReadback_refines (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    let prior := edgeWithSharedLiveStorage round κ D mode line plan tape
    let actual := edgeWithChargedSampleReadback round κ D mode line plan tape
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+AddressedPlanAmplification.sampleReadbackEnvelope.eval (n+κ) := by
  have compared := PaidDirectEdgeWire.continueWithPlanWithChargedSampleReadback_refines round κ D mode line plan tape
  have bound := AddressedPlanAmplification.sampleReadbackEnvelope_le (n := n) (κ := κ)
    (Nat.le_add_right n κ) (Nat.le_add_left κ n)
  simp only [← BinarySolverOuterControls.edge_extra n κ] at bound
  exact ⟨compared.1,compared.2.trans (Nat.add_le_add_left bound _)⟩

def edgeWithFixedSampleLookup (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithFixedSampleLookup round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithFixedSampleLookup_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithChargedSampleReadback round κ D mode line plan tape
      let actual := edgeWithFixedSampleLookup round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let costPoly := linePoly+X+linePoly*(2*X)+1
  let rowPoly := 2*(costPoly+1)+2*linePoly+3
  let amount := p+q
  refine ⟨PaidVertexAmplification.fixedSampleLookupBudget linePoly rowPoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithFixedSampleLookup_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have store := PhysicalEdgeSolver.line_size_le D positive fields
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize line.costs line.demands ≤ _ at store
  have cost : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costPoly.eval y := by
    simp only [costPoly, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have fieldWidth : ChargedVertexModes.priceWidth line ≤ costPoly.eval y+1 := by
    have bound := store.trans cost
    unfold OriginalStoreInitial.inputSize at bound
    unfold ChargedVertexModes.priceWidth
    omega
  have count : ChargedPhysicalVertexSolver.rowsCount plan ≤ rowPoly.eval y := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le line).trans
    apply (rowLimit_le line (ChargedVertexModes.priceWidth_bounds line)).trans
    simp only [rowEnvelope, rowPoly, eval_add, eval_mul, eval_ofNat, eval_one]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := PaidVertexAmplification.fixedSampleLookupBudget_mono dimension count extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithFixedSampleLookup, edgeWithChargedSampleReadback, PaidVertexAmplification.fixedSampleLookupBudget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithStreamedSampleRestoration (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithStreamedSampleRestoration round κ D mode line plan tape

set_option maxHeartbeats 1350000 in
theorem edgeWithStreamedSampleRestoration_refines (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      let prior := edgeWithChargedSampleReadback round κ D mode line plan tape
      let actual := edgeWithStreamedSampleRestoration round κ D mode line plan tape
      actual.1 = prior.1 ∧ actual.2 ≤ prior.2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p, basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q, rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let costPoly := linePoly+X+linePoly*(2*X)+1
  let rowPoly := 2*(costPoly+1)+2*linePoly+3
  let amount := p+q
  refine ⟨PaidVertexAmplification.streamedSampleRestorationBudget linePoly rowPoly ((X+2)*X+1) amount, ?_⟩
  intro n B κ D mode tape positive fields
  let y := n+D.demands.length+B+κ
  let line := (lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithStreamedSampleRestoration_refines
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly, eval_add, eval_mul, eval_X, eval_ofNat, lineSize, pow_two]
    gcongr
  have store := PhysicalEdgeSolver.line_size_le D positive fields
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize line.costs line.demands ≤ _ at store
  have cost : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costPoly.eval y := by
    simp only [costPoly, eval_add, eval_mul, eval_ofNat, eval_X, eval_one, PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have fieldWidth : ChargedVertexModes.priceWidth line ≤ costPoly.eval y+1 := by
    have bound := store.trans cost
    unfold OriginalStoreInitial.inputSize at bound
    unfold ChargedVertexModes.priceWidth
    omega
  have count : ChargedPhysicalVertexSolver.rowsCount plan ≤ rowPoly.eval y := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le line).trans
    apply (rowLimit_le line (ChargedVertexModes.priceWidth_bounds line)).trans
    simp only [rowEnvelope, rowPoly, eval_add, eval_mul, eval_ofNat, eval_one]
    gcongr
  have extra : controls.extra+1 ≤ (y+2)*y+1 := by
    simp only [controls, BinarySolverOuterControls.edge_extra]
    exact Nat.add_le_add_right ((exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)) 1
  have small := PaidVertexAmplification.streamedSampleRestorationBudget_mono dimension count extra (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithStreamedSampleRestoration, edgeWithChargedSampleReadback, PaidVertexAmplification.streamedSampleRestorationBudget_eval,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  exact ⟨compared.1, compared.2.trans (Nat.add_le_add_left small _)⟩

def edgeWithMachinePriceSums (round : Runner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n)) (width : ℕ)
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  PaidDirectEdgeWire.continueWithPlanWithMachinePriceSums round κ D mode line width plan tape

theorem edgeWithMachinePriceSums_observe (round : Runner) {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    (edgeWithMachinePriceSums round κ D mode line width plan tape).1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      (edgeWithStreamedSampleRestoration round κ D mode line plan tape).1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe :=
  PaidDirectEdgeWire.continueWithPlanWithMachinePriceSums_observe round κ D mode line plan tape positive fields

set_option maxHeartbeats 2000000 in
theorem edgeWithMachinePriceSums_work_le (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ r : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
    let line := (lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    (∀ i, StoredBounded (BinaryFractionalRows.get line.costs i) B) →
    (edgeWithMachinePriceSums round κ D mode line B plan tape).2 ≤
      (edgeWithStreamedSampleRestoration round κ D mode line plan tape).2+r.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p,basePaid⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q,rowPaid⟩ := edgeWithAddressedFrames_refines round accounted bounded
  let linePoly : Polynomial ℕ := X*2+X^2
  let costPoly := linePoly+X+linePoly*(2*X)+1
  let rowPoly := 2*(costPoly+1)+2*linePoly+3
  let amount := p+q
  refine ⟨PaidVertexAmplification.scoredRestorationBudget linePoly rowPoly X ((X+2)*X) amount,?_⟩
  intro n B κ D mode tape positive fields line plan stored
  let y := n+D.demands.length+B+κ
  let controls := BinarySolverOuterControls.edge n κ
  have prior (bits : Bits) :
      (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ amount.eval y := by
    have rows := (rowPaid κ D mode bits positive fields).2
    have total := rows.trans (Nat.add_le_add_right (basePaid κ D mode bits positive fields) (q.eval y))
    change (PaidDirectEdgeWire.continueWithPlanWithAddressedFrames round κ D mode line plan bits).2 ≤ (p+q).eval y
    rwa [eval_add]
  have compared := PaidDirectEdgeWire.continueWithPlanWithMachinePriceSums_work_le
    round κ D mode line plan tape (fun m T input bits _ seen => accounted m T input bits seen) prior positive stored
  have hn : n ≤ y := by dsimp only [y]; omega
  have hd : D.demands.length ≤ y := by dsimp only [y]; omega
  have hb : B ≤ y := by dsimp only [y]; omega
  have hk : κ ≤ y := by dsimp only [y]; omega
  have dimension : lineSize n ≤ linePoly.eval y := by
    simp only [linePoly,eval_add,eval_mul,eval_X,eval_ofNat,lineSize,pow_two]
    gcongr
  have store := PhysicalEdgeSolver.line_size_le D positive fields
  rw [← line_value D] at store
  change OriginalStoreInitial.inputSize line.costs line.demands ≤ _ at store
  have cost : PhysicalEdgeSolver.lineInputSizeBound n D.demands.length B ≤ costPoly.eval y := by
    simp only [costPoly,eval_add,eval_mul,eval_ofNat,eval_X,eval_one,PhysicalEdgeSolver.lineInputSizeBound]
    gcongr
  have fieldWidth : ChargedVertexModes.priceWidth line ≤ costPoly.eval y+1 := by
    have bound := store.trans cost
    unfold OriginalStoreInitial.inputSize at bound
    unfold ChargedVertexModes.priceWidth
    omega
  have count : ChargedPhysicalVertexSolver.rowsCount plan ≤ rowPoly.eval y := by
    apply (ChargedPhysicalVertexSolver.rowsCount_le line).trans
    apply (rowLimit_le line (ChargedVertexModes.priceWidth_bounds line)).trans
    simp only [rowEnvelope,rowPoly,eval_add,eval_mul,eval_ofNat,eval_one]
    gcongr
  have extra : controls.extra ≤ (y+2)*y := by
    simp only [controls,BinarySolverOuterControls.edge_extra]
    exact (exponent_le n κ).trans (Nat.mul_le_mul (Nat.add_le_add_right hn 2) hk)
  have allowance := PaidVertexAmplification.scoredRestorationBudget_mono dimension count hb extra
    (le_rfl : amount.eval y ≤ amount.eval y)
  simp only [edgeWithMachinePriceSums,edgeWithStreamedSampleRestoration,
    PaidVertexAmplification.scoredRestorationBudget_eval,eval_mul,eval_add,eval_X,eval_ofNat]
  exact compared.trans (Nat.add_le_add_left allowance _)

theorem edgeWithAddressedFrames_polynomial (round : Runner) (accounted : Runner.Accounted round)
    (bounded : Runner.PolynomialWork round) : ∃ p : Polynomial ℕ, ∀ {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits), 1 ≤ B →
    (∀ u v : Fin n, D.costs[u.val][v.val].num.size ≤ B ∧ D.costs[u.val][v.val].den.size ≤ B) →
      let line := (lineWithCost D).1
      let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
      (edgeWithAddressedFrames round κ D mode line plan tape).2 ≤ p.eval (n+D.demands.length+B+κ) := by
  obtain ⟨p,base⟩ := edgeWithRounding_paid round accounted bounded
  obtain ⟨q,addressed⟩ := edgeWithAddressedFrames_refines round accounted bounded
  exact ⟨p+q,fun κ D mode tape positive fields => by
    rw [eval_add]
    exact (addressed κ D mode tape positive fields).2.trans
      (Nat.add_le_add_right (base κ D mode tape positive fields) _)⟩

end DirectedFlowCutGap.AddressedEdgeAmplification
