import DirectedFlowCutGap.MachineSolverClampedControls
import DirectedFlowCutGap.PaidVertexRounding
import DirectedFlowCutGap.PaidVertexAmplification
import DirectedFlowCutGap.FramedDirectEdgeWire

/-! Keep the incurred work across the original framed edge entry. Output,
failure, old successful charge fields, and the unread tape agree pointwise
with the existing direct edge entry. -/
namespace DirectedFlowCutGap.PaidDirectEdgeWire

open BinaryArithmetic EncodedEdgeLineInput
open RetainedGridState (Flags)
open PhysicalCoverAccess (Read)
open PhysicalAmplifiedEdgeSolver (EdgeResult)
open PhysicalIntegerRounding (Result)

abbrev VertexRunner := ∀ {m : ℕ}, ChargedVertexModes.Mode → PaidVertexSampling.Runner m

private def roundOnWithRunner (rounding : VertexRunner) {n : ℕ} {D : EncodedEdgeGadget.Input n}
    (graph : EncodedEdgeGadget.Prepared D × ℕ) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  let r := rounding mode T graph.1.data tape
  let setup := graph.2+prepared
  match r.1 with
  | none => ((none,setup+r.2),0)
  | some cut =>
      let output := BinaryEdgeProjection.pullbackWithControl graph.1 cut.mask
      ((some ⟨output.1.1,cut.suffix,setup+cut.paid+output.1.2⟩,setup+r.2+output.1.2),output.2)

private def roundOnUsing {n : ℕ} {D : EncodedEdgeGadget.Input n}
    (graph : EncodedEdgeGadget.Prepared D × ℕ) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  roundOnWithRunner PaidVertexRounding.runner graph prepared mode T tape

def roundOnWithControl {n : ℕ} (D : EncodedEdgeGadget.Input n) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  roundOnUsing (BinaryEdgeGadget.build D) prepared mode T tape

def roundOn {n : ℕ} (D : EncodedEdgeGadget.Input n) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) : Read (Result (lineSize n)) :=
  (roundOnWithControl D prepared mode T tape).1

theorem roundOn_control_paid {n : ℕ} (D : EncodedEdgeGadget.Input n) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) :
    (roundOnWithControl D prepared mode T tape).2 ≤
      BinaryEdgeProjection.pullbackControlBudget n (BinaryEdgeGadget.dimension n) := by
  let graph := BinaryEdgeGadget.build D
  unfold roundOnWithControl roundOnUsing roundOnWithRunner
  dsimp only
  cases (PaidVertexRounding.runner mode T graph.1.data tape).1 with
  | none => exact Nat.zero_le _
  | some cut =>
      exact (BinaryEdgeProjection.pullback_control_paid graph.1 cut.mask).trans
        (BinaryEdgeProjection.pullbackControlBudget_mono le_rfl (BinaryEdgeGadget.size_le D))

theorem roundOn_value {n : ℕ} (D : EncodedEdgeGadget.Input n) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) :
    (roundOn D prepared mode T tape).1=PhysicalAmplifiedBinaryEdge.roundOn D prepared mode T tape := by
  unfold roundOn roundOnWithControl roundOnUsing roundOnWithRunner PhysicalAmplifiedBinaryEdge.roundOn
  dsimp only
  rw [← PaidVertexRounding.runner_value]
  cases (PaidVertexRounding.runner mode T (BinaryEdgeGadget.build D).1.data tape).1 <;> rfl

theorem roundOn_paid {n : ℕ} (D : EncodedEdgeGadget.Input n) (prepared : ℕ)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (tape : Bits) :
    let g := BinaryEdgeGadget.build D
    (roundOn D prepared mode T tape).2 ≤ g.2+prepared+(PaidVertexRounding.runner mode T g.1.data tape).2+
      BinaryEdgeProjection.pullbackBudget n g.1.size := by
  let graph := BinaryEdgeGadget.build D
  let inner := PaidVertexRounding.runner mode T graph.1.data tape
  unfold roundOn roundOnWithControl roundOnUsing roundOnWithRunner
  dsimp only
  cases inner.1 with
  | none => exact Nat.le_add_right _ _
  | some cut => exact Nat.add_le_add_left (BinaryEdgeProjection.pullback_paid graph.1 cut.mask) _

def roundWithControl {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  let input := BinaryEdgeProjection.roundingInputWithControl D r.weights
  let result := roundOnWithControl input.1.1 input.1.2 mode T tape
  (result.1,input.2+result.2)

def round {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) : PaidVertexSampling.Runner (lineSize n) :=
  fun T r tape => (roundWithControl D mode T r tape).1

def roundUsing {n : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) : PaidVertexSampling.Runner (lineSize n) :=
  fun T r tape =>
    let input := BinaryEdgeProjection.roundingInput D r.weights
    (roundOnWithRunner rounding (BinaryEdgeGadget.build input.1) input.2 mode T tape).1

private theorem roundOn_observe {n : ℕ} {D : EncodedEdgeGadget.Input n} (rounding : VertexRunner)
    (graph : EncodedEdgeGadget.Prepared D × ℕ) (prepared : ℕ) (mode : ChargedVertexModes.Mode)
    (T : ℕ) (tape : Bits) :
    (roundOnWithRunner rounding graph prepared mode T tape).1.1.map Result.observe =
      ((rounding mode T graph.1.data tape).1.map Result.observe).map
        (fun (mask,rest) => ((BinaryEdgeProjection.pullbackWithControl graph.1 mask).1.1,rest)) := by
  unfold roundOnWithRunner
  dsimp only
  cases (rounding mode T graph.1.data tape).1 <;> rfl

theorem roundUsing_observe (rounding : VertexRunner)
    (same : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) tape,
      (rounding mode T input tape).1.map Result.observe = (PaidVertexRounding.runner mode T input tape).1.map Result.observe)
    {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundUsing rounding D mode T r tape).1.map Result.observe = (round D mode T r tape).1.map Result.observe := by
  let input := BinaryEdgeProjection.roundingInput D r.weights
  let graph := BinaryEdgeGadget.build input.1
  change (roundOnWithRunner rounding graph input.2 mode T tape).1.1.map Result.observe =
    (roundOnWithRunner PaidVertexRounding.runner graph input.2 mode T tape).1.1.map Result.observe
  rw [roundOn_observe,roundOn_observe,same]

theorem roundUsing_phase_paid (rounding : VertexRunner) {n : ℕ} (D : Input n)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    let input := BinaryEdgeProjection.roundingInput D r.weights
    let graph := BinaryEdgeGadget.build input.1
    (roundUsing rounding D mode T r tape).2 ≤ graph.2+input.2+(rounding mode T graph.1.data tape).2+
      BinaryEdgeProjection.pullbackBudget n graph.1.size := by
  dsimp only [roundUsing,roundOnWithRunner]
  split
  · exact Nat.le_add_right _ _
  · rename_i cut _
    exact Nat.add_le_add_left (BinaryEdgeProjection.pullback_paid _ cut.mask) _

attribute [local irreducible] BinaryEdgeGadget.build in
theorem roundUsing_result_paid (rounding : VertexRunner)
    (paid : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1=some cut → cut.paid ≤ (rounding mode T input bits).2)
    {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) {out : Result (lineSize n)}
    (reached : (roundUsing rounding D mode T r tape).1=some out) :
    out.paid ≤ (roundUsing rounding D mode T r tape).2 := by
  let input := BinaryEdgeProjection.roundingInput D r.weights
  let graph := BinaryEdgeGadget.build input.1
  let kept := rounding mode T graph.1.data tape
  unfold roundUsing roundOnWithRunner at reached ⊢
  dsimp only at reached ⊢
  cases ran : kept.1 with
  | none => simp only [input,graph,kept] at ran; simp only [ran,reduceCtorEq] at reached
  | some cut =>
    have work := paid mode T graph.1.data tape cut ran
    simp only [input,graph,kept] at ran
    simp only [ran,Option.some.injEq] at reached
    obtain rfl := reached
    exact Nat.add_le_add_right (Nat.add_le_add_left work _) _

def roundControlBudget {R : Type*} [Semiring R] (n : R) : R :=
  BinaryEdgeProjection.gridControlBudget n 4 (BinaryVectorAccess.budget (n*2+n*n))+
    BinaryEdgeProjection.pullbackControlBudget n (BinaryEdgeGadget.dimension n)

theorem round_control_paid {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundWithControl D mode T r tape).2 ≤ roundControlBudget n :=
  Nat.add_le_add (BinaryEdgeProjection.roundingInput_control_paid D r.weights) (roundOn_control_paid _ _ _ _ _)

def roundWithGadgetControl {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  let input := BinaryEdgeProjection.roundingInputWithControl D r.weights
  let graph := BinaryEdgeGadget.buildWithControl input.1.1
  let result := roundOnUsing graph.1 input.1.2 mode T tape
  (result.1,input.2+result.2+graph.2)

theorem roundWithGadgetControl_reference {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundWithGadgetControl D mode T r tape).1=round D mode T r tape := by
  simp only [roundWithGadgetControl,round,roundWithControl,roundOnWithControl,BinaryEdgeGadget.build_control_projection]

theorem roundWithGadget_control_paid {n b : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits)
    (fits : BinaryEdgeGadget.InputFits (roundingInput D r.weights) b) :
    (roundWithGadgetControl D mode T r tape).2 ≤ roundControlBudget n+BinaryEdgeGadget.controlBudget n b := by
  let input := BinaryEdgeProjection.roundingInputWithControl D r.weights
  have raw : input.1.1=roundingInput D r.weights := BinaryEdgeProjection.roundingInput_value D r.weights
  have paid := BinaryEdgeGadget.build_control_paid input.1.1 (raw ▸ fits)
  unfold roundWithGadgetControl
  dsimp only
  rw [BinaryEdgeGadget.build_control_projection]
  exact Nat.add_le_add (round_control_paid D mode T r tape) paid

private def roundControlParts {n : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (r : EncodedVertexSolver.RoundingInput (lineSize n))
    (tape : Bits) : Read (Result (lineSize n)) × ℕ :=
  let input := BinaryEdgeProjection.roundingInputWithControl D r.weights
  let graph := BinaryEdgeGadget.buildWithControl input.1.1
  let result := roundOnWithRunner rounding graph.1 input.1.2 mode T tape
  (result.1,input.2+result.2+graph.2)

private theorem roundControlParts_value {n : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundControlParts rounding D mode T r tape).1=roundUsing rounding D mode T r tape := by
  simp only [roundControlParts,roundUsing,BinaryEdgeProjection.roundingInput,BinaryEdgeGadget.build_control_projection]

def roundUsingWithControl {n : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) : PaidVertexSampling.Runner (lineSize n) :=
  fun T r tape =>
    let actual := roundControlParts rounding D mode T r tape
    (actual.1.1,actual.1.2+actual.2)

theorem roundUsingWithControl_value {n : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundUsingWithControl rounding D mode T r tape).1=(roundUsing rounding D mode T r tape).1 := by
  change (roundControlParts rounding D mode T r tape).1.1=(roundUsing rounding D mode T r tape).1
  exact congrArg Prod.fst (roundControlParts_value rounding D mode T r tape)

attribute [local irreducible] BinaryEdgeGadget.build in
theorem roundUsingWithControl_paid {n b : ℕ} (rounding : VertexRunner) (D : Input n)
    (mode : ChargedVertexModes.Mode) (T : ℕ) (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits)
    (fits : BinaryEdgeGadget.InputFits (roundingInput D r.weights) b) :
    (roundUsingWithControl rounding D mode T r tape).2 ≤
      (roundUsing rounding D mode T r tape).2+(roundControlBudget n+BinaryEdgeGadget.controlBudget n b) := by
  let input := BinaryEdgeProjection.roundingInputWithControl D r.weights
  let graph := BinaryEdgeGadget.build input.1.1
  let cut := roundOnWithRunner rounding graph input.1.2 mode T tape
  have values : input.1.1=roundingInput D r.weights := BinaryEdgeProjection.roundingInput_value D r.weights
  have graphPaid := BinaryEdgeGadget.build_control_paid input.1.1 (values ▸ fits)
  have pull : cut.2 ≤ BinaryEdgeProjection.pullbackControlBudget n (BinaryEdgeGadget.dimension n) := by
    unfold cut roundOnWithRunner
    dsimp only
    cases (rounding mode T graph.1.data tape).1 with
    | none => exact Nat.zero_le _
    | some out =>
      exact (BinaryEdgeProjection.pullback_control_paid graph.1 out.mask).trans
        (BinaryEdgeProjection.pullbackControlBudget_mono le_rfl (BinaryEdgeGadget.size_le _))
  unfold roundUsingWithControl
  dsimp only
  rw [roundControlParts_value]
  apply Nat.add_le_add_left
  unfold roundControlParts
  simp only [BinaryEdgeGadget.build_control_projection]
  exact Nat.add_le_add (Nat.add_le_add (BinaryEdgeProjection.roundingInput_control_paid D r.weights) pull) graphPaid

theorem roundUsingWithControl_result_paid {n : ℕ} (rounding : VertexRunner)
    (paid : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1=some cut → cut.paid ≤ (rounding mode T input bits).2)
    (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (r : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) {out : Result (lineSize n)}
    (reached : (roundUsingWithControl rounding D mode T r tape).1=some out) :
    out.paid ≤ (roundUsingWithControl rounding D mode T r tape).2 := by
  rw [roundUsingWithControl_value] at reached
  exact (roundUsing_result_paid rounding paid D mode T r tape reached).trans (by
    unfold roundUsingWithControl
    dsimp only
    rw [roundControlParts_value]
    exact Nat.le_add_right _ _)

theorem round_value {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) :
    (fun T r bits => (round D mode T r bits).1)=PhysicalAmplifiedBinaryEdge.round D mode := by
  funext T r tape
  exact roundOn_value _ _ _ _ _

private def finishWithControl {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) : Read (EdgeResult n) × ℕ :=
  match r.1 with
  | none => ((none,sunk+r.2),0)
  | some result =>
      let output := BinaryEdgeProjection.outputWithControl D result.output
      let decoded := output.1
      ((some ⟨decoded.1,result.suffix,result.dispatch,result.readback,result.roundingAndSelection+setup+decoded.2⟩,
        sunk+r.2+decoded.2),output.2)

private theorem finishWithControl_fee_le {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    r.2 ≤ (finishWithControl D setup sunk r).1.2 := by
  unfold finishWithControl
  cases r.1 <;> dsimp only <;> omega

private def finish {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) : Read (EdgeResult n) :=
  (finishWithControl D setup sunk r).1

private theorem finish_control_paid {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finishWithControl D setup sunk r).2 ≤ BinaryEdgeProjection.outputControlBudget n := by
  unfold finishWithControl
  cases r.1 with
  | none => exact Nat.zero_le _
  | some result => exact BinaryEdgeProjection.output_control_paid D result.output

private theorem finish_value {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finish D setup sunk r).1=r.1.map (PhysicalAmplifiedBinaryEdge.finish D setup) := by
  unfold finish finishWithControl
  cases r.1 <;> rfl

private theorem finish_control_value {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finishWithControl D setup sunk r).1.1=r.1.map (PhysicalAmplifiedBinaryEdge.finish D setup) :=
  finish_value D setup sunk r

private theorem finish_paid {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finish D setup sunk r).2 ≤ sunk+r.2+BinaryEdgeProjection.outputBudget n := by
  unfold finish finishWithControl
  cases r.1 with
  | none => exact Nat.le_add_right _ _
  | some out => exact Nat.add_le_add_left (BinaryEdgeProjection.output_paid D out.output) _

private def runWithRunner {n : ℕ} (κ : ℕ) (D : Input n) (runner : PaidVertexSampling.Runner (lineSize n))
    (tape : Bits) :
    Read (EdgeResult n) × (ℕ × ℕ) :=
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let input := line.1
  let cover := BinaryFractionalGuesses.solveInput input.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := input.2+controls.paid
  let followed := PaidVertexAmplification.runWithPlan input.1 runner controls.draws controls.extra
    controls.confidence reader.1 cover.2 reader.2 tape
  let output := finishWithControl D setup (setup+cover.2+reader.2) followed
  (output.1,(line.2,output.2))

private def runWithBoundaryControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    Read (EdgeResult n) × (ℕ × ℕ) := runWithRunner κ D (round D mode) tape

private def runWithLineControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    Read (EdgeResult n) × ℕ :=
  let result := runWithBoundaryControl κ D mode tape
  (result.1,result.2.1)

def run {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) : Read (EdgeResult n) :=
  (runWithLineControl κ D mode tape).1

theorem run_value {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    (run κ D mode tape).1=DirectBinaryEdgeWire.run κ D mode tape := by
  simp only [run,runWithLineControl,runWithBoundaryControl,runWithRunner,DirectBinaryEdgeWire.run,
    PhysicalAmplifiedBinaryEdge.lineWithCost,finish_control_value,PaidVertexAmplification.runWithPlan_value,round_value]

theorem phase_paid {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let controls := BinarySolverOuterControls.edge n κ
    let input := PhysicalAmplifiedBinaryEdge.lineWithCost D
    let cover := BinaryFractionalGuesses.solveInput input.1
    let reader := DirectBinaryEdgeWire.read cover.1
    (run κ D mode tape).2 ≤ input.2+controls.paid+cover.2+reader.2+
      (PaidVertexAmplification.runWithPlan input.1 (round D mode) controls.draws controls.extra
        controls.confidence reader.1 cover.2 reader.2 tape).2+BinaryEdgeProjection.outputBudget n := by
  unfold run runWithLineControl runWithBoundaryControl runWithRunner
  exact finish_paid D _ _ _

structure BoundaryWork where
  prices : ℕ
  line : ℕ
  output : ℕ
  deriving Repr

def BoundaryWork.total (w : BoundaryWork) : ℕ := w.prices+w.line+w.output

private def runOnWithRoundRunner {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n)
    (choose : Input n → PaidVertexSampling.Runner (lineSize n)) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  let measured := PhysicalBinaryEdgeWire.decodeWithControl D
  let input := measured.1
  let r := runWithRunner κ input.1 (choose input.1) tape
  ((r.1.1.map (fun out => { out with roundingAndSelection := out.roundingAndSelection+input.2 }),input.2+r.1.2),
    ⟨measured.2,r.2.1,r.2.2⟩)

def runOnWithBoundaryControl {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : Read (EdgeResult n) × BoundaryWork := runOnWithRoundRunner κ D (fun input => round input mode) tape

theorem runOn_prices_work {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : (runOnWithBoundaryControl κ mode D tape).2.prices =
      (PhysicalBinaryEdgeWire.decodeWithControl D).2 := rfl

theorem runOn_output_paid {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : (runOnWithBoundaryControl κ mode D tape).2.output ≤ BinaryEdgeProjection.outputControlBudget n :=
  finish_control_paid _ _ _ _

def runOnWithLineControl {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : Read (EdgeResult n) × ℕ :=
  let result := runOnWithBoundaryControl κ mode D tape
  (result.1,result.2.line)

def runOn {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : Read (EdgeResult n) := (runOnWithLineControl κ mode D tape).1

theorem runOn_line_work {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : (runOnWithLineControl κ mode D tape).2 =
      (PhysicalAmplifiedBinaryEdge.lineWithControl (PhysicalBinaryEdgeWire.decodeWithCost D).1).2 := rfl

theorem runOn_reference {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : runOn κ mode D tape =
      let input := PhysicalBinaryEdgeWire.decodeWithCost D
      let r := run κ input.1 mode tape
      (r.1.map (fun out => { out with roundingAndSelection := out.roundingAndSelection+input.2 }),input.2+r.2) := rfl

theorem runOn_value {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n) (tape : Bits) :
    (runOn κ mode D tape).1=DirectBinaryEdgeWire.runOn κ mode D tape := by
  simp only [runOn_reference,DirectBinaryEdgeWire.runOn,run_value]

def edgeWithCost (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n,EdgeResult n) := do
  let ⟨n,D⟩ ← PhysicalSourceInputJoin.edge source
  let r := runOn κ mode D tape
  (r.1.map (fun out => ⟨n,out⟩),r.2)

def edgeWithBoundaryControl (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × BoundaryWork :=
  let input := PhysicalSourceInputJoin.edge source
  match input.1 with
  | none => ((none,input.2),⟨0,0,0⟩)
  | some ⟨n,D⟩ =>
      let r := runOnWithBoundaryControl κ mode D tape
      ((r.1.1.map (fun out => ⟨n,out⟩),input.2+r.1.2),r.2)

def edgeWithLineControl (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × ℕ :=
  let r := edgeWithBoundaryControl κ mode source tape
  (r.1,r.2.line)

theorem edgeWithLineControl_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithLineControl κ mode source tape).1=edgeWithCost κ mode source tape := by
  change (edgeWithLineControl κ mode source tape).1 =
    Read.bind (PhysicalSourceInputJoin.edge source) (fun data =>
      let r := runOn κ mode data.2 tape
      (r.1.map (fun out => ⟨data.1,out⟩),r.2))
  unfold edgeWithLineControl edgeWithBoundaryControl Read.bind
  dsimp only
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some input =>
      obtain ⟨n,D⟩ := input
      rfl

theorem edgeWithBoundaryControl_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithBoundaryControl κ mode source tape).1=edgeWithCost κ mode source tape :=
  edgeWithLineControl_value κ mode source tape

theorem edge_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithCost κ mode source tape).1=(FramedDirectEdgeWire.edgeWithCost κ mode source tape).1 := by
  simp only [edgeWithCost,FramedDirectEdgeWire.edgeWithCost,PhysicalVertexSolver.prepareOn,Read.bind_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some data =>
      rcases data with ⟨n,D⟩
      simp only [Option.bind_some,runOn_value]

theorem complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source=some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ r used, (edgeWithCost κ mode source tape).1=some ⟨n,r⟩ ∧ r.suffix=tape.drop used ∧
      used≤EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) r.output := by
  rw [edge_value]
  exact FramedDirectEdgeWire.complete κ mode D source tape parsed enough

private def roundWithWork {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) : PaidVertexSampling.Runner (lineSize n) :=
  fun T input tape =>
    let r := roundWithControl D mode T input tape
    (r.1.1,r.1.2+r.2)

def runWithRoundWork {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) : Read (EdgeResult n) :=
  (runWithRunner κ D (roundWithWork D mode) tape).1

theorem runWithRoundWork_value {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    (runWithRoundWork κ D mode tape).1=(run κ D mode tape).1 := by
  simp only [runWithRoundWork,run,runWithLineControl,runWithBoundaryControl,runWithRunner,
    finish_control_value,PaidVertexAmplification.runWithPlan_value,roundWithWork,round]

private theorem finish_extra {n : ℕ} (D : Input n) (setup sunk : ℕ)
    {a b : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))} {cap : ℕ}
    (same : b.1=a.1) (extra : b.2≤a.2+cap) : (finish D setup sunk b).2≤(finish D setup sunk a).2+cap := by
  unfold finish finishWithControl
  rw [same]
  cases a.1 <;> dsimp only <;> omega

theorem runWithRoundWork_extra {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let controls := BinarySolverOuterControls.edge n κ
    let input := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
    let cover := BinaryFractionalGuesses.solveInput input
    let reader := DirectBinaryEdgeWire.read cover.1
    (runWithRoundWork κ D mode tape).2 ≤ (run κ D mode tape).2+
      (controls.extra+1)*(ChargedPhysicalVertexSolver.rowsCount reader.1*roundControlBudget n) := by
  let controls := BinarySolverOuterControls.edge n κ
  let input := PhysicalAmplifiedBinaryEdge.lineWithCost D
  let cover := BinaryFractionalGuesses.solveInput input.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := input.2+controls.paid
  let old := PaidVertexAmplification.runWithPlan input.1 (round D mode) controls.draws controls.extra
    controls.confidence reader.1 cover.2 reader.2 tape
  let measured := PaidVertexAmplification.runWithPlan input.1 (roundWithWork D mode) controls.draws controls.extra
    controls.confidence reader.1 cover.2 reader.2 tape
  have same : measured.1=old.1 := by
    simp only [measured,old,PaidVertexAmplification.runWithPlan_value,roundWithWork,round]
  have extra := PaidVertexAmplification.runWithPlan_extra input.1 (round D mode) (roundWithWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 (roundControlBudget n) tape
    (fun _ _ _ => rfl)
    (fun T row suffix => Nat.add_le_add_left (round_control_paid D mode T row suffix) _)
  change (finish D setup (setup+cover.2+reader.2) measured).2 ≤
    (finish D setup (setup+cover.2+reader.2) old).2+
      (controls.extra+1)*(ChargedPhysicalVertexSolver.rowsCount reader.1*roundControlBudget n)
  exact finish_extra D _ _ same extra

abbrev Runner := ∀ {n : ℕ}, ℕ → Input n → ChargedVertexModes.Mode → Bits → Read (EdgeResult n)

def runOnWithRunner {n : ℕ} (runner : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : Read (EdgeResult n) :=
  let raw := PhysicalBinaryEdgeWire.decodeWithCost D
  let r := runner κ raw.1 mode tape
  (r.1.map (fun out => {out with roundingAndSelection := out.roundingAndSelection+raw.2}),raw.2+r.2)

def runOnWithRoundWork {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (tape : Bits) : Read (EdgeResult n) := runOnWithRunner runWithRoundWork κ mode D tape

def edgeWithRunner (runner : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) := do
  let ⟨n,D⟩ ← PhysicalSourceInputJoin.edge source
  let r := runOnWithRunner runner κ mode D tape
  (r.1.map (fun out => ⟨n,out⟩),r.2)

def edgeWithRoundWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n,EdgeResult n) :=
  edgeWithRunner runWithRoundWork κ mode source tape

theorem edgeWithRunner_value (runner : Runner)
    (value : ∀ {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits),
      (runner κ D mode tape).1=(run κ D mode tape).1)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithRunner runner κ mode source tape).1=(edgeWithCost κ mode source tape).1 := by
  simp only [edgeWithRunner,edgeWithCost,Read.bind_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some input =>
      rcases input with ⟨n,D⟩
      simp only [Option.bind_some,runOnWithRunner,runOn_reference,value]

theorem edgeWithRoundWork_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithRoundWork κ mode source tape).1=(edgeWithCost κ mode source tape).1 :=
  edgeWithRunner_value runWithRoundWork runWithRoundWork_value κ mode source tape

def roundWithGadgetWork {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) : PaidVertexSampling.Runner (lineSize n) :=
  fun T input tape =>
    let r := roundWithGadgetControl D mode T input tape
    (r.1.1,r.1.2+r.2)

theorem roundWithGadgetWork_reference {n : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (input : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits) :
    (roundWithGadgetWork D mode T input tape).1 = PhysicalAmplifiedBinaryEdge.round D mode T input tape := by
  simp only [roundWithGadgetWork,roundWithGadgetControl_reference]
  exact congrFun (congrFun (congrFun (round_value D mode) T) input) tape

theorem roundWithGadgetWork_paid {n b : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode) (T : ℕ)
    (input : EncodedVertexSolver.RoundingInput (lineSize n)) (tape : Bits)
    (fits : BinaryEdgeGadget.InputFits (roundingInput D input.weights) b) :
    (roundWithGadgetWork D mode T input tape).2 ≤
      (round D mode T input tape).2+roundControlBudget n+BinaryEdgeGadget.controlBudget n b := by
  unfold roundWithGadgetWork
  dsimp only
  rw [roundWithGadgetControl_reference,Nat.add_assoc]
  exact Nat.add_le_add_left (roundWithGadget_control_paid D mode T input tape fits) _

def runWithGadgetWork {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) : Read (EdgeResult n) :=
  (runWithRunner κ D (roundWithGadgetWork D mode) tape).1

theorem runWithGadgetWork_value {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    (runWithGadgetWork κ D mode tape).1=(run κ D mode tape).1 := by
  simp only [runWithGadgetWork,run,runWithLineControl,runWithBoundaryControl,runWithRunner,
    finish_control_value,PaidVertexAmplification.runWithPlan_value,roundWithGadgetWork,roundWithGadgetControl_reference]

theorem runWithGadgetWork_extra {n b : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (fits : let input := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
      let cover := BinaryFractionalGuesses.solveInput input
      let reader := DirectBinaryEdgeWire.read cover.1
      ∀ rows, reader.1=.covers rows → ∀ y ∈ rows, BinaryEdgeGadget.InputFits (roundingInput D y) b) :
    let controls := BinarySolverOuterControls.edge n κ
    let input := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
    let cover := BinaryFractionalGuesses.solveInput input
    let reader := DirectBinaryEdgeWire.read cover.1
    (runWithGadgetWork κ D mode tape).2 ≤ (run κ D mode tape).2+
      (controls.extra+1)*(ChargedPhysicalVertexSolver.rowsCount reader.1*
        (roundControlBudget n+BinaryEdgeGadget.controlBudget n b)) := by
  let controls := BinarySolverOuterControls.edge n κ
  let input := PhysicalAmplifiedBinaryEdge.lineWithCost D
  let cover := BinaryFractionalGuesses.solveInput input.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := input.2+controls.paid
  let old := PaidVertexAmplification.runWithPlan input.1 (round D mode) controls.draws controls.extra
    controls.confidence reader.1 cover.2 reader.2 tape
  let measured := PaidVertexAmplification.runWithPlan input.1 (roundWithGadgetWork D mode) controls.draws controls.extra
    controls.confidence reader.1 cover.2 reader.2 tape
  let cap := roundControlBudget n+BinaryEdgeGadget.controlBudget n b
  have same : measured.1=old.1 := by
    simp only [measured,old,PaidVertexAmplification.runWithPlan_value,roundWithGadgetWork,roundWithGadgetControl_reference]
  have extra := PaidVertexAmplification.runWithPlan_extra_on_rows input.1 (round D mode) (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 cap tape
    (fun T y bits => by
      change (roundWithGadgetControl D mode T y bits).1.1=(round D mode T y bits).1
      rw [roundWithGadgetControl_reference])
    (fun rows got y member bits => by
      unfold roundWithGadgetWork
      dsimp only
      rw [roundWithGadgetControl_reference]
      exact Nat.add_le_add_left (roundWithGadget_control_paid D mode _ _ bits (fits rows got y member)) _)
  change (finish D setup (setup+cover.2+reader.2) measured).2 ≤
    (finish D setup (setup+cover.2+reader.2) old).2+
      (controls.extra+1)*(ChargedPhysicalVertexSolver.rowsCount reader.1*cap)
  exact finish_extra D _ _ same extra

def edgeWithGadgetWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n,EdgeResult n) :=
  edgeWithRunner runWithGadgetWork κ mode source tape

theorem edgeWithGadgetWork_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithGadgetWork κ mode source tape).1=(edgeWithCost κ mode source tape).1 :=
  edgeWithRunner_value runWithGadgetWork runWithGadgetWork_value κ mode source tape

private theorem finish_output_work_same {n : ℕ} (D : Input n) (setup sunk : ℕ)
    {a b : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))} (same : b.1=a.1) :
    (finishWithControl D setup sunk b).2=(finishWithControl D setup sunk a).2 := by
  unfold finishWithControl
  rw [same]
  cases a.1 <;> rfl

private theorem runWithRunner_boundaries_same {n : ℕ} (κ : ℕ) (D : Input n)
    (old newer : PaidVertexSampling.Runner (lineSize n)) (tape : Bits)
    (same : ∀ T input bits, (newer T input bits).1=(old T input bits).1) :
    (runWithRunner κ D newer tape).2=(runWithRunner κ D old tape).2 := by
  have observed : (fun T input bits => (newer T input bits).1)=(fun T input bits => (old T input bits).1) :=
    funext fun T => funext fun input => funext fun bits => same T input bits
  unfold runWithRunner
  dsimp only
  congr 1
  apply finish_output_work_same
  simp only [PaidVertexAmplification.runWithPlan_value,observed]

private def runOnWithGadgetBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  runOnWithRoundRunner κ D (fun input => roundWithGadgetWork input mode) tape

private theorem runOn_gadgetBoundary_paid_value {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    (runOnWithGadgetBoundary κ mode D tape).1=runOnWithRunner runWithGadgetWork κ mode D tape := rfl

private theorem runOn_gadgetBoundary_work {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    (runOnWithGadgetBoundary κ mode D tape).2=(runOnWithBoundaryControl κ mode D tape).2 := by
  let raw := (PhysicalBinaryEdgeWire.decodeWithControl D).1.1
  have parts := runWithRunner_boundaries_same κ raw (round raw mode) (roundWithGadgetWork raw mode) tape
    (fun T row bits => by
      change (roundWithGadgetControl raw mode T row bits).1.1=(round raw mode T row bits).1
      rw [roundWithGadgetControl_reference])
  unfold runOnWithGadgetBoundary runOnWithBoundaryControl runOnWithRoundRunner
  dsimp only
  change (⟨(PhysicalBinaryEdgeWire.decodeWithControl D).2,
    (runWithRunner κ raw (roundWithGadgetWork raw mode) tape).2.1,
    (runWithRunner κ raw (roundWithGadgetWork raw mode) tape).2.2⟩ : BoundaryWork) =
    ⟨(PhysicalBinaryEdgeWire.decodeWithControl D).2,(runWithRunner κ raw (round raw mode) tape).2.1,
      (runWithRunner κ raw (round raw mode) tape).2.2⟩
  rw [parts]

private def edgeWithFramedRun
    (runner : {n : ℕ} → ℕ → ChargedVertexModes.Mode → EncodedEdgeInput.Input n → Bits →
      Read (EdgeResult n) × BoundaryWork)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  let parsed := PhysicalSourceInputJoin.edgeWithFramingRecords source
  let result : Read (Σ n,EdgeResult n) × BoundaryWork := match parsed.1.1 with
    | none => ((none,parsed.1.2),⟨0,0,0⟩)
    | some ⟨n,D⟩ =>
        let executed := runner κ mode D tape
        ((executed.1.1.map (fun out => ⟨n,out⟩),parsed.1.2+executed.1.2),executed.2)
  (result.1,(result.2,parsed.2))

/-- The same literal execution carries the modeled framer records, the
edge boundary work, and the paid gadget and projection work of reached rounds. -/
def edgeWithJoinedWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithGadgetBoundary κ mode source tape

theorem edgeWithJoinedWork_paid_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithJoinedWork κ mode source tape).1=edgeWithGadgetWork κ mode source tape := by
  unfold edgeWithJoinedWork edgeWithFramedRun edgeWithGadgetWork edgeWithRunner
  dsimp only
  rw [PhysicalSourceInputJoin.edge_framing_records_value]
  change _ = Read.bind (PhysicalSourceInputJoin.edge source) _
  unfold Read.bind
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    simp only [runOn_gadgetBoundary_paid_value]

theorem edgeWithJoinedWork_boundary (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithJoinedWork κ mode source tape).2.1=(edgeWithBoundaryControl κ mode source tape).2 := by
  unfold edgeWithJoinedWork edgeWithFramedRun edgeWithBoundaryControl
  dsimp only
  rw [PhysicalSourceInputJoin.edge_framing_records_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    exact runOn_gadgetBoundary_work κ mode D tape

theorem edgeWithJoinedWork_frames (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithJoinedWork κ mode source tape).2.2=(PhysicalSourceInputJoin.edgeWithFramingRecords source).2 := rfl

theorem edgeWithJoinedWork_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithJoinedWork κ mode source tape).1.1=(edgeWithCost κ mode source tape).1 := by
  rw [edgeWithJoinedWork_paid_value,edgeWithGadgetWork_value]

private theorem finish_headers {n : ℕ} (D : Input n) (setup oldSunk newSunk extra : ℕ)
    {a b : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))}
    (same : b.1.map PhysicalAmplifiedVertexSolver.Result.observe=a.1.map PhysicalAmplifiedVertexSolver.Result.observe)
    (fee : b.2=a.2) (sunk : newSunk≤oldSunk+extra) :
    (finish D setup newSunk b).1.map EdgeResult.observe=(finish D setup oldSunk a).1.map EdgeResult.observe ∧
      (finish D setup newSunk b).2 ≤ (finish D setup oldSunk a).2+extra ∧
      (finishWithControl D setup newSunk b).2=(finishWithControl D setup oldSunk a).2 := by
  unfold finish finishWithControl
  cases first : a.1 <;> cases second : b.1 <;>
    simp only [first,second,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at same ⊢
  · exact ⟨True.intro,by omega,True.intro⟩
  · rename_i earlier later
    obtain ⟨output,tape⟩ := Prod.mk.inj same
    simp only [EdgeResult.observe,output,tape]
    exact ⟨True.intro,by omega,True.intro⟩

private theorem finish_phase {n setup oldSunk newSunk : ℕ} (D : Input n)
    {a b : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))}
    (same : b.1.map PhysicalAmplifiedVertexSolver.Result.observe=a.1.map PhysicalAmplifiedVertexSolver.Result.observe)
    (phase : b.1.map PhysicalAmplifiedVertexSolver.Result.roundingAndSelection=
      a.1.map PhysicalAmplifiedVertexSolver.Result.roundingAndSelection) :
    (finish D setup newSunk b).1.map EdgeResult.roundingAndSelection=
      (finish D setup oldSunk a).1.map EdgeResult.roundingAndSelection := by
  unfold finish finishWithControl
  cases first : a.1 <;> cases second : b.1 <;>
    simp only [first,second,Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq] at same phase ⊢
  obtain ⟨output,_⟩ := Prod.mk.inj same
  simp only [output,phase]

/-- The physical fractional controller runs on the actual encoded line
input. Dispatch and readback fees describe that execution. -/
private def runWithPhysicalControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let physical := PhysicalSourceReadback.runWithTerminalCharge line.1.1
  let setup := line.1.2+controls.paid
  let r := match physical.1 with
    | none => ((none,setup),0)
    | some (plan,dispatch,readback) =>
        let sample := PaidVertexAmplification.runWithPlan line.1.1 (roundWithGadgetWork D mode)
          controls.draws controls.extra controls.confidence plan dispatch readback tape
        finishWithControl D setup (setup+dispatch+readback) sample
  (r.1,((line.2,r.2),physical.2))

def runWithPhysicalGadgetWork {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    Read (EdgeResult n) × ℕ :=
  let r := runWithPhysicalControl κ D mode tape
  (r.1,r.2.2)

private theorem runWithPhysicalControl_comparison {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let binary := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
    let size := (PhysicalSourceDispatch.input binary).length
    let raw := PhysicalSourceReadback.runWithTerminalCharge binary
    let new := runWithPhysicalControl κ D mode tape
    let old := runWithGadgetWork κ D mode tape
    new.1.1.map EdgeResult.observe=old.1.map EdgeResult.observe ∧
      new.1.2 ≤ old.2+PhysicalSourceDispatch.paidPolynomial.eval size+
        ((raw.1.map (fun p => p.2.2)).getD 0) ∧
      new.2.1=(runWithRunner κ D (roundWithGadgetWork D mode) tape).2 := by
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithCost D
  let cover := BinaryFractionalGuesses.solveInput line.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := line.2+controls.paid
  obtain ⟨dispatch,_,readback,_,known,dispatchPaid⟩ := PhysicalSourceReadback.terminal_headers line.1
  have observed := DirectBinaryEdgeWire.read_value cover.1
  change (PhysicalSourceReadback.runWithTerminalCharge line.1).1 =
    some (PhysicalCoverReader.plan cover.1,dispatch,readback) at known
  rw [← observed] at known
  let old := PaidVertexAmplification.runWithPlan line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 tape
  let fresh := PaidVertexAmplification.runWithPlan line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 dispatch readback tape
  have aligned := PaidVertexAmplification.runWithPlan_headers line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 dispatch readback tape
  change (fresh.1.map PhysicalAmplifiedVertexSolver.Result.observe,fresh.2)=
    (old.1.map PhysicalAmplifiedVertexSolver.Result.observe,old.2) at aligned
  have sunk : setup+dispatch+readback ≤ setup+cover.2+reader.2+(dispatch+readback) := by omega
  have fee : fresh.2=old.2 := congrArg (fun (p : Option (EncodedVertexSolver.Output (lineSize n) × Bits) × ℕ) => p.2) aligned
  have result := finish_headers D setup (setup+cover.2+reader.2) (setup+dispatch+readback)
    (dispatch+readback) (congrArg Prod.fst aligned) fee sunk
  have knownControl :
      (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 =
        some (reader.1,dispatch,readback) := known
  unfold runWithPhysicalControl
  dsimp only
  rw [knownControl,known]
  simp only [Option.map_some,Option.getD_some]
  refine ⟨result.1,result.2.1.trans ?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.add_le_add_right dispatchPaid readback) _).trans_eq (Nat.add_assoc ..).symm
  · exact Prod.ext rfl result.2.2

theorem runWithPhysicalGadgetWork_comparison {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let binary := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
    let size := (PhysicalSourceDispatch.input binary).length
    let raw := PhysicalSourceReadback.runWithTerminalCharge binary
    let new := runWithPhysicalGadgetWork κ D mode tape
    let old := runWithGadgetWork κ D mode tape
    new.1.1.map EdgeResult.observe=old.1.map EdgeResult.observe ∧
      new.1.2 ≤ old.2+PhysicalSourceDispatch.paidPolynomial.eval size+
        ((raw.1.map (fun p => p.2.2)).getD 0) :=
  let compared := runWithPhysicalControl_comparison κ D mode tape
  ⟨compared.1,compared.2.1⟩

theorem physical_line_cache_work {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) :
    (runWithPhysicalGadgetWork κ D mode tape).2 =
      (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithCost D).1).2 := rfl

private theorem runWithPhysicalControl_phase {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    (runWithPhysicalControl κ D mode tape).1.1.map EdgeResult.roundingAndSelection=
      (run κ D mode tape).1.map EdgeResult.roundingAndSelection := by
  rw [← runWithGadgetWork_value]
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithCost D
  let cover := BinaryFractionalGuesses.solveInput line.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := line.2+controls.paid
  obtain ⟨dispatch,_,readback,_,known,_⟩ := PhysicalSourceReadback.terminal_headers line.1
  have observed := DirectBinaryEdgeWire.read_value cover.1
  change (PhysicalSourceReadback.runWithTerminalCharge line.1).1=
    some (PhysicalCoverReader.plan cover.1,dispatch,readback) at known
  rw [← observed] at known
  let old := PaidVertexAmplification.runWithPlan line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 tape
  let fresh := PaidVertexAmplification.runWithPlan line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 dispatch readback tape
  have aligned := PaidVertexAmplification.runWithPlan_headers line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 dispatch readback tape
  change (fresh.1.map PhysicalAmplifiedVertexSolver.Result.observe,fresh.2)=
    (old.1.map PhysicalAmplifiedVertexSolver.Result.observe,old.2) at aligned
  have phase := PaidVertexAmplification.runWithPlan_phase line.1 (roundWithGadgetWork D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 dispatch readback tape
  have knownControl :
      (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1=
        some (reader.1,dispatch,readback) := known
  simp only [runWithPhysicalControl,knownControl,runWithGadgetWork,runWithRunner]
  exact finish_phase D (oldSunk := setup+cover.2+reader.2) (newSunk := setup+dispatch+readback)
    (congrArg Prod.fst aligned) phase

def runWithPhysicalWork : Runner := fun κ D mode tape =>
  let result := runWithPhysicalGadgetWork κ D mode tape
  (result.1.1,result.1.2+result.2)

def edgeWithPhysicalWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read (Σ n,EdgeResult n) :=
  edgeWithRunner runWithPhysicalWork κ mode source tape

def observeWireEdge (r : Σ n,EdgeResult n) : Σ n,EncodedEdgeSolver.Output n × Bits := ⟨r.1,r.2.observe⟩

theorem edgeWithPhysicalWork_observe (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithPhysicalWork κ mode source tape).1.map observeWireEdge=
      (edgeWithCost κ mode source tape).1.map observeWireEdge := by
  rw [← edgeWithGadgetWork_value κ mode source tape]
  simp only [edgeWithPhysicalWork,edgeWithGadgetWork,edgeWithRunner,Read.bind_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    simp only [Option.bind_some,runOnWithRunner,Option.map_map,Function.comp_def]
    let raw := (PhysicalBinaryEdgeWire.decodeWithCost D).1
    have same := (runWithPhysicalGadgetWork_comparison κ raw mode tape).1
    have lifted := congrArg (Option.map (fun v : EncodedEdgeSolver.Output n × Bits =>
      (⟨n,v⟩ : Σ m,EncodedEdgeSolver.Output m × Bits))) same
    simp only [Option.map_map,Function.comp_def] at lifted
    exact lifted

private def runOnWithPhysicalBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let r := runWithPhysicalControl κ prices.1.1 mode tape
  ((r.1.1.map (fun out => { out with roundingAndSelection := out.roundingAndSelection+prices.1.2 }),
    prices.1.2+(r.1.2+r.2.2)), ⟨prices.2,r.2.1.1,r.2.1.2⟩)

private theorem runOn_physical_boundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    (runOnWithPhysicalBoundary κ mode D tape).2=(runOnWithGadgetBoundary κ mode D tape).2 := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  have h := (runWithPhysicalControl_comparison κ prices.1.1 mode tape).2.2
  exact congrArg (fun a : ℕ × ℕ => (⟨prices.2,a.1,a.2⟩ : BoundaryWork)) h

/-- Keep the original framer and edge boundary work with the measured
fractional terminal pass and all reached gadget rounds on one source run. -/
def edgeWithTerminalWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithPhysicalBoundary κ mode source tape

theorem edgeWithTerminalWork_paid (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithTerminalWork κ mode source tape).1=edgeWithPhysicalWork κ mode source tape := by
  unfold edgeWithTerminalWork edgeWithFramedRun edgeWithPhysicalWork edgeWithRunner
  dsimp only
  rw [PhysicalSourceInputJoin.edge_framing_records_value]
  change _ = Read.bind (PhysicalSourceInputJoin.edge source) _
  unfold Read.bind
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some encoded => obtain ⟨n,D⟩ := encoded; rfl

theorem edgeWithTerminalWork_boundary (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithTerminalWork κ mode source tape).2=(edgeWithJoinedWork κ mode source tape).2 := by
  unfold edgeWithTerminalWork edgeWithJoinedWork edgeWithFramedRun
  dsimp only
  cases (PhysicalSourceInputJoin.edgeWithFramingRecords source).1.1 with
  | none => rfl
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    exact congrArg (fun a => (a,(PhysicalSourceInputJoin.edgeWithFramingRecords source).2))
      (runOn_physical_boundary κ mode D tape)

theorem edgeWithTerminalWork_observe (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithTerminalWork κ mode source tape).1.1.map observeWireEdge =
      (edgeWithCost κ mode source tape).1.map observeWireEdge := by
  rw [edgeWithTerminalWork_paid,edgeWithPhysicalWork_observe]

private abbrev MeasuredAmplifier (m : ℕ) :=
  BinaryFractionalGuesses.Input m → PaidVertexSampling.Runner m →
    ℕ → ℕ → ℕ → PhysicalCoverReader.Plan m → ℕ → ℕ → Bits → Read (PhysicalAmplifiedVertexSolver.Result m) × ℕ

private def runWithPhysicalAmplificationControl {n : ℕ} (amplify : MeasuredAmplifier (lineSize n)) (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let physical := PhysicalSourceReadback.runWithTerminalCharge line.1.1
  let setup := line.1.2+controls.paid
  let r : Read (EdgeResult n) × (ℕ × ℕ) := match physical.1 with
    | none => ((none,setup),(0,0))
    | some (plan,dispatch,readback) =>
      let amplified := amplify line.1.1 (roundWithGadgetWork D mode)
        controls.draws controls.extra controls.confidence plan dispatch readback tape
      let out := finishWithControl D setup (setup+dispatch+readback) amplified.1
      (out.1,(out.2,amplified.2))
  (r.1,((line.2,r.2.1),physical.2+r.2.2))

private def runWithPhysicalScalarControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  runWithPhysicalAmplificationControl (@PaidVertexAmplification.runWithPlanScalarWork (lineSize n)) κ D mode tape

private def runWithPhysicalSelectionControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  runWithPhysicalAmplificationControl (@PaidVertexAmplification.runWithPlanSelectionWork (lineSize n)) κ D mode tape

private def runWithPhysicalStreamControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  runWithPhysicalAmplificationControl (@PaidVertexAmplification.runWithPlanStreamWork (lineSize n)) κ D mode tape

private def runWithPhysicalRowControl {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Read (EdgeResult n) × ((ℕ × ℕ) × ℕ) :=
  runWithPhysicalAmplificationControl (@PaidVertexAmplification.runWithPlanRowWork (lineSize n)) κ D mode tape

private theorem run_physical_scalar_reference {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let new := runWithPhysicalScalarControl κ D mode tape
    let old := runWithPhysicalControl κ D mode tape
    new.1=old.1 ∧ new.2.1=old.2.1 := by
  simp only [runWithPhysicalScalarControl,runWithPhysicalAmplificationControl,runWithPhysicalControl]
  cases (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => exact ⟨rfl,rfl⟩
  | some input =>
    obtain ⟨plan,dispatch,readback⟩ := input
    constructor <;> simp only [PaidVertexAmplification.runWithPlanScalarWork_reference]

private theorem run_physical_scalar_paid {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits)
    (wide : ((runWithPhysicalControl κ D mode tape).1.2+4).size≤B) :
    (runWithPhysicalScalarControl κ D mode tape).2.2≤(runWithPhysicalControl κ D mode tape).2.2+
      (((BinarySolverOuterControls.edge n κ).extra+2)*PaidVertexAmplification.sampleControlBudget B+1) := by
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let setup := line.1.2+controls.paid
  simp only [runWithPhysicalScalarControl,runWithPhysicalAmplificationControl,runWithPhysicalControl] at wide ⊢
  cases h : (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => simpa only [Nat.add_zero] using Nat.le_add_right _ _
  | some input =>
    obtain ⟨plan,dispatch,reader⟩ := input
    rw [h] at wide
    let old := PaidVertexAmplification.runWithPlan line.1.1 (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch reader tape
    let out := finishWithControl D setup (setup+dispatch+reader) old
    change (out.1.2+4).size≤B at wide
    have included : old.2≤out.1.2 := by
      unfold out finishWithControl
      cases old.1 with
      | none => exact Nat.le_add_left _ _
      | some r => exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have cap : (old.2+4).size≤B := (Nat.size_le_size (Nat.add_le_add_right included 4)).trans wide
    exact Nat.add_le_add_left (PaidVertexAmplification.runWithPlanScalarWork_paid line.1.1
      (roundWithGadgetWork D mode) controls.draws controls.extra controls.confidence
      plan dispatch reader tape cap) _

private def runOnWithTerminalAmplificationBoundary {n : ℕ} (amplify : MeasuredAmplifier (lineSize n))
    (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let r := runWithPhysicalAmplificationControl amplify κ prices.1.1 mode tape
  ((r.1.1.map (fun out => { out with roundingAndSelection := out.roundingAndSelection+prices.1.2 }),
    prices.1.2+(r.1.2+r.2.2)), ⟨prices.2,r.2.1.1,r.2.1.2⟩)

private def runOnWithTerminalScalarBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  runOnWithTerminalAmplificationBoundary (@PaidVertexAmplification.runWithPlanScalarWork (lineSize n)) κ mode D tape

private def runOnWithTerminalSelectionBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  runOnWithTerminalAmplificationBoundary (@PaidVertexAmplification.runWithPlanSelectionWork (lineSize n)) κ mode D tape

private def runOnWithTerminalStreamBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  runOnWithTerminalAmplificationBoundary (@PaidVertexAmplification.runWithPlanStreamWork (lineSize n)) κ mode D tape

private def runOnWithTerminalRowBoundary {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) : Read (EdgeResult n) × BoundaryWork :=
  runOnWithTerminalAmplificationBoundary (@PaidVertexAmplification.runWithPlanRowWork (lineSize n)) κ mode D tape

private theorem runOn_terminal_scalar_reference {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    let new := runOnWithTerminalScalarBoundary κ mode D tape
    let old := runOnWithPhysicalBoundary κ mode D tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  have same := run_physical_scalar_reference κ prices.1.1 mode tape
  simp only [runOnWithTerminalScalarBoundary,runOnWithTerminalAmplificationBoundary,runOnWithPhysicalBoundary]
  change ((runWithPhysicalScalarControl κ prices.1.1 mode tape).1.1.map _ =
    (runWithPhysicalControl κ prices.1.1 mode tape).1.1.map _) ∧ _
  constructor
  · rw [same.1]
  · exact congrArg (fun a : ℕ × ℕ => (⟨prices.2,a.1,a.2⟩ : BoundaryWork)) same.2

private theorem runOn_terminal_scalar_paid {n B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits)
    (wide : ((runOnWithPhysicalBoundary κ mode D tape).1.2+4).size≤B) :
    (runOnWithTerminalScalarBoundary κ mode D tape).1.2≤(runOnWithPhysicalBoundary κ mode D tape).1.2+
      (((BinarySolverOuterControls.edge n κ).extra+2)*PaidVertexAmplification.sampleControlBudget B+1) := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let old := runWithPhysicalControl κ prices.1.1 mode tape
  let new := runWithPhysicalScalarControl κ prices.1.1 mode tape
  let reward := ((BinarySolverOuterControls.edge n κ).extra+2)*PaidVertexAmplification.sampleControlBudget B+1
  have h : (old.1.2+4).size≤B := (Nat.size_le_size (Nat.add_le_add_right
    ((Nat.le_add_right old.1.2 old.2.2).trans (Nat.le_add_left _ _)) 4)).trans wide
  have paid : new.2.2≤old.2.2+reward := run_physical_scalar_paid κ prices.1.1 mode tape h
  have identity : new.1=old.1 := (run_physical_scalar_reference κ prices.1.1 mode tape).1
  change prices.1.2+(new.1.2+new.2.2)≤prices.1.2+(old.1.2+old.2.2)+reward
  rw [identity]
  omega

def edgeWithTerminalScalarWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithTerminalScalarBoundary κ mode source tape

theorem edge_terminal_scalar_reference (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    let new := edgeWithTerminalScalarWork κ mode source tape
    let old := edgeWithTerminalWork κ mode source tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  simp only [edgeWithTerminalScalarWork,edgeWithTerminalWork,edgeWithFramedRun]
  cases (PhysicalSourceInputJoin.edgeWithFramingRecords source).1.1 with
  | none => exact ⟨rfl,rfl⟩
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    have same := runOn_terminal_scalar_reference κ mode D tape
    refine ⟨?_,?_⟩
    · exact congrArg (Option.map (fun out => (⟨n,out⟩ : Σ i,EdgeResult i))) same.1
    · exact congrArg (fun a => (a,(PhysicalSourceInputJoin.edgeWithFramingRecords source).2)) same.2

theorem edge_terminal_scalar_paid {B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits)
    (wide : ((edgeWithTerminalWork κ mode source tape).1.2+4).size≤B) :
    let n := ((PhysicalSourceInputJoin.edge source).1.map Sigma.fst).getD 0
    (edgeWithTerminalScalarWork κ mode source tape).1.2≤(edgeWithTerminalWork κ mode source tape).1.2+
      (((BinarySolverOuterControls.edge n κ).extra+2)*
        PaidVertexAmplification.sampleControlBudget B+1) := by
  unfold edgeWithTerminalWork edgeWithFramedRun at wide
  unfold edgeWithTerminalScalarWork edgeWithTerminalWork edgeWithFramedRun
  dsimp only at wide ⊢
  rw [PhysicalSourceInputJoin.edge_framing_records_value] at wide ⊢
  cases parsed : (PhysicalSourceInputJoin.edge source).1 with
  | none => exact Nat.le_add_right _ _
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    rw [parsed] at wide
    let old := runOnWithPhysicalBoundary κ mode D tape
    let new := runOnWithTerminalScalarBoundary κ mode D tape
    let parse := (PhysicalSourceInputJoin.edge source).2
    let extra := (((BinarySolverOuterControls.edge n κ).extra+2)*PaidVertexAmplification.sampleControlBudget B+1)
    change (parse+old.1.2+4).size≤B at wide
    have inner : (old.1.2+4).size≤B :=
      (Nat.size_le_size (Nat.add_le_add_right (Nat.le_add_left _ _) 4)).trans wide
    have step : new.1.2≤old.1.2+extra := runOn_terminal_scalar_paid κ mode D tape inner
    change parse+new.1.2≤parse+old.1.2+extra
    simpa only [Nat.add_assoc] using Nat.add_le_add_left step parse

private theorem run_physical_selection_reference {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let new := runWithPhysicalSelectionControl κ D mode tape
    let old := runWithPhysicalScalarControl κ D mode tape
    new.1=old.1 ∧ new.2.1=old.2.1 := by
  simp only [runWithPhysicalSelectionControl,runWithPhysicalScalarControl,runWithPhysicalAmplificationControl]
  cases (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => exact ⟨rfl,rfl⟩
  | some input =>
    obtain ⟨plan,dispatch,readback⟩ := input
    constructor <;> simp only [PaidVertexAmplification.runWithPlanSelectionWork_reference]

private theorem run_physical_stream_reference {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let new := runWithPhysicalStreamControl κ D mode tape
    let old := runWithPhysicalSelectionControl κ D mode tape
    new.1=old.1 ∧ new.2.1=old.2.1 := by
  simp only [runWithPhysicalStreamControl,runWithPhysicalSelectionControl,runWithPhysicalAmplificationControl]
  cases (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => exact ⟨rfl,rfl⟩
  | some input =>
    obtain ⟨plan,dispatch,readback⟩ := input
    constructor <;> simp only [PaidVertexAmplification.runWithPlanStreamWork_reference]

private theorem run_physical_stream_paid {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits)
    (wide : ∀ out ∈ (runWithPhysicalSelectionControl κ D mode tape).1.1, out.roundingAndSelection.size≤B) :
    (runWithPhysicalStreamControl κ D mode tape).2.2≤(runWithPhysicalSelectionControl κ D mode tape).2.2+
      ((BinarySolverOuterControls.edge n κ).extra+1)*PaidVertexAmplification.retainedFeeBudget B := by
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let setup := line.1.2+controls.paid
  simp only [runWithPhysicalStreamControl,runWithPhysicalSelectionControl,runWithPhysicalAmplificationControl] at wide ⊢
  cases h : (PhysicalSourceReadback.runWithTerminalCharge line.1.1).1 with
  | none => exact Nat.le_add_right _ _
  | some input =>
    obtain ⟨plan,dispatch,reader⟩ := input
    rw [h] at wide
    let old := PaidVertexAmplification.runWithPlanSelectionWork line.1.1 (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch reader tape
    have fits : ∀ out ∈ old.1.1, out.roundingAndSelection.size≤B := by
      intro out present
      let answer := PhysicalAmplifiedBinaryEdge.finish D setup out
      have seen : answer ∈ (finish D setup (setup+dispatch+reader) old.1).1 := by
        rw [finish_value,Option.mem_def.mp present]
        exact Option.mem_some_iff.mpr rfl
      have bound := wide answer seen
      have included : out.roundingAndSelection≤answer.roundingAndSelection :=
        (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      exact (Nat.size_le_size included).trans bound
    have bound := PaidVertexAmplification.runWithPlanStreamWork_paid line.1.1 (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch reader tape fits
    simpa only [Nat.add_assoc] using Nat.add_le_add_left bound (PhysicalSourceReadback.runWithTerminalCharge line.1.1).2

private theorem run_physical_selection_paid {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits)
    (wide : (runWithPhysicalScalarControl κ D mode tape).1.2.size ≤ B) :
    (runWithPhysicalSelectionControl κ D mode tape).2.2 ≤ (runWithPhysicalScalarControl κ D mode tape).2.2+
      BinaryCutPriceSelection.minimumControlBudget (BinarySolverOuterControls.edge n κ).extra
        (BinaryCutPriceSelection.fieldControlBudget (lineSize n)) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithControl D
  let setup := line.1.2+controls.paid
  rw [(run_physical_scalar_reference κ D mode tape).1] at wide
  simp only [runWithPhysicalSelectionControl,runWithPhysicalScalarControl,runWithPhysicalAmplificationControl]
  cases h : (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => simpa only [Nat.add_zero] using Nat.le_add_right _ _
  | some input =>
    obtain ⟨plan,dispatch,reader⟩ := input
    simp only [runWithPhysicalControl,h] at wide
    let prior := PaidVertexAmplification.runWithPlan line.1.1 (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch reader tape
    let out := finishWithControl D setup (setup+dispatch+reader) prior
    change out.1.2.size≤B at wide
    have included : prior.2≤out.1.2 := by
      unfold out finishWithControl
      cases prior.1 with
      | none => exact Nat.le_add_left _ _
      | some r => exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have cap : prior.2.size≤B := (Nat.size_le_size included).trans wide
    have addition := PaidVertexAmplification.runWithPlanSelectionWork_paid line.1.1 (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch reader tape cap
    simpa only [Nat.add_assoc] using Nat.add_le_add_left addition
      (PhysicalSourceReadback.runWithTerminalCharge line.1.1).2

private theorem runOn_terminal_selection_reference {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    let new := runOnWithTerminalSelectionBoundary κ mode D tape
    let old := runOnWithTerminalScalarBoundary κ mode D tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  have same := run_physical_selection_reference κ prices.1.1 mode tape
  simp only [runOnWithTerminalSelectionBoundary,runOnWithTerminalScalarBoundary,runOnWithTerminalAmplificationBoundary]
  change ((runWithPhysicalSelectionControl κ prices.1.1 mode tape).1.1.map _ =
    (runWithPhysicalScalarControl κ prices.1.1 mode tape).1.1.map _) ∧ _
  constructor
  · rw [same.1]
  · exact congrArg (fun a : ℕ × ℕ => (⟨prices.2,a.1,a.2⟩ : BoundaryWork)) same.2

private theorem runOn_terminal_selection_phase {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    (runOnWithTerminalSelectionBoundary κ mode D tape).1.1.map EdgeResult.roundingAndSelection=
      (runOn κ mode D tape).1.map EdgeResult.roundingAndSelection := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  have first := (run_physical_selection_reference κ prices.1.1 mode tape).1
  have second := (run_physical_scalar_reference κ prices.1.1 mode tape).1
  have paid := runWithPhysicalControl_phase κ prices.1.1 mode tape
  simp only [runOnWithTerminalSelectionBoundary,runOnWithTerminalAmplificationBoundary,runOn_reference,
    PhysicalBinaryEdgeWire.decodeWithCost]
  change ((runWithPhysicalSelectionControl κ prices.1.1 mode tape).1.1.map _).map _ = _
  rw [first,second]
  simpa only [Option.map_map,Function.comp_def] using congrArg (Option.map fun x => x+prices.1.2) paid

private theorem runOn_terminal_stream_reference {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits) :
    let new := runOnWithTerminalStreamBoundary κ mode D tape
    let old := runOnWithTerminalSelectionBoundary κ mode D tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  have same := run_physical_stream_reference κ prices.1.1 mode tape
  simp only [runOnWithTerminalStreamBoundary,runOnWithTerminalSelectionBoundary,runOnWithTerminalAmplificationBoundary]
  change ((runWithPhysicalStreamControl κ prices.1.1 mode tape).1.1.map _ =
    (runWithPhysicalSelectionControl κ prices.1.1 mode tape).1.1.map _) ∧ _
  constructor
  · rw [same.1]
  · exact congrArg (fun a : ℕ × ℕ => (⟨prices.2,a.1,a.2⟩ : BoundaryWork)) same.2

private theorem runOn_terminal_stream_paid {n B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits)
    (width : ∀ out ∈ (runOnWithTerminalSelectionBoundary κ mode D tape).1.1,
      out.roundingAndSelection.size≤B) :
    (runOnWithTerminalStreamBoundary κ mode D tape).1.2≤(runOnWithTerminalSelectionBoundary κ mode D tape).1.2+
      ((BinarySolverOuterControls.edge n κ).extra+1)*PaidVertexAmplification.retainedFeeBudget B := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let old := runWithPhysicalSelectionControl κ prices.1.1 mode tape
  let new := runWithPhysicalStreamControl κ prices.1.1 mode tape
  let extra := ((BinarySolverOuterControls.edge n κ).extra+1)*PaidVertexAmplification.retainedFeeBudget B
  have raw : ∀ out ∈ old.1.1, out.roundingAndSelection.size≤B := by
    intro out present
    let result := {out with roundingAndSelection := out.roundingAndSelection+prices.1.2}
    have found : result ∈ (runOnWithTerminalSelectionBoundary κ mode D tape).1.1 := by
      change result ∈ old.1.1.map _
      rw [Option.mem_def.mp present]
      exact Option.mem_some_iff.mpr rfl
    exact (Nat.size_le_size (Nat.le_add_right _ _)).trans (width result found)
  have paid : new.2.2≤old.2.2+extra := run_physical_stream_paid κ prices.1.1 mode tape raw
  have identity : new.1=old.1 := (run_physical_stream_reference κ prices.1.1 mode tape).1
  change prices.1.2+(new.1.2+new.2.2)≤prices.1.2+(old.1.2+old.2.2)+extra
  rw [identity]
  omega

private theorem runOn_terminal_selection_paid {n B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode)
    (D : EncodedEdgeInput.Input n) (tape : Bits)
    (wide : (runOnWithTerminalScalarBoundary κ mode D tape).1.2.size≤B) :
    (runOnWithTerminalSelectionBoundary κ mode D tape).1.2≤(runOnWithTerminalScalarBoundary κ mode D tape).1.2+
      BinaryCutPriceSelection.minimumControlBudget (BinarySolverOuterControls.edge n κ).extra
        (BinaryCutPriceSelection.fieldControlBudget (lineSize n)) B := by
  let prices := PhysicalBinaryEdgeWire.decodeWithControl D
  let old := runWithPhysicalScalarControl κ prices.1.1 mode tape
  let new := runWithPhysicalSelectionControl κ prices.1.1 mode tape
  let extra := BinaryCutPriceSelection.minimumControlBudget (BinarySolverOuterControls.edge n κ).extra
    (BinaryCutPriceSelection.fieldControlBudget (lineSize n)) B
  have h : old.1.2.size≤B := (Nat.size_le_size
    ((Nat.le_add_right old.1.2 old.2.2).trans (Nat.le_add_left _ _))).trans wide
  have paid : new.2.2≤old.2.2+extra := run_physical_selection_paid κ prices.1.1 mode tape h
  have identity : new.1=old.1 := (run_physical_selection_reference κ prices.1.1 mode tape).1
  change prices.1.2+(new.1.2+new.2.2)≤prices.1.2+(old.1.2+old.2.2)+extra
  rw [identity]
  omega

def edgeWithTerminalSelectionWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithTerminalSelectionBoundary κ mode source tape

theorem edge_terminal_selection_reference (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    let new := edgeWithTerminalSelectionWork κ mode source tape
    let old := edgeWithTerminalScalarWork κ mode source tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  simp only [edgeWithTerminalSelectionWork,edgeWithTerminalScalarWork,edgeWithFramedRun]
  cases (PhysicalSourceInputJoin.edgeWithFramingRecords source).1.1 with
  | none => exact ⟨rfl,rfl⟩
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    have same := runOn_terminal_selection_reference κ mode D tape
    exact ⟨congrArg (Option.map (fun out => (⟨n,out⟩ : Σ i,EdgeResult i))) same.1,
      congrArg (fun a => (a,(PhysicalSourceInputJoin.edgeWithFramingRecords source).2)) same.2⟩

theorem edge_terminal_selection_phase (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithTerminalSelectionWork κ mode source tape).1.1.map (fun out => out.2.roundingAndSelection)=
      (edgeWithCost κ mode source tape).1.map (fun out => out.2.roundingAndSelection) := by
  simp only [edgeWithTerminalSelectionWork,edgeWithFramedRun,edgeWithCost,Read.bind_value,
    PhysicalSourceInputJoin.edge_framing_records_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    simp only [Option.bind_some,Option.map_map,Function.comp_def]
    exact runOn_terminal_selection_phase κ mode D tape

theorem edge_terminal_selection_paid {B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits)
    (wide : (edgeWithTerminalScalarWork κ mode source tape).1.2.size≤B) :
    let n := ((PhysicalSourceInputJoin.edge source).1.map Sigma.fst).getD 0
    (edgeWithTerminalSelectionWork κ mode source tape).1.2≤(edgeWithTerminalScalarWork κ mode source tape).1.2+
      BinaryCutPriceSelection.minimumControlBudget (BinarySolverOuterControls.edge n κ).extra
        (BinaryCutPriceSelection.fieldControlBudget (lineSize n)) B := by
  unfold edgeWithTerminalScalarWork edgeWithFramedRun at wide
  unfold edgeWithTerminalSelectionWork edgeWithTerminalScalarWork edgeWithFramedRun
  dsimp only at wide ⊢
  rw [PhysicalSourceInputJoin.edge_framing_records_value] at wide ⊢
  cases parsed : (PhysicalSourceInputJoin.edge source).1 with
  | none => exact Nat.le_add_right _ _
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    rw [parsed] at wide
    let old := runOnWithTerminalScalarBoundary κ mode D tape
    let new := runOnWithTerminalSelectionBoundary κ mode D tape
    let parse := (PhysicalSourceInputJoin.edge source).2
    let extra := BinaryCutPriceSelection.minimumControlBudget (BinarySolverOuterControls.edge n κ).extra
      (BinaryCutPriceSelection.fieldControlBudget (lineSize n)) B
    change (parse+old.1.2).size≤B at wide
    have inner : old.1.2.size≤B := (Nat.size_le_size (Nat.le_add_left _ _)).trans wide
    have step : new.1.2≤old.1.2+extra := runOn_terminal_selection_paid κ mode D tape inner
    change parse+new.1.2≤parse+old.1.2+extra
    simpa only [Nat.add_assoc] using Nat.add_le_add_left step parse

def edgeWithTerminalStreamWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithTerminalStreamBoundary κ mode source tape

theorem edge_terminal_stream_reference (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    let new := edgeWithTerminalStreamWork κ mode source tape
    let old := edgeWithTerminalSelectionWork κ mode source tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  simp only [edgeWithTerminalStreamWork,edgeWithTerminalSelectionWork,edgeWithFramedRun]
  cases (PhysicalSourceInputJoin.edgeWithFramingRecords source).1.1 with
  | none => exact ⟨rfl,rfl⟩
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    have same := runOn_terminal_stream_reference κ mode D tape
    exact ⟨congrArg (Option.map (fun out => (⟨n,out⟩ : Σ i,EdgeResult i))) same.1,
      congrArg (fun a => (a,(PhysicalSourceInputJoin.edgeWithFramingRecords source).2)) same.2⟩

theorem edge_terminal_stream_paid {B : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits)
    (width : ∀ out ∈ (edgeWithTerminalSelectionWork κ mode source tape).1.1, out.2.roundingAndSelection.size≤B) :
    let n := ((PhysicalSourceInputJoin.edge source).1.map Sigma.fst).getD 0
    (edgeWithTerminalStreamWork κ mode source tape).1.2≤(edgeWithTerminalSelectionWork κ mode source tape).1.2+
      ((BinarySolverOuterControls.edge n κ).extra+1)*PaidVertexAmplification.retainedFeeBudget B := by
  unfold edgeWithTerminalStreamWork edgeWithTerminalSelectionWork edgeWithFramedRun
  dsimp only
  rw [PhysicalSourceInputJoin.edge_framing_records_value]
  cases parsed : (PhysicalSourceInputJoin.edge source).1 with
  | none => exact Nat.le_add_right _ _
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    let old := runOnWithTerminalSelectionBoundary κ mode D tape
    let new := runOnWithTerminalStreamBoundary κ mode D tape
    let parse := (PhysicalSourceInputJoin.edge source).2
    let extra := ((BinarySolverOuterControls.edge n κ).extra+1)*PaidVertexAmplification.retainedFeeBudget B
    have inner : ∀ out ∈ old.1.1, out.roundingAndSelection.size≤B := by
      intro out present
      have existsOnWire : (⟨n,out⟩ : Σ i,EdgeResult i) ∈ (edgeWithTerminalSelectionWork κ mode source tape).1.1 := by
        simp only [edgeWithTerminalSelectionWork,edgeWithFramedRun,PhysicalSourceInputJoin.edge_framing_records_value,parsed]
        change (⟨n,out⟩ : Σ i,EdgeResult i) ∈ old.1.1.map _
        rw [Option.mem_def.mp present]
        exact Option.mem_some_iff.mpr rfl
      exact width ⟨n,out⟩ existsOnWire
    have step : new.1.2≤old.1.2+extra := runOn_terminal_stream_paid κ mode D tape inner
    change parse+new.1.2≤parse+old.1.2+extra
    simpa only [Nat.add_assoc] using Nat.add_le_add_left step parse

def RowWorkBound {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode) (tape : Bits) (cap : ℕ) : Prop :=
  let controls := BinarySolverOuterControls.edge n κ
  let line := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
  let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
  let round := roundWithGadgetWork D mode
  ∀ dispatch reader,
    (PaidVertexAmplification.runWithPlanRowWork line round controls.draws controls.extra controls.confidence
      plan dispatch reader tape).2 ≤
    (PaidVertexAmplification.runWithPlanStreamWork line round controls.draws controls.extra controls.confidence
      plan dispatch reader tape).2+cap

private theorem run_physical_row_reference {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) :
    let new := runWithPhysicalRowControl κ D mode tape
    let old := runWithPhysicalStreamControl κ D mode tape
    new.1=old.1 ∧ new.2.1=old.2.1 := by
  simp only [runWithPhysicalRowControl,runWithPhysicalStreamControl,runWithPhysicalAmplificationControl]
  cases (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1 with
  | none => exact ⟨rfl,rfl⟩
  | some input =>
    obtain ⟨plan,dispatch,reader⟩ := input
    constructor <;> simp only [PaidVertexAmplification.runWithPlanRowWork_reference]

private theorem run_physical_row_paid {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (tape : Bits) (cap : ℕ) (paid : RowWorkBound κ D mode tape cap) :
    (runWithPhysicalRowControl κ D mode tape).2.2≤(runWithPhysicalStreamControl κ D mode tape).2.2+cap := by
  let line := (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1
  obtain ⟨dispatch,_,reader,_,measured,_⟩ := PhysicalSourceReadback.terminal_headers line
  have ready : (PhysicalSourceReadback.runWithTerminalCharge (PhysicalAmplifiedBinaryEdge.lineWithControl D).1.1).1=
      some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1,dispatch,reader) := measured
  simp only [runWithPhysicalRowControl,runWithPhysicalStreamControl,runWithPhysicalAmplificationControl,ready]
  simp only [RowWorkBound,PhysicalAmplifiedBinaryEdge.lineWithCost] at paid
  simpa only [Nat.add_assoc] using Nat.add_le_add_left (paid dispatch reader) (PhysicalSourceReadback.runWithTerminalCharge line).2

def edgeWithTerminalRowWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun runOnWithTerminalRowBoundary κ mode source tape

theorem edge_terminal_row_reference (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    let new := edgeWithTerminalRowWork κ mode source tape
    let old := edgeWithTerminalStreamWork κ mode source tape
    new.1.1=old.1.1 ∧ new.2=old.2 := by
  simp only [edgeWithTerminalRowWork,edgeWithTerminalStreamWork,edgeWithFramedRun]
  cases (PhysicalSourceInputJoin.edgeWithFramingRecords source).1.1 with
  | none => exact ⟨rfl,rfl⟩
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    let prices := PhysicalBinaryEdgeWire.decodeWithControl D
    have same := run_physical_row_reference κ prices.1.1 mode tape
    constructor
    · change ((runWithPhysicalRowControl κ prices.1.1 mode tape).1.1.map _).map _ =
        ((runWithPhysicalStreamControl κ prices.1.1 mode tape).1.1.map _).map _
      rw [same.1]
    · exact congrArg (fun a : ℕ × ℕ => ((⟨prices.2,a.1,a.2⟩ : BoundaryWork),
        (PhysicalSourceInputJoin.edgeWithFramingRecords source).2)) same.2

theorem edge_terminal_row_paid (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) (cap : ℕ)
    (paid : ∀ {n} (D : EncodedEdgeInput.Input n), (PhysicalSourceInputJoin.edge source).1=some ⟨n,D⟩ →
      RowWorkBound κ (PhysicalBinaryEdgeWire.decodeWithCost D).1 mode tape cap) :
    (edgeWithTerminalRowWork κ mode source tape).1.2≤(edgeWithTerminalStreamWork κ mode source tape).1.2+cap := by
  simp only [edgeWithTerminalRowWork,edgeWithTerminalStreamWork,edgeWithFramedRun,
    PhysicalSourceInputJoin.edge_framing_records_value]
  cases parsed : (PhysicalSourceInputJoin.edge source).1 with
  | none => exact Nat.le_add_right _ _
  | some encoded =>
    obtain ⟨n,D⟩ := encoded
    let parse := (PhysicalSourceInputJoin.edge source).2
    let prices := PhysicalBinaryEdgeWire.decodeWithControl D
    let new := runWithPhysicalRowControl κ prices.1.1 mode tape
    let old := runWithPhysicalStreamControl κ prices.1.1 mode tape
    have fees : new.1=old.1 := (run_physical_row_reference κ prices.1.1 mode tape).1
    have more : new.2.2≤old.2.2+cap := run_physical_row_paid κ prices.1.1 mode tape cap (paid D parsed)
    change parse+(prices.1.2+(new.1.2+new.2.2)) ≤ parse+(prices.1.2+(old.1.2+old.2.2))+cap
    rw [fees]
    omega


/-- The line result consumed by the measured original edge output conversion. -/
def terminalRowLineResult {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) : Option (PhysicalAmplifiedVertexSolver.Result (lineSize n)) :=
  let controls := BinarySolverOuterControls.edge n κ
  let line := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
  match (PhysicalSourceReadback.runWithTerminalCharge line).1 with
  | none => none
  | some (plan,dispatch,readback) =>
    (PaidVertexAmplification.runWithPlanRowWork line (roundWithGadgetWork D mode)
      controls.draws controls.extra controls.confidence plan dispatch readback tape).1.1

set_option maxHeartbeats 1500000 in
theorem edge_terminal_row_observe_line (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edgeWithTerminalRowWork κ mode source tape).1.1.map observeWireEdge =
      match (PhysicalSourceInputJoin.edge source).1 with
      | none => none
      | some ⟨n,D⟩ =>
        let raw := (PhysicalBinaryEdgeWire.decodeWithCost D).1
        (terminalRowLineResult κ raw mode tape).map (fun r =>
          (⟨n,((BinaryEdgeProjection.outputWithControl raw r.output).1.1,r.suffix)⟩ :
            Σ m,EncodedEdgeSolver.Output m × Bits)) := by
  simp only [edgeWithTerminalRowWork,edgeWithFramedRun,PhysicalSourceInputJoin.edge_framing_records_value]
  cases (PhysicalSourceInputJoin.edge source).1 with
  | none => rfl
  | some accepted =>
    obtain ⟨n,D⟩ := accepted
    let raw := (PhysicalBinaryEdgeWire.decodeWithControl D).1.1
    let line := (PhysicalAmplifiedBinaryEdge.lineWithControl raw).1.1
    let controls := BinarySolverOuterControls.edge n κ
    simp only [runOnWithTerminalRowBoundary,runOnWithTerminalAmplificationBoundary,runWithPhysicalAmplificationControl,
      terminalRowLineResult,PhysicalBinaryEdgeWire.decodeWithCost,PhysicalAmplifiedBinaryEdge.lineWithCost]
    cases (PhysicalSourceReadback.runWithTerminalCharge line).1 with
    | none => rfl
    | some data =>
      obtain ⟨plan,dispatch,reader⟩ := data
      simp only [finishWithControl]
      cases (PaidVertexAmplification.runWithPlanRowWork line (roundWithGadgetWork raw mode)
        controls.draws controls.extra controls.confidence plan dispatch reader tape).1.1 <;> rfl


/-- The measured original edge source with explicit sample and row stacks. -/
def edgeWithTerminalFrameStackWork (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    Read (Σ n,EdgeResult n) × (BoundaryWork × ℕ) :=
  edgeWithFramedRun (fun {n} =>
    runOnWithTerminalAmplificationBoundary (@PaidVertexAmplification.runWithPlanFrameStackWork (lineSize n)))
    κ mode source tape

theorem edge_terminal_frame_stack_reference (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    edgeWithTerminalFrameStackWork κ mode source tape=edgeWithTerminalRowWork κ mode source tape := by
  unfold edgeWithTerminalFrameStackWork edgeWithTerminalRowWork runOnWithTerminalRowBoundary
  have same {m : ℕ} : @PaidVertexAmplification.runWithPlanFrameStackWork m=@PaidVertexAmplification.runWithPlanRowWork m := by
    funext data round draw extra confidence plan dispatch readback bits
    exact PaidVertexAmplification.runWithPlanFrameStackWork_reference data round draw extra confidence plan dispatch readback bits
  simp only [same]

/-- Continue on the retained line input and cover. The previous preparation
and dispatch phase has its own work account. -/
def continueWithPlan {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let followed := PaidVertexAmplification.runWithPlan line (round D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  finish D controls.paid controls.paid followed

def continueWithPlanUsing (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let followed := PaidVertexAmplification.runWithPlan line (roundUsing rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  finish D controls.paid controls.paid followed

/-- The output pullback depends only on the chosen line cut and tape. -/
theorem continueWithPlanUsing_observe (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    let controls := BinarySolverOuterControls.edge n κ
    let followed := PaidVertexAmplification.runWithPlan line (roundUsing rounding D mode)
      controls.draws controls.extra controls.confidence plan 0 0 tape
    (continueWithPlanUsing rounding κ D mode line plan tape).1.map EdgeResult.observe =
      (followed.1.map PhysicalAmplifiedVertexSolver.Result.observe).map
        (fun (out,rest) => ((BinaryEdgeProjection.output D out).1,rest)) := by
  simp only [continueWithPlanUsing,finish_value,Option.map_map,Function.comp_def]
  rfl

theorem continueWithPlanUsing_paid (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    let controls := BinarySolverOuterControls.edge n κ
    let followed := PaidVertexAmplification.runWithPlan line (roundUsing rounding D mode)
      controls.draws controls.extra controls.confidence plan 0 0 tape
    (continueWithPlanUsing rounding κ D mode line plan tape).2 ≤ controls.paid+followed.2+BinaryEdgeProjection.outputBudget n :=
  finish_paid _ _ _ _

theorem continueWithPlanUsing_reference {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    continueWithPlanUsing PaidVertexRounding.runner κ D mode line plan tape = continueWithPlan κ D mode line plan tape := rfl

/-- Include the explicit row and sample stacks and control work for the
final edge projection. -/
def continueWithPlanWithControl (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithPlanFrameStackWork line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1,projected.1.2+chosen.2+projected.2)

/-- Charge addressed row storage while sampling the retained line cover. -/
def continueWithPlanWithAddressedFrames (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithPlanAddressedStackWork line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1050000 in
theorem continueWithPlanWithAddressedFrames_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithControl rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithControl rounding κ D mode line plan tape
    let actual := continueWithPlanWithAddressedFrames rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      (controls.extra+1)*BinaryRowFrameCodec.runBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let setup := BinaryAmplificationPreparation.prepare line.costs controls.draws controls.extra controls.confidence
  let prior := PaidVertexAmplification.runWithPlanFrameStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let actual := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have width (bits : Bits) :
      (PaidVertexSampling.fromPlanWithFrameStack line setup.costs round setup.trials plan bits).1.2.size ≤ B := by
    have first := PaidVertexAmplification.firstFrameSample_paid line round controls.draws controls.extra
      controls.confidence plan 0 0 bits
    change (PaidVertexSampling.fromPlanWithFrameStack line setup.costs round setup.trials plan bits).1.2 ≤
      (prior bits).1.2 at first
    have lower : (prior bits).1.2 ≤ (project (prior bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (prior bits).1
    have total := paid bits
    change (project (prior bits).1).1.2+(prior bits).2+(project (prior bits).1).2 ≤ B at total
    exact (BinaryNaturalOperations.size_le_self _).trans (first.trans (by omega))
  have related := PaidVertexAmplification.runWithPlanAddressedStackWork_refines
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun _ _ row _ bits _ seen =>
      roundUsingWithControl_result_paid rounding accounted D mode setup.trials
        ⟨line.adjacency, row, setup.costs⟩ bits seen) width
  change (actual tape).1 = (prior tape).1 ∧ (actual tape).2 ≤ (prior tape).2+
    (controls.extra+1)*BinaryRowFrameCodec.runBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) B
    at related
  change (project (actual tape).1).1.1 = (project (prior tape).1).1.1 ∧
    (project (actual tape).1).1.2+(actual tape).2+(project (actual tape).1).2 ≤
      (project (prior tape).1).1.2+(prior tape).2+(project (prior tape).1).2+
        (controls.extra+1)*BinaryRowFrameCodec.runBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) B
  rw [related.1]
  exact ⟨rfl, by omega⟩

/-- Store the reached line-cover samples before projecting the selected
result to the original edge mask. -/
def continueWithPlanWithSampleFrames (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithAddressedSampleFrames line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithSampleFrames_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithAddressedFrames rounding κ D mode line plan tape
    let actual := continueWithPlanWithSampleFrames rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+AddressedSampleFrameCodec.budget (lineSize n) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithAddressedSampleFrames line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  obtain ⟨work, measured, restored⟩ := PaidVertexAmplification.runWithAddressedSampleFrames_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  change after tape = ((before tape).1,(before tape).2+work) at restored
  change (project (after tape).1).1.1 = (project (before tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (before tape).1).1.2+(before tape).2+(project (before tape).1).2+
        AddressedSampleFrameCodec.budget (lineSize n) (controls.extra+1) B
  rw [restored]
  dsimp only
  exact ⟨rfl, by omega⟩

def continueWithPlanWithDirectSampleStorage (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithDirectSampleStorage line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithDirectSampleStorage_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithSampleFrames rounding κ D mode line plan tape
    let actual := continueWithPlanWithDirectSampleStorage rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      PaidVertexAmplification.directSampleStorageBudget (lineSize n) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithAddressedSampleFrames line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithDirectSampleStorage line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  have compared := PaidVertexAmplification.runWithDirectSampleStorage_frames_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2+
    PaidVertexAmplification.directSampleStorageBudget (lineSize n) (controls.extra+1) B := compared.2
  change (project (after tape).1).1.1 = (project (stored tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (stored tape).1).1.2+(stored tape).2+(project (stored tape).1).2+
        PaidVertexAmplification.directSampleStorageBudget (lineSize n) (controls.extra+1) B
  rw [equal]
  exact ⟨rfl, by omega⟩

theorem continueWithPlanWithControl_value (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    (continueWithPlanWithControl rounding κ D mode line plan tape).1 =
      (continueWithPlanUsing rounding κ D mode line plan tape).1 := by
  have agree : (fun T r bits => (roundUsingWithControl rounding D mode T r bits).1) =
      (fun T r bits => (roundUsing rounding D mode T r bits).1) := by
    funext T r bits
    exact roundUsingWithControl_value rounding D mode T r bits
  simp only [continueWithPlanWithControl,continueWithPlanUsing,finish_control_value,finish_value,
    PaidVertexAmplification.runWithPlanFrameStackWork_value,PaidVertexAmplification.runWithPlan_value,agree]

theorem continueWithPlanWithControl_paid (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    let controls := BinarySolverOuterControls.edge n κ
    let chosen := PaidVertexAmplification.runWithPlanFrameStackWork line (roundUsingWithControl rounding D mode)
      controls.draws controls.extra controls.confidence plan 0 0 tape
    (continueWithPlanWithControl rounding κ D mode line plan tape).2 ≤ controls.paid+(chosen.1.2+chosen.2)+
      BinaryEdgeProjection.outputBudget n+BinaryEdgeProjection.outputControlBudget n := by
  dsimp only
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithPlanFrameStackWork line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  have old := finish_paid D controls.paid controls.paid chosen.1
  have extra := finish_control_paid D controls.paid controls.paid chosen.1
  have combined := Nat.add_le_add (Nat.add_le_add_right old chosen.2) extra
  change (finish D controls.paid controls.paid chosen.1).2+chosen.2+
      (finishWithControl D controls.paid controls.paid chosen.1).2 ≤
    controls.paid+(chosen.1.2+chosen.2)+BinaryEdgeProjection.outputBudget n+BinaryEdgeProjection.outputControlBudget n
  exact combined.trans_eq (by ac_rfl)

private theorem finish_setup_observe {n : ℕ} (D : Input n) (a b sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finish D a sunk r).1.map EdgeResult.observe = (finish D b sunk r).1.map EdgeResult.observe := by
  simp only [finish_value,Option.map_map,Function.comp_def,PhysicalAmplifiedBinaryEdge.finish,EdgeResult.observe]

attribute [local irreducible] PaidVertexAmplification.runWithPlan in
set_option maxHeartbeats 700000 in
theorem continueWithPlan_comparison {n : ℕ} (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (tape : Bits) :
    let line := (PhysicalAmplifiedBinaryEdge.lineWithCost D).1
    let plan := PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput line).1
    let next := continueWithPlan κ D mode line plan tape
    let old := run κ D mode tape
    next.1.map EdgeResult.observe = old.1.map EdgeResult.observe ∧ next.2 ≤ old.2 := by
  let controls := BinarySolverOuterControls.edge n κ
  let line := PhysicalAmplifiedBinaryEdge.lineWithCost D
  let cover := BinaryFractionalGuesses.solveInput line.1
  let reader := DirectBinaryEdgeWire.read cover.1
  let setup := line.2+controls.paid
  let before := PaidVertexAmplification.runWithPlan line.1 (round D mode)
    controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 tape
  let after := PaidVertexAmplification.runWithPlan line.1 (round D mode)
    controls.draws controls.extra controls.confidence reader.1 0 0 tape
  have same : (after.1.map PhysicalAmplifiedVertexSolver.Result.observe,after.2) =
      (before.1.map PhysicalAmplifiedVertexSolver.Result.observe,before.2) :=
    PaidVertexAmplification.runWithPlan_headers line.1 (round D mode)
      controls.draws controls.extra controls.confidence reader.1 cover.2 reader.2 0 0 tape
  have sunk : controls.paid ≤ setup+cover.2+reader.2+0 := by
    unfold setup
    omega
  have fee : after.2 = before.2 :=
    congrArg (fun p : Option (EncodedVertexSolver.Output (lineSize n) × Bits) × ℕ => p.2) same
  have compared := finish_headers D setup (setup+cover.2+reader.2) controls.paid 0
    (congrArg Prod.fst same) fee sunk
  have plan : reader.1 = PhysicalCoverReader.plan cover.1 := DirectBinaryEdgeWire.read_value _
  unfold run runWithLineControl runWithBoundaryControl runWithRunner continueWithPlan
  dsimp only
  change (finish D controls.paid controls.paid
      (PaidVertexAmplification.runWithPlan line.1 (round D mode) controls.draws controls.extra
        controls.confidence (PhysicalCoverReader.plan cover.1) 0 0 tape)).1.map EdgeResult.observe = _ ∧ _
  rw [← plan]
  change (finish D controls.paid controls.paid after).1.map EdgeResult.observe =
    (finish D setup (setup+cover.2+reader.2) before).1.map EdgeResult.observe ∧
    (finish D controls.paid controls.paid after).2 ≤ (finish D setup (setup+cover.2+reader.2) before).2
  refine ⟨(finish_setup_observe D controls.paid setup controls.paid after).trans compared.1,?_⟩
  have sameCharge : (finish D controls.paid controls.paid after).2 = (finish D setup controls.paid after).2 := by
    unfold finish finishWithControl
    cases after.1 <;> rfl
  simpa only [sameCharge,Nat.add_zero] using compared.2.1

def continueWithPlanWithLiveSampleStorage (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithLiveSampleStorage line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithLiveSampleStorage_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithSampleFrames rounding κ D mode line plan tape
    let actual := continueWithPlanWithLiveSampleStorage rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      PaidVertexAmplification.liveSampleStorageBudget (lineSize n) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithAddressedSampleFrames line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithLiveSampleStorage line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  have compared := PaidVertexAmplification.runWithLiveSampleStorage_frames_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2+
    PaidVertexAmplification.liveSampleStorageBudget (lineSize n) (controls.extra+1) B := compared.2
  change (project (after tape).1).1.1 = (project (stored tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (stored tape).1).1.2+(stored tape).2+(project (stored tape).1).2+
        PaidVertexAmplification.liveSampleStorageBudget (lineSize n) (controls.extra+1) B
  rw [equal]
  exact ⟨rfl, by omega⟩

def continueWithPlanWithSharedLiveStorage (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithSharedLiveStorage line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithSharedLiveStorage_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithLiveSampleStorage rounding κ D mode line plan tape
    let actual := continueWithPlanWithSharedLiveStorage rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      PaidVertexAmplification.sharedLiveStorageBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithLiveSampleStorage line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithSharedLiveStorage line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  have compared := PaidVertexAmplification.runWithSharedLiveStorage_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2+
    PaidVertexAmplification.sharedLiveStorageBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := compared.2
  change (project (after tape).1).1.1 = (project (stored tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (stored tape).1).1.2+(stored tape).2+(project (stored tape).1).2+
        PaidVertexAmplification.sharedLiveStorageBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B
  rw [equal]
  exact ⟨rfl, by omega⟩

def continueWithPlanWithChargedSampleReadback (rounding : VertexRunner) {n : ℕ} (κ : ℕ)
    (D : Input n) (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithChargedSampleReadback line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1,projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithChargedSampleReadback_refines (rounding : VertexRunner) {n : ℕ} (κ : ℕ)
    (D : Input n) (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) :
    let prior := continueWithPlanWithSharedLiveStorage rounding κ D mode line plan tape
    let actual := continueWithPlanWithChargedSampleReadback rounding κ D mode line plan tape
    let count := (BinarySolverOuterControls.edge n κ).extra+1
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+count*PaidVertexAmplification.sampleReadbackBudget count := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let prior := PaidVertexAmplification.runWithSharedLiveStorage line round controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let actual := PaidVertexAmplification.runWithChargedSampleReadback line round controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let project := finishWithControl D controls.paid controls.paid
  obtain ⟨work,paid,equal⟩ := PaidVertexAmplification.runWithChargedSampleReadback_refines
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
  change actual = (prior.1,prior.2+work) at equal
  change (project actual.1).1.1 = (project prior.1).1.1 ∧
    (project actual.1).1.2+actual.2+(project actual.1).2 ≤
      (project prior.1).1.2+prior.2+(project prior.1).2+
        (controls.extra+1)*PaidVertexAmplification.sampleReadbackBudget (controls.extra+1)
  rw [equal]
  exact ⟨rfl,by dsimp only; omega⟩

def continueWithPlanWithFixedSampleLookup (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithFixedSampleLookup line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithFixedSampleLookup_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithChargedSampleReadback rounding κ D mode line plan tape
    let actual := continueWithPlanWithFixedSampleLookup rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      PaidVertexAmplification.fixedSampleLookupBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithChargedSampleReadback line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithFixedSampleLookup line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  have compared := PaidVertexAmplification.runWithFixedSampleLookup_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2+
    PaidVertexAmplification.fixedSampleLookupBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := compared.2
  change (project (after tape).1).1.1 = (project (stored tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (stored tape).1).1.2+(stored tape).2+(project (stored tape).1).2+
        PaidVertexAmplification.fixedSampleLookupBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B
  rw [equal]
  exact ⟨rfl, by omega⟩

def continueWithPlanWithStreamedSampleRestoration (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithStreamedSampleRestoration line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1100000 in
theorem continueWithPlanWithStreamedSampleRestoration_refines (rounding : VertexRunner) {n B : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let prior := continueWithPlanWithChargedSampleReadback rounding κ D mode line plan tape
    let actual := continueWithPlanWithStreamedSampleRestoration rounding κ D mode line plan tape
    let controls := BinarySolverOuterControls.edge n κ
    actual.1 = prior.1 ∧ actual.2 ≤ prior.2+
      PaidVertexAmplification.streamedSampleRestorationBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let stored := PaidVertexAmplification.runWithChargedSampleReadback line round controls.draws controls.extra
    controls.confidence plan 0 0
  let after := PaidVertexAmplification.runWithStreamedSampleRestoration line round controls.draws controls.extra
    controls.confidence plan 0 0
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (before bits).1.2+(before bits).2 ≤ B := by
    have included : (before bits).1.2 ≤ (project (before bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (before bits).1
    have total := paid bits
    change (project (before bits).1).1.2+(before bits).2+(project (before bits).1).2 ≤ B at total
    omega
  have compared := PaidVertexAmplification.runWithStreamedSampleRestoration_refines_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid
  have equal : (after tape).1 = (stored tape).1 := compared.1
  have measured : (after tape).2 ≤ (stored tape).2+
    PaidVertexAmplification.streamedSampleRestorationBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B := compared.2
  change (project (after tape).1).1.1 = (project (stored tape).1).1.1 ∧
    (project (after tape).1).1.2+(after tape).2+(project (after tape).1).2 ≤
      (project (stored tape).1).1.2+(stored tape).2+(project (stored tape).1).2+
        PaidVertexAmplification.streamedSampleRestorationBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B
  rw [equal]
  exact ⟨rfl, by omega⟩

private theorem finishWithControl_observed {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (previous : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finishWithControl D setup sunk previous).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      (previous.1.map PhysicalAmplifiedVertexSolver.Result.observe).map
        (fun (output,tail) => ((BinaryEdgeProjection.outputWithControl D output).1.1,tail)) := by
  unfold finishWithControl
  cases previous.1 <;> rfl

def continueWithPlanWithMachinePriceSums (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n)) (width : ℕ)
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithMachinePriceSums line width (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1, projected.1.2+chosen.2+projected.2)

theorem continueWithPlanWithMachinePriceSums_observe (rounding : VertexRunner) {n width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    (continueWithPlanWithMachinePriceSums rounding κ D mode line width plan tape).1.map
        PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      (continueWithPlanWithStreamedSampleRestoration rounding κ D mode line plan tape).1.map
        PhysicalAmplifiedEdgeSolver.EdgeResult.observe := by
  let controls := BinarySolverOuterControls.edge n κ
  have same := PaidVertexAmplification.runWithMachinePriceSums_observe line (roundUsingWithControl rounding D mode)
    controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
  simp only [continueWithPlanWithMachinePriceSums,continueWithPlanWithStreamedSampleRestoration,
    finishWithControl_observed]
  exact congrArg (Option.map _) same

private theorem finishWithControl_work {n : ℕ} (D : Input n) (setup sunk : ℕ)
    (r : Read (PhysicalAmplifiedVertexSolver.Result (lineSize n))) :
    (finishWithControl D setup sunk r).1.2+(finishWithControl D setup sunk r).2 =
      sunk+r.2+((r.1.map PhysicalAmplifiedVertexSolver.Result.observe).map fun (output,_) =>
        let decoded := BinaryEdgeProjection.outputWithControl D output
        decoded.1.2+decoded.2).getD 0 := by
  cases found : r.1 <;> simp only [finishWithControl,found,Option.map_none,Option.map_some,Option.getD,
    PhysicalAmplifiedVertexSolver.Result.observe,Nat.add_zero,Nat.add_assoc]

set_option maxHeartbeats 1500000 in
theorem continueWithPlanWithMachinePriceSums_work_le (rounding : VertexRunner) {n B width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B)
    (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let controls := BinarySolverOuterControls.edge n κ
    (continueWithPlanWithMachinePriceSums rounding κ D mode line width plan tape).2 ≤
      (continueWithPlanWithStreamedSampleRestoration rounding κ D mode line plan tape).2+
        PaidVertexAmplification.scoredRestorationBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan)
          width controls.extra B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let stack := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let before := PaidVertexAmplification.runWithStreamedSampleRestoration line round controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachinePriceSums line width round controls.draws controls.extra
    controls.confidence plan 0 0 tape
  let project := finishWithControl D controls.paid controls.paid
  have amplifierPaid (bits : Bits) : (stack bits).1.2+(stack bits).2 ≤ B := by
    have included : (stack bits).1.2 ≤ (project (stack bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (stack bits).1
    have total := paid bits
    change (project (stack bits).1).1.2+(stack bits).2+(project (stack bits).1).2 ≤ B at total
    omega
  obtain ⟨fees,work⟩ := PaidVertexAmplification.runWithMachinePriceSums_paid_of_paid
    line round controls.draws controls.extra controls.confidence plan 0 0 tape
    (fun T input bits _ seen => roundUsingWithControl_result_paid rounding accounted D mode T input bits seen)
    amplifierPaid positive fields
  have same : after.1.1.map PhysicalAmplifiedVertexSolver.Result.observe =
      before.1.1.map PhysicalAmplifiedVertexSolver.Result.observe :=
    PaidVertexAmplification.runWithMachinePriceSums_observe line round controls.draws controls.extra
      controls.confidence plan 0 0 tape positive fields
  change after.1.2 ≤ before.1.2+_ at fees
  change after.2 ≤ before.2+_+_ at work
  have projected : (project after.1).1.2+(project after.1).2 ≤
      (project before.1).1.2+(project before.1).2+MachineSamplePriceFold.selectionFee (lineSize n) width controls.extra := by
    simp only [project,finishWithControl_work,same]
    omega
  change (project after.1).1.2+after.2+(project after.1).2 ≤
    (project before.1).1.2+before.2+(project before.1).2+
      PaidVertexAmplification.scoredRestorationBudget (lineSize n) (ChargedPhysicalVertexSolver.rowsCount plan)
        width controls.extra B
  unfold PaidVertexAmplification.scoredRestorationBudget
  omega

def continueWithPlanWithMachineSampleOrder (rounding : VertexRunner) {n : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n)) (width : ℕ)
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) : Read (EdgeResult n) :=
  let controls := BinarySolverOuterControls.edge n κ
  let chosen := PaidVertexAmplification.runWithMachinePricesAndComparisons line width
    (roundUsingWithControl rounding D mode) controls.draws controls.extra controls.confidence plan 0 0 tape
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1,projected.1.2+chosen.2+projected.2)

set_option maxHeartbeats 1500000 in
theorem continueWithPlanWithMachineSampleOrder_refines (rounding : VertexRunner) {n width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let before := continueWithPlanWithMachinePriceSums rounding κ D mode line width plan tape
    let after := continueWithPlanWithMachineSampleOrder rounding κ D mode line width plan tape
    after.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      before.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    after.2 ≤ before.2+PaidVertexAmplification.machineSampleComparisonBudget (lineSize n) width
      (BinarySolverOuterControls.edge n κ).extra before.2 := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let before := PaidVertexAmplification.runWithMachinePriceSums line width round controls.draws
    controls.extra controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachinePricesAndComparisons line width round controls.draws
    controls.extra controls.confidence plan 0 0 tape
  let project := finishWithControl D controls.paid controls.paid
  have same : after.1.1.map PhysicalAmplifiedVertexSolver.Result.observe =
      before.1.1.map PhysicalAmplifiedVertexSolver.Result.observe :=
    PaidVertexAmplification.runWithMachinePricesAndComparisons_observe line round controls.draws
      controls.extra controls.confidence plan 0 0 tape positive fields
  obtain ⟨fee,work⟩ := PaidVertexAmplification.runWithMachinePricesAndComparisons_paid line round controls.draws
    controls.extra controls.confidence plan 0 0 tape positive fields
  change after.1.2 ≤ before.1.2 at fee
  change after.2 ≤ before.2+PaidVertexAmplification.machineSampleComparisonBudget (lineSize n) width
    controls.extra before.1.2 at work
  let prior := (project before.1).1.2+before.2+(project before.1).2
  have included : before.1.2 ≤ prior := by
    have coversFee : before.1.2 ≤ (project before.1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid before.1
    exact coversFee.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have allowance := PaidVertexAmplification.machineSampleComparisonBudget_mono
    (le_rfl : lineSize n ≤ lineSize n) (le_rfl : width ≤ width) (le_rfl : controls.extra ≤ controls.extra) included
  have projected : (project after.1).1.2+(project after.1).2 ≤ (project before.1).1.2+(project before.1).2 := by
    simp only [project,finishWithControl_work,same]
    omega
  change ((project after.1).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    (project before.1).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) ∧
      (project after.1).1.2+after.2+(project after.1).2 ≤
        prior+PaidVertexAmplification.machineSampleComparisonBudget (lineSize n) width controls.extra prior
  refine ⟨?_,?_⟩
  · simp only [project,finishWithControl_observed]
    exact congrArg (Option.map _) same
  · dsimp only [prior] at allowance ⊢
    omega

private def coverRowsUsing (controls : BinarySolverOuterControls.Controls) (rounding : VertexRunner)
    {n width : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) : Read (EdgeResult n) :=
  let chosen := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons line
    (roundUsingWithControl rounding D mode) controls.draws controls.extra controls.confidence plan 0 0 tape positive fields
  let projected := finishWithControl D controls.paid controls.paid chosen.1
  (projected.1.1,projected.1.2+chosen.2+projected.2)

/-- Compare priced rows on the shared machine arena before projecting the selected line cut. -/
def continueWithPlanWithMachineCoverRows (rounding : VertexRunner) {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    Read (EdgeResult n) :=
  coverRowsUsing (BinarySolverOuterControls.edge n κ) rounding D mode line plan tape positive fields

set_option maxHeartbeats 1800000 in
theorem continueWithPlanWithMachineCoverRows_refines (rounding : VertexRunner) {n width B : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width)
    (accounted : ∀ {m : ℕ} (mode : ChargedVertexModes.Mode) T (input : EncodedUnitCostReplication.Input m) bits
      (cut : Result m), (rounding mode T input bits).1 = some cut → cut.paid ≤ (rounding mode T input bits).2)
    (paid : ∀ bits, (continueWithPlanWithAddressedFrames rounding κ D mode line plan bits).2 ≤ B) :
    let before := continueWithPlanWithMachineSampleOrder rounding κ D mode line width plan tape
    let after := continueWithPlanWithMachineCoverRows rounding κ D mode line plan tape positive fields
    after.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      before.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    after.2 ≤ before.2+PaidVertexAmplification.machineCoverRowsAndComparisonsBudget (lineSize n) width
      (ChargedPhysicalVertexSolver.rowsCount plan) ((BinarySolverOuterControls.edge n κ).extra+1) B := by
  let controls := BinarySolverOuterControls.edge n κ
  let round := roundUsingWithControl rounding D mode
  let stack := PaidVertexAmplification.runWithPlanAddressedStackWork line round controls.draws controls.extra
    controls.confidence plan 0 0
  let before := PaidVertexAmplification.runWithMachinePricesAndComparisons line width round controls.draws
    controls.extra controls.confidence plan 0 0 tape
  let after := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons line round controls.draws
    controls.extra controls.confidence plan 0 0 tape positive fields
  let project := finishWithControl D controls.paid controls.paid
  have earlier (bits : Bits) : (stack bits).1.2+(stack bits).2 ≤ B := by
    have included : (stack bits).1.2 ≤ (project (stack bits).1).1.2 :=
      finishWithControl_fee_le D controls.paid controls.paid (stack bits).1
    have bound := paid bits
    change (project (stack bits).1).1.2+(stack bits).2+(project (stack bits).1).2 ≤ B at bound
    omega
  have accountedRound (T : ℕ) (input : EncodedVertexSolver.RoundingInput (lineSize n)) (bits : Bits)
      (cut : Result (lineSize n)) (seen : (round T input bits).1 = some cut) :
      cut.paid ≤ (round T input bits).2 :=
    roundUsingWithControl_result_paid rounding accounted D mode T input bits seen
  have equal : after.1.1.map PhysicalAmplifiedVertexSolver.Result.observe =
      before.1.1.map PhysicalAmplifiedVertexSolver.Result.observe :=
    PaidVertexAmplification.runWithMachineCoverRowsAndComparisons_observe_of_paid line round
      controls.draws controls.extra controls.confidence plan 0 0 tape positive fields accountedRound earlier
  have work := PaidVertexAmplification.runWithMachineCoverRowsAndComparisons_paid line round controls.draws controls.extra
    controls.confidence plan 0 0 tape positive fields accountedRound earlier
  change after.1.2+after.2 ≤ _ at work
  have projected : (project after.1).1.2+(project after.1).2+before.1.2 =
      (project before.1).1.2+(project before.1).2+after.1.2 := by
    simp only [project,finishWithControl_work,equal]
    omega
  change ((project after.1).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    (project before.1).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe) ∧
    (project after.1).1.2+after.2+(project after.1).2 ≤
      (project before.1).1.2+before.2+(project before.1).2+
        PaidVertexAmplification.machineCoverRowsAndComparisonsBudget (lineSize n) width
          (ChargedPhysicalVertexSolver.rowsCount plan) (controls.extra+1) B
  refine ⟨?_,?_⟩
  · simp only [project,finishWithControl_observed]
    exact congrArg (Option.map _) equal
  · omega

/-- Feed the addressed draw-count program into the original edge line-cover amplifier. -/
def continueWithPlanWithMachineCoverDraws (rounding : VertexRunner) {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits)
    (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    Read (EdgeResult n) :=
  coverRowsUsing (BinarySolverOuterControls.edgeWithMachineDraws n κ) rounding D mode line plan tape positive fields

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem coverRowsUsing_refines (rounding : VertexRunner) {n width cap : ℕ}
    (D : Input n) (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width)
    {prev next : BinarySolverOuterControls.Controls}
    (draw : next.draws = prev.draws) (extra : next.extra = prev.extra)
    (confidence : next.confidence = prev.confidence) (paid : next.paid ≤ prev.paid+cap) :
    let previous := coverRowsUsing prev rounding D mode line plan tape positive fields
    let current := coverRowsUsing next rounding D mode line plan tape positive fields
    current.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      previous.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧ current.2 ≤ previous.2+cap := by
  let sample := fun c : BinarySolverOuterControls.Controls =>
    PaidVertexAmplification.runWithMachineCoverRowsAndComparisons line (roundUsingWithControl rounding D mode)
      c.draws c.extra c.confidence plan 0 0 tape positive fields
  have same : sample next = sample prev := by
    simp only [sample,draw,extra,confidence]
  let close := fun c : BinarySolverOuterControls.Controls => finishWithControl D c.paid c.paid (sample prev).1
  have fit : (close next).1.2+(close next).2 ≤ (close prev).1.2+(close prev).2+cap := by
    simp only [close,finishWithControl_work]
    omega
  change
    (finishWithControl D next.paid next.paid (sample next).1).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      (close prev).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    ((finishWithControl D next.paid next.paid (sample next).1).1.2+(sample next).2+
      (finishWithControl D next.paid next.paid (sample next).1).2) ≤
      (close prev).1.2+(sample prev).2+(close prev).2+cap
  rw [same]
  change (close next).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
    (close prev).1.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    (close next).1.2+(sample prev).2+(close next).2 ≤ (close prev).1.2+(sample prev).2+(close prev).2+cap
  refine ⟨?_,by omega⟩
  simp only [close,finishWithControl_observed]

attribute [local irreducible] BinarySolverOuterControls.edgeWithMachineDraws

theorem continueWithPlanWithMachineCoverDraws_refines (rounding : VertexRunner) {n width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let previous := continueWithPlanWithMachineCoverRows rounding κ D mode line plan tape positive fields
    let current := continueWithPlanWithMachineCoverDraws rounding κ D mode line plan tape positive fields
    current.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      previous.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    current.2 ≤ previous.2+BinarySolverOuterControls.machineDrawsExtra n := by
  obtain ⟨draw,extra,confidence⟩ := BinarySolverOuterControls.edgeWithMachineDraws_values n κ
  unfold continueWithPlanWithMachineCoverRows continueWithPlanWithMachineCoverDraws
  exact coverRowsUsing_refines rounding D mode line plan tape positive fields draw extra confidence
    (BinarySolverOuterControls.edgeWithMachineDraws_paid n κ)

/-- Use fixed scalar arithmetic to set up the addressed edge line-cover run. -/
def continueWithPlanWithMachineCoverArithmetic (rounding : VertexRunner) {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) : Read (EdgeResult n) :=
  coverRowsUsing (BinarySolverOuterControls.edgeWithMachineArithmetic n κ) rounding D mode line plan tape positive fields

attribute [local irreducible] BinarySolverOuterControls.edgeWithMachineArithmetic in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem continueWithPlanWithMachineCoverArithmetic_refines (rounding : VertexRunner) {n width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let previous := continueWithPlanWithMachineCoverDraws rounding κ D mode line plan tape positive fields
    let current := continueWithPlanWithMachineCoverArithmetic rounding κ D mode line plan tape positive fields
    current.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe =
      previous.1.map PhysicalAmplifiedEdgeSolver.EdgeResult.observe ∧
    current.2 ≤ previous.2+BinarySolverOuterControls.machineArithmeticExtra n κ := by
  obtain ⟨draw,extra,confidence,paid⟩ := BinarySolverOuterControls.edgeWithMachineArithmetic_refines n κ
  unfold continueWithPlanWithMachineCoverDraws continueWithPlanWithMachineCoverArithmetic
  exact coverRowsUsing_refines rounding D mode line plan tape positive fields draw extra confidence paid


/-- Use the addressed width clamp for the decoded line plan. -/
def continueWithPlanWithClampedSetup (rounding : VertexRunner) {n width : ℕ} (κ : ℕ) (D : Input n)
    (mode : ChargedVertexModes.Mode) (line : BinaryFractionalGuesses.Input (lineSize n))
    (plan : PhysicalCoverReader.Plan (lineSize n)) (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) : Read (EdgeResult n) :=
  coverRowsUsing (MachineSolverClampedControls.edge n κ) rounding D mode line plan tape positive fields

private theorem coverRowsUsing_addFee (control : BinarySolverOuterControls.Controls) (fee : ℕ)
    (rounding : VertexRunner) {n width : ℕ} (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let old := coverRowsUsing control rounding D mode line plan tape positive fields
    let reached := coverRowsUsing {control with paid := control.paid+fee} rounding D mode line plan tape positive fields
    reached.1.map EdgeResult.observe = old.1.map EdgeResult.observe ∧ reached.2 ≤ old.2+fee :=
  coverRowsUsing_refines (cap := fee) rounding D mode line plan tape positive fields
    (prev := control) (next := {control with paid := control.paid+fee}) rfl rfl rfl le_rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem continueWithPlanWithClampedSetup_spec (rounding : VertexRunner) {n width : ℕ}
    (κ : ℕ) (D : Input n) (mode : ChargedVertexModes.Mode)
    (line : BinaryFractionalGuesses.Input (lineSize n)) (plan : PhysicalCoverReader.Plan (lineSize n))
    (tape : Bits) (positive : 1 ≤ width)
    (fields : ∀ i, BinaryRational.StoredBounded (BinaryFractionalRows.get line.costs i) width) :
    let old := continueWithPlanWithMachineCoverArithmetic rounding κ D mode line plan tape positive fields
    let reached := continueWithPlanWithClampedSetup rounding κ D mode line plan tape positive fields
    reached.1.map EdgeResult.observe = old.1.map EdgeResult.observe ∧
      reached.2 ≤ old.2+(MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2 := by
  simpa only [continueWithPlanWithClampedSetup,continueWithPlanWithMachineCoverArithmetic,
    MachineSolverClampedControls.edge_value] using
    coverRowsUsing_addFee (BinarySolverOuterControls.edgeWithMachineArithmetic n κ)
      (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2 rounding D mode line plan tape positive fields

end DirectedFlowCutGap.PaidDirectEdgeWire
