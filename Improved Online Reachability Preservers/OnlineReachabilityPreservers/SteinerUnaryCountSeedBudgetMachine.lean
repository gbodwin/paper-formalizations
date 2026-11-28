import OnlineReachabilityPreservers.SteinerUnaryBitWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryPreparedSeedBudgetMachine
import OnlineReachabilityPreservers.SteinerStackFrame

/-! Derive both index widths before the native bit-budget arithmetic. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The graph cardinalities and already computed seed coordinates. -/
structure SteinerUnarySeedBudgetCounts where
  arcCount : ℕ
  vertexCount : ℕ
  earlyCount : ℕ
  proposalWidth : ℕ
  hubCount : ℕ

/-- Compute the widths needed to index the vertex and arc populations. -/
def SteinerUnarySeedBudgetCounts.fields (counts : SteinerUnarySeedBudgetCounts) : SteinerUnarySeedBudgetFields where
  arcCount := counts.arcCount
  earlyCount := counts.earlyCount
  proposalWidth := counts.proposalWidth
  hubCount := counts.hubCount
  vertexBits := (counts.vertexCount-1).size
  arcBits := (counts.arcCount-1).size

private abbrev CountIndexWidth := steinerUnaryIndexBitWidthMachine
private abbrev CountBudget := steinerUnaryPreparedSeedBudgetMachine
private instance : Fintype CountIndexWidth.Λ := CountIndexWidth.ΛFin
private instance : Fintype CountIndexWidth.σ := CountIndexWidth.σFin
private instance : Fintype CountBudget.Λ := CountBudget.ΛFin
private instance : Fintype CountBudget.σ := CountBudget.σFin

private inductive CountBudgetLabel where
  | arcs | vertices | archive | feedVertex | measure (vertices : Bool) (label : CountIndexWidth.Λ)
  | saveVertex | feedArc | beginWidths | stageArcWidth | stageVertexWidth | restoreTail | prependArcs
  | budget (label : CountBudget.Λ)
  deriving Fintype

private abbrev CountBudgetRegister := Option Bool × CountIndexWidth.σ × CountBudget.σ
private abbrev CountBudgetProgram := StackMachineTag.Program (Fin 10) Bool CountBudgetLabel CountBudgetRegister

private def countBudgetInitial : CountBudgetRegister := (none,CountIndexWidth.initialState,CountBudget.initialState)
private def countBudgetNext (label : CountBudgetLabel) : CountBudgetProgram := load (fun _ => countBudgetInitial) (goto fun _ => label)
private def countBudgetPop (slot : Fin 10) (code : CountBudgetProgram) : CountBudgetProgram :=
  pop slot (fun _ seen => (seen,CountIndexWidth.initialState,CountBudget.initialState)) code
private def countBudgetTrue (slot : Fin 10) (code : CountBudgetProgram) : CountBudgetProgram := push slot (fun _ => true) code
private def countBudgetField (code : CountBudgetProgram) : CountBudgetProgram := push 0 (fun _ => false) code

private def countBudgetTransfer (source dest : Fin 10) (again : CountBudgetLabel) (finish : CountBudgetProgram) : CountBudgetProgram :=
  countBudgetPop source <| branch (fun r => r.1.isSome) (countBudgetTrue dest (countBudgetNext again)) finish

private def countBudgetCopy (source dest : Fin 10) (again : CountBudgetLabel) (finish : CountBudgetProgram) : CountBudgetProgram :=
  countBudgetPop source <| branch (fun r => r.1.isSome) (push dest (fun r => r.1.getD false) (countBudgetNext again)) finish

private def countBudgetSlots (k : ℕ) (fits : k ≤ 10) : Fin k ↪ Fin 10 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) h)

private abbrev countBudgetWidthSlots := countBudgetSlots 3 (by decide)
private abbrev countBudgetBudgetSlots := countBudgetSlots 6 (by decide)

private def countBudgetWidthTag (vertices : Bool) :
    StackMachineTag Bool Bool CountIndexWidth.Λ CountBudgetLabel CountIndexWidth.σ CountBudgetRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,CountBudget.initialState)
  readRegister r := r.2.1
  writeLabel := .measure vertices
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def countBudgetBudgetTag :
    StackMachineTag Bool Bool CountBudget.Λ CountBudgetLabel CountBudget.σ CountBudgetRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,CountIndexWidth.initialState,r)
  readRegister r := r.2.2
  writeLabel := .budget
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def countBudgetAfterWidth (vertices : Bool) : CountBudgetLabel := if vertices then .saveVertex else .beginWidths

private def countBudgetWidthCode : CountBudgetLabel → StackMachineTag.Program (Fin 3) Bool CountBudgetLabel CountBudgetRegister
  | .measure vertices label => (countBudgetWidthTag vertices).returningStatement (countBudgetAfterWidth vertices) (CountIndexWidth.m label)
  | _ => halt

private def countBudgetBudgetCode : CountBudgetLabel → StackMachineTag.Program (Fin 6) Bool CountBudgetLabel CountBudgetRegister
  | .budget label => countBudgetBudgetTag.statement (CountBudget.m label)
  | _ => halt

private def countBudgetWidthStart (vertices : Bool) : CountBudgetLabel := .measure vertices CountIndexWidth.main
private def countBudgetBudgetStart : CountBudgetLabel := .budget CountBudget.main

private def countBudgetProgram : CountBudgetLabel → CountBudgetProgram
  | .arcs => countBudgetPop 0 <| branch (fun r => r.1 == some true)
      (countBudgetTrue 6 <| countBudgetTrue 7 (countBudgetNext .arcs)) (countBudgetNext .vertices)
  | .vertices => countBudgetPop 0 <| branch (fun r => r.1 == some true)
      (countBudgetTrue 8 (countBudgetNext .vertices)) (countBudgetNext .archive)
  | .archive => countBudgetCopy 0 9 .archive (countBudgetNext .feedVertex)
  | .feedVertex => countBudgetTransfer 8 0 .feedVertex (countBudgetNext (countBudgetWidthStart true))
  | .measure vertices label => StackIndexEmbedding.statement countBudgetWidthSlots (countBudgetWidthCode (.measure vertices label))
  | .saveVertex => countBudgetTransfer 2 8 .saveVertex (countBudgetNext .feedArc)
  | .feedArc => countBudgetTransfer 7 0 .feedArc (countBudgetNext (countBudgetWidthStart false))
  | .beginWidths => countBudgetField (countBudgetNext .stageArcWidth)
  | .stageArcWidth => countBudgetTransfer 2 0 .stageArcWidth (countBudgetField (countBudgetNext .stageVertexWidth))
  | .stageVertexWidth => countBudgetTransfer 8 0 .stageVertexWidth (countBudgetNext .restoreTail)
  | .restoreTail => countBudgetCopy 9 0 .restoreTail (countBudgetField (countBudgetNext .prependArcs))
  | .prependArcs => countBudgetTransfer 6 0 .prependArcs (countBudgetNext countBudgetBudgetStart)
  | .budget label => StackIndexEmbedding.statement countBudgetBudgetSlots (countBudgetBudgetCode (.budget label))

/-- Archive the two cardinalities and three prepared fields while the
index-width machine runs on each cardinality. -/
abbrev steinerUnaryCountSeedBudgetMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := CountBudgetLabel
  main := .arcs
  σ := CountBudgetRegister
  initialState := countBudgetInitial
  m := countBudgetProgram

private def countBudgetTallies (n : ℕ) : List Bool := List.replicate n true

private def countBudgetTapes (word width result arcs arcIn vertexIn tail : List Bool) : Fin 10 → List Bool :=
  ![word,[],width,[],result,[],arcs,arcIn,vertexIn,tail]

private def countBudgetCfg (label : Option CountBudgetLabel) (word width result arcs arcIn vertexIn tail : List Bool) :
    steinerUnaryCountSeedBudgetMachine.Cfg := ⟨label,countBudgetInitial,countBudgetTapes word width result arcs arcIn vertexIn tail⟩

private abbrev CountBudgetRun (a b : steinerUnaryCountSeedBudgetMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryCountSeedBudgetMachine.step a (some b) time

private def countBudgetOne {a b : steinerUnaryCountSeedBudgetMachine.Cfg}
    (move : steinerUnaryCountSeedBudgetMachine.step a = some b) : CountBudgetRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def countBudgetThen {a b c : steinerUnaryCountSeedBudgetMachine.Cfg} {x y : ℕ}
    (first : CountBudgetRun a b x) (second : CountBudgetRun b c y) : CountBudgetRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def countBudgetRelax {a b : steinerUnaryCountSeedBudgetMachine.Cfg} {x y : ℕ}
    (run : CountBudgetRun a b x) (bound : x ≤ y) : CountBudgetRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private def countBudgetTail (counts : SteinerUnarySeedBudgetCounts) : List Bool :=
  countBudgetTallies counts.earlyCount++false::(countBudgetTallies counts.proposalWidth++false::(countBudgetTallies counts.hubCount++[false]))

/-- Arc count, vertex count, early count, proposal width and hub count. -/
def encodeSteinerUnaryCountSeedBudget (counts : SteinerUnarySeedBudgetCounts) : List Bool :=
  countBudgetTallies counts.arcCount++false::(countBudgetTallies counts.vertexCount++false::countBudgetTail counts)

/-- The exact prepared budget after deriving the two index lengths. -/
def steinerUnaryCountSeedBudgetAnswer (counts : SteinerUnarySeedBudgetCounts) : List Bool :=
  steinerUnaryPreparedSeedBudgetAnswer counts.fields

private theorem countBudgetUpdate0 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 0 new = countBudgetTapes new width result arcs arcIn vertexIn tail := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetUpdate2 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 2 new = countBudgetTapes word new result arcs arcIn vertexIn tail := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetUpdate6 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 6 new = countBudgetTapes word width result new arcIn vertexIn tail := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetUpdate7 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 7 new = countBudgetTapes word width result arcs new vertexIn tail := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetUpdate8 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 8 new = countBudgetTapes word width result arcs arcIn new tail := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetUpdate9 (word width result arcs arcIn vertexIn tail new : List Bool) :
    Function.update (countBudgetTapes word width result arcs arcIn vertexIn tail) 9 new = countBudgetTapes word width result arcs arcIn vertexIn new := by
  funext i
  fin_cases i <;> simp [countBudgetTapes,Function.update]

private theorem countBudgetAppend_push (n : ℕ) (tail : List Bool) :
    countBudgetTallies n++true::tail = countBudgetTallies (n+1)++tail := by
  simp only [countBudgetTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem countBudgetArcs_push (word arcs arcIn : List Bool) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetCfg (some .arcs) (true::word) [] [] arcs arcIn [] []) =
      some (countBudgetCfg (some .arcs) word [] [] (true::arcs) (true::arcIn) [] []) := by
  simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
    countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate0,countBudgetUpdate6,countBudgetUpdate7]
  rfl

private theorem countBudgetArcs_end (word arcs arcIn : List Bool) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetCfg (some .arcs) (false::word) [] [] arcs arcIn [] []) =
      some (countBudgetCfg (some .vertices) word [] [] arcs arcIn [] []) := by
  simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
    countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate0,countBudgetUpdate6,countBudgetUpdate7]
  rfl

private def countBudgetReadArcs (n : ℕ) (word arcs arcIn : List Bool) :
    CountBudgetRun (countBudgetCfg (some .arcs) (countBudgetTallies n++false::word) [] [] arcs arcIn [] [])
      (countBudgetCfg (some .vertices) word [] [] (countBudgetTallies n++arcs) (countBudgetTallies n++arcIn) [] []) (n+1) := by
  induction n generalizing arcs arcIn with
  | zero => exact countBudgetOne (countBudgetArcs_end word arcs arcIn)
  | succ n ih =>
    have run := countBudgetThen (countBudgetOne (countBudgetArcs_push _ arcs arcIn)) (ih (true::arcs) (true::arcIn))
    rw [countBudgetAppend_push,countBudgetAppend_push] at run
    exact countBudgetRelax run (by omega)

private theorem countBudgetVertices_push (word arcs arcIn vertexIn : List Bool) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetCfg (some .vertices) (true::word) [] [] arcs arcIn vertexIn []) =
      some (countBudgetCfg (some .vertices) word [] [] arcs arcIn (true::vertexIn) []) := by
  simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
    countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate0,countBudgetUpdate8]
  rfl

private theorem countBudgetVertices_end (word arcs arcIn vertexIn : List Bool) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetCfg (some .vertices) (false::word) [] [] arcs arcIn vertexIn []) =
      some (countBudgetCfg (some .archive) word [] [] arcs arcIn vertexIn []) := by
  simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
    countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate0,countBudgetUpdate8]
  rfl

private def countBudgetReadVertices (n : ℕ) (word arcs arcIn vertexIn : List Bool) :
    CountBudgetRun (countBudgetCfg (some .vertices) (countBudgetTallies n++false::word) [] [] arcs arcIn vertexIn [])
      (countBudgetCfg (some .archive) word [] [] arcs arcIn (countBudgetTallies n++vertexIn) []) (n+1) := by
  induction n generalizing vertexIn with
  | zero => exact countBudgetOne (countBudgetVertices_end word arcs arcIn vertexIn)
  | succ n ih =>
    have run := countBudgetThen (countBudgetOne (countBudgetVertices_push _ arcs arcIn vertexIn)) (ih (true::vertexIn))
    rw [countBudgetAppend_push] at run
    exact countBudgetRelax run (by omega)

private def countBudgetMoveWord (phase : List Bool → List Bool → steinerUnaryCountSeedBudgetMachine.Cfg)
    (done : List Bool → steinerUnaryCountSeedBudgetMachine.Cfg)
    (move : ∀ s src dst, steinerUnaryCountSeedBudgetMachine.step (phase (s::src) dst) = some (phase src (s::dst)))
    (finish : ∀ dst, steinerUnaryCountSeedBudgetMachine.step (phase [] dst) = some (done dst))
    (src dst : List Bool) : CountBudgetRun (phase src dst) (done (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact countBudgetOne (finish dst)
  | cons symbol src ih =>
    have run := countBudgetThen (countBudgetOne (move symbol src dst)) (ih (symbol::dst))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def countBudgetMoveTallies (phase : List Bool → List Bool → steinerUnaryCountSeedBudgetMachine.Cfg)
    (done : List Bool → steinerUnaryCountSeedBudgetMachine.Cfg)
    (move : ∀ src dst, steinerUnaryCountSeedBudgetMachine.step (phase (true::src) dst) = some (phase src (true::dst)))
    (finish : ∀ dst, steinerUnaryCountSeedBudgetMachine.step (phase [] dst) = some (done dst))
    (n : ℕ) (dst : List Bool) : CountBudgetRun (phase (countBudgetTallies n) dst) (done (countBudgetTallies n++dst)) (n+1) := by
  induction n generalizing dst with
  | zero => exact countBudgetOne (finish dst)
  | succ n ih =>
    have run := countBudgetThen (countBudgetOne (move _ dst)) (ih (true::dst))
    rw [countBudgetAppend_push] at run
    exact countBudgetRelax run (by omega)

private theorem countBudgetBegin (width arcs vertexIn tail : List Bool) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetCfg (some .beginWidths) [] width [] arcs [] vertexIn tail) =
      some (countBudgetCfg (some .stageArcWidth) [false] width [] arcs [] vertexIn tail) := by
  simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
    countBudgetField,countBudgetNext,countBudgetUpdate0]
  rfl

private def countBudgetArchive (src dst arcs arcIn vertexIn : List Bool) :
    CountBudgetRun (countBudgetCfg (some .archive) src [] [] arcs arcIn vertexIn dst)
      (countBudgetCfg (some .feedVertex) [] [] [] arcs arcIn vertexIn (src.reverse++dst)) (src.length+1) := by
  refine countBudgetMoveWord (fun remaining output => countBudgetCfg (some .archive) remaining [] [] arcs arcIn vertexIn output)
    (fun output => countBudgetCfg (some .feedVertex) [] [] [] arcs arcIn vertexIn output) ?_ ?_ src dst
  · intro symbol remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetCopy,countBudgetPop,countBudgetNext,countBudgetUpdate0, countBudgetUpdate9]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetCopy,countBudgetPop,countBudgetNext,countBudgetUpdate0, countBudgetUpdate9]
    rfl

private def countBudgetFeedVertex (n : ℕ) (dst arcs arcIn tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some .feedVertex) dst [] [] arcs arcIn (countBudgetTallies n) tail)
      (countBudgetCfg (some (countBudgetWidthStart true)) (countBudgetTallies n++dst) [] [] arcs arcIn [] tail) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .feedVertex) output [] [] arcs arcIn remaining tail)
    (fun output => countBudgetCfg (some (countBudgetWidthStart true)) output [] [] arcs arcIn [] tail) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate8, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate8, countBudgetUpdate0]
    rfl

private def countBudgetSaveVertex (n : ℕ) (dst arcs arcIn tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some .saveVertex) [] (countBudgetTallies n) [] arcs arcIn dst tail)
      (countBudgetCfg (some .feedArc) [] [] [] arcs arcIn (countBudgetTallies n++dst) tail) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .saveVertex) [] remaining [] arcs arcIn output tail)
    (fun output => countBudgetCfg (some .feedArc) [] [] [] arcs arcIn output tail) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate2, countBudgetUpdate8]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate2, countBudgetUpdate8]
    rfl

private def countBudgetFeedArc (n : ℕ) (dst arcs vertexIn tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some .feedArc) dst [] [] arcs (countBudgetTallies n) vertexIn tail)
      (countBudgetCfg (some (countBudgetWidthStart false)) (countBudgetTallies n++dst) [] [] arcs [] vertexIn tail) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .feedArc) output [] [] arcs remaining vertexIn tail)
    (fun output => countBudgetCfg (some (countBudgetWidthStart false)) output [] [] arcs [] vertexIn tail) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate7, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate7, countBudgetUpdate0]
    rfl

private def countBudgetStageArcWidth (n : ℕ) (dst arcs vertexIn tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some .stageArcWidth) dst (countBudgetTallies n) [] arcs [] vertexIn tail)
      (countBudgetCfg (some .stageVertexWidth) (false::(countBudgetTallies n++dst)) [] [] arcs [] vertexIn tail) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .stageArcWidth) output remaining [] arcs [] vertexIn tail)
    (fun output => countBudgetCfg (some .stageVertexWidth) (false::output) [] [] arcs [] vertexIn tail) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetField,countBudgetUpdate2, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetField,countBudgetUpdate2, countBudgetUpdate0]
    rfl

private def countBudgetStageVertexWidth (n : ℕ) (dst arcs tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some .stageVertexWidth) dst [] [] arcs [] (countBudgetTallies n) tail)
      (countBudgetCfg (some .restoreTail) (countBudgetTallies n++dst) [] [] arcs [] [] tail) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .stageVertexWidth) output [] [] arcs [] remaining tail)
    (fun output => countBudgetCfg (some .restoreTail) output [] [] arcs [] [] tail) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate8, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate8, countBudgetUpdate0]
    rfl

private def countBudgetRestoreTail (src dst arcs : List Bool) :
    CountBudgetRun (countBudgetCfg (some .restoreTail) dst [] [] arcs [] [] src)
      (countBudgetCfg (some .prependArcs) (false::(src.reverse++dst)) [] [] arcs [] [] []) (src.length+1) := by
  refine countBudgetMoveWord (fun remaining output => countBudgetCfg (some .restoreTail) output [] [] arcs [] [] remaining)
    (fun output => countBudgetCfg (some .prependArcs) (false::output) [] [] arcs [] [] []) ?_ ?_ src dst
  · intro symbol remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetCopy,countBudgetPop,countBudgetNext,countBudgetField,countBudgetUpdate9, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetCopy,countBudgetPop,countBudgetNext,countBudgetField,countBudgetUpdate9, countBudgetUpdate0]
    rfl

private def countBudgetPrependArcs (n : ℕ) (dst : List Bool) :
    CountBudgetRun (countBudgetCfg (some .prependArcs) dst [] [] (countBudgetTallies n) [] [] [])
      (countBudgetCfg (some countBudgetBudgetStart) (countBudgetTallies n++dst) [] [] [] [] [] []) (n+1) := by
  refine countBudgetMoveTallies (fun remaining output => countBudgetCfg (some .prependArcs) output [] [] remaining [] [] [])
    (fun output => countBudgetCfg (some countBudgetBudgetStart) output [] [] [] [] [] []) ?_ ?_ n dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate6, countBudgetUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryCountSeedBudgetMachine,countBudgetCfg,TM2.step,TM2.stepAux,countBudgetProgram,
      countBudgetTransfer,countBudgetPop,countBudgetTrue,countBudgetNext,countBudgetUpdate6, countBudgetUpdate0]
    rfl

private theorem countBudgetMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 10)
    (active : Fin k → List Bool) (extra expected : Fin 10 → List Bool)
    (inside : ∀ i, active i = expected (slots i)) (outside : ∀ j, (∀ i, slots i ≠ j) → extra j = expected j) :
    StackIndexEmbedding.tapesAt slots active extra = expected := by
  funext j
  by_cases found : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    exact inside i
  · have absent : ∀ i, slots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra slots _ _ absent]
    exact outside j absent

private def countBudgetLift {C : Type} {base : C → Option C} (mounted : C → steinerUnaryCountSeedBudgetMachine.Cfg)
    (simulate : ∀ {a b : C}, base a = some b → steinerUnaryCountSeedBudgetMachine.step (mounted a) = some (mounted b))
    {a b : C} {entry exit : steinerUnaryCountSeedBudgetMachine.Cfg} {time : ℕ}
    (initial : mounted a = entry) (terminal : mounted b = exit)
    (run : EvalsToInTime base a (some b) time) : CountBudgetRun entry exit time := by
  have moved := iterate_map_some (base := base) mounted (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def countBudgetWidthMounted (vertices : Bool) (arcs arcIn vertexIn tail : List Bool)
    (c : CountIndexWidth.Cfg) : steinerUnaryCountSeedBudgetMachine.Cfg :=
  StackIndexEmbedding.configuration countBudgetWidthSlots (countBudgetTapes [] [] [] arcs arcIn vertexIn tail)
    ((countBudgetWidthTag vertices).returningConfiguration (countBudgetAfterWidth vertices) c)

private theorem countBudgetWidthStep (vertices : Bool) (arcs arcIn vertexIn tail : List Bool)
    {a b : CountIndexWidth.Cfg} (move : CountIndexWidth.step a = some b) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetWidthMounted vertices arcs arcIn vertexIn tail a) =
      some (countBudgetWidthMounted vertices arcs arcIn vertexIn tail b) := by
  have tagged := (countBudgetWidthTag vertices).step_embedded_return (countBudgetAfterWidth vertices)
    (base := CountIndexWidth.m) (host := countBudgetWidthCode) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on countBudgetWidthSlots (base := countBudgetWidthCode)
    (countBudgetTapes [] [] [] arcs arcIn vertexIn tail)
    ((countBudgetWidthTag vertices).returningConfiguration (countBudgetAfterWidth vertices) a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem countBudgetWidthTapes (vertices : Bool) (word width arcs arcIn vertexIn tail : List Bool)
    (c : CountIndexWidth.Cfg) (shape : c.stk = ![word,[],width]) :
    (countBudgetWidthMounted vertices arcs arcIn vertexIn tail c).stk = countBudgetTapes word width [] arcs arcIn vertexIn tail := by
  change StackIndexEmbedding.tapesAt countBudgetWidthSlots (fun i => (c.stk i).map id)
    (countBudgetTapes [] [] [] arcs arcIn vertexIn tail) = _
  apply countBudgetMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outside2 : j ≠ 2 := fun same => outside 2 same.symm
    have same0 := congrFun (countBudgetUpdate0 [] [] [] arcs arcIn vertexIn tail word) j
    have same2 := congrFun (countBudgetUpdate2 word [] [] arcs arcIn vertexIn tail width) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside2] at same2
    exact same0.trans same2

private theorem countBudgetWidthInit (vertices : Bool) (word arcs arcIn vertexIn tail : List Bool) :
    countBudgetWidthMounted vertices arcs arcIn vertexIn tail (initList CountIndexWidth word) =
      countBudgetCfg (some (countBudgetWidthStart vertices)) word [] [] arcs arcIn vertexIn tail := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨some (countBudgetWidthStart vertices),countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  exact countBudgetWidthTapes vertices word [] arcs arcIn vertexIn tail _ (by funext i; fin_cases i <;> rfl)

private theorem countBudgetWidthHalt (vertices : Bool) (width arcs arcIn vertexIn tail : List Bool) :
    countBudgetWidthMounted vertices arcs arcIn vertexIn tail (haltList CountIndexWidth width) =
      countBudgetCfg (some (countBudgetAfterWidth vertices)) [] width [] arcs arcIn vertexIn tail := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨some (countBudgetAfterWidth vertices),countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  exact countBudgetWidthTapes vertices [] width arcs arcIn vertexIn tail _ (by funext i; fin_cases i <;> rfl)

private noncomputable def countBudgetWidthRun (vertices : Bool) (n : ℕ) (arcs arcIn vertexIn tail : List Bool) :
    CountBudgetRun (countBudgetCfg (some (countBudgetWidthStart vertices)) (countBudgetTallies n) [] [] arcs arcIn vertexIn tail)
      (countBudgetCfg (some (countBudgetAfterWidth vertices)) [] (countBudgetTallies (n-1).size) [] arcs arcIn vertexIn tail)
      (3*n+2) := by
  have same (k : ℕ) : encodeSteinerUnaryProductCount k = countBudgetTallies k := rfl
  have run := countBudgetLift (base := CountIndexWidth.step) (countBudgetWidthMounted vertices arcs arcIn vertexIn tail)
    (fun move => countBudgetWidthStep vertices arcs arcIn vertexIn tail move)
    (countBudgetWidthInit vertices (encodeSteinerUnaryProductCount n) arcs arcIn vertexIn tail)
    (countBudgetWidthHalt vertices (encodeSteinerUnaryProductCount (n-1).size) arcs arcIn vertexIn tail)
    (steinerUnaryIndexBitWidthMachine_run n)
  simpa only [same] using run

private noncomputable def countBudgetComputeMounted (c : CountBudget.Cfg) : steinerUnaryCountSeedBudgetMachine.Cfg :=
  StackIndexEmbedding.configuration countBudgetBudgetSlots (countBudgetTapes [] [] [] [] [] [] []) (countBudgetBudgetTag.configuration c)

private theorem countBudgetComputeStep {a b : CountBudget.Cfg} (move : CountBudget.step a = some b) :
    steinerUnaryCountSeedBudgetMachine.step (countBudgetComputeMounted a) = some (countBudgetComputeMounted b) := by
  have tagged := countBudgetBudgetTag.step_embedded (base := CountBudget.m) (host := countBudgetBudgetCode) (fun _ => rfl) a
  change TM2.step CountBudget.m a = some b at move
  rw [move] at tagged
  have host := StackIndexEmbedding.step_on countBudgetBudgetSlots (base := countBudgetBudgetCode)
    (countBudgetTapes [] [] [] [] [] [] []) (countBudgetBudgetTag.configuration a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem countBudgetComputeTapes (word result : List Bool) (c : CountBudget.Cfg)
    (shape : c.stk = ![word,[],[],[],result,[]]) :
    (countBudgetComputeMounted c).stk = countBudgetTapes word [] result [] [] [] [] := by
  change StackIndexEmbedding.tapesAt countBudgetBudgetSlots (fun i => (c.stk i).map id)
    (countBudgetTapes [] [] [] [] [] [] []) = _
  apply countBudgetMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (countBudgetUpdate0 [] [] [] [] [] [] [] word) j
    rw [Function.update_of_ne outside0] at same0
    have resultSame : countBudgetTapes word [] [] [] [] [] [] j = countBudgetTapes word [] result [] [] [] [] j := by
      fin_cases j <;> try rfl
      exact False.elim (outside 4 rfl)
    exact same0.trans resultSame

private theorem countBudgetComputeInit (word : List Bool) :
    countBudgetComputeMounted (initList CountBudget word) = countBudgetCfg (some countBudgetBudgetStart) word [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨some countBudgetBudgetStart,countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  exact countBudgetComputeTapes word [] _ (by funext i; fin_cases i <;> rfl)

private theorem countBudgetComputeHalt (result : List Bool) :
    countBudgetComputeMounted (haltList CountBudget result) = countBudgetCfg none [] [] result [] [] [] [] := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨none,countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  exact countBudgetComputeTapes [] result _ (by funext i; fin_cases i <;> rfl)

private noncomputable def countBudgetCompute (fields : SteinerUnarySeedBudgetFields) :
    let word := encodeSteinerUnaryPreparedSeedBudget fields
    CountBudgetRun (countBudgetCfg (some countBudgetBudgetStart) word [] [] [] [] [] [])
      (countBudgetCfg none [] [] (steinerUnaryPreparedSeedBudgetAnswer fields) [] [] [] [])
      (steinerUnaryPreparedSeedBudgetTime word.length) :=
  countBudgetLift (base := CountBudget.step) countBudgetComputeMounted (fun move => countBudgetComputeStep move)
    (countBudgetComputeInit _) (countBudgetComputeHalt _) (steinerUnaryPreparedSeedBudgetMachine_run fields)

private theorem countBudgetPreparedFrame (counts : SteinerUnarySeedBudgetCounts) :
    encodeSteinerUnaryPreparedSeedBudget counts.fields =
      countBudgetTallies counts.arcCount++false::(countBudgetTail counts++
        (countBudgetTallies (counts.vertexCount-1).size++false::(countBudgetTallies (counts.arcCount-1).size++[false]))) := by
  change (countBudgetTallies counts.arcCount++[false])++((countBudgetTallies counts.earlyCount++[false])++
    ((countBudgetTallies counts.proposalWidth++[false])++((countBudgetTallies counts.hubCount++[false])++
      ((countBudgetTallies (counts.vertexCount-1).size++[false])++((countBudgetTallies (counts.arcCount-1).size++[false])++[]))))) = _
  simp only [countBudgetTail,List.append_nil,List.nil_append,List.append_assoc,List.cons_append]

private theorem countBudgetWidth_le (n : ℕ) : (n-1).size ≤ n := uniformProposalWidth_le n

/-- Including the computed index widths gives a frame of at most twice the original length. -/
theorem steinerUnaryCountSeedBudgetFrame_length_le (counts : SteinerUnarySeedBudgetCounts) :
    (encodeSteinerUnaryPreparedSeedBudget counts.fields).length ≤ 2*(encodeSteinerUnaryCountSeedBudget counts).length := by
  rw [countBudgetPreparedFrame]
  have vertex := countBudgetWidth_le counts.vertexCount
  have arc := countBudgetWidth_le counts.arcCount
  simp only [encodeSteinerUnaryCountSeedBudget,countBudgetTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

/-- The native budget runs on the complete prepared frame after the index-width stages. -/
def steinerUnaryCountSeedBudgetTime (X : ℕ) : ℕ := steinerUnaryPreparedSeedBudgetTime (2*X)+7*X+15

private theorem countBudgetInit (word : List Bool) :
    initList steinerUnaryCountSeedBudgetMachine word = countBudgetCfg (some .arcs) word [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨some .arcs,countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem countBudgetHalt (result : List Bool) :
    haltList steinerUnaryCountSeedBudgetMachine result = countBudgetCfg none [] [] result [] [] [] [] := by
  apply congrArg (fun tapes : Fin 10 → List Bool =>
    (⟨none,countBudgetInitial,tapes⟩ : steinerUnaryCountSeedBudgetMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The two population counts and the three seed parameters suffice to compute the budget natively. -/
noncomputable def steinerUnaryCountSeedBudgetMachine_run (counts : SteinerUnarySeedBudgetCounts) :
    let input := encodeSteinerUnaryCountSeedBudget counts
    TM2OutputsInTime steinerUnaryCountSeedBudgetMachine input (some (steinerUnaryCountSeedBudgetAnswer counts))
      (steinerUnaryCountSeedBudgetTime input.length) := by
  let m := counts.arcCount
  let n := counts.vertexCount
  let v := (n-1).size
  let a := (m-1).size
  let tail := countBudgetTail counts
  let rev := tail.reverse
  let X := (encodeSteinerUnaryCountSeedBudget counts).length
  let encoded := encodeSteinerUnaryPreparedSeedBudget counts.fields
  let Y := encoded.length
  have xlen : X = m+n+tail.length+2 := by
    simp only [X,m,n,tail,encodeSteinerUnaryCountSeedBudget,countBudgetTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have readM := countBudgetReadArcs m (countBudgetTallies n++false::tail) [] []
  simp only [List.append_nil] at readM
  have readN := countBudgetReadVertices n tail (countBudgetTallies m) (countBudgetTallies m) []
  rw [List.append_nil] at readN
  have archive := countBudgetArchive tail [] (countBudgetTallies m) (countBudgetTallies m) (countBudgetTallies n)
  rw [List.append_nil] at archive
  have feedN := countBudgetFeedVertex n [] (countBudgetTallies m) (countBudgetTallies m) rev
  rw [List.append_nil] at feedN
  have measureN := countBudgetWidthRun true n (countBudgetTallies m) (countBudgetTallies m) [] rev
  have saveN := countBudgetSaveVertex v [] (countBudgetTallies m) (countBudgetTallies m) rev
  rw [List.append_nil] at saveN
  have feedM := countBudgetFeedArc m [] (countBudgetTallies m) (countBudgetTallies v) rev
  rw [List.append_nil] at feedM
  have measureM := countBudgetWidthRun false m (countBudgetTallies m) [] (countBudgetTallies v) rev
  have beginWidths := countBudgetOne (countBudgetBegin (countBudgetTallies a) (countBudgetTallies m) (countBudgetTallies v) rev)
  have arcBits := countBudgetStageArcWidth a [false] (countBudgetTallies m) (countBudgetTallies v) rev
  let indexArc := countBudgetTallies a++[false]
  let indexVertex := countBudgetTallies v++false::indexArc
  have vertexBits := countBudgetStageVertexWidth v (false::indexArc) (countBudgetTallies m) rev
  have restore := countBudgetRestoreTail tail.reverse indexVertex (countBudgetTallies m)
  rw [List.reverse_reverse,List.length_reverse] at restore
  have lead := countBudgetPrependArcs m (false::(tail++indexVertex))
  have start := countBudgetThen (countBudgetThen readM readN) archive
  have vertex := countBudgetThen (countBudgetThen feedN measureN) saveN
  have arc := countBudgetThen feedM measureM
  have index := countBudgetThen (countBudgetThen beginWidths arcBits) vertexBits
  have arranged := countBudgetThen (countBudgetThen (countBudgetThen (countBudgetThen start vertex) arc) index) (countBudgetThen restore lead)
  have compute := countBudgetCompute counts.fields
  change CountBudgetRun (countBudgetCfg (some countBudgetBudgetStart) encoded [] [] [] [] [] [])
    (countBudgetCfg none [] [] (steinerUnaryPreparedSeedBudgetAnswer counts.fields) [] [] [] [])
    (steinerUnaryPreparedSeedBudgetTime Y) at compute
  have framing : encoded = countBudgetTallies m++false::(tail++indexVertex) := countBudgetPreparedFrame counts
  rw [framing] at compute
  have run := countBudgetThen arranged compute
  change CountBudgetRun (initList steinerUnaryCountSeedBudgetMachine (encodeSteinerUnaryCountSeedBudget counts))
    (haltList steinerUnaryCountSeedBudgetMachine (steinerUnaryCountSeedBudgetAnswer counts)) (steinerUnaryCountSeedBudgetTime X)
  rw [countBudgetInit,countBudgetHalt]
  refine countBudgetRelax run ?_
  have vLe : v ≤ n := countBudgetWidth_le n
  have aLe : a ≤ m := countBudgetWidth_le m
  have computeLe := steinerUnaryPreparedSeedBudgetTime_mono (steinerUnaryCountSeedBudgetFrame_length_le counts)
  change steinerUnaryPreparedSeedBudgetTime Y ≤ steinerUnaryPreparedSeedBudgetTime (2*X) at computeLe
  unfold steinerUnaryCountSeedBudgetTime
  omega

/-- The complete native transition bound is polynomial in the original five fields. -/
noncomputable def steinerUnaryCountSeedBudgetMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryCountSeedBudget id steinerUnaryCountSeedBudgetAnswer where
  tm := steinerUnaryCountSeedBudgetMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    steinerUnaryPreparedSeedBudgetMachine_polytime.time.comp (Polynomial.C 2*X)+Polynomial.C 7*X+Polynomial.C 15
  outputsFun counts := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPreparedSeedBudgetTime_eval,steinerUnaryCountSeedBudgetTime] using
      steinerUnaryCountSeedBudgetMachine_run counts

/-- The source decoder determines the five input fields. -/
def SteinerUnarySeedBudgetCounts.ofDecoderSizes {V : Type*} [Fintype V] {G : Arcs V} {h w : ℕ}
    (sizes : SteinerSeedDecoderSizes G h w) : SteinerUnarySeedBudgetCounts where
  arcCount := sizes.arcCount
  vertexCount := sizes.vertexCount
  earlyCount := sizes.earlyCount
  proposalWidth := w
  hubCount := sizes.hubCount

/-- The native widths agree with the index widths in the source decoder. -/
theorem SteinerUnarySeedBudgetCounts.fields_ofDecoderSizes {V : Type*} [Fintype V] {G : Arcs V} {h w : ℕ}
    (sizes : SteinerSeedDecoderSizes G h w) :
    (ofDecoderSizes sizes).fields = SteinerUnarySeedBudgetFields.ofDecoderSizes sizes := by
  simp only [ofDecoderSizes,fields,SteinerUnarySeedBudgetFields.ofDecoderSizes,sizes.vertexWidth_eq,sizes.arcWidth_eq,
    sizes.vertexCount_eq,sizes.arcCount_eq,uniformProposalWidth]

/-- For source decoder counts and the graph's proposal width, the output is the exact fair-bit budget. -/
noncomputable def steinerUnaryCountSeedBudgetMachine_source {V : Type*} [LinearOrder V] [Fintype V]
    {G : Arcs V} {h w : ℕ} (sizes : SteinerSeedDecoderSizes G h w) (width_eq : w = (forestScale G h).log2+1) :
    let counts := SteinerUnarySeedBudgetCounts.ofDecoderSizes sizes
    let input := encodeSteinerUnaryCountSeedBudget counts
    TM2OutputsInTime steinerUnaryCountSeedBudgetMachine input (some (encodeSteinerUnaryProductCount (steinerBitBudget G h)))
      (steinerUnaryCountSeedBudgetTime input.length) := by
  let counts := SteinerUnarySeedBudgetCounts.ofDecoderSizes sizes
  have value : steinerScaledProduct counts.fields.productRequest = steinerBitBudget G h := by
    dsimp only [counts]
    rw [SteinerUnarySeedBudgetCounts.fields_ofDecoderSizes]
    exact (steinerSeedBudgetProductRequest_eq sizes).trans (steinerBitBudgetFromDecoderSizes_eq width_eq sizes)
  have answer : steinerUnaryCountSeedBudgetAnswer counts = encodeSteinerUnaryProductCount (steinerBitBudget G h) :=
    congrArg encodeSteinerUnaryProductCount value
  rw [← answer]
  exact steinerUnaryCountSeedBudgetMachine_run counts

/-- Evaluation gives the concrete bound used for the exact run. -/
theorem steinerUnaryCountSeedBudgetTime_eval (X : ℕ) :
    steinerUnaryCountSeedBudgetMachine_polytime.time.eval X = steinerUnaryCountSeedBudgetTime X := by
  simp only [steinerUnaryCountSeedBudgetMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPreparedSeedBudgetTime_eval,steinerUnaryCountSeedBudgetTime]

/-- Increasing the length cap preserves the bound for this execution. -/
theorem steinerUnaryCountSeedBudgetTime_mono : Monotone steinerUnaryCountSeedBudgetTime := by
  intro a b bound
  unfold steinerUnaryCountSeedBudgetTime
  have mounted := steinerUnaryPreparedSeedBudgetTime_mono (Nat.mul_le_mul_left 2 bound)
  omega

end OnlineReachabilityPreservers
