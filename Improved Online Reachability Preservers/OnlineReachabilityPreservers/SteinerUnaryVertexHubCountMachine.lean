import OnlineReachabilityPreservers.SteinerSeedDecoderWork
import OnlineReachabilityPreservers.SteinerUnaryBitWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryHubCountMachine
import OnlineReachabilityPreservers.SteinerUnaryThinThresholdMachine

/-! Compute the integer hub-draw count directly from the unary vertex count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev VertexThreshold := steinerUnaryThinThresholdMachine
private abbrev VertexWidth := steinerUnaryBitWidthMachine
private abbrev VertexHub := steinerUnaryHubCountMachine
private instance : Fintype VertexThreshold.Λ := VertexThreshold.ΛFin
private instance : Fintype VertexThreshold.σ := VertexThreshold.σFin
private instance : Fintype VertexWidth.Λ := VertexWidth.ΛFin
private instance : Fintype VertexWidth.σ := VertexWidth.σFin
private instance : Fintype VertexHub.Λ := VertexHub.ΛFin
private instance : Fintype VertexHub.σ := VertexHub.σFin

private inductive VertexHubLabel where
  | copy | restoreThreshold | threshold (label : VertexThreshold.Λ) | archiveThreshold | restoreWidth
  | width (label : VertexWidth.Λ) | stageThreshold | stageWidth | stageCount | hub (label : VertexHub.Λ)
  deriving Fintype

private abbrev VertexHubSymbol := Option Bool
private abbrev VertexHubRegister := Option VertexHubSymbol × VertexThreshold.σ × VertexWidth.σ × VertexHub.σ
private abbrev VertexHubProgram := StackMachineTag.Program (Fin 15) VertexHubSymbol VertexHubLabel VertexHubRegister

private def vertexHubInitial : VertexHubRegister :=
  (none,VertexThreshold.initialState,VertexWidth.initialState,VertexHub.initialState)
private def vertexHubNext (label : VertexHubLabel) : VertexHubProgram := load (fun _ => vertexHubInitial) (goto fun _ => label)
private def vertexHubPop (slot : Fin 15) (code : VertexHubProgram) : VertexHubProgram :=
  pop slot (fun _ seen => (seen,VertexThreshold.initialState,VertexWidth.initialState,VertexHub.initialState)) code
private def vertexHubPush (slot : Fin 15) (code : VertexHubProgram) : VertexHubProgram := push slot (fun _ => some true) code
private def vertexHubField (code : VertexHubProgram) : VertexHubProgram := push 0 (fun _ => none) code

private def vertexHubTransfer (source dest : Fin 15) (again : VertexHubLabel) (finish : VertexHubProgram) : VertexHubProgram :=
  vertexHubPop source <| branch (fun r => r.1.isSome) (vertexHubPush dest (vertexHubNext again)) finish

private def vertexHubSlots (k : ℕ) (fits : k ≤ 15) : Fin k ↪ Fin 15 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h)

private abbrev vertexHubThresholdSlots := vertexHubSlots 12 (by decide)
private abbrev vertexHubWidthSlots := vertexHubSlots 3 (by decide)
private abbrev vertexHubResultSlots := vertexHubSlots 7 (by decide)

private def vertexHubThresholdTag :
    StackMachineTag Bool VertexHubSymbol VertexThreshold.Λ VertexHubLabel VertexThreshold.σ VertexHubRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,r,VertexWidth.initialState,VertexHub.initialState)
  readRegister r := r.2.1
  writeLabel := .threshold
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexHubWidthTag :
    StackMachineTag Bool VertexHubSymbol VertexWidth.Λ VertexHubLabel VertexWidth.σ VertexHubRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,VertexThreshold.initialState,r,VertexHub.initialState)
  readRegister r := r.2.2.1
  writeLabel := .width
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexHubResultTag :
    StackMachineTag VertexHubSymbol VertexHubSymbol VertexHub.Λ VertexHubLabel VertexHub.σ VertexHubRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,VertexThreshold.initialState,VertexWidth.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .hub
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexHubThresholdCode : VertexHubLabel → StackMachineTag.Program (Fin 12) VertexHubSymbol VertexHubLabel VertexHubRegister
  | .threshold label => vertexHubThresholdTag.returningStatement .archiveThreshold (VertexThreshold.m label)
  | _ => halt

private def vertexHubWidthCode : VertexHubLabel → StackMachineTag.Program (Fin 3) VertexHubSymbol VertexHubLabel VertexHubRegister
  | .width label => vertexHubWidthTag.returningStatement .stageThreshold (VertexWidth.m label)
  | _ => halt

private def vertexHubResultCode : VertexHubLabel → StackMachineTag.Program (Fin 7) VertexHubSymbol VertexHubLabel VertexHubRegister
  | .hub label => vertexHubResultTag.statement (VertexHub.m label)
  | _ => halt

private def vertexHubThresholdStart : VertexHubLabel := .threshold VertexThreshold.main
private def vertexHubWidthStart : VertexHubLabel := .width VertexWidth.main
private def vertexHubResultStart : VertexHubLabel := .hub VertexHub.main

private def vertexHubProgram : VertexHubLabel → VertexHubProgram
  | .copy => vertexHubPop 0 <| branch (fun r => r.1.isSome)
      (vertexHubPush 12 <| vertexHubPush 13 <| vertexHubPush 14 (vertexHubNext .copy)) (vertexHubNext .restoreThreshold)
  | .restoreThreshold => vertexHubTransfer 14 0 .restoreThreshold (vertexHubNext vertexHubThresholdStart)
  | .threshold label => StackIndexEmbedding.statement vertexHubThresholdSlots (vertexHubThresholdCode (.threshold label))
  | .archiveThreshold => vertexHubTransfer 0 14 .archiveThreshold (vertexHubNext .restoreWidth)
  | .restoreWidth => vertexHubTransfer 13 0 .restoreWidth (vertexHubNext vertexHubWidthStart)
  | .width label => StackIndexEmbedding.statement vertexHubWidthSlots (vertexHubWidthCode (.width label))
  | .stageThreshold => vertexHubTransfer 14 0 .stageThreshold (vertexHubField (vertexHubNext .stageWidth))
  | .stageWidth => vertexHubTransfer 2 0 .stageWidth (vertexHubField (vertexHubNext .stageCount))
  | .stageCount => vertexHubTransfer 12 0 .stageCount (vertexHubNext vertexHubResultStart)
  | .hub label => StackIndexEmbedding.statement vertexHubResultSlots (vertexHubResultCode (.hub label))

/-- Archive the count while computing the threshold and logarithm width,
then pass all three operands to the native hub-draw arithmetic. -/
abbrev steinerUnaryVertexHubCountMachine : FinTM2 where
  K := Fin 15
  k₀ := 0
  k₁ := 0
  Γ _ := VertexHubSymbol
  Λ := VertexHubLabel
  main := .copy
  σ := VertexHubRegister
  initialState := vertexHubInitial
  m := vertexHubProgram

private def vertexHubTallies (n : ℕ) : List VertexHubSymbol := List.replicate n (some true)

private def vertexHubTapes (word width count spare threshold : List VertexHubSymbol) : Fin 15 → List VertexHubSymbol :=
  ![word,[],width,[],[],[],[],[],[],[],[],[],count,spare,threshold]

private def vertexHubCfg (label : Option VertexHubLabel) (word width count spare threshold : List VertexHubSymbol) :
    steinerUnaryVertexHubCountMachine.Cfg := ⟨label,vertexHubInitial,vertexHubTapes word width count spare threshold⟩

private abbrev VertexHubRun (a b : steinerUnaryVertexHubCountMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryVertexHubCountMachine.step a (some b) time

private def vertexHubOne {a b : steinerUnaryVertexHubCountMachine.Cfg}
    (move : steinerUnaryVertexHubCountMachine.step a = some b) : VertexHubRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def vertexHubThen {a b c : steinerUnaryVertexHubCountMachine.Cfg} {x y : ℕ}
    (first : VertexHubRun a b x) (second : VertexHubRun b c y) : VertexHubRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def vertexHubRelax {a b : steinerUnaryVertexHubCountMachine.Cfg} {x y : ℕ}
    (run : VertexHubRun a b x) (bound : x ≤ y) : VertexHubRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem vertexHubAppend_push (n : ℕ) (tail : List VertexHubSymbol) :
    vertexHubTallies n++some true::tail = vertexHubTallies (n+1)++tail := by
  simp only [vertexHubTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem vertexHubUpdate0 (word width count spare threshold new : List VertexHubSymbol) :
    Function.update (vertexHubTapes word width count spare threshold) 0 new = vertexHubTapes new width count spare threshold := by
  funext i
  fin_cases i <;> simp [vertexHubTapes,Function.update]

private theorem vertexHubUpdate2 (word width count spare threshold new : List VertexHubSymbol) :
    Function.update (vertexHubTapes word width count spare threshold) 2 new = vertexHubTapes word new count spare threshold := by
  funext i
  fin_cases i <;> simp [vertexHubTapes,Function.update]

private theorem vertexHubUpdate12 (word width count spare threshold new : List VertexHubSymbol) :
    Function.update (vertexHubTapes word width count spare threshold) 12 new = vertexHubTapes word width new spare threshold := by
  funext i
  fin_cases i <;> simp [vertexHubTapes,Function.update]

private theorem vertexHubUpdate13 (word width count spare threshold new : List VertexHubSymbol) :
    Function.update (vertexHubTapes word width count spare threshold) 13 new = vertexHubTapes word width count new threshold := by
  funext i
  fin_cases i <;> simp [vertexHubTapes,Function.update]

private theorem vertexHubUpdate14 (word width count spare threshold new : List VertexHubSymbol) :
    Function.update (vertexHubTapes word width count spare threshold) 14 new = vertexHubTapes word width count spare new := by
  funext i
  fin_cases i <;> simp [vertexHubTapes,Function.update]

private theorem vertexHubCopy_push (word count spare threshold : List VertexHubSymbol) :
    steinerUnaryVertexHubCountMachine.step (vertexHubCfg (some .copy) (some true::word) [] count spare threshold) =
      some (vertexHubCfg (some .copy) word [] (some true::count) (some true::spare) (some true::threshold)) := by
  simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
    vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate0,vertexHubUpdate12,vertexHubUpdate13,vertexHubUpdate14]
  rfl

private theorem vertexHubCopy_end (count spare threshold : List VertexHubSymbol) :
    steinerUnaryVertexHubCountMachine.step (vertexHubCfg (some .copy) [] [] count spare threshold) =
      some (vertexHubCfg (some .restoreThreshold) [] [] count spare threshold) := by
  simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
    vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate0,vertexHubUpdate12,vertexHubUpdate13,vertexHubUpdate14]
  rfl

private def vertexHubCopy (n : ℕ) (count spare threshold : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .copy) (vertexHubTallies n) [] count spare threshold)
      (vertexHubCfg (some .restoreThreshold) [] [] (vertexHubTallies n++count) (vertexHubTallies n++spare)
        (vertexHubTallies n++threshold)) (n+1) := by
  induction n generalizing count spare threshold with
  | zero => exact vertexHubOne (vertexHubCopy_end count spare threshold)
  | succ n ih =>
    have run := vertexHubThen (vertexHubOne (vertexHubCopy_push _ count spare threshold))
      (ih (some true::count) (some true::spare) (some true::threshold))
    rw [vertexHubAppend_push,vertexHubAppend_push,vertexHubAppend_push] at run
    exact vertexHubRelax run (by omega)

private def vertexHubMoveAll (phase : List VertexHubSymbol → List VertexHubSymbol → steinerUnaryVertexHubCountMachine.Cfg)
    (done : List VertexHubSymbol → steinerUnaryVertexHubCountMachine.Cfg)
    (move : ∀ src dst, steinerUnaryVertexHubCountMachine.step (phase (some true::src) dst) = some (phase src (some true::dst)))
    (finish : ∀ dst, steinerUnaryVertexHubCountMachine.step (phase [] dst) = some (done dst))
    (n : ℕ) (dst : List VertexHubSymbol) :
    VertexHubRun (phase (vertexHubTallies n) dst) (done (vertexHubTallies n++dst)) (n+1) := by
  induction n generalizing dst with
  | zero => exact vertexHubOne (finish dst)
  | succ n ih =>
    have run := vertexHubThen (vertexHubOne (move _ dst)) (ih (some true::dst))
    rw [vertexHubAppend_push] at run
    exact vertexHubRelax run (by omega)

private def vertexHubRestoreThreshold (n : ℕ) (word count spare : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .restoreThreshold) word [] count spare (vertexHubTallies n))
      (vertexHubCfg (some vertexHubThresholdStart) (vertexHubTallies n++word) [] count spare []) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .restoreThreshold) dst [] count spare src)
    (fun dst => vertexHubCfg (some vertexHubThresholdStart) dst [] count spare []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate14, vertexHubUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate14, vertexHubUpdate0]
    rfl

private def vertexHubArchiveThreshold (n : ℕ) (word count spare : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .archiveThreshold) (vertexHubTallies n) [] count spare word)
      (vertexHubCfg (some .restoreWidth) [] [] count spare (vertexHubTallies n++word)) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .archiveThreshold) src [] count spare dst)
    (fun dst => vertexHubCfg (some .restoreWidth) [] [] count spare dst) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate0, vertexHubUpdate14]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate0, vertexHubUpdate14]
    rfl

private def vertexHubRestoreWidth (n : ℕ) (word count threshold : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .restoreWidth) word [] count (vertexHubTallies n) threshold)
      (vertexHubCfg (some vertexHubWidthStart) (vertexHubTallies n++word) [] count [] threshold) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .restoreWidth) dst [] count src threshold)
    (fun dst => vertexHubCfg (some vertexHubWidthStart) dst [] count [] threshold) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate13, vertexHubUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate13, vertexHubUpdate0]
    rfl

private def vertexHubStageThreshold (n : ℕ) (word width count : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .stageThreshold) word width count [] (vertexHubTallies n))
      (vertexHubCfg (some .stageWidth) (none::(vertexHubTallies n++word)) width count [] []) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .stageThreshold) dst width count [] src)
    (fun dst => vertexHubCfg (some .stageWidth) (none::dst) width count [] []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubField,vertexHubUpdate14, vertexHubUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubField,vertexHubUpdate14, vertexHubUpdate0]
    rfl

private def vertexHubStageWidth (n : ℕ) (word count : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .stageWidth) word (vertexHubTallies n) count [] [])
      (vertexHubCfg (some .stageCount) (none::(vertexHubTallies n++word)) [] count [] []) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .stageWidth) dst src count [] [])
    (fun dst => vertexHubCfg (some .stageCount) (none::dst) [] count [] []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubField,vertexHubUpdate2, vertexHubUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubField,vertexHubUpdate2, vertexHubUpdate0]
    rfl

private def vertexHubStageCount (n : ℕ) (word : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some .stageCount) word [] (vertexHubTallies n) [] [])
      (vertexHubCfg (some vertexHubResultStart) (vertexHubTallies n++word) [] [] [] []) (n+1) := by
  refine vertexHubMoveAll (fun src dst => vertexHubCfg (some .stageCount) dst [] src [] [])
    (fun dst => vertexHubCfg (some vertexHubResultStart) dst [] [] [] []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate12, vertexHubUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryVertexHubCountMachine,vertexHubCfg,TM2.step,TM2.stepAux,vertexHubProgram,
      vertexHubTransfer,vertexHubPop,vertexHubPush,vertexHubNext,vertexHubUpdate12, vertexHubUpdate0]
    rfl

private theorem vertexHubMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 15)
    (active : Fin k → List VertexHubSymbol) (extra expected : Fin 15 → List VertexHubSymbol)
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

private def vertexHubLift {C : Type} {base : C → Option C} (mounted : C → steinerUnaryVertexHubCountMachine.Cfg)
    (simulate : ∀ {a b : C}, base a = some b → steinerUnaryVertexHubCountMachine.step (mounted a) = some (mounted b))
    {a b : C} {entry exit : steinerUnaryVertexHubCountMachine.Cfg} {time : ℕ}
    (initial : mounted a = entry) (terminal : mounted b = exit)
    (run : EvalsToInTime base a (some b) time) : VertexHubRun entry exit time := by
  have moved := iterate_map_some (base := base) mounted (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def vertexHubThresholdMounted (count spare : List VertexHubSymbol) (c : VertexThreshold.Cfg) :
    steinerUnaryVertexHubCountMachine.Cfg :=
  StackIndexEmbedding.configuration vertexHubThresholdSlots (vertexHubTapes [] [] count spare [])
    (vertexHubThresholdTag.returningConfiguration .archiveThreshold c)

private theorem vertexHubThresholdStep (count spare : List VertexHubSymbol) {a b : VertexThreshold.Cfg}
    (move : VertexThreshold.step a = some b) :
    steinerUnaryVertexHubCountMachine.step (vertexHubThresholdMounted count spare a) =
      some (vertexHubThresholdMounted count spare b) := by
  have tagged := vertexHubThresholdTag.step_embedded_return .archiveThreshold (base := VertexThreshold.m)
    (host := vertexHubThresholdCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on vertexHubThresholdSlots (base := vertexHubThresholdCode)
    (vertexHubTapes [] [] count spare []) (vertexHubThresholdTag.returningConfiguration .archiveThreshold a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem vertexHubThresholdTapes (word : List Bool) (count spare : List VertexHubSymbol) (c : VertexThreshold.Cfg)
    (shape : c.stk = ![word,[],[],[],[],[],[],[],[],[],[],[]]) :
    (vertexHubThresholdMounted count spare c).stk = vertexHubTapes (word.map some) [] count spare [] := by
  change StackIndexEmbedding.tapesAt vertexHubThresholdSlots (fun k => (c.stk k).map some)
    (vertexHubTapes [] [] count spare []) = _
  apply vertexHubMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have apart : j ≠ 0 := fun same => outside 0 same.symm
    have same := congrFun (vertexHubUpdate0 [] [] count spare [] (word.map some)) j
    rw [Function.update_of_ne apart] at same
    exact same

private theorem vertexHubThresholdInit (word : List Bool) (count spare : List VertexHubSymbol) :
    vertexHubThresholdMounted count spare (initList VertexThreshold word) =
      vertexHubCfg (some vertexHubThresholdStart) (word.map some) [] count spare [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some vertexHubThresholdStart,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubThresholdTapes word count spare _ (by funext j; fin_cases j <;> rfl)

private theorem vertexHubThresholdHalt (word : List Bool) (count spare : List VertexHubSymbol) :
    vertexHubThresholdMounted count spare (haltList VertexThreshold word) =
      vertexHubCfg (some .archiveThreshold) (word.map some) [] count spare [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some .archiveThreshold,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubThresholdTapes word count spare _ (by funext j; fin_cases j <;> rfl)

private theorem vertexHubMapTallies (n : ℕ) : (List.replicate n true).map some = vertexHubTallies n := by
  simp only [vertexHubTallies,List.map_replicate]

private noncomputable def vertexHubThresholdRun (n : ℕ) (count spare : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some vertexHubThresholdStart) (vertexHubTallies n) [] count spare [])
      (vertexHubCfg (some .archiveThreshold) (vertexHubTallies (steinerThinThreshold n)) [] count spare [])
      (steinerUnaryThinThresholdTime n) := by
  have input : (encodeSteinerUnaryThinThreshold n).map some = vertexHubTallies n := vertexHubMapTallies n
  have output : (steinerUnaryThinThresholdAnswer n).map some = vertexHubTallies (steinerThinThreshold n) :=
    vertexHubMapTallies (steinerThinThreshold n)
  have size : (encodeSteinerUnaryThinThreshold n).length = n := List.length_replicate
  have run := vertexHubLift (vertexHubThresholdMounted count spare) (fun move => vertexHubThresholdStep count spare move)
    (vertexHubThresholdInit (encodeSteinerUnaryThinThreshold n) count spare)
    (vertexHubThresholdHalt (steinerUnaryThinThresholdAnswer n) count spare)
    (steinerUnaryThinThresholdMachine_run n)
  have normalized := vertexHubRelax run (congrArg steinerUnaryThinThresholdTime size).le
  simpa only [input,output] using normalized

private noncomputable def vertexHubWidthMounted (count threshold : List VertexHubSymbol) (c : VertexWidth.Cfg) :
    steinerUnaryVertexHubCountMachine.Cfg :=
  StackIndexEmbedding.configuration vertexHubWidthSlots (vertexHubTapes [] [] count [] threshold)
    (vertexHubWidthTag.returningConfiguration .stageThreshold c)

private theorem vertexHubWidthStep (count threshold : List VertexHubSymbol) {a b : VertexWidth.Cfg}
    (move : VertexWidth.step a = some b) :
    steinerUnaryVertexHubCountMachine.step (vertexHubWidthMounted count threshold a) =
      some (vertexHubWidthMounted count threshold b) := by
  have tagged := vertexHubWidthTag.step_embedded_return .stageThreshold (base := VertexWidth.m)
    (host := vertexHubWidthCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on vertexHubWidthSlots (base := vertexHubWidthCode)
    (vertexHubTapes [] [] count [] threshold) (vertexHubWidthTag.returningConfiguration .stageThreshold a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem vertexHubWidthTapes (word width : List Bool) (count threshold : List VertexHubSymbol) (c : VertexWidth.Cfg)
    (shape : c.stk = ![word,[],width]) :
    (vertexHubWidthMounted count threshold c).stk = vertexHubTapes (word.map some) (width.map some) count [] threshold := by
  change StackIndexEmbedding.tapesAt vertexHubWidthSlots (fun k => (c.stk k).map some)
    (vertexHubTapes [] [] count [] threshold) = _
  apply vertexHubMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outside2 : j ≠ 2 := fun same => outside 2 same.symm
    have same0 := congrFun (vertexHubUpdate0 [] [] count [] threshold (word.map some)) j
    have same2 := congrFun (vertexHubUpdate2 (word.map some) [] count [] threshold (width.map some)) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside2] at same2
    exact same0.trans same2

private theorem vertexHubWidthInit (word : List Bool) (count threshold : List VertexHubSymbol) :
    vertexHubWidthMounted count threshold (initList VertexWidth word) =
      vertexHubCfg (some vertexHubWidthStart) (word.map some) [] count [] threshold := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some vertexHubWidthStart,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubWidthTapes word [] count threshold _ (by funext j; fin_cases j <;> rfl)

private theorem vertexHubWidthHalt (width : List Bool) (count threshold : List VertexHubSymbol) :
    vertexHubWidthMounted count threshold (haltList VertexWidth width) =
      vertexHubCfg (some .stageThreshold) [] (width.map some) count [] threshold := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some .stageThreshold,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubWidthTapes [] width count threshold _ (by funext j; fin_cases j <;> rfl)

private noncomputable def vertexHubWidthRun (n : ℕ) (count threshold : List VertexHubSymbol) :
    VertexHubRun (vertexHubCfg (some vertexHubWidthStart) (vertexHubTallies n) [] count [] threshold)
      (vertexHubCfg (some .stageThreshold) [] (vertexHubTallies n.size) count [] threshold) (3*n+1) := by
  have frame (v : ℕ) : (encodeSteinerUnaryProductCount v).map some = vertexHubTallies v := vertexHubMapTallies v
  have run := vertexHubLift (vertexHubWidthMounted count threshold) (fun move => vertexHubWidthStep count threshold move)
    (vertexHubWidthInit (encodeSteinerUnaryProductCount n) count threshold)
    (vertexHubWidthHalt (encodeSteinerUnaryProductCount n.size) count threshold)
    (steinerUnaryBitWidthMachine_run n)
  simpa only [List.map_nil,frame] using run

private noncomputable def vertexHubResultMounted (c : VertexHub.Cfg) : steinerUnaryVertexHubCountMachine.Cfg :=
  StackIndexEmbedding.configuration vertexHubResultSlots (vertexHubTapes [] [] [] [] []) (vertexHubResultTag.configuration c)

private theorem vertexHubResultStep {a b : VertexHub.Cfg} (move : VertexHub.step a = some b) :
    steinerUnaryVertexHubCountMachine.step (vertexHubResultMounted a) = some (vertexHubResultMounted b) := by
  have tagged := vertexHubResultTag.step_embedded (base := VertexHub.m) (host := vertexHubResultCode) (fun _ => rfl) a
  change TM2.step VertexHub.m a = some b at move
  rw [move] at tagged
  have mounted := StackIndexEmbedding.step_on vertexHubResultSlots (base := vertexHubResultCode)
    (vertexHubTapes [] [] [] [] []) (vertexHubResultTag.configuration a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem vertexHubResultTapes (word : List VertexHubSymbol) (c : VertexHub.Cfg)
    (shape : c.stk = ![word,[],[],[],[],[],[]]) :
    (vertexHubResultMounted c).stk = vertexHubTapes word [] [] [] [] := by
  change StackIndexEmbedding.tapesAt vertexHubResultSlots (fun k => (c.stk k).map id)
    (vertexHubTapes [] [] [] [] []) = _
  apply vertexHubMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have apart : j ≠ 0 := fun same => outside 0 same.symm
    have same := congrFun (vertexHubUpdate0 [] [] [] [] [] word) j
    rw [Function.update_of_ne apart] at same
    exact same

private theorem vertexHubResultInit (word : List VertexHubSymbol) :
    vertexHubResultMounted (initList VertexHub word) = vertexHubCfg (some vertexHubResultStart) word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some vertexHubResultStart,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubResultTapes word _ (by funext j; fin_cases j <;> rfl)

private theorem vertexHubResultHalt (word : List VertexHubSymbol) :
    vertexHubResultMounted (haltList VertexHub word) = vertexHubCfg none word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨none,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  exact vertexHubResultTapes word _ (by funext j; fin_cases j <;> rfl)

private noncomputable def vertexHubResultRun (request : ℕ × ℕ × ℕ) :
    let word := encodeSteinerUnaryHubCount request
    VertexHubRun (vertexHubCfg (some vertexHubResultStart) word [] [] [] [])
      (vertexHubCfg none (steinerUnaryHubCountAnswer request) [] [] [] []) (steinerUnaryHubCountTime word.length) :=
  vertexHubLift vertexHubResultMounted (fun move => vertexHubResultStep move)
    (vertexHubResultInit _) (vertexHubResultHalt _) (steinerUnaryHubCountMachine_run request)

private theorem vertexHubSize (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))

private theorem vertexHubExactCount (n r : ℕ) : steinerUnaryHubCountValue (n,n.size,r) = steinerHubDraws n r := by
  by_cases empty : n = 0
  · subst n
    rfl
  · have positive : 1 ≤ n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero empty)
    have exactWidth : n.size = n.log2+1 := by
      simpa only [max_eq_right positive] using max_size_eq_log2_add_one n
    rw [exactWidth,steinerUnaryHubCountValue_source]

/-- The input has one tally per vertex. -/
def encodeSteinerUnaryVertexHubCount (n : ℕ) : List VertexHubSymbol := vertexHubTallies n

/-- The formalization's exact integer hub-draw count, in unary. -/
def steinerUnaryVertexHubCountAnswer (n : ℕ) : List VertexHubSymbol :=
  vertexHubTallies (steinerHubDraws n (steinerThinThreshold n))

/-- The final triple has length at most 3X+2. -/
def steinerUnaryVertexHubCountTime (X : ℕ) : ℕ :=
  steinerUnaryThinThresholdTime X+steinerUnaryHubCountTime (3*X+2)+10*X+8

private theorem vertexHubInit (word : List VertexHubSymbol) :
    initList steinerUnaryVertexHubCountMachine word = vertexHubCfg (some .copy) word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨some .copy,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem vertexHubHalt (word : List VertexHubSymbol) :
    haltList steinerUnaryVertexHubCountMachine word = vertexHubCfg none word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 15 → List VertexHubSymbol =>
    (⟨none,vertexHubInitial,tapes⟩ : steinerUnaryVertexHubCountMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The original tally count suffices to compute the exact hub-draw count. -/
noncomputable def steinerUnaryVertexHubCountMachine_run (n : ℕ) :
    let input := encodeSteinerUnaryVertexHubCount n
    TM2OutputsInTime steinerUnaryVertexHubCountMachine input (some (steinerUnaryVertexHubCountAnswer n))
      (steinerUnaryVertexHubCountTime input.length) := by
  let r := steinerThinThreshold n
  let l := n.size
  let request := (n,l,r)
  have copy := vertexHubCopy n [] [] []
  simp only [List.append_nil] at copy
  have restore₁ := vertexHubRestoreThreshold n [] (vertexHubTallies n) (vertexHubTallies n)
  rw [List.append_nil] at restore₁
  have threshold := vertexHubThresholdRun n (vertexHubTallies n) (vertexHubTallies n)
  have archive := vertexHubArchiveThreshold r [] (vertexHubTallies n) (vertexHubTallies n)
  rw [List.append_nil] at archive
  have restore₂ := vertexHubRestoreWidth n [] (vertexHubTallies n) (vertexHubTallies r)
  rw [List.append_nil] at restore₂
  have width := vertexHubWidthRun n (vertexHubTallies n) (vertexHubTallies r)
  have stageR := vertexHubStageThreshold r [] (vertexHubTallies l) (vertexHubTallies n)
  rw [List.append_nil] at stageR
  have stageL := vertexHubStageWidth l (none::vertexHubTallies r) (vertexHubTallies n)
  have stageN := vertexHubStageCount n (none::(vertexHubTallies l++none::vertexHubTallies r))
  have setup := vertexHubThen (vertexHubThen (vertexHubThen copy restore₁) threshold) archive
  have measured := vertexHubThen restore₂ width
  have staged := vertexHubThen (vertexHubThen stageR stageL) stageN
  have run := vertexHubThen (vertexHubThen (vertexHubThen setup measured) staged) (vertexHubResultRun request)
  have answer : steinerUnaryHubCountAnswer request = steinerUnaryVertexHubCountAnswer n := by
    change vertexHubTallies (steinerUnaryHubCountValue request) = vertexHubTallies (steinerHubDraws n r)
    exact congrArg vertexHubTallies (vertexHubExactCount n r)
  have size : (encodeSteinerUnaryVertexHubCount n).length = n := List.length_replicate
  have tripleSize : (encodeSteinerUnaryHubCount request).length = n+l+r+2 := by
    change (vertexHubTallies n++none::(vertexHubTallies l++none::vertexHubTallies r)).length = _
    simp only [vertexHubTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have thresholdSize : (steinerUnaryThinThresholdAnswer n).length = r := List.length_replicate
  have thresholdLe : r ≤ n := thresholdSize ▸ steinerUnaryThinThresholdAnswer_length_le n
  have widthLe : l ≤ n := vertexHubSize n
  have resultCost := steinerUnaryHubCountTime_mono (show (encodeSteinerUnaryHubCount request).length ≤ 3*n+2 by omega)
  change VertexHubRun (initList steinerUnaryVertexHubCountMachine (encodeSteinerUnaryVertexHubCount n))
    (haltList steinerUnaryVertexHubCountMachine (steinerUnaryVertexHubCountAnswer n))
    (steinerUnaryVertexHubCountTime (encodeSteinerUnaryVertexHubCount n).length)
  rw [vertexHubInit,vertexHubHalt,← answer,size]
  refine vertexHubRelax run ?_
  unfold steinerUnaryVertexHubCountTime
  omega

/-- Every stage and the complete unary vertex-count run have polynomial transition bounds. -/
noncomputable def steinerUnaryVertexHubCountMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryVertexHubCount id steinerUnaryVertexHubCountAnswer where
  tm := steinerUnaryVertexHubCountMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    steinerUnaryThinThresholdMachine_polytime.time+
      steinerUnaryHubCountMachine_polytime.time.comp (Polynomial.C 3*X+Polynomial.C 2)+Polynomial.C 10*X+Polynomial.C 8
  outputsFun n := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryThinThresholdTime_eval,steinerUnaryHubCountTime_eval,
      steinerUnaryVertexHubCountTime] using steinerUnaryVertexHubCountMachine_run n

/-- Evaluation of the complete polynomial gives its transition budget. -/
theorem steinerUnaryVertexHubCountTime_eval (X : ℕ) :
    steinerUnaryVertexHubCountMachine_polytime.time.eval X = steinerUnaryVertexHubCountTime X := by
  simp only [steinerUnaryVertexHubCountMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryThinThresholdTime_eval,steinerUnaryHubCountTime_eval,
    steinerUnaryVertexHubCountTime]

end OnlineReachabilityPreservers
