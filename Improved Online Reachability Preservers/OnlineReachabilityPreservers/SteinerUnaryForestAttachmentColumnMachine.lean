import OnlineReachabilityPreservers.SteinerUnaryForestPriceInputMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankedAttachmentRowsMachine

/-! Compute all entry or exit attachment bits from one original request terminal. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev TerminalColumnSymbol := SteinerForestPriceFramesSymbol
private abbrev TerminalColumnPrep := steinerUnaryForestPriceInputMachine
private abbrev TerminalColumnFrame := steinerUnaryForestPriceFramesMachine
private abbrev TerminalColumnCheck := steinerUnaryForestAttachmentRowsMachine

private def terminalColumnGraphMark : TerminalColumnSymbol := .inr (.inl false)
private def terminalColumnRequestMark : TerminalColumnSymbol := .inr (embedSteinerUnaryForestRankSymbol (.inl ()))
private def terminalColumnRequest (input : SteinerForestAttachmentBatchInput) : List TerminalColumnSymbol :=
  (encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val).map
    (fun symbol => Sum.inr (embedSteinerUnaryForestRankSymbol symbol))

/-- The original dimension fields and one request terminal and orientation. -/
def encodeSteinerUnaryForestAttachmentColumn (input : SteinerForestAttachmentBatchInput) : List TerminalColumnSymbol :=
  encodeSteinerUnaryForestSharedPrefixInput input.height input.vertices (terminalColumnRequest input)

private instance : Fintype TerminalColumnPrep.Λ := TerminalColumnPrep.ΛFin
private instance : Fintype TerminalColumnPrep.σ := TerminalColumnPrep.σFin
private instance : Fintype TerminalColumnFrame.Λ := TerminalColumnFrame.ΛFin
private instance : Fintype TerminalColumnFrame.σ := TerminalColumnFrame.σFin
private instance : Fintype TerminalColumnCheck.Λ := TerminalColumnCheck.ΛFin
private instance : Fintype TerminalColumnCheck.σ := TerminalColumnCheck.σFin

private inductive TerminalColumnLabel where
  | prepare (state : TerminalColumnPrep.Λ) | replaceMark | restoreFrame
  | frame (state : TerminalColumnFrame.Λ) | check (state : TerminalColumnCheck.Λ) | finish
  deriving Fintype

private abbrev TerminalColumnRegister := Option TerminalColumnSymbol × TerminalColumnPrep.σ × TerminalColumnFrame.σ × TerminalColumnCheck.σ
private abbrev TerminalColumnTapes := Fin 30 → List TerminalColumnSymbol
private abbrev TerminalColumnCode := StackMachineTag.Program (Fin 30) TerminalColumnSymbol TerminalColumnLabel TerminalColumnRegister

private def terminalColumnRecord (seen : Option TerminalColumnSymbol) : TerminalColumnRegister :=
  (seen,TerminalColumnPrep.initialState,TerminalColumnFrame.initialState,TerminalColumnCheck.initialState)
private def terminalColumnInitial := terminalColumnRecord none
private def terminalColumnPrepSlots : Fin 16 ↪ Fin 30 := Fin.castLEEmb (by decide)
private def terminalColumnFrameSlots : Fin 6 ↪ Fin 30 where
  toFun := ![4,0,1,2,3,26]
  inj' := by intro a b eq; fin_cases a <;> fin_cases b <;> simp_all
private def terminalColumnCheckSlots : Fin 30 ↪ Fin 30 := (Equiv.refl (Fin 30)).toEmbedding

private def terminalColumnPrepTag :
    StackMachineTag TerminalColumnSymbol TerminalColumnSymbol TerminalColumnPrep.Λ TerminalColumnLabel TerminalColumnPrep.σ TerminalColumnRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .prepare
  writeRegister state := (none,state,TerminalColumnFrame.initialState,TerminalColumnCheck.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalColumnFrameTag :
    StackMachineTag TerminalColumnSymbol TerminalColumnSymbol TerminalColumnFrame.Λ TerminalColumnLabel TerminalColumnFrame.σ TerminalColumnRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister state := (none,TerminalColumnPrep.initialState,state,TerminalColumnCheck.initialState)
  readRegister state := state.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalColumnCheckTag :
    StackMachineTag TerminalColumnSymbol TerminalColumnSymbol TerminalColumnCheck.Λ TerminalColumnLabel TerminalColumnCheck.σ TerminalColumnRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .check
  writeRegister state := (none,TerminalColumnPrep.initialState,TerminalColumnFrame.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalColumnReplace : StackPrefixMove (Fin 30) TerminalColumnSymbol TerminalColumnLabel TerminalColumnRegister where
  source := 4
  destination := 16
  apart := by decide
  delimiter := some terminalColumnGraphMark
  insert := [terminalColumnRequestMark]
  again := .replaceMark
  after := some .restoreFrame
  initial := terminalColumnInitial
  record := terminalColumnRecord
  read := Prod.fst
  read_record _ := rfl

private def terminalColumnRestore : StackPrefixMove (Fin 30) TerminalColumnSymbol TerminalColumnLabel TerminalColumnRegister where
  source := 16
  destination := 4
  apart := by decide
  delimiter := none
  insert := []
  again := .restoreFrame
  after := some (.frame TerminalColumnFrame.main)
  initial := terminalColumnInitial
  record := terminalColumnRecord
  read := Prod.fst
  read_record _ := rfl

private def terminalColumnProgram : TerminalColumnLabel → TerminalColumnCode
  | .prepare state => StackIndexEmbedding.statement terminalColumnPrepSlots
    (terminalColumnPrepTag.returningStatement .replaceMark (TerminalColumnPrep.m state))
  | .replaceMark => terminalColumnReplace.code
  | .restoreFrame => terminalColumnRestore.code
  | .frame state => StackIndexEmbedding.statement terminalColumnFrameSlots
    (terminalColumnFrameTag.returningStatement (.check TerminalColumnCheck.main) (TerminalColumnFrame.m state))
  | .check state => StackIndexEmbedding.statement terminalColumnCheckSlots
    (terminalColumnCheckTag.returningStatement .finish (TerminalColumnCheck.m state))
  | .finish => load (fun _ => terminalColumnInitial) halt

/-- The native machine prepares, frames and checks every canonical pair for the original terminal. -/
abbrev steinerUnaryForestAttachmentColumnMachine : FinTM2 where
  K := Fin 30
  k₀ := 11
  k₁ := 29
  Γ _ := TerminalColumnSymbol
  Λ := TerminalColumnLabel
  σ := TerminalColumnRegister
  m := terminalColumnProgram
  main := .prepare TerminalColumnPrep.main
  initialState := terminalColumnInitial

private def terminalColumnEmpty : TerminalColumnTapes := fun _ => []
private def terminalColumnCfg (state : Option TerminalColumnLabel) (port : Fin 30) (word : List TerminalColumnSymbol) :
    steinerUnaryForestAttachmentColumnMachine.Cfg := ⟨state,terminalColumnInitial,Function.update terminalColumnEmpty port word⟩

private abbrev TerminalColumnRun (a b : steinerUnaryForestAttachmentColumnMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestAttachmentColumnMachine.step a (some b) clock

private def terminalColumnThen {a b c : steinerUnaryForestAttachmentColumnMachine.Cfg} {x y : ℕ}
    (first : TerminalColumnRun a b x) (next : TerminalColumnRun b c y) : TerminalColumnRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem terminalColumnInit (word : List TerminalColumnSymbol) :
    initList steinerUnaryForestAttachmentColumnMachine word =
      terminalColumnCfg (some (.prepare TerminalColumnPrep.main)) 11 word := by
  apply congrArg (fun stk : TerminalColumnTapes =>
    (⟨some (.prepare TerminalColumnPrep.main),terminalColumnInitial,stk⟩ : steinerUnaryForestAttachmentColumnMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem terminalColumnHalt (word : List TerminalColumnSymbol) :
    haltList steinerUnaryForestAttachmentColumnMachine word = terminalColumnCfg none 29 word := by
  apply congrArg (fun stk : TerminalColumnTapes => (⟨none,terminalColumnInitial,stk⟩ : steinerUnaryForestAttachmentColumnMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private noncomputable def terminalColumnPrepareRun (input : SteinerForestAttachmentBatchInput) :
    let raw := encodeSteinerUnaryForestAttachmentColumn input
    let prepared := steinerUnaryForestSharedPrefixAnswer input.height input.vertices (terminalColumnRequest input)
    TerminalColumnRun (terminalColumnCfg (some (.prepare TerminalColumnPrep.main)) 11 raw)
      (terminalColumnCfg (some .replaceMark) 4 prepared) (steinerUnaryForestPriceInputTime input.height raw.length) := by
  let raw := encodeSteinerUnaryForestAttachmentColumn input
  let prepared := steinerUnaryForestSharedPrefixAnswer input.height input.vertices (terminalColumnRequest input)
  have vacant (port : Fin 16) : terminalColumnEmpty (terminalColumnPrepSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalColumnPrepSlots terminalColumnPrepTag .replaceMark
    terminalColumnEmpty vacant rfl (initList TerminalColumnPrep raw) 11 raw (.prepare TerminalColumnPrep.main)
    terminalColumnInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalColumnPrepSlots terminalColumnPrepTag .replaceMark
    terminalColumnEmpty vacant rfl (haltList TerminalColumnPrep prepared) 4 prepared .replaceMark
    terminalColumnInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime TerminalColumnPrep raw (some prepared) (steinerUnaryForestPriceInputTime input.height raw.length) :=
    steinerUnaryForestSharedPrefixMachine_run input.height input.vertices (terminalColumnRequest input)
  have run := StackIndexEmbedding.mountedReturn_run terminalColumnPrepSlots terminalColumnPrepTag .replaceMark terminalColumnEmpty
    (base := TerminalColumnPrep.m) (host := terminalColumnProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private def terminalColumnReplaceRun (request rest : List TerminalColumnSymbol)
    (allowed : ∀ value ∈ request, terminalColumnReplace.accept (some value) = true) :
    TerminalColumnRun (terminalColumnCfg (some .replaceMark) 4 (request++terminalColumnGraphMark::rest))
      (terminalColumnCfg (some (.frame TerminalColumnFrame.main)) 4 (request++terminalColumnRequestMark::rest))
      (2*request.length+3) := by
  let raw := request++terminalColumnGraphMark::rest
  let reversed := terminalColumnRequestMark::request.reverse
  let first := Function.update terminalColumnEmpty 4 raw
  let middle := Function.update (Function.update terminalColumnEmpty 4 rest) 16 reversed
  have replace := terminalColumnReplace.run (host := terminalColumnProgram) rfl request
    (terminalColumnGraphMark::rest) first rfl allowed rfl
  have replaced : terminalColumnReplace.afterTapes request (terminalColumnGraphMark::rest) first = middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,terminalColumnReplace,first,middle,terminalColumnEmpty,reversed]
  rw [replaced] at replace
  have restore := terminalColumnRestore.runAll (host := terminalColumnProgram) rfl reversed middle rfl rfl
  have restored : terminalColumnRestore.afterTapes reversed [] middle =
      Function.update terminalColumnEmpty 4 (request++terminalColumnRequestMark::rest) := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,terminalColumnRestore,middle,reversed,terminalColumnEmpty,
      List.reverse_cons,List.append_assoc]
  rw [restored] at restore
  have stages := terminalColumnThen replace restore
  change TerminalColumnRun (terminalColumnCfg (some .replaceMark) 4 raw)
    (terminalColumnCfg (some (.frame TerminalColumnFrame.main)) 4 (request++terminalColumnRequestMark::rest))
    (request.length+1+(reversed.length+1)) at stages
  simpa only [raw,reversed,List.length_cons,List.length_reverse,
    show request.length+1+(request.length+1+1) = 2*request.length+3 by omega] using stages

private def terminalColumnRewrite (input : SteinerForestAttachmentBatchInput) :
    let prepared := steinerUnaryForestSharedPrefixAnswer input.height input.vertices (terminalColumnRequest input)
    let framed := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestAttachmentBatchFrameInput input)
    TerminalColumnRun (terminalColumnCfg (some .replaceMark) 4 prepared)
      (terminalColumnCfg (some (.frame TerminalColumnFrame.main)) 4 framed)
      (2*(terminalColumnRequest input).length+3) := by
  let P := terminalColumnRequest input
  let D := (encodeSteinerUnaryForestVertexInput input.height input.vertices 0).map steinerForestPriceFramesRowSymbol
  let R := (steinerUnaryForestPairEnumerationAnswer input.height input.vertices).map steinerForestPriceFramesRowSymbol
  let tail := D++Sum.inl ()::terminalColumnRequestMark::(D++Sum.inl ()::R)
  have prepared : steinerUnaryForestSharedPrefixAnswer input.height input.vertices P =
      P++terminalColumnGraphMark::tail := steinerUnaryForestSharedPrefixAnswer_fields ..
  have framed : encodeSteinerUnaryForestPriceFrames (steinerUnaryForestAttachmentBatchFrameInput input) =
      P++terminalColumnRequestMark::tail := encodeSteinerUnaryForestAttachmentBatchFrameInput_fields input
  have allowed (value : TerminalColumnSymbol) (present : value ∈ P) : terminalColumnReplace.accept (some value) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  change TerminalColumnRun (terminalColumnCfg (some .replaceMark) 4 _) (terminalColumnCfg (some (.frame TerminalColumnFrame.main)) 4 _)
    (2*P.length+3)
  rw [prepared,framed]
  exact terminalColumnReplaceRun P tail allowed

private noncomputable def terminalColumnFrameRun (input : SteinerForestAttachmentBatchInput) :
    let shared := steinerUnaryForestAttachmentBatchFrameInput input
    let raw := encodeSteinerUnaryForestPriceFrames shared
    let packets := steinerUnaryForestPriceFramesAnswer shared
    TerminalColumnRun (terminalColumnCfg (some (.frame TerminalColumnFrame.main)) 4 raw)
      (terminalColumnCfg (some (.check TerminalColumnCheck.main)) 26 packets) (steinerUnaryForestPriceFramesTime raw.length) := by
  let shared := steinerUnaryForestAttachmentBatchFrameInput input
  let raw := encodeSteinerUnaryForestPriceFrames shared
  let packets := steinerUnaryForestPriceFramesAnswer shared
  let returnTo := TerminalColumnLabel.check TerminalColumnCheck.main
  have vacant (port : Fin 6) : terminalColumnEmpty (terminalColumnFrameSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalColumnFrameSlots terminalColumnFrameTag returnTo
    terminalColumnEmpty vacant rfl (initList TerminalColumnFrame raw) 0 raw (.frame TerminalColumnFrame.main)
    terminalColumnInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalColumnFrameSlots terminalColumnFrameTag returnTo
    terminalColumnEmpty vacant rfl (haltList TerminalColumnFrame packets) 5 packets returnTo
    terminalColumnInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run terminalColumnFrameSlots terminalColumnFrameTag returnTo terminalColumnEmpty
    (base := TerminalColumnFrame.m) (host := terminalColumnProgram) (fun _ => rfl) (steinerUnaryForestPriceFramesMachine_run shared)
  rw [first,last] at run
  exact run

private noncomputable def terminalColumnCheckRun (input : SteinerForestAttachmentBatchInput) :
    let raw := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestAttachmentBatchFrameInput input)
    let output := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
    TerminalColumnRun (terminalColumnCfg (some (.check TerminalColumnCheck.main)) 26 raw)
      (terminalColumnCfg (some .finish) 29 output) (steinerUnaryForestAttachmentRowsTime input.height raw.length) := by
  let raw := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestAttachmentBatchFrameInput input)
  let output := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
  have vacant (port : Fin 30) : terminalColumnEmpty (terminalColumnCheckSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalColumnCheckSlots terminalColumnCheckTag .finish
    terminalColumnEmpty vacant rfl (initList TerminalColumnCheck raw) 26 raw (.check TerminalColumnCheck.main)
    terminalColumnInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalColumnCheckSlots terminalColumnCheckTag .finish
    terminalColumnEmpty vacant rfl (haltList TerminalColumnCheck output) 29 output .finish terminalColumnInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run terminalColumnCheckSlots terminalColumnCheckTag .finish terminalColumnEmpty
    (base := TerminalColumnCheck.m) (host := terminalColumnProgram) (fun _ => rfl)
    (steinerUnaryForestAttachmentRowsMachine_run_terminal input)
  rw [first,last] at run
  exact run

private def terminalColumnFinish (word : List TerminalColumnSymbol) :
    TerminalColumnRun (terminalColumnCfg (some .finish) 29 word) (terminalColumnCfg none 29 word) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem terminalColumnCardLength (h n : ℕ) :
    (encodeSteinerUnaryForestCardinality h n).length = h+n+1 := by
  change ((List.replicate h true++false::List.replicate n true).map some).length = _
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem terminalColumnDimensionLength (h n : ℕ) :
    (encodeSteinerUnaryForestVertexInput h n 0).length = h+n+2 := by
  change (List.replicate n (some true)++some false::(List.replicate h (some true)++[some false])).length = _
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

private theorem terminalColumnPrepared_length_le (input : SteinerForestAttachmentBatchInput) :
    let X := (encodeSteinerUnaryForestAttachmentColumn input).length
    (encodeSteinerUnaryForestPriceFrames (steinerUnaryForestAttachmentBatchFrameInput input)).length ≤
      steinerUnaryForestPriceInputSizeBound input.height X := by
  let X := (encodeSteinerUnaryForestAttachmentColumn input).length
  let C := (encodeSteinerUnaryForestCardinality input.height input.vertices).length
  let P := terminalColumnRequest input
  let N := 6*X*(X+1)^input.height
  have rawSize : X = C+1+P.length := by
    simp only [X,encodeSteinerUnaryForestAttachmentColumn,encodeSteinerUnaryForestSharedPrefixInput,List.length_append,
      List.length_cons,List.length_map,C,P]
    simp only [terminalColumnRequest,List.length_map]
    omega
  have rankBound := steinerUnaryForestPairEnumerationAnswer_length_le input.height input.vertices
  have fits : C ≤ X := by omega
  have ranks : (steinerUnaryForestPairEnumerationAnswer input.height input.vertices).length ≤ N^3+N^2 :=
    rankBound.trans (by dsimp only [N]; gcongr)
  have card : C = input.height+input.vertices+1 := terminalColumnCardLength ..
  have requestLength : P.length = (encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val).length :=
    List.length_map ..
  rw [encodeSteinerUnaryForestAttachmentBatchFrameInput_fields]
  simp only [List.length_append,List.length_cons,List.length_map,terminalColumnDimensionLength]
  rw [← requestLength]
  change P.length+(input.height+input.vertices+2+(input.height+input.vertices+2+
    ((steinerUnaryForestPairEnumerationAnswer input.height input.vertices).length+1)+1+1)+1) ≤ 3*X+11+N^3+N^2
  omega

private theorem terminalColumnFrameTime_mono : Monotone steinerUnaryForestPriceFramesTime := by
  intro a b fits
  unfold steinerUnaryForestPriceFramesTime
  gcongr

private theorem terminalColumnCheckTime_mono (height : ℕ) : Monotone (steinerUnaryForestAttachmentRowsTime height) := by
  intro a b fits
  unfold steinerUnaryForestAttachmentRowsTime
  refine Nat.add_le_add_right (Nat.mul_le_mul fits (Nat.add_le_add_right ?_ _)) _
  have decode := steinerUnaryForestRankPairTime_mono height fits
  unfold steinerUnaryForestRankedAttachmentTime
  omega

/-- The original-terminal computation composes all native clocks at their polynomial frame bounds. -/
def steinerUnaryForestAttachmentColumnTime (height X : ℕ) : ℕ :=
  let B := steinerUnaryForestPriceInputSizeBound height X
  steinerUnaryForestPriceInputTime height X+2*X+4+steinerUnaryForestPriceFramesTime B+
    steinerUnaryForestAttachmentRowsTime height (B^2+B)

/-- The result is one exact entry or exit bit for each canonical ordered pair. -/
theorem steinerUnaryForestAttachmentColumnAnswer_length (input : SteinerForestAttachmentBatchInput) :
    (steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)).length =
      (steinerForestNetworkSize input.vertices input.height)^2 := by
  simp only [steinerUnaryForestAttachmentRowsAnswer_length,steinerForestAttachmentBatchRows,List.length_map,
    steinerAllArcQueries_length,pow_two]

/-- Native entry or exit computation from the original dimensions, terminal and orientation. -/
noncomputable def steinerUnaryForestAttachmentColumnMachine_run (input : SteinerForestAttachmentBatchInput) :
    let raw := encodeSteinerUnaryForestAttachmentColumn input
    let output := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
    TM2OutputsInTime steinerUnaryForestAttachmentColumnMachine raw (some output)
      (steinerUnaryForestAttachmentColumnTime input.height raw.length) := by
  let raw := encodeSteinerUnaryForestAttachmentColumn input
  let output := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
  let shared := steinerUnaryForestAttachmentBatchFrameInput input
  let prepared := encodeSteinerUnaryForestPriceFrames shared
  let packets := steinerUnaryForestPriceFramesAnswer shared
  let X := raw.length
  let B := steinerUnaryForestPriceInputSizeBound input.height X
  have prep := terminalColumnPrepareRun input
  have rewrite := terminalColumnRewrite input
  have frame := terminalColumnFrameRun input
  have check := terminalColumnCheckRun input
  have finish := terminalColumnFinish output
  have run := terminalColumnThen (terminalColumnThen (terminalColumnThen (terminalColumnThen prep rewrite) frame) check) finish
  change TerminalColumnRun (initList _ raw) (haltList _ output) _
  rw [terminalColumnInit,terminalColumnHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have requestSize : (terminalColumnRequest input).length ≤ X := by
    simp only [X,raw,encodeSteinerUnaryForestAttachmentColumn,encodeSteinerUnaryForestSharedPrefixInput,List.length_append,
      List.length_cons]
    omega
  have preparedSize : prepared.length ≤ B := terminalColumnPrepared_length_le input
  have packetsSize : packets.length ≤ B^2+B :=
    (steinerUnaryForestPriceFramesAnswer_length_le shared).trans (by gcongr)
  have frameTime := terminalColumnFrameTime_mono preparedSize
  have checkTime := terminalColumnCheckTime_mono input.height packetsSize
  change steinerUnaryForestPriceInputTime input.height X+(2*(terminalColumnRequest input).length+3)+
    steinerUnaryForestPriceFramesTime prepared.length+steinerUnaryForestAttachmentRowsTime input.height packets.length+1 ≤
      steinerUnaryForestPriceInputTime input.height X+2*X+4+steinerUnaryForestPriceFramesTime B+
        steinerUnaryForestAttachmentRowsTime input.height (B^2+B)
  omega

private theorem terminalColumnFrameTime_eval (X : ℕ) :
    steinerUnaryForestPriceFramesMachine_polytime.time.eval X = steinerUnaryForestPriceFramesTime X := by
  simp only [steinerUnaryForestPriceFramesMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryForestPriceFramesTime]

/-- The original-terminal attachment computation has a uniform polynomial at fixed height. -/
noncomputable def steinerUnaryForestAttachmentColumnMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : {request : SteinerForestAttachmentBatchInput // request.height = height} =>
        encodeSteinerUnaryForestAttachmentColumn input.val)
      id (fun input => steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input.val)) where
  tm := steinerUnaryForestAttachmentColumnMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let M := Polynomial.C 6*X*(X+Polynomial.C 1)^height
    let B := Polynomial.C 3*X+Polynomial.C 11+M^3+M^2
    (steinerUnaryForestPriceInputMachine_polytime height).time+Polynomial.C 2*X+Polynomial.C 4+
      steinerUnaryForestPriceFramesMachine_polytime.time.comp B+
      (steinerUnaryForestAttachmentRowsMachine_polytime height).time.comp (B^2+B)
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestPriceInputTime_eval,
      steinerUnaryForestAttachmentRowsTime_eval,terminalColumnFrameTime_eval,steinerUnaryForestAttachmentColumnTime,
      steinerUnaryForestPriceInputSizeBound,input.property] using steinerUnaryForestAttachmentColumnMachine_run input.val

end OnlineReachabilityPreservers
