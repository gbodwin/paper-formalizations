import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryUnrankMachine
import OnlineReachabilityPreservers.SteinerUnaryPowerMachine

/-! Construct all canonical history block sizes in their native descending frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The unary height and vertex count use the existing history-count input format. -/
def encodeSteinerUnaryHistoryTable (height vertices : ℕ) : List (Option Bool) :=
  (encodeSteinerUnaryPowerInput height vertices).map some

/-- The top block size is followed by the descending table needed to decode a history. -/
def steinerUnaryHistoryTableAnswer (height vertices : ℕ) : List (Option Bool) :=
  encodeSteinerUnaryHistoryLabels (steinerHistoryBlocks vertices (height+1))

private abbrev TableSymbol := Option Bool
private def tableTally : TableSymbol := some true
private def tableEnd : TableSymbol := some false
private def tableUnary (count : ℕ) : List TableSymbol := List.replicate count tableTally

private abbrev TableCount := steinerUnaryHistoryCountMachine
private instance : Fintype TableCount.Λ := TableCount.ΛFin
private instance : Fintype TableCount.σ := TableCount.σFin

private inductive TableMove where
  | readHeight | readSize | copySize | copyHeight | collect | output
  deriving DecidableEq

private instance : Fintype TableMove where
  elems := {.readHeight,.readSize,.copySize,.copyHeight,.collect,.output}
  complete mode := by cases mode <;> decide

private inductive TableCopy where
  | height | size
  deriving DecidableEq

private instance : Fintype TableCopy where
  elems := {.height,.size}
  complete operand := by cases operand <;> decide

private inductive TableLabel where
  | move (mode : TableMove)
  | duplicate (operand : TableCopy)
  | count (label : TableCount.Λ)
  | advance | clearSize
  deriving Fintype

private abbrev TableTapes := Fin 14 → List TableSymbol
private abbrev TableRegister := Option TableSymbol × TableCount.σ
private abbrev TableCode := StackMachineTag.Program (Fin 14) TableSymbol TableLabel TableRegister

private def tableInitial : TableRegister := (none,TableCount.initialState)
private def tableRecord (seen : Option TableSymbol) : TableRegister := (seen,TableCount.initialState)
private def tableGoto (label : TableLabel) : TableCode :=
  load (fun _ => tableInitial) (goto fun _ => label)
private def tablePop (slot : Fin 14) (rest : TableCode) : TableCode :=
  pop slot (fun _ seen => tableRecord seen) rest
private def tablePush (slot : Fin 14) (symbol : TableSymbol) (rest : TableCode) : TableCode :=
  push slot (fun _ => symbol) rest

private def tableSlots : Fin 8 ↪ Fin 14 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) same)

private def tableTag : StackMachineTag Bool TableSymbol TableCount.Λ TableLabel TableCount.σ TableRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .count
  writeRegister r := (none,r)
  readRegister r := r.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def tableSource : TableMove → Fin 14
  | .readHeight | .readSize => 8
  | .copySize => 10
  | .copyHeight => 9
  | .collect => 4
  | .output => 11

private def tableDestination : TableMove → Fin 14
  | .readHeight => 9
  | .readSize => 10
  | .copyHeight | .copySize => 12
  | .collect => 11
  | .output => 13

private def tableStop : TableMove → Option TableSymbol
  | .readHeight => some tableEnd
  | _ => none

private def tableMoveMark : TableMove → List TableSymbol
  | .collect => [tableEnd]
  | _ => []

private def tableAfter : TableMove → Option TableLabel
  | .readHeight => some (.move .readSize)
  | .readSize => some (.move .copySize)
  | .copySize => some (.duplicate .size)
  | .copyHeight => some (.duplicate .height)
  | .collect => some .advance
  | .output => none

private def tableMove (mode : TableMove) : StackPrefixMove (Fin 14) TableSymbol TableLabel TableRegister where
  source := tableSource mode
  destination := tableDestination mode
  apart := by cases mode <;> decide
  delimiter := tableStop mode
  insert := tableMoveMark mode
  again := .move mode
  after := tableAfter mode
  initial := tableInitial
  record := tableRecord
  read := Prod.fst
  read_record _ := rfl

private def tableSaved : TableCopy → Fin 14
  | .height => 9
  | .size => 10

private def tableDupAfter : TableCopy → TableLabel
  | .height => .count TableCount.main
  | .size => .move .copyHeight

private def tableDupMark : TableCopy → List TableSymbol
  | .height => []
  | .size => [tableEnd]

private def tableProgram : TableLabel → TableCode
  | .move mode => (tableMove mode).code
  | .duplicate operand =>
    tablePop 12 <| branch (fun r => r.1.isSome)
      (tablePush 0 tableTally (tablePush (tableSaved operand) tableTally (tableGoto (.duplicate operand))))
      (match operand with
        | .height => tableGoto (.count TableCount.main)
        | .size => tablePush 0 tableEnd (tableGoto (.move .copyHeight)))
  | .count label => StackIndexEmbedding.statement tableSlots
      (tableTag.returningStatement (.move .collect) (TableCount.m label))
  | .advance => tablePop 9 <| branch (fun r => r.1.isSome)
      (tableGoto (.move .copySize)) (tableGoto .clearSize)
  | .clearSize => tablePop 10 <| branch (fun r => r.1.isSome)
      (tableGoto .clearSize) (tableGoto (.move .output))

/-- Compute all descending lexicographic history counts from the unary height and vertex count. -/
abbrev steinerUnaryHistoryTableMachine : FinTM2 where
  K := Fin 14
  k₀ := 8
  k₁ := 13
  Γ _ := TableSymbol
  Λ := TableLabel
  σ := TableRegister
  m := tableProgram
  main := .move .readHeight
  initialState := tableInitial

private def tableEmpty : TableTapes := fun _ => []
private def tableHold (height vertices archive : List TableSymbol) : TableTapes :=
  Function.update (Function.update (Function.update tableEmpty 9 height) 10 vertices) 11 archive

private def tableCfg (label : Option TableLabel) (tapes : TableTapes) : steinerUnaryHistoryTableMachine.Cfg :=
  ⟨label,tableInitial,tapes⟩

private abbrev TableRun (a b : steinerUnaryHistoryTableMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryHistoryTableMachine.step a (some b) clock

private def tableOne {a b : steinerUnaryHistoryTableMachine.Cfg}
    (step : steinerUnaryHistoryTableMachine.step a = some b) : TableRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def tableThen {a b c : steinerUnaryHistoryTableMachine.Cfg} {x y : ℕ}
    (first : TableRun a b x) (next : TableRun b c y) : TableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def tableWithin {a b : steinerUnaryHistoryTableMachine.Cfg} {x y : ℕ}
    (run : TableRun a b x) (fits : x ≤ y) : TableRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def tableArrange {first : steinerUnaryHistoryTableMachine.Cfg} {label : Option TableLabel}
    {tapes assembled : TableTapes} {clock : ℕ}
    (run : TableRun first (tableCfg label tapes) clock) (same : tapes = assembled) :
    TableRun first (tableCfg label assembled) clock := same ▸ run

private def tableMoveUnary (mode : TableMove) (count : ℕ) (boundary : List TableSymbol) (tapes : TableTapes)
    (shape : tapes (tableSource mode) = tableUnary count ++ boundary)
    (allowed : (tableMove mode).accept (some tableTally) = true)
    (stop : (tableMove mode).accept boundary.head? = false) :
    TableRun (tableCfg (some (.move mode)) tapes)
      (tableCfg (tableAfter mode) (Function.update
        (Function.update tapes (tableDestination mode) (tableMoveMark mode ++ tableUnary count ++ tapes (tableDestination mode)))
        (tableSource mode) boundary.tail)) (count+1) := by
  have run := (tableMove mode).runUnary (host := tableProgram) rfl tableTally count boundary tapes shape allowed stop
  rw [StackPrefixMove.afterTapes,List.reverse_replicate] at run
  exact run

private def tableDrainUnary (mode : TableMove) (count : ℕ) (tapes : TableTapes)
    (shape : tapes (tableSource mode) = tableUnary count) (allowed : (tableMove mode).accept (some tableTally) = true) :
    TableRun (tableCfg (some (.move mode)) tapes)
      (tableCfg (tableAfter mode) (Function.update
        (Function.update tapes (tableDestination mode) (tableMoveMark mode ++ tableUnary count ++ tapes (tableDestination mode)))
        (tableSource mode) [])) (count+1) :=
  tableMoveUnary mode count [] tapes (by simpa only [List.append_nil] using shape) allowed rfl

private def tableDupTapes (operand : TableCopy) (passive : TableTapes) (saved input scratch : List TableSymbol) : TableTapes :=
  Function.update (Function.update (Function.update passive (tableSaved operand) saved) 0 input) 12 scratch

private theorem tableDupStep (operand : TableCopy) (passive : TableTapes) (saved input scratch : List TableSymbol) :
    steinerUnaryHistoryTableMachine.step
      (tableCfg (some (.duplicate operand)) (tableDupTapes operand passive saved input (tableTally::scratch))) =
      some (tableCfg (some (.duplicate operand)) (tableDupTapes operand passive (tableTally::saved) (tableTally::input) scratch)) := by
  change some (TM2.stepAux (tableProgram (.duplicate operand)) tableInitial
    (tableDupTapes operand passive saved input (tableTally::scratch))) = _
  have spareInput : (12 : Fin 14) ≠ 0 := by decide
  have spareSaved : (12 : Fin 14) ≠ tableSaved operand := by cases operand <;> decide
  have inputSaved : (0 : Fin 14) ≠ tableSaved operand := by cases operand <;> decide
  simp only [tableProgram,tablePop,tablePush,tableGoto,tableDupTapes,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,tableRecord,Option.isSome_some,Bool.cond_true,
    Function.update_of_ne spareInput.symm,Function.update_of_ne spareSaved.symm,Function.update_of_ne inputSaved.symm,
    Function.update_comm spareInput,Function.update_comm spareSaved,Function.update_comm inputSaved]
  rfl

private theorem tableDupDone (operand : TableCopy) (passive : TableTapes) (saved input : List TableSymbol) :
    steinerUnaryHistoryTableMachine.step
      (tableCfg (some (.duplicate operand)) (tableDupTapes operand passive saved input [])) =
      some (tableCfg (some (tableDupAfter operand)) (tableDupTapes operand passive saved (tableDupMark operand++input) [])) := by
  change some (TM2.stepAux (tableProgram (.duplicate operand)) tableInitial (tableDupTapes operand passive saved input [])) = _
  have spareInput : (12 : Fin 14) ≠ 0 := by decide
  simp only [tableProgram,tablePop,tableDupTapes,TM2.stepAux,Function.update_self,Function.update_idem,tableRecord,List.head?_nil,
    List.tail_nil,Option.isSome_none,Bool.cond_false]
  cases operand
  · rfl
  · simp only [tablePush,tableGoto,TM2.stepAux,Function.update_of_ne spareInput.symm,Function.update_self,
      Function.update_comm spareInput,Function.update_idem]
    rfl

private def tableDuplicate (operand : TableCopy) (count : ℕ) (passive : TableTapes) (saved input : List TableSymbol) :
    TableRun (tableCfg (some (.duplicate operand)) (tableDupTapes operand passive saved input (tableUnary count)))
      (tableCfg (some (tableDupAfter operand))
        (tableDupTapes operand passive (tableUnary count++saved) (tableDupMark operand++tableUnary count++input) [])) (count+1) := by
  induction count generalizing saved input with
  | zero =>
    simpa only [tableUnary,List.replicate_zero,List.nil_append,List.append_nil,Nat.zero_add] using tableOne (tableDupDone operand passive saved input)
  | succ count ih =>
    have one := tableOne (tableDupStep operand passive saved input (tableUnary count))
    have remaining := ih (tableTally::saved) (tableTally::input)
    have padding (word : List TableSymbol) : tableUnary count++tableTally::word = tableUnary (count+1)++word := by
      simp only [tableUnary,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
    rw [List.append_assoc,padding saved,padding input] at remaining
    simpa only [tableUnary,List.replicate_succ,List.append_assoc,Nat.add_comm] using tableThen one remaining

private theorem tableFrame (height vertices : ℕ) :
    encodeSteinerUnaryHistoryTable height vertices = tableUnary height++tableEnd::tableUnary vertices := by
  change (List.replicate height true++false::List.replicate vertices true).map some = _
  simp only [List.map_append,List.map_cons,List.map_replicate,tableUnary,tableTally,tableEnd]

private theorem tableFrameLength (height vertices : ℕ) :
    (encodeSteinerUnaryHistoryTable height vertices).length = height+vertices+1 := by
  rw [tableFrame]
  simp only [tableUnary,List.length_replicate,List.length_append,List.length_cons]
  omega

private noncomputable def tableCountRun (height vertices : ℕ) (archive : List TableSymbol) :
    let input := encodeSteinerUnaryPowerInput height vertices
    let passive := tableHold (tableUnary height) (tableUnary vertices) archive
    TableRun (tableCfg (some (.count TableCount.main))
        (Function.update passive 0 (encodeSteinerUnaryHistoryTable height vertices)))
      (tableCfg (some (.move .collect)) (Function.update passive 4 (tableUnary (heightLexBlockCount vertices height))))
      (steinerUnaryHistoryCountTime height input.length) := by
  let input := encodeSteinerUnaryPowerInput height vertices
  let output := steinerUnaryHistoryCountAnswer height vertices
  let passive := tableHold (tableUnary height) (tableUnary vertices) archive
  let after : TableLabel := .move .collect
  have quiet (i : Fin 8) : passive (tableSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton tableSlots tableTag after passive quiet
    (initList TableCount input) 0 input (.count TableCount.main) tableInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton tableSlots tableTag after passive quiet
    (haltList TableCount output) 4 output after tableInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run tableSlots tableTag after passive
    (base := TableCount.m) (host := tableProgram) (fun _ => rfl) (steinerUnaryHistoryCountMachine_run height vertices)
  rw [first,last] at run
  have marks : output.map some = tableUnary (heightLexBlockCount vertices height) := by
    change (List.replicate (heightLexBlockCount vertices height) true).map some = _
    simp only [List.map_replicate,tableUnary,tableTally]
  change TableRun (tableCfg (some (.count TableCount.main)) (Function.update passive 0 (input.map some)))
    (tableCfg (some after) (Function.update passive 4 (output.map some))) _ at run
  rw [marks] at run
  exact run

private theorem tableAdvanceStep (height vertices archive : List TableSymbol) :
    steinerUnaryHistoryTableMachine.step (tableCfg (some .advance) (tableHold height vertices archive)) =
      some (tableCfg (some (if height.isEmpty then .clearSize else .move .copySize))
        (tableHold height.tail vertices archive)) := by
  change some (TM2.stepAux (tableProgram .advance) tableInitial (tableHold height vertices archive)) = _
  have read : tableHold height vertices archive 9 = height := rfl
  have truncate : Function.update (tableHold height vertices archive) 9 height.tail = tableHold height.tail vertices archive := by
    unfold tableHold
    rw [Function.update_comm (show (11 : Fin 14) ≠ 9 by decide),Function.update_comm (show (10 : Fin 14) ≠ 9 by decide),
      Function.update_idem]
  simp only [tableProgram,tablePop,tableGoto,TM2.stepAux,read,truncate,tableRecord]
  cases height <;> rfl

private theorem tableClearStep (vertices archive : List TableSymbol) :
    steinerUnaryHistoryTableMachine.step (tableCfg (some .clearSize) (tableHold [] vertices archive)) =
      some (tableCfg (some (if vertices.isEmpty then .move .output else .clearSize))
        (tableHold [] vertices.tail archive)) := by
  change some (TM2.stepAux (tableProgram .clearSize) tableInitial (tableHold [] vertices archive)) = _
  have read : tableHold [] vertices archive 10 = vertices := rfl
  have truncate : Function.update (tableHold [] vertices archive) 10 vertices.tail = tableHold [] vertices.tail archive := by
    unfold tableHold
    rw [Function.update_comm (show (11 : Fin 14) ≠ 10 by decide),Function.update_idem]
  simp only [tableProgram,tablePop,tableGoto,TM2.stepAux,read,truncate,tableRecord]
  cases vertices <;> rfl

private def tableClear (vertices archive : List TableSymbol) :
    TableRun (tableCfg (some .clearSize) (tableHold [] vertices archive))
      (tableCfg (some (.move .output)) (tableHold [] [] archive)) (vertices.length+1) := by
  induction vertices with
  | nil => exact tableOne (tableClearStep [] archive)
  | cons mark vertices ih =>
    have first := tableOne (tableClearStep (mark::vertices) archive)
    simpa only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,List.length_cons,Nat.add_comm] using
      tableThen first ih

private def tableReadInput (height vertices : ℕ) :
    TableRun (tableCfg (some (.move .readHeight))
        (Function.update tableEmpty 8 (encodeSteinerUnaryHistoryTable height vertices)))
      (tableCfg (some (.move .copySize)) (tableHold (tableUnary height) (tableUnary vertices) []))
      (height+vertices+2) := by
  let raw := Function.update tableEmpty 8 (encodeSteinerUnaryHistoryTable height vertices)
  let boundary := tableEnd :: tableUnary vertices
  let pending := Function.update (tableHold (tableUnary height) [] []) 8 (tableUnary vertices)
  have heightStage : TableRun (tableCfg (some (.move .readHeight)) raw)
      (tableCfg (some (.move .readSize)) pending) (height+1) := by
    refine tableArrange (tableMoveUnary .readHeight height boundary raw (tableFrame height vertices) rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have sizeStage : TableRun (tableCfg (some (.move .readSize)) pending)
      (tableCfg (some (.move .copySize)) (tableHold (tableUnary height) (tableUnary vertices) [])) (vertices+1) := by
    refine tableArrange (tableDrainUnary .readSize vertices pending rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  exact tableWithin (tableThen heightStage sizeStage) (by omega)

private def tablePrepareCount (height vertices : ℕ) (archive : List TableSymbol) :
    let passive := tableHold (tableUnary height) (tableUnary vertices) archive
    TableRun (tableCfg (some (.move .copySize)) passive)
      (tableCfg (some (.count TableCount.main))
        (Function.update passive 0 (encodeSteinerUnaryHistoryTable height vertices))) (2*(height+vertices)+4) := by
  let passive := tableHold (tableUnary height) (tableUnary vertices) archive
  let sizeStaged := tableDupTapes .size passive [] [] (tableUnary vertices)
  let base := tableEnd :: tableUnary vertices
  let sizeFramed := Function.update passive 0 base
  let heightStaged := tableDupTapes .height passive [] base (tableUnary height)
  have stageSize : TableRun (tableCfg (some (.move .copySize)) passive)
      (tableCfg (some (.duplicate .size)) sizeStaged) (vertices+1) := by
    refine tableArrange (tableDrainUnary .copySize vertices passive rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have feedSize : TableRun (tableCfg (some (.duplicate .size)) sizeStaged)
      (tableCfg (some (.move .copyHeight)) sizeFramed) (vertices+1) := by
    refine tableArrange (tableDuplicate .size vertices passive [] []) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have stageHeight : TableRun (tableCfg (some (.move .copyHeight)) sizeFramed)
      (tableCfg (some (.duplicate .height)) heightStaged) (height+1) := by
    refine tableArrange (tableDrainUnary .copyHeight height sizeFramed rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have feedHeight : TableRun (tableCfg (some (.duplicate .height)) heightStaged)
      (tableCfg (some (.count TableCount.main))
        (Function.update passive 0 (encodeSteinerUnaryHistoryTable height vertices))) (height+1) := by
    rw [tableFrame]
    refine tableArrange (tableDuplicate .height height passive [] base) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  exact tableWithin (tableThen (tableThen (tableThen stageSize feedSize) stageHeight) feedHeight) (by omega)

private def tableCollect (height vertices count : ℕ) (archive : List TableSymbol) :
    TableRun (tableCfg (some (.move .collect))
        (Function.update (tableHold (tableUnary height) (tableUnary vertices) archive) 4 (tableUnary count)))
      (tableCfg (some .advance)
        (tableHold (tableUnary height) (tableUnary vertices) (tableEnd :: (tableUnary count ++ archive)))) (count+1) := by
  let collected := Function.update (tableHold (tableUnary height) (tableUnary vertices) archive) 4 (tableUnary count)
  refine tableArrange (tableDrainUnary .collect count collected rfl rfl) ?_
  funext i
  fin_cases i <;> rfl

private noncomputable def tableRound (height vertices : ℕ) (archive : List TableSymbol) :
    TableRun (tableCfg (some (.move .copySize)) (tableHold (tableUnary height) (tableUnary vertices) archive))
      (tableCfg (some .advance) (tableHold (tableUnary height) (tableUnary vertices)
        (tableEnd :: (tableUnary (heightLexBlockCount vertices height) ++ archive))))
      (steinerUnaryHistoryCountTime height (height+vertices+1)+2*(height+vertices)+heightLexBlockCount vertices height+5) := by
  have setup := tablePrepareCount height vertices archive
  have count := tableCountRun height vertices archive
  have size : (encodeSteinerUnaryPowerInput height vertices).length = height+vertices+1 := by
    rw [← tableFrameLength]
    simp only [encodeSteinerUnaryHistoryTable,List.length_map]
  dsimp only at count
  rw [size] at count
  have collect := tableCollect height vertices (heightLexBlockCount vertices height) archive
  exact tableWithin (tableThen (tableThen setup count) collect) (by omega)

private def tableEmit (word : List TableSymbol) :
    TableRun (tableCfg (some (.move .output)) (tableHold [] [] word.reverse))
      (tableCfg none (Function.update tableEmpty 13 word)) (word.length+1) := by
  let held := tableHold [] [] word.reverse
  let part := tableMove .output
  have base := part.runAll (host := tableProgram) rfl word.reverse held rfl rfl
  rw [List.length_reverse] at base
  have run : TableRun (tableCfg (some (.move .output)) held)
      (tableCfg none (part.afterTapes word.reverse [] held)) (word.length+1) := base
  refine tableArrange run ?_
  funext i
  fin_cases i <;> first | rfl |
    simp [StackPrefixMove.afterTapes,part,held,tableMove,tableHold,tableSource,tableDestination,tableEmpty,tableMoveMark,Function.update]

private theorem tableAnswerStep (height vertices : ℕ) :
    steinerUnaryHistoryTableAnswer height vertices = tableUnary (heightLexBlockCount vertices height) ++
      tableEnd :: encodeSteinerUnaryHistoryLabels (steinerHistoryBlocks vertices height) := rfl

/-- The descending frame holds one field per level and each count fits the fixed-height power bound. -/
theorem steinerUnaryHistoryTableAnswer_length_le (height vertices : ℕ) :
    (steinerUnaryHistoryTableAnswer height vertices).length ≤ (height+1)*((vertices+1)^height+1) := by
  induction height with
  | zero =>
    simp [tableAnswerStep,steinerHistoryBlocks,encodeSteinerUnaryHistoryLabels,tableUnary,heightLexBlockCount]
  | succ height ih =>
    have length : (steinerUnaryHistoryTableAnswer (height+1) vertices).length =
        heightLexBlockCount vertices (height+1)+(steinerUnaryHistoryTableAnswer height vertices).length+1 := by
      rw [tableAnswerStep]
      change (tableUnary (heightLexBlockCount vertices (height+1)) ++
        tableEnd :: steinerUnaryHistoryTableAnswer height vertices).length = _
      simp only [tableUnary,List.length_append,List.length_cons,List.length_replicate]
      omega
    rw [length,Nat.succ_mul]
    have power : (vertices+1)^height ≤ (vertices+1)^(height+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have tail := Nat.mul_le_mul_left (height+1) (Nat.add_le_add_right power 1)
    have count := heightLexBlockCount_le_pow vertices (height+1)
    omega

private theorem tableCountClock_le {height cap size X : ℕ} (height_le : height ≤ cap) (size_le : size ≤ X) :
    steinerUnaryHistoryCountTime height size ≤ steinerUnaryHistoryCountTime cap X := by
  have power : (size+1)^height ≤ (X+1)^cap :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) height_le)
  dsimp only [steinerUnaryHistoryCountTime]
  gcongr

private def tableRoundBudget (height X : ℕ) : ℕ :=
  steinerUnaryHistoryCountTime height X + (X+1)^height + 2*X+6

private theorem tableRoundBudget_le {height cap vertices X : ℕ} (height_le : height ≤ cap)
    (size_le : height+vertices+1 ≤ X) :
    steinerUnaryHistoryCountTime height (height+vertices+1) + 2*(height+vertices) +
      heightLexBlockCount vertices height + 5 + 1 ≤ tableRoundBudget cap X := by
  have clock := tableCountClock_le height_le size_le
  have power : (vertices+1)^height ≤ (X+1)^cap :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) height_le)
  have count := (heightLexBlockCount_le_pow vertices height).trans power
  dsimp only [tableRoundBudget]
  omega

private noncomputable def tableLoop (height vertices : ℕ) (archive : List TableSymbol) (cap X : ℕ)
    (height_le : height ≤ cap) (size_le : height+vertices+1 ≤ X) :
    TableRun (tableCfg (some (.move .copySize)) (tableHold (tableUnary height) (tableUnary vertices) archive))
      (tableCfg (some .clearSize) (tableHold [] (tableUnary vertices) ((steinerUnaryHistoryTableAnswer height vertices).reverse++archive)))
      ((height+1)*tableRoundBudget cap X) := by
  induction height generalizing archive with
  | zero =>
    let saved := tableEnd :: (tableUnary (heightLexBlockCount vertices 0) ++ archive)
    have run := tableRound 0 vertices archive
    have advance := tableOne (tableAdvanceStep [] (tableUnary vertices) saved)
    have budget := tableRoundBudget_le height_le size_le
    have joined := tableThen run advance
    apply tableWithin joined
    simpa only [Nat.zero_add,Nat.one_mul] using budget
  | succ height ih =>
    let saved := tableEnd :: (tableUnary (heightLexBlockCount vertices (height+1)) ++ archive)
    have once := tableRound (height+1) vertices archive
    have advance := tableOne (tableAdvanceStep (tableUnary (height+1)) (tableUnary vertices) saved)
    have next := ih saved (by omega) (by omega)
    have order : (steinerUnaryHistoryTableAnswer height vertices).reverse ++ saved =
        (steinerUnaryHistoryTableAnswer (height+1) vertices).reverse ++ archive := by
      rw [tableAnswerStep (height+1)]
      change (steinerUnaryHistoryTableAnswer height vertices).reverse ++
          (tableEnd :: (tableUnary (heightLexBlockCount vertices (height+1)) ++ archive)) =
        (tableUnary (heightLexBlockCount vertices (height+1)) ++
          tableEnd :: steinerUnaryHistoryTableAnswer height vertices).reverse ++ archive
      simp only [tableUnary,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,
        List.cons_append,List.nil_append]
    rw [order] at next
    have budget := tableRoundBudget_le height_le size_le
    apply tableWithin (tableThen (tableThen once advance) next)
    rw [Nat.succ_mul (height+1)]
    omega

private theorem tableInit (word : List TableSymbol) :
    initList steinerUnaryHistoryTableMachine word =
      tableCfg (some (.move .readHeight)) (Function.update tableEmpty 8 word) := by
  apply congrArg (tableCfg (some (.move .readHeight)))
  funext i
  fin_cases i <;> rfl

private theorem tableDone (word : List TableSymbol) :
    haltList steinerUnaryHistoryTableMachine word = tableCfg none (Function.update tableEmpty 13 word) := by
  apply congrArg (tableCfg none)
  funext i
  fin_cases i <;> rfl

/-- There is one history-count computation per level and two linear passes over the emitted counts. -/
def steinerUnaryHistoryTableTime (height X : ℕ) : ℕ :=
  (height+1)*(steinerUnaryHistoryCountTime height X+2*(X+1)^height+2*X+7)+2*X+3

/-- Compute the top count and all smaller history block sizes directly from the unary height and vertex count. -/
noncomputable def steinerUnaryHistoryTableMachine_run (height vertices : ℕ) :
    let word := encodeSteinerUnaryHistoryTable height vertices
    TM2OutputsInTime steinerUnaryHistoryTableMachine word (some (steinerUnaryHistoryTableAnswer height vertices))
      (steinerUnaryHistoryTableTime height word.length) := by
  let X := (encodeSteinerUnaryHistoryTable height vertices).length
  let output := steinerUnaryHistoryTableAnswer height vertices
  have shape : X = height+vertices+1 := tableFrameLength height vertices
  have setup := tableReadInput height vertices
  have loop := tableLoop height vertices [] height X le_rfl (by omega)
  simp only [List.append_nil] at loop
  have clear := tableClear (tableUnary vertices) output.reverse
  have unaryLength : (tableUnary vertices).length = vertices := List.length_replicate
  rw [unaryLength] at clear
  have emit := tableEmit output
  have run := tableThen (tableThen (tableThen setup loop) clear) emit
  change TableRun (initList _ _) (haltList _ _) _
  rw [tableInit,tableDone]
  apply tableWithin run
  change height+vertices+2+((height+1)*tableRoundBudget height X)+(vertices+1)+(output.length+1) ≤
    steinerUnaryHistoryTableTime height X
  have growth : (vertices+1)^height ≤ (X+1)^height := Nat.pow_le_pow_left (by omega) _
  have length : output.length ≤ (height+1)*((X+1)^height+1) :=
    (steinerUnaryHistoryTableAnswer_length_le height vertices).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right growth 1))
  have combine :
      (height+1)*(steinerUnaryHistoryCountTime height X+2*(X+1)^height+2*X+7) =
        (height+1)*tableRoundBudget height X + (height+1)*((X+1)^height+1) := by
    unfold tableRoundBudget
    ring
  rw [steinerUnaryHistoryTableTime,combine]
  omega

/-- At each fixed tree height, constructing the exact descending history counts takes polynomial time. -/
noncomputable def steinerUnaryHistoryTableMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryHistoryTable height) id (steinerUnaryHistoryTableAnswer height) where
  tm := steinerUnaryHistoryTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    Polynomial.C (height+1)*((steinerUnaryHistoryCountMachine_polytime height).time+
      Polynomial.C 2*(X+Polynomial.C 1)^height+Polynomial.C 2*X+Polynomial.C 7)+Polynomial.C 2*X+Polynomial.C 3
  outputsFun vertices := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime_eval,steinerUnaryHistoryTableTime]
      using steinerUnaryHistoryTableMachine_run height vertices

/-- Enlarging the input-length cap preserves the native transition bound at a fixed height. -/
theorem steinerUnaryHistoryTableTime_mono (height : ℕ) : Monotone (steinerUnaryHistoryTableTime height) := by
  intro X Y grows
  have clock := tableCountClock_le (height := height) (cap := height) le_rfl grows
  have power := Nat.pow_le_pow_left (Nat.add_le_add_right grows 1) height
  unfold steinerUnaryHistoryTableTime
  gcongr

/-- The fixed-height polynomial evaluates to the explicit table-construction clock. -/
theorem steinerUnaryHistoryTableTime_eval (height X : ℕ) :
    (steinerUnaryHistoryTableMachine_polytime height).time.eval X = steinerUnaryHistoryTableTime height X := by
  simp only [steinerUnaryHistoryTableMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime_eval,steinerUnaryHistoryTableTime]

end OnlineReachabilityPreservers
