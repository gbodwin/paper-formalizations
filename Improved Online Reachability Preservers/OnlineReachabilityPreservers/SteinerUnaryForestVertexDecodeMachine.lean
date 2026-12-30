import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestRankIndicesMachine
import OnlineReachabilityPreservers.SteinerUnaryHistoryTableMachine

/-! Decode a forest vertex directly from the original vertex count, height and numeric rank. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev VertexSymbol := Option Bool
private def vertexTally : VertexSymbol := some true
private def vertexMark : VertexSymbol := some false
private def vertexUnary (value : ℕ) : List VertexSymbol := List.replicate value vertexTally

/-- The original vertex count and height have marks before the next field, with the vertex rank last. -/
def encodeSteinerUnaryForestVertexInput (height vertices rank : ℕ) : List (Option Bool) :=
  vertexUnary vertices ++ vertexMark :: (vertexUnary height ++ vertexMark :: vertexUnary rank)

private def vertexFieldPrefix (layer root side : ℕ) : List VertexSymbol :=
  vertexUnary layer ++ none :: (vertexUnary root ++ none :: (vertexUnary side ++ [none]))

/-- Unary layer, root and direction fields precede the complete original history. -/
def encodeSteinerUnaryForestVertexFields (fields : SteinerForestRankFields) : List (Option Bool) :=
  vertexFieldPrefix fields.layer fields.root (if fields.outward then 1 else 0) ++
    encodeSteinerUnaryHistoryLabels fields.history

/-- Recover the original vertex fields using the canonical block size and recursive history decoder. -/
def steinerUnaryForestVertexAnswer (height vertices rank : ℕ) : List (Option Bool) :=
  let digits := steinerForestRankIndices vertices (heightLexBlockCount vertices height) rank
  vertexFieldPrefix digits.layer digits.root digits.side ++
    encodeSteinerUnaryHistoryLabels (steinerUnrankHeightHistory vertices height digits.history)

private abbrev VertexTable := steinerUnaryHistoryTableMachine
private abbrev VertexDigits := steinerUnaryForestRankIndicesMachine
private abbrev VertexHistory := steinerUnaryHistoryUnrankMachine

private instance : Fintype VertexTable.Λ := VertexTable.ΛFin
private instance : Fintype VertexTable.σ := VertexTable.σFin
private instance : Fintype VertexDigits.Λ := VertexDigits.ΛFin
private instance : Fintype VertexDigits.σ := VertexDigits.σFin
private instance : Fintype VertexHistory.Λ := VertexHistory.ΛFin
private instance : Fintype VertexHistory.σ := VertexHistory.σFin

private inductive VertexMove where
  | tableHeight | prepareRank | readTopBlock | archiveBlocks | rankSize
  | layer | root | side | historyRank | restoreBlocks | restoreRank
  | archiveHistory | restoreHistory | restoreDigits
  deriving DecidableEq

private instance : Fintype VertexMove where
  elems := {.tableHeight,.prepareRank,.readTopBlock,.archiveBlocks,.rankSize,
    .layer,.root,.side,.historyRank,.restoreBlocks,.restoreRank,.archiveHistory,.restoreHistory,.restoreDigits}
  complete mode := by cases mode <;> decide

private inductive VertexLabel where
  | readSize
  | move (mode : VertexMove)
  | table (label : VertexTable.Λ)
  | digits (label : VertexDigits.Λ)
  | history (label : VertexHistory.Λ)
  deriving Fintype

private abbrev VertexTapes := Fin 22 → List VertexSymbol
private abbrev VertexRegister := Option VertexSymbol × VertexTable.σ × VertexDigits.σ × VertexHistory.σ
private abbrev VertexCode := StackMachineTag.Program (Fin 22) VertexSymbol VertexLabel VertexRegister

private def vertexInitial : VertexRegister :=
  (none,VertexTable.initialState,VertexDigits.initialState,VertexHistory.initialState)

private def vertexRecord (seen : Option VertexSymbol) : VertexRegister :=
  (seen,VertexTable.initialState,VertexDigits.initialState,VertexHistory.initialState)

private def vertexGoto (label : VertexLabel) : VertexCode :=
  load (fun _ => vertexInitial) (goto fun _ => label)

private def vertexSlots (k : ℕ) (fits : k ≤ 22) : Fin k ↪ Fin 22 where
  toFun i := i.castLE fits
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) same)

private def vertexTableSlots : Fin 14 ↪ Fin 22 := vertexSlots 14 (by decide)
private def vertexDigitsSlots : Fin 17 ↪ Fin 22 := vertexSlots 17 (by decide)
private def vertexHistorySlots : Fin 15 ↪ Fin 22 := vertexSlots 15 (by decide)

private def vertexTableTag :
    StackMachineTag VertexSymbol VertexSymbol VertexTable.Λ VertexLabel VertexTable.σ VertexRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .table
  writeRegister r := (none,r,VertexDigits.initialState,VertexHistory.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexDigitsTag :
    StackMachineTag VertexSymbol VertexSymbol VertexDigits.Λ VertexLabel VertexDigits.σ VertexRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .digits
  writeRegister r := (none,VertexTable.initialState,r,VertexHistory.initialState)
  readRegister r := r.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexHistoryTag :
    StackMachineTag VertexSymbol VertexSymbol VertexHistory.Λ VertexLabel VertexHistory.σ VertexRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .history
  writeRegister r := (none,VertexTable.initialState,VertexDigits.initialState,r)
  readRegister r := r.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def vertexSource : VertexMove → Fin 22
  | .tableHeight | .prepareRank | .restoreRank => 17
  | .readTopBlock | .archiveBlocks => 13
  | .rankSize => 18
  | .layer | .root | .side | .historyRank => 16
  | .restoreBlocks | .restoreHistory => 19
  | .archiveHistory => 14
  | .restoreDigits => 20

private def vertexDestination : VertexMove → Fin 22
  | .tableHeight => 8
  | .prepareRank | .readTopBlock | .rankSize | .restoreBlocks | .restoreRank => 11
  | .archiveBlocks | .archiveHistory => 19
  | .layer | .root | .side => 20
  | .historyRank => 17
  | .restoreHistory | .restoreDigits => 21

private def vertexStop : VertexMove → Option VertexSymbol
  | .tableHeight | .readTopBlock => some vertexMark
  | .layer | .root | .side => some none
  | _ => none

private def vertexInsert : VertexMove → List VertexSymbol
  | .prepareRank | .layer | .root | .side => [none]
  | .readTopBlock | .restoreBlocks => [vertexMark]
  | _ => []

private def vertexAfter : VertexMove → Option VertexLabel
  | .tableHeight => some (.table VertexTable.main)
  | .prepareRank => some (.move .readTopBlock)
  | .readTopBlock => some (.move .archiveBlocks)
  | .archiveBlocks => some (.move .rankSize)
  | .rankSize => some (.digits VertexDigits.main)
  | .layer => some (.move .root)
  | .root => some (.move .side)
  | .side => some (.move .historyRank)
  | .historyRank => some (.move .restoreBlocks)
  | .restoreBlocks => some (.move .restoreRank)
  | .restoreRank => some (.history VertexHistory.main)
  | .archiveHistory => some (.move .restoreHistory)
  | .restoreHistory => some (.move .restoreDigits)
  | .restoreDigits => none

private def vertexMove (mode : VertexMove) : StackPrefixMove (Fin 22) VertexSymbol VertexLabel VertexRegister where
  source := vertexSource mode
  destination := vertexDestination mode
  apart := by cases mode <;> decide
  delimiter := vertexStop mode
  insert := vertexInsert mode
  again := .move mode
  after := vertexAfter mode
  initial := vertexInitial
  record := vertexRecord
  read := Prod.fst
  read_record _ := rfl

private def vertexProgram : VertexLabel → VertexCode
  | .readSize =>
    pop 17 (fun _ seen => vertexRecord seen) <| branch (fun r => r.1 == some vertexTally)
      (push 18 (fun _ => vertexTally) (push 8 (fun _ => vertexTally) (vertexGoto .readSize)))
      (push 8 (fun _ => vertexMark) (vertexGoto (.move .tableHeight)))
  | .move mode => (vertexMove mode).code
  | .table label => StackIndexEmbedding.statement vertexTableSlots
      (vertexTableTag.returningStatement (.move .prepareRank) (VertexTable.m label))
  | .digits label => StackIndexEmbedding.statement vertexDigitsSlots
      (vertexDigitsTag.returningStatement (.move .layer) (VertexDigits.m label))
  | .history label => StackIndexEmbedding.statement vertexHistorySlots
      (vertexHistoryTag.returningStatement (.move .archiveHistory) (VertexHistory.m label))

/-- Compute the exact forest vertex fields using the native table, digit and history subroutines. -/
abbrev steinerUnaryForestVertexDecodeMachine : FinTM2 where
  K := Fin 22
  k₀ := 17
  k₁ := 21
  Γ _ := VertexSymbol
  Λ := VertexLabel
  σ := VertexRegister
  m := vertexProgram
  main := .readSize
  initialState := vertexInitial

private def vertexEmpty : VertexTapes := fun _ => []
private def vertexHeldInput (rank size : List VertexSymbol) : VertexTapes :=
  Function.update (Function.update vertexEmpty 17 rank) 18 size
private def vertexHeldBlocks (reversed : List VertexSymbol) : VertexTapes :=
  Function.update vertexEmpty 19 reversed
private def vertexHeldPrefix (reversed : List VertexSymbol) : VertexTapes :=
  Function.update vertexEmpty 20 reversed

private def vertexCfg (label : Option VertexLabel) (tapes : VertexTapes) : steinerUnaryForestVertexDecodeMachine.Cfg :=
  ⟨label,vertexInitial,tapes⟩

private abbrev VertexRun (a b : steinerUnaryForestVertexDecodeMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestVertexDecodeMachine.step a (some b) clock

private def vertexOne {a b : steinerUnaryForestVertexDecodeMachine.Cfg}
    (step : steinerUnaryForestVertexDecodeMachine.step a = some b) : VertexRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def vertexThen {a b c : steinerUnaryForestVertexDecodeMachine.Cfg} {x y : ℕ}
    (first : VertexRun a b x) (next : VertexRun b c y) : VertexRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def vertexWithin {a b : steinerUnaryForestVertexDecodeMachine.Cfg} {x y : ℕ}
    (run : VertexRun a b x) (fits : x ≤ y) : VertexRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def vertexArrange {first : steinerUnaryForestVertexDecodeMachine.Cfg} {label : Option VertexLabel}
    {tapes assembled : VertexTapes} {clock : ℕ}
    (run : VertexRun first (vertexCfg label tapes) clock) (same : tapes = assembled) :
    VertexRun first (vertexCfg label assembled) clock := same ▸ run

private def vertexMoveUnary (mode : VertexMove) (count : ℕ) (boundary : List VertexSymbol) (tapes : VertexTapes)
    (shape : tapes (vertexSource mode) = vertexUnary count ++ boundary)
    (allowed : (vertexMove mode).accept (some vertexTally) = true)
    (stop : (vertexMove mode).accept boundary.head? = false) :
    VertexRun (vertexCfg (some (.move mode)) tapes)
      (vertexCfg (vertexAfter mode) (Function.update
        (Function.update tapes (vertexDestination mode) (vertexInsert mode ++ vertexUnary count ++ tapes (vertexDestination mode)))
        (vertexSource mode) boundary.tail)) (count+1) := by
  have run := (vertexMove mode).runUnary (host := vertexProgram) rfl vertexTally count boundary tapes shape allowed stop
  rw [StackPrefixMove.afterTapes,List.reverse_replicate] at run
  exact run

private def vertexDrainUnary (mode : VertexMove) (count : ℕ) (tapes : VertexTapes)
    (shape : tapes (vertexSource mode) = vertexUnary count) (allowed : (vertexMove mode).accept (some vertexTally) = true) :
    VertexRun (vertexCfg (some (.move mode)) tapes)
      (vertexCfg (vertexAfter mode) (Function.update
        (Function.update tapes (vertexDestination mode) (vertexInsert mode ++ vertexUnary count ++ tapes (vertexDestination mode)))
        (vertexSource mode) [])) (count+1) :=
  vertexMoveUnary mode count [] tapes (by simpa only [List.append_nil] using shape) allowed rfl

private def vertexMoveAll (mode : VertexMove) (word : List VertexSymbol) (tapes : VertexTapes)
    (shape : tapes (vertexSource mode) = word) (delimiter : (vertexMove mode).delimiter = none) :
    VertexRun (vertexCfg (some (.move mode)) tapes)
      (vertexCfg (vertexAfter mode) (Function.update
        (Function.update tapes (vertexDestination mode) (vertexInsert mode ++ word.reverse ++ tapes (vertexDestination mode)))
        (vertexSource mode) [])) (word.length+1) := by
  have run := (vertexMove mode).runAll (host := vertexProgram) rfl word tapes shape delimiter
  rw [StackPrefixMove.afterTapes] at run
  exact run

private def vertexSizeTapes (raw retained framed : List VertexSymbol) : VertexTapes :=
  Function.update (vertexHeldInput raw retained) 8 framed

private theorem vertexSizeStep (raw retained framed : List VertexSymbol) :
    steinerUnaryForestVertexDecodeMachine.step (vertexCfg (some .readSize)
      (vertexSizeTapes (vertexTally::raw) retained framed)) =
      some (vertexCfg (some .readSize) (vertexSizeTapes raw (vertexTally::retained) (vertexTally::framed))) := by
  change some (TM2.stepAux (vertexProgram .readSize) vertexInitial
    (vertexSizeTapes (vertexTally::raw) retained framed)) = _
  have vertexInputApart : (8 : Fin 22) ≠ 17 := by decide
  have heldInputApart : (18 : Fin 22) ≠ 17 := by decide
  have vertexHeldApart : (8 : Fin 22) ≠ 18 := by decide
  simp only [vertexProgram,TM2.stepAux,vertexSizeTapes,vertexHeldInput,Function.update_self,Function.update_idem,
    Function.update_of_ne vertexInputApart.symm,Function.update_of_ne heldInputApart.symm,
    Function.update_of_ne vertexInputApart,Function.update_of_ne heldInputApart,
    Function.update_of_ne vertexHeldApart,Function.update_of_ne vertexHeldApart.symm,
    Function.update_comm vertexInputApart,Function.update_comm heldInputApart,Function.update_comm vertexHeldApart,
    List.head?_cons,List.tail_cons,vertexRecord,BEq.refl,Bool.cond_true,vertexGoto]
  rfl

private theorem vertexSizeDone (raw retained framed : List VertexSymbol) :
    steinerUnaryForestVertexDecodeMachine.step (vertexCfg (some .readSize)
      (vertexSizeTapes (vertexMark::raw) retained framed)) =
      some (vertexCfg (some (.move .tableHeight)) (vertexSizeTapes raw retained (vertexMark::framed))) := by
  change some (TM2.stepAux (vertexProgram .readSize) vertexInitial
    (vertexSizeTapes (vertexMark::raw) retained framed)) = _
  have vertexInputApart : (8 : Fin 22) ≠ 17 := by decide
  have heldInputApart : (18 : Fin 22) ≠ 17 := by decide
  have different : ((some vertexMark : Option VertexSymbol) == some vertexTally) = false := rfl
  simp only [vertexProgram,TM2.stepAux,vertexSizeTapes,vertexHeldInput,Function.update_self,Function.update_idem,
    Function.update_of_ne vertexInputApart.symm,Function.update_of_ne heldInputApart.symm,Function.update_of_ne vertexInputApart,
    Function.update_comm vertexInputApart,Function.update_comm heldInputApart,List.head?_cons,List.tail_cons,vertexRecord,
    different,Bool.cond_false,vertexGoto]
  rfl

private def vertexReadSize (count kept framed : ℕ) (raw : List VertexSymbol) :
    VertexRun (vertexCfg (some .readSize) (vertexSizeTapes (vertexUnary count++vertexMark::raw)
        (vertexUnary kept) (vertexUnary framed)))
      (vertexCfg (some (.move .tableHeight)) (vertexSizeTapes raw (vertexUnary (count+kept))
        (vertexMark::vertexUnary (count+framed)))) (count+1) := by
  induction count generalizing kept framed with
  | zero =>
    simpa only [vertexUnary,List.replicate_zero,List.nil_append,Nat.zero_add] using
      vertexOne (vertexSizeDone raw (vertexUnary kept) (vertexUnary framed))
  | succ count ih =>
    have read := vertexOne (vertexSizeStep (vertexUnary count++vertexMark::raw) (vertexUnary kept) (vertexUnary framed))
    have rest := ih (kept+1) (framed+1)
    have grow (k : ℕ) : count+(k+1) = count+1+k := by omega
    rw [grow kept,grow framed] at rest
    simpa only [vertexUnary,List.replicate_succ,List.cons_append,Nat.succ_add,Nat.zero_add,Nat.add_comm] using
      vertexThen read rest

private theorem vertexTableInput (h n : ℕ) :
    encodeSteinerUnaryHistoryTable h n = vertexUnary h ++ vertexMark :: vertexUnary n := by
  change (List.replicate h true ++ false :: List.replicate n true).map some = _
  simp only [List.map_append,List.map_cons,List.map_replicate,vertexUnary,vertexTally,vertexMark]

private theorem vertexTableOutput (h n : ℕ) :
    steinerUnaryHistoryTableAnswer h n = vertexUnary (heightLexBlockCount n h) ++
      vertexMark :: encodeSteinerUnaryHistoryLabels (steinerHistoryBlocks n h) := rfl

private theorem vertexDigitsInput (n b r : ℕ) :
    encodeSteinerUnaryForestRankIndices (n,b,r) = vertexUnary n ++ vertexMark ::
      (vertexUnary b ++ none :: vertexUnary r) := rfl

private theorem vertexDigitsOutput (n b r : ℕ) :
    let digits := steinerForestRankIndices n b r
    steinerUnaryForestRankIndicesAnswer (n,b,r) = vertexFieldPrefix digits.layer digits.root digits.side ++
      vertexUnary digits.history := by
  simp only [steinerUnaryForestRankIndicesAnswer,encodeSteinerUnaryForestRankDigits,vertexFieldPrefix,List.append_assoc,
    List.cons_append,List.nil_append]
  rfl

private theorem vertexHistoryInput (blocks : List ℕ) (r : ℕ) :
    encodeSteinerUnaryHistoryUnrank (blocks,r) = vertexUnary r ++ vertexMark :: encodeSteinerUnaryHistoryLabels blocks := rfl

private noncomputable def vertexRunTable (h n r : ℕ) :
    let input := encodeSteinerUnaryHistoryTable h n
    let output := steinerUnaryHistoryTableAnswer h n
    let passive := vertexHeldInput (vertexUnary r) (vertexUnary n)
    VertexRun (vertexCfg (some (.table VertexTable.main)) (Function.update passive 8 input))
      (vertexCfg (some (.move .prepareRank)) (Function.update passive 13 output))
      (steinerUnaryHistoryTableTime h input.length) := by
  let input := encodeSteinerUnaryHistoryTable h n
  let output := steinerUnaryHistoryTableAnswer h n
  let passive := vertexHeldInput (vertexUnary r) (vertexUnary n)
  let after : VertexLabel := .move .prepareRank
  have quiet (i : Fin 14) : passive (vertexTableSlots i) = [] := by fin_cases i <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton vertexTableSlots vertexTableTag after passive quiet rfl
    (initList VertexTable input) 8 input (.table VertexTable.main) vertexInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton vertexTableSlots vertexTableTag after passive quiet rfl
    (haltList VertexTable output) 13 output after vertexInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run vertexTableSlots vertexTableTag after passive
    (base := VertexTable.m) (host := vertexProgram) (fun _ => rfl) (steinerUnaryHistoryTableMachine_run h n)
  rw [start,finish] at run
  exact run

private noncomputable def vertexRunDigits (n b r : ℕ) (table : List VertexSymbol) :
    let input := encodeSteinerUnaryForestRankIndices (n,b,r)
    let output := steinerUnaryForestRankIndicesAnswer (n,b,r)
    let passive := vertexHeldBlocks table.reverse
    VertexRun (vertexCfg (some (.digits VertexDigits.main)) (Function.update passive 11 input))
      (vertexCfg (some (.move .layer)) (Function.update passive 16 output))
      (54*input.length+40) := by
  let input := encodeSteinerUnaryForestRankIndices (n,b,r)
  let output := steinerUnaryForestRankIndicesAnswer (n,b,r)
  let passive := vertexHeldBlocks table.reverse
  let after : VertexLabel := .move .layer
  have quiet (i : Fin 17) : passive (vertexDigitsSlots i) = [] := by fin_cases i <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton vertexDigitsSlots vertexDigitsTag after passive quiet rfl
    (initList VertexDigits input) 11 input (.digits VertexDigits.main) vertexInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton vertexDigitsSlots vertexDigitsTag after passive quiet rfl
    (haltList VertexDigits output) 16 output after vertexInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run vertexDigitsSlots vertexDigitsTag after passive
    (base := VertexDigits.m) (host := vertexProgram) (fun _ => rfl) (steinerUnaryForestRankIndicesMachine_run (n,b,r))
  rw [start,finish] at run
  exact run

private noncomputable def vertexRunHistory (blocks : List ℕ) (rank : ℕ) (digits : List VertexSymbol) :
    let input := encodeSteinerUnaryHistoryUnrank (blocks,rank)
    let output := steinerUnaryHistoryUnrankAnswer (blocks,rank)
    let passive := vertexHeldPrefix digits.reverse
    VertexRun (vertexCfg (some (.history VertexHistory.main)) (Function.update passive 11 input))
      (vertexCfg (some (.move .archiveHistory)) (Function.update passive 14 output))
      (18*input.length^2+36*input.length+2) := by
  let input := encodeSteinerUnaryHistoryUnrank (blocks,rank)
  let output := steinerUnaryHistoryUnrankAnswer (blocks,rank)
  let passive := vertexHeldPrefix digits.reverse
  let after : VertexLabel := .move .archiveHistory
  have quiet (i : Fin 15) : passive (vertexHistorySlots i) = [] := by fin_cases i <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton vertexHistorySlots vertexHistoryTag after passive quiet rfl
    (initList VertexHistory input) 11 input (.history VertexHistory.main) vertexInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton vertexHistorySlots vertexHistoryTag after passive quiet rfl
    (haltList VertexHistory output) 14 output after vertexInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run vertexHistorySlots vertexHistoryTag after passive
    (base := VertexHistory.m) (host := vertexProgram) (fun _ => rfl) (steinerUnaryHistoryUnrankMachine_run (blocks,rank))
  rw [start,finish] at run
  exact run

private def vertexBegin (h n r : ℕ) :
    VertexRun (vertexCfg (some .readSize) (Function.update vertexEmpty 17
        (encodeSteinerUnaryForestVertexInput h n r)))
      (vertexCfg (some (.table VertexTable.main)) (Function.update (vertexHeldInput (vertexUnary r) (vertexUnary n)) 8
        (encodeSteinerUnaryHistoryTable h n))) (n+h+2) := by
  let raw := encodeSteinerUnaryForestVertexInput h n r
  let unread := vertexUnary h ++ vertexMark :: vertexUnary r
  let ready := vertexSizeTapes unread (vertexUnary n) (vertexMark :: vertexUnary n)
  have read := vertexReadSize n 0 0 unread
  simp only [Nat.add_zero] at read
  have assemble : vertexSizeTapes raw [] [] = Function.update vertexEmpty 17 raw := by
    funext i
    fin_cases i <;> rfl
  change VertexRun (vertexCfg (some .readSize) (vertexSizeTapes raw [] []))
    (vertexCfg (some (.move .tableHeight)) ready) (n+1) at read
  rw [assemble] at read
  have framed : VertexRun (vertexCfg (some (.move .tableHeight)) ready)
      (vertexCfg (some (.table VertexTable.main)) (Function.update (vertexHeldInput (vertexUnary r) (vertexUnary n)) 8
        (encodeSteinerUnaryHistoryTable h n))) (h+1) := by
    rw [vertexTableInput]
    refine vertexArrange (vertexMoveUnary .tableHeight h (vertexMark::vertexUnary r) ready rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  exact vertexWithin (vertexThen read framed) (by omega)

private def vertexFeedDigits (n b r : ℕ) (table : List VertexSymbol) :
    VertexRun (vertexCfg (some (.move .prepareRank)) (Function.update (vertexHeldInput (vertexUnary r) (vertexUnary n)) 13
        (vertexUnary b ++ vertexMark :: table)))
      (vertexCfg (some (.digits VertexDigits.main)) (Function.update (vertexHeldBlocks table.reverse) 11
        (encodeSteinerUnaryForestRankIndices (n,b,r)))) (r+b+table.length+n+4) := by
  let retained := vertexHeldInput [] (vertexUnary n)
  let tableFrame := vertexUnary b ++ vertexMark :: table
  let start := Function.update (vertexHeldInput (vertexUnary r) (vertexUnary n)) 13 tableFrame
  let rankFrame := Function.update (Function.update retained 13 tableFrame) 11 (none::vertexUnary r)
  let blockFrame := vertexMark :: (vertexUnary b ++ none :: vertexUnary r)
  let blockReady := Function.update (Function.update retained 13 table) 11 blockFrame
  let tableSaved := Function.update (Function.update retained 19 table.reverse) 11 blockFrame
  have prime : VertexRun (vertexCfg (some (.move .prepareRank)) start)
      (vertexCfg (some (.move .readTopBlock)) rankFrame) (r+1) := by
    refine vertexArrange (vertexDrainUnary .prepareRank r start rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons none) (List.append_nil _)
  have size : VertexRun (vertexCfg (some (.move .readTopBlock)) rankFrame)
      (vertexCfg (some (.move .archiveBlocks)) blockReady) (b+1) := by
    refine vertexArrange (vertexMoveUnary .readTopBlock b (vertexMark::table) rankFrame rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  have save : VertexRun (vertexCfg (some (.move .archiveBlocks)) blockReady)
      (vertexCfg (some (.move .rankSize)) tableSaved) (table.length+1) := by
    refine vertexArrange (vertexMoveAll .archiveBlocks table blockReady rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have feed : VertexRun (vertexCfg (some (.move .rankSize)) tableSaved)
      (vertexCfg (some (.digits VertexDigits.main)) (Function.update (vertexHeldBlocks table.reverse) 11
        (encodeSteinerUnaryForestRankIndices (n,b,r)))) (n+1) := by
    rw [vertexDigitsInput]
    refine vertexArrange (vertexDrainUnary .rankSize n tableSaved rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  exact vertexWithin (vertexThen (vertexThen (vertexThen prime size) save) feed) (by omega)

private def vertexSeparated (table fields : List VertexSymbol) (rank : ℕ) : VertexTapes :=
  Function.update (Function.update (vertexHeldPrefix fields.reverse) 19 table.reverse) 17 (vertexUnary rank)

private def vertexSeparate (layer root side rank : ℕ) (table : List VertexSymbol) :
    let fields := vertexFieldPrefix layer root side
    VertexRun (vertexCfg (some (.move .layer)) (Function.update (vertexHeldBlocks table.reverse) 16
        (fields ++ vertexUnary rank)))
      (vertexCfg (some (.move .restoreBlocks)) (vertexSeparated table fields rank)) (layer+root+side+rank+4) := by
  let fields := vertexFieldPrefix layer root side
  let tailSide := none :: vertexUnary rank
  let sideFrame := vertexUnary side ++ tailSide
  let rootFrame := vertexUnary root ++ none :: sideFrame
  let layerFrame := vertexUnary layer ++ none :: rootFrame
  let layerSaved := none :: vertexUnary layer
  let rootSaved := none :: (vertexUnary root ++ layerSaved)
  let sideSaved := none :: (vertexUnary side ++ rootSaved)
  let passive := vertexHeldBlocks table.reverse
  let start := Function.update passive 16 layerFrame
  let afterLayer := Function.update (Function.update passive 20 layerSaved) 16 rootFrame
  let afterRoot := Function.update (Function.update passive 20 rootSaved) 16 sideFrame
  let afterSide := Function.update (Function.update passive 20 sideSaved) 16 (vertexUnary rank)
  have fieldsShape : fields ++ vertexUnary rank = layerFrame := by
    simp only [fields,vertexFieldPrefix,layerFrame,rootFrame,sideFrame,tailSide,List.append_assoc,List.cons_append,
      List.nil_append]
  have archiveShape : fields.reverse = sideSaved := by
    simp only [fields,vertexFieldPrefix,sideSaved,rootSaved,layerSaved,vertexUnary,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append]
  have readLayer : VertexRun (vertexCfg (some (.move .layer)) start)
      (vertexCfg (some (.move .root)) afterLayer) (layer+1) := by
    refine vertexArrange (vertexMoveUnary .layer layer (none::rootFrame) start rfl rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons none) (List.append_nil _)
  have readRoot : VertexRun (vertexCfg (some (.move .root)) afterLayer)
      (vertexCfg (some (.move .side)) afterRoot) (root+1) := by
    refine vertexArrange (vertexMoveUnary .root root (none::sideFrame) afterLayer rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  have readSide : VertexRun (vertexCfg (some (.move .side)) afterRoot)
      (vertexCfg (some (.move .historyRank)) afterSide) (side+1) := by
    refine vertexArrange (vertexMoveUnary .side side tailSide afterRoot rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  have saveRank : VertexRun (vertexCfg (some (.move .historyRank)) afterSide)
      (vertexCfg (some (.move .restoreBlocks)) (vertexSeparated table fields rank)) (rank+1) := by
    refine vertexArrange (vertexDrainUnary .historyRank rank afterSide rfl rfl) ?_
    unfold vertexSeparated
    rw [archiveShape]
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  change VertexRun (vertexCfg (some (.move .layer)) (Function.update passive 16 (fields ++ vertexUnary rank)))
    (vertexCfg (some (.move .restoreBlocks)) (vertexSeparated table fields rank)) _
  rw [fieldsShape]
  exact vertexWithin (vertexThen (vertexThen (vertexThen readLayer readRoot) readSide) saveRank) (by omega)

private def vertexFeedHistory (blocks : List ℕ) (prefixWord : List VertexSymbol) (rank : ℕ) :
    let table := encodeSteinerUnaryHistoryLabels blocks
    VertexRun (vertexCfg (some (.move .restoreBlocks)) (vertexSeparated table prefixWord rank))
      (vertexCfg (some (.history VertexHistory.main)) (Function.update (vertexHeldPrefix prefixWord.reverse) 11
        (encodeSteinerUnaryHistoryUnrank (blocks,rank)))) (table.length+rank+2) := by
  let table := encodeSteinerUnaryHistoryLabels blocks
  let passive := vertexHeldPrefix prefixWord.reverse
  let pending := Function.update (Function.update passive 17 (vertexUnary rank)) 11 (vertexMark :: table)
  have restore : VertexRun (vertexCfg (some (.move .restoreBlocks)) (vertexSeparated table prefixWord rank))
      (vertexCfg (some (.move .restoreRank)) pending) (table.reverse.length+1) := by
    refine vertexArrange (vertexMoveAll .restoreBlocks table.reverse (vertexSeparated table prefixWord rank) rfl rfl) ?_
    have wordShape : table.reverse.reverse ++ [] = table := (List.append_nil _).trans (List.reverse_reverse _)
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons vertexMark) wordShape
  rw [List.length_reverse] at restore
  have rankFrame : VertexRun (vertexCfg (some (.move .restoreRank)) pending)
      (vertexCfg (some (.history VertexHistory.main)) (Function.update passive 11
        (encodeSteinerUnaryHistoryUnrank (blocks,rank)))) (rank+1) := by
    rw [vertexHistoryInput]
    refine vertexArrange (vertexDrainUnary .restoreRank rank pending rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  change VertexRun _ _ (table.length+rank+2)
  exact vertexWithin (vertexThen restore rankFrame) (by omega)

private def vertexEmit (prefixWord historyWord : List VertexSymbol) :
    VertexRun (vertexCfg (some (.move .archiveHistory)) (Function.update (vertexHeldPrefix prefixWord.reverse) 14 historyWord))
      (vertexCfg none (Function.update vertexEmpty 21 (prefixWord ++ historyWord)))
      (2*historyWord.length+prefixWord.length+3) := by
  let passive := vertexHeldPrefix prefixWord.reverse
  let active := Function.update passive 14 historyWord
  let archived := Function.update passive 19 historyWord.reverse
  let wroteHistory := Function.update passive 21 historyWord
  have save : VertexRun (vertexCfg (some (.move .archiveHistory)) active)
      (vertexCfg (some (.move .restoreHistory)) archived) (historyWord.length+1) := by
    refine vertexArrange (vertexMoveAll .archiveHistory historyWord active rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have write : VertexRun (vertexCfg (some (.move .restoreHistory)) archived)
      (vertexCfg (some (.move .restoreDigits)) wroteHistory) (historyWord.reverse.length+1) := by
    refine vertexArrange (vertexMoveAll .restoreHistory historyWord.reverse archived rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _)
  have digits : VertexRun (vertexCfg (some (.move .restoreDigits)) wroteHistory)
      (vertexCfg none (Function.update vertexEmpty 21 (prefixWord ++ historyWord))) (prefixWord.reverse.length+1) := by
    refine vertexArrange (vertexMoveAll .restoreDigits prefixWord.reverse wroteHistory rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (fun word => word ++ historyWord) (List.reverse_reverse _)
  rw [List.length_reverse] at write digits
  exact vertexWithin (vertexThen (vertexThen save write) digits) (by omega)

private theorem vertexInputLength (h n r : ℕ) :
    (encodeSteinerUnaryForestVertexInput h n r).length = n+h+r+2 := by
  simp only [encodeSteinerUnaryForestVertexInput,vertexUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem vertexTableInputLength (h n : ℕ) : (encodeSteinerUnaryHistoryTable h n).length = h+n+1 := by
  rw [vertexTableInput]
  simp only [vertexUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem vertexTableOutputLength (h n : ℕ) :
    (steinerUnaryHistoryTableAnswer h n).length = heightLexBlockCount n h+
      (encodeSteinerUnaryHistoryLabels (steinerHistoryBlocks n h)).length+1 := by
  rw [vertexTableOutput]
  simp only [vertexUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem vertexDigitsInputLength (n b r : ℕ) :
    (encodeSteinerUnaryForestRankIndices (n,b,r)).length = n+b+r+2 := by
  rw [vertexDigitsInput]
  simp only [vertexUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem vertexHistoryInputLength (blocks : List ℕ) (r : ℕ) :
    (encodeSteinerUnaryHistoryUnrank (blocks,r)).length = r+(encodeSteinerUnaryHistoryLabels blocks).length+1 := by
  rw [vertexHistoryInput]
  simp only [vertexUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem vertexPrefixLength (layer root side : ℕ) :
    (vertexFieldPrefix layer root side).length = layer+root+side+3 := by
  simp only [vertexFieldPrefix,vertexUnary,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem vertexDigitsSum_le (n b r : ℕ) :
    let digits := steinerForestRankIndices n b r
    digits.layer+digits.root+digits.side+digits.history ≤ r := by
  let digits := steinerForestRankIndices n b r
  have size := steinerUnaryForestRankIndicesAnswer_length_le n b r
  rw [vertexDigitsOutput,List.length_append,vertexPrefixLength] at size
  simp only [vertexUnary,List.length_replicate] at size
  change digits.layer+digits.root+digits.side+3+digits.history ≤ r+3 at size
  change digits.layer+digits.root+digits.side+digits.history ≤ r
  omega

private theorem vertexHistoryAnswer (h n rank : ℕ) :
    steinerUnaryHistoryUnrankAnswer (steinerHistoryBlocks n h,rank) =
      encodeSteinerUnaryHistoryLabels (steinerUnrankHeightHistory n h rank) := by
  simp only [steinerUnaryHistoryUnrankAnswer,steinerUnrankHistoryWithBlocks_eq]

/-- The decoded vertex fields and label sequence use at most the original rank plus three marks. -/
theorem steinerUnaryForestVertexAnswer_length_le (h n r : ℕ) :
    (steinerUnaryForestVertexAnswer h n r).length ≤ r+3 := by
  let digits := steinerForestRankIndices n (heightLexBlockCount n h) r
  have sum : digits.layer+digits.root+digits.side+digits.history ≤ r := vertexDigitsSum_le n _ r
  have history := steinerUnaryHistoryUnrankAnswer_length_le (steinerHistoryBlocks n h,digits.history)
  rw [vertexHistoryAnswer] at history
  change (vertexFieldPrefix digits.layer digits.root digits.side ++
    encodeSteinerUnaryHistoryLabels (steinerUnrankHeightHistory n h digits.history)).length ≤ r+3
  rw [List.length_append,vertexPrefixLength]
  omega

private theorem vertexInit (word : List VertexSymbol) :
    initList steinerUnaryForestVertexDecodeMachine word =
      vertexCfg (some .readSize) (Function.update vertexEmpty 17 word) := by
  apply congrArg (vertexCfg (some .readSize))
  funext i
  fin_cases i <;> rfl

private theorem vertexDone (word : List VertexSymbol) :
    haltList steinerUnaryForestVertexDecodeMachine word = vertexCfg none (Function.update vertexEmpty 21 word) := by
  apply congrArg (vertexCfg none)
  funext i
  fin_cases i <;> rfl

/-- The full history table has this length cap in terms of the original vertex frame. -/
def steinerUnaryForestVertexTableBound (height X : ℕ) : ℕ :=
  (height+1)*((X+1)^height+1)

/-- The bound combines the native table, digit and recursive history clocks with the frame transfers. -/
def steinerUnaryForestVertexDecodeTime (height X : ℕ) : ℕ :=
  let C := X+steinerUnaryForestVertexTableBound height X
  steinerUnaryHistoryTableTime height X+18*C^2+98*C+58

/-- The native computation decodes a complete vertex directly from its count, height and rank. -/
noncomputable def steinerUnaryForestVertexDecodeMachine_run (height vertices rank : ℕ) :
    let word := encodeSteinerUnaryForestVertexInput height vertices rank
    TM2OutputsInTime steinerUnaryForestVertexDecodeMachine word
      (some (steinerUnaryForestVertexAnswer height vertices rank)) (steinerUnaryForestVertexDecodeTime height word.length) := by
  let X := (encodeSteinerUnaryForestVertexInput height vertices rank).length
  let A := steinerUnaryForestVertexTableBound height X
  let C := X+A
  let base := heightLexBlockCount vertices height
  let digits := steinerForestRankIndices vertices base rank
  let blocks := steinerHistoryBlocks vertices height
  let table := encodeSteinerUnaryHistoryLabels blocks
  let fields := vertexFieldPrefix digits.layer digits.root digits.side
  let labels := steinerUnaryHistoryUnrankAnswer (blocks,digits.history)
  let tableInput := encodeSteinerUnaryHistoryTable height vertices
  let digitsInput := encodeSteinerUnaryForestRankIndices (vertices,base,rank)
  let historyInput := encodeSteinerUnaryHistoryUnrank (blocks,digits.history)
  have raw : X = vertices+height+rank+2 := vertexInputLength height vertices rank
  have tableIn : tableInput.length = height+vertices+1 := vertexTableInputLength height vertices
  have tableFits : tableInput.length ≤ X := by omega
  have growth : (vertices+1)^height ≤ (X+1)^height := Nat.pow_le_pow_left (by omega) _
  have tableOut : base+table.length+1 ≤ A := by
    rw [← vertexTableOutputLength height vertices]
    exact (steinerUnaryHistoryTableAnswer_length_le height vertices).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right growth 1))
  have digitsIn : digitsInput.length = vertices+base+rank+2 := vertexDigitsInputLength vertices base rank
  have digitsFit : digitsInput.length ≤ C := by dsimp only [C]; omega
  have allDigits : digits.layer+digits.root+digits.side+digits.history ≤ rank := vertexDigitsSum_le vertices base rank
  have historyIn : historyInput.length = digits.history+table.length+1 := vertexHistoryInputLength blocks digits.history
  have historyFit : historyInput.length ≤ C := by dsimp only [C]; omega
  have digitsOut : fields.length = digits.layer+digits.root+digits.side+3 := vertexPrefixLength ..
  have historyOut : labels.length ≤ digits.history := steinerUnaryHistoryUnrankAnswer_length_le (blocks,digits.history)
  have boot := vertexBegin height vertices rank
  have nativeTable := vertexRunTable height vertices rank
  have nativeDigits := vertexRunDigits vertices base rank table
  dsimp only at nativeTable nativeDigits
  rw [vertexTableOutput] at nativeTable
  rw [vertexDigitsOutput] at nativeDigits
  have feedDigits := vertexFeedDigits vertices base rank table
  have split := vertexSeparate digits.layer digits.root digits.side digits.history table
  have feedHistory := vertexFeedHistory blocks fields digits.history
  have nativeHistory := vertexRunHistory blocks digits.history fields
  have finish := vertexEmit fields labels
  have output : fields++labels = steinerUnaryForestVertexAnswer height vertices rank := by
    change fields++steinerUnaryHistoryUnrankAnswer (steinerHistoryBlocks vertices height,digits.history) = _
    rw [vertexHistoryAnswer]
    rfl
  rw [output] at finish
  have parsed := vertexThen (vertexThen (vertexThen boot nativeTable) feedDigits) nativeDigits
  have run := vertexThen (vertexThen (vertexThen (vertexThen parsed split) feedHistory) nativeHistory) finish
  change VertexRun (initList _ _) (haltList _ _) _
  rw [vertexInit,vertexDone]
  apply vertexWithin run
  change vertices+height+2+(steinerUnaryHistoryTableTime height tableInput.length)
    +(rank+base+table.length+vertices+4)+(54*digitsInput.length+40)
    +(digits.layer+digits.root+digits.side+digits.history+4)+(table.length+digits.history+2)
    +(18*historyInput.length^2+36*historyInput.length+2)
    +(2*labels.length+fields.length+3) ≤ steinerUnaryHistoryTableTime height X+18*C^2+98*C+58
  have tableClock := steinerUnaryHistoryTableTime_mono height tableFits
  have historySquare := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left historyFit 2)
  have cap : C = X+A := rfl
  omega

/-- For a fixed height the complete native vertex decoder has a polynomial clock. -/
noncomputable def steinerUnaryForestVertexDecodeMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (fun input : ℕ × ℕ => encodeSteinerUnaryForestVertexInput height input.1 input.2)
      id (fun input : ℕ × ℕ => steinerUnaryForestVertexAnswer height input.1 input.2) where
  tm := steinerUnaryForestVertexDecodeMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let C := X+Polynomial.C (height+1)*((X+Polynomial.C 1)^height+Polynomial.C 1)
    (steinerUnaryHistoryTableMachine_polytime height).time+Polynomial.C 18*C^2+Polynomial.C 98*C+Polynomial.C 58
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryTableTime_eval,steinerUnaryForestVertexDecodeTime,
      steinerUnaryForestVertexTableBound] using steinerUnaryForestVertexDecodeMachine_run height input.1 input.2

/-- For every valid index the output describes the original indexed forest vertex, with its entire history. -/
theorem steinerUnaryForestVertexAnswer_index {n h : ℕ} (index : Fin (steinerForestNetworkSize n h)) :
    let vertex := (steinerForestNetworkIndex n h).symm index
    let body := (ofLex vertex).2
    steinerUnaryForestVertexAnswer h n index.val =
      encodeSteinerUnaryForestVertexFields ⟨(ofLex vertex).1.val,(heightForestRoot body).val,heightForestSide body,
        (heightForestHistory body).val.map Fin.val⟩ := by
  let vertex := (steinerForestNetworkIndex n h).symm index
  have digits := steinerForestRankIndices_index vertex
  dsimp only [vertex] at digits
  rw [Equiv.apply_symm_apply] at digits
  simp only [steinerUnaryForestVertexAnswer,encodeSteinerUnaryForestVertexFields,digits,steinerUnrankHeightHistory_rank]

/-- The vertex decoder's original unary input is polynomial in the graph size for every valid forest rank. -/
theorem encodeSteinerUnaryForestVertexInput_index_length_le {n h : ℕ} (index : Fin (steinerForestNetworkSize n h)) :
    (encodeSteinerUnaryForestVertexInput h n index.val).length ≤ n+h+6*n*(n+1)^h+2 := by
  rw [vertexInputLength]
  have size := index.isLt.trans_le (steinerForestNetworkSize_le n h)
  omega

/-- The native run yields the exact indexed forest vertex fields on its canonical original input. -/
noncomputable def steinerUnaryForestVertexDecodeMachine_run_index {n h : ℕ} (index : Fin (steinerForestNetworkSize n h)) :
    let word := encodeSteinerUnaryForestVertexInput h n index.val
    let vertex := (steinerForestNetworkIndex n h).symm index
    let body := (ofLex vertex).2
    TM2OutputsInTime steinerUnaryForestVertexDecodeMachine word
      (some (encodeSteinerUnaryForestVertexFields ⟨(ofLex vertex).1.val,(heightForestRoot body).val,heightForestSide body,
        (heightForestHistory body).val.map Fin.val⟩)) (steinerUnaryForestVertexDecodeTime h word.length) := by
  have run := steinerUnaryForestVertexDecodeMachine_run h n index.val
  rw [steinerUnaryForestVertexAnswer_index index] at run
  exact run

end OnlineReachabilityPreservers
