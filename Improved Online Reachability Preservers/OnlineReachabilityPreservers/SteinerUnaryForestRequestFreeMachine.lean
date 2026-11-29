import OnlineReachabilityPreservers.SteinerUnaryForestAttachmentColumnMachine
import OnlineReachabilityPreservers.SteinerUnaryForestFreeRowsMachine

/-! Compute the exact weighted request free rows from the original terminals and intrinsic free flags. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RequestFreeSymbol := Unit ⊕ SteinerForestPriceFramesSymbol
private instance : DecidableEq RequestFreeSymbol := by
  haveI : DecidableEq SteinerForestPriceFramesSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ SteinerForestArcPriceSymbol))
  unfold RequestFreeSymbol
  infer_instance

private def requestFreeBoundary : RequestFreeSymbol := .inl ()
private def requestFreeRank (symbol : Option Bool) : RequestFreeSymbol := Sum.inr (steinerForestPriceFramesRowSymbol symbol)
private def requestFreeBit (bit : Bool) : RequestFreeSymbol := requestFreeRank (some bit)
private def requestFreeCard (height vertices : ℕ) : List RequestFreeSymbol :=
  (encodeSteinerUnaryForestCardinality height vertices).map requestFreeRank
private def requestFreeTerminal (input : SteinerForestAttachmentBatchInput) : List RequestFreeSymbol :=
  (encodeSteinerUnaryForestAttachmentColumn input).map Sum.inr
private noncomputable def requestFreeZeros {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) : List RequestFreeSymbol :=
  (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height)).map requestFreeBit

/-- Pack the live terminal fields with the stored intrinsic free column. -/
def encodeSteinerUnaryForestRequestFreeFields (height vertices : ℕ) (request : Fin vertices × Fin vertices)
    (flags : List Bool) : List RequestFreeSymbol :=
  requestFreeCard height vertices++requestFreeBoundary::
    (requestFreeTerminal ⟨vertices,height,false,request.1⟩++requestFreeBoundary::
      (requestFreeTerminal ⟨vertices,height,true,request.2⟩++requestFreeBoundary::flags.map requestFreeBit))

/-- The original request and dimensions precede one copy of the graph's intrinsic free column. -/
noncomputable def encodeSteinerUnaryForestRequestFree {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) : List RequestFreeSymbol :=
  encodeSteinerUnaryForestRequestFreeFields height n request
    (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height))

/-- The exact indexed free rows of the weighted request, in the selector's alphabet. -/
noncomputable def steinerUnaryForestRequestFreeAnswer {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) : List RequestFreeSymbol :=
  (encodeSteinerUnaryArcRows ((steinerUnaryForestWeightedRequest G height request).free.map steinerUnaryArcValues)).map requestFreeRank

private abbrev RequestFreeEnum := steinerUnaryForestPairEnumerationMachine
private abbrev RequestFreeColumn := steinerUnaryForestAttachmentColumnMachine
private abbrev RequestFreeSelect := steinerUnaryForestFreeRowsMachine

private instance : Fintype RequestFreeEnum.Λ := RequestFreeEnum.ΛFin
private instance : Fintype RequestFreeEnum.σ := RequestFreeEnum.σFin
private instance : Fintype RequestFreeColumn.Λ := RequestFreeColumn.ΛFin
private instance : Fintype RequestFreeColumn.σ := RequestFreeColumn.σFin
private instance : Fintype RequestFreeSelect.Λ := RequestFreeSelect.ΛFin
private instance : Fintype RequestFreeSelect.σ := RequestFreeSelect.σFin

private inductive RequestFreePart where
  | card | entry | exit
  deriving DecidableEq

private instance : Fintype RequestFreePart where
  elems := {.card,.entry,.exit}
  complete part := by cases part <;> decide

private inductive RequestFreeLabel where
  | read (part : RequestFreePart) | restore (part : RequestFreePart)
  | enumerate (state : RequestFreeEnum.Λ) | archiveKeys
  | column (outward : Bool) (state : RequestFreeColumn.Λ) | archiveEntry
  | reverseExit | packExit | packEntry | reverseIntrinsic | packIntrinsic | packKeys
  | select (state : RequestFreeSelect.Λ) | finish
  deriving Fintype

private abbrev RequestFreeRegister := Option RequestFreeSymbol × RequestFreeEnum.σ × RequestFreeColumn.σ × RequestFreeSelect.σ
private abbrev RequestFreeTapes := Fin 34 → List RequestFreeSymbol
private abbrev RequestFreeCode := StackMachineTag.Program (Fin 34) RequestFreeSymbol RequestFreeLabel RequestFreeRegister

private def requestFreeRecord (seen : Option RequestFreeSymbol) : RequestFreeRegister :=
  (seen,RequestFreeEnum.initialState,RequestFreeColumn.initialState,RequestFreeSelect.initialState)
private def requestFreeInitial := requestFreeRecord none

private def requestFreeEnumSlots : Fin 11 ↪ Fin 34 := Fin.castLEEmb (by decide)
private def requestFreeColumnSlots : Fin 30 ↪ Fin 34 := Fin.castLEEmb (by decide)
private def requestFreeSelectSlots : Fin 7 ↪ Fin 34 := Fin.castLEEmb (by decide)

private def requestFreeReadRank : RequestFreeSymbol → Option (Option Bool)
  | .inr (.inr symbol) => (readSteinerUnaryForestRankSymbol symbol).bind Sum.getRight?
  | _ => none

private def requestFreeReadColumn : RequestFreeSymbol → Option SteinerForestPriceFramesSymbol
  | .inr symbol => some symbol
  | .inl _ => none

private def requestFreeReadSelect (value : RequestFreeSymbol) : Option SteinerForestArcHeaderSymbol :=
  match value with
  | .inl () => some (.inl ())
  | .inr _ => (requestFreeReadRank value).map Sum.inr

private def requestFreeEnumTag :
    StackMachineTag (Option Bool) RequestFreeSymbol RequestFreeEnum.Λ RequestFreeLabel RequestFreeEnum.σ RequestFreeRegister where
  writeSymbol := requestFreeRank
  readSymbol := requestFreeReadRank
  writeLabel := .enumerate
  writeRegister state := (none,state,RequestFreeColumn.initialState,RequestFreeSelect.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def requestFreeColumnTag (outward : Bool) :
    StackMachineTag SteinerForestPriceFramesSymbol RequestFreeSymbol RequestFreeColumn.Λ RequestFreeLabel
      RequestFreeColumn.σ RequestFreeRegister where
  writeSymbol := Sum.inr
  readSymbol := requestFreeReadColumn
  writeLabel := .column outward
  writeRegister state := (none,RequestFreeEnum.initialState,state,RequestFreeSelect.initialState)
  readRegister state := state.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def requestFreeSelectTag :
    StackMachineTag SteinerForestArcHeaderSymbol RequestFreeSymbol RequestFreeSelect.Λ RequestFreeLabel
      RequestFreeSelect.σ RequestFreeRegister where
  writeSymbol := steinerForestFreeRowsSymbol
  readSymbol := requestFreeReadSelect
  writeLabel := .select
  writeRegister state := (none,RequestFreeEnum.initialState,RequestFreeColumn.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol symbol := by cases symbol <;> rfl
  read_written_register _ := rfl

private def requestFreeMove (source destination : Fin 34) (apart : source ≠ destination)
    (delimiter : Option RequestFreeSymbol) (insert : List RequestFreeSymbol)
    (again after : RequestFreeLabel) : StackPrefixMove (Fin 34) RequestFreeSymbol RequestFreeLabel RequestFreeRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := requestFreeInitial
  record := requestFreeRecord
  read := Prod.fst
  read_record _ := rfl

private def requestFreePartPort : RequestFreePart → Fin 34
  | .card => 8
  | .entry | .exit => 11

private def requestFreePartLabel : RequestFreePart → RequestFreeLabel
  | .card => .enumerate RequestFreeEnum.main
  | .entry => .column false RequestFreeColumn.main
  | .exit => .column true RequestFreeColumn.main

private def requestFreeRead (part : RequestFreePart) :=
  requestFreeMove 30 31 (by decide) (some requestFreeBoundary) [] (.read part) (.restore part)
private def requestFreeRestore (part : RequestFreePart) :=
  requestFreeMove 31 (requestFreePartPort part) (by cases part <;> decide) none [] (.restore part) (requestFreePartLabel part)
private def requestFreeArchiveKeys := requestFreeMove 4 32 (by decide) none [] .archiveKeys (.read .entry)
private def requestFreeArchiveEntry := requestFreeMove 29 33 (by decide) none [] .archiveEntry (.read .exit)
private def requestFreeReverseExit := requestFreeMove 29 31 (by decide) none [] .reverseExit .packExit
private def requestFreePackExit := requestFreeMove 31 0 (by decide) none [requestFreeBoundary] .packExit .packEntry
private def requestFreePackEntry := requestFreeMove 33 0 (by decide) none [requestFreeBoundary] .packEntry .reverseIntrinsic
private def requestFreeReverseIntrinsic := requestFreeMove 30 31 (by decide) none [] .reverseIntrinsic .packIntrinsic
private def requestFreePackIntrinsic := requestFreeMove 31 0 (by decide) none [requestFreeBoundary] .packIntrinsic .packKeys
private def requestFreePackKeys := requestFreeMove 32 0 (by decide) none [] .packKeys (.select RequestFreeSelect.main)

private def requestFreeColumnReturn (outward : Bool) : RequestFreeLabel :=
  if outward then .reverseExit else .archiveEntry

private def requestFreeProgram : RequestFreeLabel → RequestFreeCode
  | .read part => (requestFreeRead part).code
  | .restore part => (requestFreeRestore part).code
  | .enumerate state => StackIndexEmbedding.statement requestFreeEnumSlots
    (requestFreeEnumTag.returningStatement .archiveKeys (RequestFreeEnum.m state))
  | .archiveKeys => requestFreeArchiveKeys.code
  | .column outward state => StackIndexEmbedding.statement requestFreeColumnSlots
    ((requestFreeColumnTag outward).returningStatement (requestFreeColumnReturn outward) (RequestFreeColumn.m state))
  | .archiveEntry => requestFreeArchiveEntry.code
  | .reverseExit => requestFreeReverseExit.code
  | .packExit => requestFreePackExit.code
  | .packEntry => requestFreePackEntry.code
  | .reverseIntrinsic => requestFreeReverseIntrinsic.code
  | .packIntrinsic => requestFreePackIntrinsic.code
  | .packKeys => requestFreePackKeys.code
  | .select state => StackIndexEmbedding.statement requestFreeSelectSlots
    (requestFreeSelectTag.returningStatement .finish (RequestFreeSelect.m state))
  | .finish => load (fun _ => requestFreeInitial) halt

/-- Compute both original-terminal columns and combine their exact free rows with the intrinsic flags. -/
abbrev steinerUnaryForestRequestFreeMachine : FinTM2 where
  K := Fin 34
  k₀ := 30
  k₁ := 6
  Γ _ := RequestFreeSymbol
  Λ := RequestFreeLabel
  σ := RequestFreeRegister
  m := requestFreeProgram
  main := .read .card
  initialState := requestFreeInitial

private structure RequestFreeWords where
  raw : List RequestFreeSymbol := []
  scratch : List RequestFreeSymbol := []
  keyArchive : List RequestFreeSymbol := []
  entryArchive : List RequestFreeSymbol := []
  active : Fin 34 := 0
  work : List RequestFreeSymbol := []

private def requestFreePassive (words : RequestFreeWords) (slot : Fin 34) : List RequestFreeSymbol :=
  match slot.val with
  | 30 => words.raw
  | 31 => words.scratch
  | 32 => words.keyArchive
  | 33 => words.entryArchive
  | _ => []

private def requestFreeTapes (words : RequestFreeWords) : RequestFreeTapes :=
  Function.update (requestFreePassive words) words.active words.work

private def requestFreeCfg (state : Option RequestFreeLabel) (words : RequestFreeWords) : steinerUnaryForestRequestFreeMachine.Cfg :=
  ⟨state,requestFreeInitial,requestFreeTapes words⟩

private abbrev RequestFreeRun (a b : steinerUnaryForestRequestFreeMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRequestFreeMachine.step a (some b) clock

private def requestFreeThen {a b c : steinerUnaryForestRequestFreeMachine.Cfg} {x y : ℕ}
    (first : RequestFreeRun a b x) (next : RequestFreeRun b c y) : RequestFreeRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem requestFreeInit (word : List RequestFreeSymbol) :
    initList steinerUnaryForestRequestFreeMachine word = requestFreeCfg (some (.read .card)) {raw := word} := by
  apply congrArg (fun stk : RequestFreeTapes =>
    (⟨some (.read .card),requestFreeInitial,stk⟩ : steinerUnaryForestRequestFreeMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem requestFreeHalt (word : List RequestFreeSymbol) :
    haltList steinerUnaryForestRequestFreeMachine word = requestFreeCfg none {active := 6,work := word} := by
  apply congrArg (fun stk : RequestFreeTapes => (⟨none,requestFreeInitial,stk⟩ : steinerUnaryForestRequestFreeMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def requestFreeLoadPart (part : RequestFreePart) (word rest : List RequestFreeSymbol) (saved : RequestFreeWords)
    (payload : ∀ symbol ∈ word, ∃ inner : SteinerForestPriceFramesSymbol, symbol = Sum.inr inner) :
    RequestFreeRun (requestFreeCfg (some (.read part))
        {saved with raw := word++requestFreeBoundary::rest,scratch := [],active := 0,work := []})
      (requestFreeCfg (some (requestFreePartLabel part))
        {saved with raw := rest,scratch := [],active := requestFreePartPort part,work := word}) (2*word.length+2) := by
  let first : RequestFreeWords := {saved with raw := word++requestFreeBoundary::rest,scratch := [],active := 0,work := []}
  let middle : RequestFreeWords := {first with raw := rest,scratch := word.reverse}
  let last : RequestFreeWords := {saved with raw := rest,scratch := [],active := requestFreePartPort part,work := word}
  have allowed (symbol : RequestFreeSymbol) (present : symbol ∈ word) : (requestFreeRead part).accept (some symbol) = true := by
    obtain ⟨_,rfl⟩ := payload symbol present
    rfl
  have read := (requestFreeRead part).run (host := requestFreeProgram) rfl word (requestFreeBoundary::rest)
    (requestFreeTapes first) rfl allowed rfl
  have readTapes : (requestFreeRead part).afterTapes word (requestFreeBoundary::rest) (requestFreeTapes first) =
      requestFreeTapes middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeRead,requestFreeMove,requestFreeTapes,requestFreePassive,first,middle]
  rw [readTapes] at read
  have restore := (requestFreeRestore part).runAll (host := requestFreeProgram) rfl word.reverse (requestFreeTapes middle) rfl rfl
  have restoreTapes : (requestFreeRestore part).afterTapes word.reverse [] (requestFreeTapes middle) = requestFreeTapes last := by
    funext slot
    cases part <;> fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeRestore,requestFreeMove,
      requestFreePartPort,requestFreeTapes,requestFreePassive,middle,first,last]
  rw [restoreTapes,List.length_reverse] at restore
  have run := requestFreeThen read restore
  change RequestFreeRun (requestFreeCfg (some (.read part)) first) (requestFreeCfg (some (requestFreePartLabel part)) last)
    (word.length+1+(word.length+1)) at run
  simpa only [first,last,show word.length+1+(word.length+1) = 2*word.length+2 by omega] using run

private noncomputable def requestFreeEnumerate (height n : ℕ) (rest : List RequestFreeSymbol) :
    let card := encodeSteinerUnaryForestCardinality height n
    let keys := steinerUnaryForestPairEnumerationAnswer height n
    RequestFreeRun (requestFreeCfg (some (.enumerate RequestFreeEnum.main)) {raw := rest,active := 8,work := card.map requestFreeRank})
      (requestFreeCfg (some .archiveKeys) {raw := rest,active := 4,work := keys.map requestFreeRank})
      (steinerUnaryForestPairEnumerationTime height card.length) := by
  let card := encodeSteinerUnaryForestCardinality height n
  let keys := steinerUnaryForestPairEnumerationAnswer height n
  let passive := requestFreePassive {raw := rest}
  have vacant (port : Fin 11) : passive (requestFreeEnumSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeEnumSlots requestFreeEnumTag .archiveKeys passive
    vacant (initList RequestFreeEnum card) 8 card (.enumerate RequestFreeEnum.main) requestFreeInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeEnumSlots requestFreeEnumTag .archiveKeys passive
    vacant (haltList RequestFreeEnum keys) 4 keys .archiveKeys requestFreeInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run requestFreeEnumSlots requestFreeEnumTag .archiveKeys passive
    (base := RequestFreeEnum.m) (host := requestFreeProgram) (fun _ => rfl) (steinerUnaryForestPairEnumerationMachine_run height n)
  rw [first,last] at run
  exact run

private def requestFreeSaveKeys (raw keys : List RequestFreeSymbol) :
    RequestFreeRun (requestFreeCfg (some .archiveKeys) {raw := raw,active := 4,work := keys})
      (requestFreeCfg (some (.read .entry)) {raw := raw,keyArchive := keys.reverse}) (keys.length+1) := by
  let first := requestFreeTapes {raw := raw,active := 4,work := keys}
  have transfer := requestFreeArchiveKeys.runAll (host := requestFreeProgram) rfl keys first rfl rfl
  have placed : requestFreeArchiveKeys.afterTapes keys [] first = requestFreeTapes {raw := raw,keyArchive := keys.reverse} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeArchiveKeys,requestFreeMove,first,requestFreeTapes,requestFreePassive]
  rw [placed] at transfer
  exact transfer

private noncomputable def requestFreeColumnRun (input : SteinerForestAttachmentBatchInput) (saved : RequestFreeWords) :
    let raw := encodeSteinerUnaryForestAttachmentColumn input
    let flags := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
    RequestFreeRun (requestFreeCfg (some (.column input.outward RequestFreeColumn.main)) {saved with active := 11,work := raw.map Sum.inr})
      (requestFreeCfg (some (requestFreeColumnReturn input.outward)) {saved with active := 29,work := flags.map Sum.inr})
      (steinerUnaryForestAttachmentColumnTime input.height raw.length) := by
  let raw := encodeSteinerUnaryForestAttachmentColumn input
  let flags := steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)
  let tag := requestFreeColumnTag input.outward
  let returnTo := requestFreeColumnReturn input.outward
  let passive := requestFreePassive saved
  have vacant (port : Fin 30) : passive (requestFreeColumnSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeColumnSlots tag returnTo passive
    vacant (initList RequestFreeColumn raw) 11 raw (.column input.outward RequestFreeColumn.main) requestFreeInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeColumnSlots tag returnTo passive
    vacant (haltList RequestFreeColumn flags) 29 flags returnTo requestFreeInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run requestFreeColumnSlots tag returnTo passive
    (base := RequestFreeColumn.m) (host := requestFreeProgram) (fun _ => rfl) (steinerUnaryForestAttachmentColumnMachine_run input)
  rw [first,last] at run
  exact run

private def requestFreeSaveEntry (raw keys flags : List RequestFreeSymbol) :
    RequestFreeRun (requestFreeCfg (some .archiveEntry) {raw := raw,keyArchive := keys,active := 29,work := flags})
      (requestFreeCfg (some (.read .exit)) {raw := raw,keyArchive := keys,entryArchive := flags.reverse}) (flags.length+1) := by
  let first := requestFreeTapes {raw := raw,keyArchive := keys,active := 29,work := flags}
  have transfer := requestFreeArchiveEntry.runAll (host := requestFreeProgram) rfl flags first rfl rfl
  have placed : requestFreeArchiveEntry.afterTapes flags [] first =
      requestFreeTapes {raw := raw,keyArchive := keys,entryArchive := flags.reverse} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeArchiveEntry,requestFreeMove,first,requestFreeTapes,requestFreePassive]
  rw [placed] at transfer
  exact transfer

private def requestFreePack (keys intrinsic entry exit : List RequestFreeSymbol) :
    RequestFreeRun (requestFreeCfg (some .reverseExit)
        {raw := intrinsic,keyArchive := keys.reverse,entryArchive := entry.reverse,active := 29,work := exit})
      (requestFreeCfg (some (.select RequestFreeSelect.main))
        {work := keys++requestFreeBoundary::(intrinsic++requestFreeBoundary::(entry++requestFreeBoundary::exit))})
      (2*exit.length+entry.length+2*intrinsic.length+keys.length+6) := by
  let first : RequestFreeWords := {raw := intrinsic,keyArchive := keys.reverse,entryArchive := entry.reverse,active := 29,work := exit}
  let reversed : RequestFreeWords := {raw := intrinsic,keyArchive := keys.reverse,entryArchive := entry.reverse,scratch := exit.reverse}
  let withExit : RequestFreeWords := {reversed with scratch := [],work := requestFreeBoundary::exit}
  let withEntry : RequestFreeWords := {withExit with entryArchive := [],work := requestFreeBoundary::(entry++requestFreeBoundary::exit)}
  let zeroReverse : RequestFreeWords := {withEntry with raw := [],scratch := intrinsic.reverse}
  let withIntrinsic : RequestFreeWords := {zeroReverse with scratch := [],work := requestFreeBoundary::(intrinsic++withEntry.work)}
  let ready : RequestFreeWords := {work := keys++requestFreeBoundary::(intrinsic++requestFreeBoundary::(entry++requestFreeBoundary::exit))}
  have reverse := requestFreeReverseExit.runAll (host := requestFreeProgram) rfl exit (requestFreeTapes first) rfl rfl
  have reverseTapes : requestFreeReverseExit.afterTapes exit [] (requestFreeTapes first) = requestFreeTapes reversed := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeReverseExit,requestFreeMove,first,reversed,requestFreeTapes,
      requestFreePassive]
  rw [reverseTapes] at reverse
  have attachExit := requestFreePackExit.runAll (host := requestFreeProgram) rfl exit.reverse (requestFreeTapes reversed) rfl rfl
  have exitTapes : requestFreePackExit.afterTapes exit.reverse [] (requestFreeTapes reversed) = requestFreeTapes withExit := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreePackExit,requestFreeMove,reversed,withExit,requestFreeTapes,
      requestFreePassive]
  rw [exitTapes,List.length_reverse] at attachExit
  have attachEntry := requestFreePackEntry.runAll (host := requestFreeProgram) rfl entry.reverse (requestFreeTapes withExit) rfl rfl
  have entryTapes : requestFreePackEntry.afterTapes entry.reverse [] (requestFreeTapes withExit) = requestFreeTapes withEntry := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreePackEntry,requestFreeMove,withExit,withEntry,requestFreeTapes,
      requestFreePassive,reversed]
  rw [entryTapes,List.length_reverse] at attachEntry
  have reverseZero := requestFreeReverseIntrinsic.runAll (host := requestFreeProgram) rfl intrinsic (requestFreeTapes withEntry) rfl rfl
  have zeroTapes : requestFreeReverseIntrinsic.afterTapes intrinsic [] (requestFreeTapes withEntry) = requestFreeTapes zeroReverse := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreeReverseIntrinsic,requestFreeMove,withEntry,withExit,reversed,
      zeroReverse,requestFreeTapes,requestFreePassive]
  rw [zeroTapes] at reverseZero
  have attachZero := requestFreePackIntrinsic.runAll (host := requestFreeProgram) rfl intrinsic.reverse
    (requestFreeTapes zeroReverse) rfl rfl
  have packedZero : requestFreePackIntrinsic.afterTapes intrinsic.reverse [] (requestFreeTapes zeroReverse) =
      requestFreeTapes withIntrinsic := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreePackIntrinsic,requestFreeMove,withEntry,withExit,reversed,
      zeroReverse,withIntrinsic,requestFreeTapes,requestFreePassive]
  rw [packedZero,List.length_reverse] at attachZero
  have attachKeys := requestFreePackKeys.runAll (host := requestFreeProgram) rfl keys.reverse (requestFreeTapes withIntrinsic) rfl rfl
  have keyTapes : requestFreePackKeys.afterTapes keys.reverse [] (requestFreeTapes withIntrinsic) = requestFreeTapes ready := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,requestFreePackKeys,requestFreeMove,ready,withEntry,withExit,reversed,
      zeroReverse,withIntrinsic,requestFreeTapes,requestFreePassive]
  rw [keyTapes,List.length_reverse] at attachKeys
  have run := requestFreeThen (requestFreeThen (requestFreeThen (requestFreeThen (requestFreeThen reverse attachExit)
    attachEntry) reverseZero) attachZero) attachKeys
  change RequestFreeRun (requestFreeCfg (some .reverseExit) first) (requestFreeCfg (some (.select RequestFreeSelect.main)) ready)
    (exit.length+1+(exit.length+1)+(entry.length+1)+(intrinsic.length+1)+(intrinsic.length+1)+(keys.length+1)) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

private noncomputable def requestFreeSelectRun {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    let raw := encodeSteinerUnaryForestFreeRows (steinerForestOrderedFreeRows G height request)
    let output := steinerUnaryForestRequestFreeAnswer G height request
    RequestFreeRun (requestFreeCfg (some (.select RequestFreeSelect.main)) {work := raw.map steinerForestFreeRowsSymbol})
      (requestFreeCfg (some .finish) {active := 6,work := output}) (steinerUnaryForestFreeRowsTime raw.length) := by
  let raw := encodeSteinerUnaryForestFreeRows (steinerForestOrderedFreeRows G height request)
  let free := (steinerUnaryForestWeightedRequest G height request).free
  let output := (encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map (Sum.inr : Option Bool → SteinerForestArcHeaderSymbol)
  let passive := requestFreePassive {}
  have vacant (port : Fin 7) : passive (requestFreeSelectSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeSelectSlots requestFreeSelectTag .finish passive
    vacant (initList RequestFreeSelect raw) 0 raw (.select RequestFreeSelect.main) requestFreeInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestFreeSelectSlots requestFreeSelectTag .finish passive
    vacant (haltList RequestFreeSelect output) 6 output .finish requestFreeInitial rfl rfl (fun _ => rfl)
  have phase : TM2OutputsInTime RequestFreeSelect raw (some output) (steinerUnaryForestFreeRowsTime raw.length) :=
    steinerUnaryForestFreeRowsMachine_run_request G height request
  have run := StackIndexEmbedding.mountedReturn_run requestFreeSelectSlots requestFreeSelectTag .finish passive
    (base := RequestFreeSelect.m) (host := requestFreeProgram) (fun _ => rfl) phase
  rw [first,last] at run
  have answer : output.map steinerForestFreeRowsSymbol = steinerUnaryForestRequestFreeAnswer G height request := by
    simp only [output,List.map_map]
    rfl
  change RequestFreeRun (requestFreeCfg (some (.select RequestFreeSelect.main)) {work := raw.map steinerForestFreeRowsSymbol})
    (requestFreeCfg (some .finish) {active := 6,work := output.map steinerForestFreeRowsSymbol}) _ at run
  rw [answer] at run
  exact run

private def requestFreeFinish (word : List RequestFreeSymbol) :
    RequestFreeRun (requestFreeCfg (some .finish) {active := 6,work := word}) (requestFreeCfg none {active := 6,work := word}) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem requestFreeColumnTime_eval (height X : ℕ) :
    (steinerUnaryForestAttachmentColumnMachine_polytime height).time.eval X = steinerUnaryForestAttachmentColumnTime height X := by
  simp only [steinerUnaryForestAttachmentColumnMachine_polytime,steinerUnaryForestPriceFramesMachine_polytime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerUnaryForestAttachmentRowsTime_eval,steinerUnaryForestPriceInputTime_eval,steinerUnaryForestAttachmentColumnTime,
    steinerUnaryForestPriceInputSizeBound,steinerUnaryForestPriceFramesTime]

private theorem requestFreeColumnTime_mono (height : ℕ) : Monotone (steinerUnaryForestAttachmentColumnTime height) := by
  intro a b ordered
  let clock := (steinerUnaryForestAttachmentColumnMachine_polytime height).time
  have evaluation : clock.eval a ≤ clock.eval b := by
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))
  simpa only [clock,requestFreeColumnTime_eval] using evaluation

private theorem requestFreeEnumTime_mono (height : ℕ) : Monotone (steinerUnaryForestPairEnumerationTime height) := by
  intro a b ordered
  unfold steinerUnaryForestPairEnumerationTime steinerUnaryForestCardinalityTime steinerUnaryHistoryCountTime
  dsimp only
  gcongr

private theorem requestFreeZeros_length {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :
    (requestFreeZeros G height).length = (steinerForestNetworkSize n height)^2 := by
  simp only [requestFreeZeros,List.length_map,steinerForestOrderedCopiedWeights_zero,steinerAllArcQueries_length,pow_two]

private theorem requestFreeInput_length {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    (encodeSteinerUnaryForestRequestFree G height request).length =
      (requestFreeCard height n).length+(requestFreeTerminal ⟨n,height,false,request.1⟩).length+
        (requestFreeTerminal ⟨n,height,true,request.2⟩).length+(requestFreeZeros G height).length+3 := by
  simp only [encodeSteinerUnaryForestRequestFree,encodeSteinerUnaryForestRequestFreeFields,requestFreeZeros,
    List.length_append,List.length_cons]
  omega

private theorem requestFreeKeySize {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    let X := (encodeSteinerUnaryForestRequestFree G height request).length
    (steinerUnaryForestPairEnumerationAnswer height n).length ≤ X^2+X := by
  let X := (encodeSteinerUnaryForestRequestFree G height request).length
  let N := steinerForestNetworkSize n height
  have length : (requestFreeZeros G height).length = N^2 := requestFreeZeros_length G height
  have raw := requestFreeInput_length G height request
  have square : N^2 ≤ X := by dsimp only [X]; omega
  have one : N ≤ X := (show N ≤ N^2 by rw [pow_two]; exact Nat.le_mul_self _).trans square
  have cube : N^3 ≤ X^2 := by
    rw [show N^3 = N^2*N by ring,pow_two X]
    exact Nat.mul_le_mul square one
  rw [steinerUnaryForestPairEnumerationAnswer_length]
  exact Nat.add_le_add cube square

/-- The serialized free rows have a quadratic length bound in the original request word. -/
theorem steinerUnaryForestRequestFreeAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) :
    let X := (encodeSteinerUnaryForestRequestFree G height request).length
    (steinerUnaryForestRequestFreeAnswer G height request).length ≤ X^2+4*X+3 := by
  let X := (encodeSteinerUnaryForestRequestFree G height request).length
  let rows := steinerForestOrderedFreeRows G height request
  have output := steinerUnaryForestFreeRowsAnswer_length_le rows
  rw [steinerUnaryForestFreeRowsAnswer_request] at output
  simp only [List.length_map] at output
  have packed := congrArg List.length (encodeSteinerUnaryForestFreeRows_request_words G height request)
  simp only [List.length_map,List.length_append,List.length_cons] at packed
  change (encodeSteinerUnaryForestFreeRows rows).length = _ at packed
  rw [steinerUnaryForestAttachmentColumnAnswer_length,steinerUnaryForestAttachmentColumnAnswer_length] at packed
  change (encodeSteinerUnaryForestFreeRows rows).length =
    (steinerUnaryForestPairEnumerationAnswer height n).length+
      ((steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height)).length+
        ((steinerForestNetworkSize n height)^2+((steinerForestNetworkSize n height)^2+1)+1)+1) at packed
  have zeros := requestFreeZeros_length G height
  simp only [requestFreeZeros,List.length_map] at zeros
  have available := requestFreeInput_length G height request
  have zeroFits : (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height)).length ≤ X := by
    simpa only [requestFreeZeros,List.length_map] using (show (requestFreeZeros G height).length ≤ X by
      change X = _ at available
      omega)
  have keys := requestFreeKeySize G height request
  change (steinerUnaryForestPairEnumerationAnswer height n).length ≤ X^2+X at keys
  change (steinerUnaryForestRequestFreeAnswer G height request).length ≤ X^2+4*X+3
  simp only [steinerUnaryForestRequestFreeAnswer,List.length_map]
  omega

/-- Two original-terminal computations and linear transfers feed the native free-row scan. -/
def steinerUnaryForestRequestFreeTime (height X : ℕ) : ℕ :=
  steinerUnaryForestPriceInputTime height X+2*steinerUnaryForestAttachmentColumnTime height X+6*X^2+26*X+27

/-- Compute the exact free rows from original terminal fields and the graph's intrinsic free flags. -/
noncomputable def steinerUnaryForestRequestFreeMachine_run {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) :
    let raw := encodeSteinerUnaryForestRequestFree G height request
    TM2OutputsInTime steinerUnaryForestRequestFreeMachine raw (some (steinerUnaryForestRequestFreeAnswer G height request))
      (steinerUnaryForestRequestFreeTime height raw.length) := by
  let raw := encodeSteinerUnaryForestRequestFree G height request
  let output := steinerUnaryForestRequestFreeAnswer G height request
  let X := raw.length
  let entry : SteinerForestAttachmentBatchInput := ⟨n,height,false,request.1⟩
  let exit : SteinerForestAttachmentBatchInput := ⟨n,height,true,request.2⟩
  let C := requestFreeCard height n
  let left := requestFreeTerminal entry
  let right := requestFreeTerminal exit
  let Z := requestFreeZeros G height
  let rest := right++requestFreeBoundary::Z
  let terminals := left++requestFreeBoundary::rest
  let K := (steinerUnaryForestPairEnumerationAnswer height n).map requestFreeRank
  let E := (steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows entry)).map (Sum.inr : _ → RequestFreeSymbol)
  let T := (steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows exit)).map (Sum.inr : _ → RequestFreeSymbol)
  let selected := encodeSteinerUnaryForestFreeRows (steinerForestOrderedFreeRows G height request)
  have tagged (word : List SteinerForestPriceFramesSymbol) (symbol : RequestFreeSymbol) (present : symbol ∈ word.map Sum.inr) :
      ∃ inner : SteinerForestPriceFramesSymbol, symbol = Sum.inr inner := by
    obtain ⟨inner,_,rfl⟩ := List.mem_map.mp present
    exact ⟨inner,rfl⟩
  have cardTagged (symbol : RequestFreeSymbol) (present : symbol ∈ C) : ∃ inner, symbol = Sum.inr inner := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    exact ⟨steinerForestPriceFramesRowSymbol value,rfl⟩
  have loadCard := requestFreeLoadPart .card C terminals {} cardTagged
  have enumerate := requestFreeEnumerate height n terminals
  have archiveKeys := requestFreeSaveKeys terminals K
  have loadEntry := requestFreeLoadPart .entry left rest {keyArchive := K.reverse}
    (tagged (encodeSteinerUnaryForestAttachmentColumn entry))
  have entryRun := requestFreeColumnRun entry {raw := rest,keyArchive := K.reverse}
  have storeEntry := requestFreeSaveEntry rest K.reverse E
  have loadExit := requestFreeLoadPart .exit right Z {keyArchive := K.reverse,entryArchive := E.reverse}
    (tagged (encodeSteinerUnaryForestAttachmentColumn exit))
  have exitRun := requestFreeColumnRun exit {raw := Z,keyArchive := K.reverse,entryArchive := E.reverse}
  have pack := requestFreePack K Z E T
  have prepared : selected.map steinerForestFreeRowsSymbol = K++requestFreeBoundary::(Z++requestFreeBoundary::(E++requestFreeBoundary::T)) :=
    encodeSteinerUnaryForestFreeRows_request_words G height request
  rw [← prepared] at pack
  have select := requestFreeSelectRun G height request
  have finish := requestFreeFinish output
  have first := requestFreeThen (requestFreeThen loadCard enumerate) archiveKeys
  have pair := requestFreeThen (requestFreeThen loadEntry entryRun) storeEntry
  have later := requestFreeThen (requestFreeThen loadExit exitRun) pack
  have run := requestFreeThen (requestFreeThen (requestFreeThen (requestFreeThen first pair) later) select) finish
  change RequestFreeRun (initList _ raw) (haltList _ output) _
  rw [requestFreeInit,requestFreeHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have inputSize : X = C.length+left.length+right.length+Z.length+3 := requestFreeInput_length G height request
  have cardFits : C.length ≤ X := by omega
  have leftFits : left.length ≤ X := by omega
  have rightFits : right.length ≤ X := by omega
  have cardLen : (encodeSteinerUnaryForestCardinality height n).length = C.length := (List.length_map ..).symm
  have leftLen : (encodeSteinerUnaryForestAttachmentColumn entry).length = left.length := (List.length_map ..).symm
  have rightLen : (encodeSteinerUnaryForestAttachmentColumn exit).length = right.length := (List.length_map ..).symm
  have enumTime := requestFreeEnumTime_mono height cardFits
  have leftTime := requestFreeColumnTime_mono height leftFits
  have rightTime := requestFreeColumnTime_mono height rightFits
  have keySize : K.length ≤ X^2+X := by simpa only [K,List.length_map] using requestFreeKeySize G height request
  have zeros : Z.length = (steinerForestNetworkSize n height)^2 := requestFreeZeros_length G height
  have entries : E.length = (steinerForestNetworkSize n height)^2 := by
    simpa only [E,List.length_map] using steinerUnaryForestAttachmentColumnAnswer_length entry
  have exits : T.length = (steinerForestNetworkSize n height)^2 := by
    simpa only [T,List.length_map] using steinerUnaryForestAttachmentColumnAnswer_length exit
  have aligned : selected.length = K.length+Z.length+E.length+T.length+3 := by
    have length := congrArg List.length prepared
    simp only [List.length_map,List.length_append,List.length_cons] at length
    omega
  change (2*C.length+2+steinerUnaryForestPairEnumerationTime height (encodeSteinerUnaryForestCardinality height n).length+(K.length+1))+
    (2*left.length+2+steinerUnaryForestAttachmentColumnTime height (encodeSteinerUnaryForestAttachmentColumn entry).length+(E.length+1))+
    (2*right.length+2+steinerUnaryForestAttachmentColumnTime height (encodeSteinerUnaryForestAttachmentColumn exit).length+
      (2*T.length+E.length+2*Z.length+K.length+6))+steinerUnaryForestFreeRowsTime selected.length+1 ≤
    steinerUnaryForestRequestFreeTime height X
  rw [cardLen,leftLen,rightLen,aligned]
  unfold steinerUnaryForestRequestFreeTime steinerUnaryForestPriceInputTime steinerUnaryForestFreeRowsTime
  omega

/-- The exact weighted free rows are computed with a uniform polynomial at each fixed height. -/
noncomputable def steinerUnaryForestRequestFreeMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, Arcs (Fin n) × (Fin n × Fin n) => encodeSteinerUnaryForestRequestFree input.2.1 height input.2.2)
      id (fun input => steinerUnaryForestRequestFreeAnswer input.2.1 height input.2.2) where
  tm := steinerUnaryForestRequestFreeMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    (steinerUnaryForestPriceInputMachine_polytime height).time+
      Polynomial.C 2*(steinerUnaryForestAttachmentColumnMachine_polytime height).time+
      Polynomial.C 6*X^2+Polynomial.C 26*X+Polynomial.C 27
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryForestPriceInputTime_eval,requestFreeColumnTime_eval,
      steinerUnaryForestRequestFreeTime] using steinerUnaryForestRequestFreeMachine_run input.2.1 height input.2.2

end OnlineReachabilityPreservers
