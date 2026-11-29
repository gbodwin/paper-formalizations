import OnlineReachabilityPreservers.SteinerUnaryForestPriceTableMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankedAttachmentRowsMachine

/-! Select the exact ordered per-request free rows from the three aligned membership columns. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing Turing.TM2.Stmt

/-- The three free-link verdicts at one ordered pair of canonical ranks. -/
structure SteinerForestFreeRow where
  ranks : ℕ × ℕ
  intrinsic : Bool
  entry : Bool
  exit : Bool

/-- A request can use every intrinsic free link and both of its attachment sets. -/
def SteinerForestFreeRow.keep (row : SteinerForestFreeRow) : Bool := row.intrinsic || row.entry || row.exit

private abbrev ForestFreeSymbol := SteinerForestArcHeaderSymbol
private def forestFreeBoundary : ForestFreeSymbol := .inl ()
private def forestFreeField (value : Option Bool) : ForestFreeSymbol := .inr value
private def forestFreeBit (value : Bool) : ForestFreeSymbol := forestFreeField (some value)

private def forestFreeRanks (rows : List SteinerForestFreeRow) : List ForestFreeSymbol :=
  (encodeSteinerUnaryArcRows (rows.map SteinerForestFreeRow.ranks)).map forestFreeField
private def forestFreeFlags (rows : List SteinerForestFreeRow) (bit : SteinerForestFreeRow → Bool) : List ForestFreeSymbol :=
  rows.map (forestFreeBit ∘ bit)

/-- The rank payload and the three Boolean columns share the same canonical pair order. -/
def encodeSteinerUnaryForestFreeRows (rows : List SteinerForestFreeRow) : List ForestFreeSymbol :=
  forestFreeRanks rows++forestFreeBoundary::
    (forestFreeFlags rows SteinerForestFreeRow.intrinsic++forestFreeBoundary::
      (forestFreeFlags rows SteinerForestFreeRow.entry++forestFreeBoundary::forestFreeFlags rows SteinerForestFreeRow.exit))

/-- Serialize the exact selected rank keys in their input order. -/
def steinerUnaryForestFreeRowsAnswer (rows : List SteinerForestFreeRow) : List ForestFreeSymbol :=
  forestFreeRanks (rows.filter SteinerForestFreeRow.keep)

private inductive ForestFreeLabel where
  | readKeys | restoreKeys | readIntrinsic | restoreIntrinsic | readEntry | restoreEntry
  | next | field (target keep : Bool) | output
  deriving Fintype

private abbrev ForestFreeRegister := Option ForestFreeSymbol × Bool
private abbrev ForestFreeTapes := Fin 7 → List ForestFreeSymbol
private abbrev ForestFreeCode := StackMachineTag.Program (Fin 7) ForestFreeSymbol ForestFreeLabel ForestFreeRegister

private def forestFreeInitial : ForestFreeRegister := (none,false)
private def forestFreeReadBit : Option ForestFreeSymbol → Bool
  | some (.inr (some flag)) => flag
  | _ => false

private def forestFreeMove (source destination : Fin 7) (apart : source ≠ destination)
    (delimiter : Option ForestFreeSymbol) (again : ForestFreeLabel) (after : Option ForestFreeLabel) :
    StackPrefixMove (Fin 7) ForestFreeSymbol ForestFreeLabel ForestFreeRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := after
  initial := forestFreeInitial
  record := fun read => (read,false)
  read := Prod.fst
  read_record _ := rfl

private def forestFreeReadKeys := forestFreeMove 0 1 (by decide) (some forestFreeBoundary) .readKeys (some .restoreKeys)
private def forestFreeRestoreKeys := forestFreeMove 1 2 (by decide) none .restoreKeys (some .readIntrinsic)
private def forestFreeReadIntrinsic := forestFreeMove 0 1 (by decide) (some forestFreeBoundary) .readIntrinsic (some .restoreIntrinsic)
private def forestFreeRestoreIntrinsic := forestFreeMove 1 3 (by decide) none .restoreIntrinsic (some .readEntry)
private def forestFreeReadEntry := forestFreeMove 0 1 (by decide) (some forestFreeBoundary) .readEntry (some .restoreEntry)
private def forestFreeRestoreEntry := forestFreeMove 1 4 (by decide) none .restoreEntry (some .next)
private def forestFreeOutput := forestFreeMove 5 6 (by decide) none .output none

private def forestFreeGoto (label : ForestFreeLabel) : ForestFreeCode :=
  load (fun _ => forestFreeInitial) (goto fun _ => label)

private def forestFreeMerge (slot : Fin 7) (next : ForestFreeCode) : ForestFreeCode :=
  pop slot (fun register value => (none,register.2 || forestFreeReadBit value)) next

private def forestFreeWrite (keep : Bool) (symbol : Option Bool) (label : ForestFreeLabel) : ForestFreeCode :=
  if keep then push 5 (fun _ => forestFreeField symbol) (forestFreeGoto label) else forestFreeGoto label

private def forestFreeProgram : ForestFreeLabel → ForestFreeCode
  | .readKeys => forestFreeReadKeys.code
  | .restoreKeys => forestFreeRestoreKeys.code
  | .readIntrinsic => forestFreeReadIntrinsic.code
  | .restoreIntrinsic => forestFreeRestoreIntrinsic.code
  | .readEntry => forestFreeReadEntry.code
  | .restoreEntry => forestFreeRestoreEntry.code
  | .next => peek 2 (fun _ seen => (seen,false)) <|
    branch (fun register => register.1.isSome)
      (forestFreeMerge 3 (forestFreeMerge 4 (forestFreeMerge 0 <|
        branch Prod.snd (forestFreeGoto (.field false true)) (forestFreeGoto (.field false false)))))
      (forestFreeGoto .output)
  | .field target keep => pop 2 (fun _ seen => (seen,false)) <|
    branch (fun read => read.1 == some (forestFreeBit true))
      (forestFreeWrite keep (some true) (.field target keep))
      (forestFreeWrite keep none (if target then .next else .field true keep))
  | .output => forestFreeOutput.code

/-- Merge the three Boolean flags and copy each selected pair to the output. -/
abbrev steinerUnaryForestFreeRowsMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := ForestFreeSymbol
  Λ := ForestFreeLabel
  σ := ForestFreeRegister
  m := forestFreeProgram
  main := .readKeys
  initialState := forestFreeInitial

private structure ForestFreeWords where
  raw : List ForestFreeSymbol := []
  scratch : List ForestFreeSymbol := []
  keys : List ForestFreeSymbol := []
  intrinsic : List ForestFreeSymbol := []
  entry : List ForestFreeSymbol := []
  saved : List ForestFreeSymbol := []
  output : List ForestFreeSymbol := []

private def forestFreeTapes (words : ForestFreeWords) : ForestFreeTapes :=
  ![words.raw,words.scratch,words.keys,words.intrinsic,words.entry,words.saved,words.output]

private def forestFreeCfg (label : Option ForestFreeLabel) (words : ForestFreeWords) : steinerUnaryForestFreeRowsMachine.Cfg :=
  ⟨label,forestFreeInitial,forestFreeTapes words⟩

private abbrev ForestFreeRun (a b : steinerUnaryForestFreeRowsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestFreeRowsMachine.step a (some b) clock

private def forestFreeOne {a b : steinerUnaryForestFreeRowsMachine.Cfg}
    (step : steinerUnaryForestFreeRowsMachine.step a = some b) : ForestFreeRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def forestFreeThen {a b c : steinerUnaryForestFreeRowsMachine.Cfg} {x y : ℕ}
    (first : ForestFreeRun a b x) (next : ForestFreeRun b c y) : ForestFreeRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private abbrev forestFreeExecuted (label : ForestFreeLabel) (w : ForestFreeWords) :=
  TM2.stepAux (forestFreeProgram label) forestFreeInitial (forestFreeTapes w)

private theorem forestFreeStep {label : ForestFreeLabel} {state : Option ForestFreeLabel} {w w' : ForestFreeWords}
    (next : (forestFreeExecuted label w).l = state) (register : (forestFreeExecuted label w).var = forestFreeInitial)
    (raw : (forestFreeExecuted label w).stk 0 = w'.raw)
    (scratch : (forestFreeExecuted label w).stk 1 = w'.scratch)
    (keys : (forestFreeExecuted label w).stk 2 = w'.keys)
    (intrinsic : (forestFreeExecuted label w).stk 3 = w'.intrinsic)
    (entry : (forestFreeExecuted label w).stk 4 = w'.entry)
    (saved : (forestFreeExecuted label w).stk 5 = w'.saved)
    (output : (forestFreeExecuted label w).stk 6 = w'.output) :
    steinerUnaryForestFreeRowsMachine.step (forestFreeCfg (some label) w) = some (forestFreeCfg state w') := by
  change some (forestFreeExecuted label w) = _
  apply congrArg some
  rcases result : forestFreeExecuted label w with ⟨lab,reg,stk⟩
  rw [result] at next register raw scratch keys intrinsic entry saved output
  change lab = state at next
  change reg = forestFreeInitial at register
  subst lab
  subst reg
  apply congrArg (fun tapes : ForestFreeTapes => (⟨state,forestFreeInitial,tapes⟩ : steinerUnaryForestFreeRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact raw | exact scratch | exact keys | exact intrinsic | exact entry | exact saved | exact output

private theorem forestFreeInit (word : List ForestFreeSymbol) :
    initList steinerUnaryForestFreeRowsMachine word = forestFreeCfg (some .readKeys) {raw := word} := by
  apply congrArg (fun stk : ForestFreeTapes => (⟨some .readKeys,forestFreeInitial,stk⟩ : steinerUnaryForestFreeRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem forestFreeHalt (word : List ForestFreeSymbol) :
    haltList steinerUnaryForestFreeRowsMachine word = forestFreeCfg none {output := word} := by
  apply congrArg (fun stk : ForestFreeTapes => (⟨none,forestFreeInitial,stk⟩ : steinerUnaryForestFreeRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private inductive ForestFreePart where
  | keys | intrinsic | entry

private def forestFreeReadPart : ForestFreePart → StackPrefixMove (Fin 7) ForestFreeSymbol ForestFreeLabel ForestFreeRegister
  | .keys => forestFreeReadKeys
  | .intrinsic => forestFreeReadIntrinsic
  | .entry => forestFreeReadEntry

private def forestFreeRestorePart : ForestFreePart → StackPrefixMove (Fin 7) ForestFreeSymbol ForestFreeLabel ForestFreeRegister
  | .keys => forestFreeRestoreKeys
  | .intrinsic => forestFreeRestoreIntrinsic
  | .entry => forestFreeRestoreEntry

private def forestFreePlace (part : ForestFreePart) (words : ForestFreeWords) (word : List ForestFreeSymbol) : ForestFreeWords :=
  match part with
  | .keys => {words with keys := word++words.keys}
  | .intrinsic => {words with intrinsic := word++words.intrinsic}
  | .entry => {words with entry := word++words.entry}

private def forestFreeSplitPart (part : ForestFreePart) (word rest : List ForestFreeSymbol) (words : ForestFreeWords)
    (symbols : ∀ value ∈ word, ∃ input : Option Bool, value = forestFreeField input) :
    let read := forestFreeReadPart part
    let restore := forestFreeRestorePart part
    ForestFreeRun (forestFreeCfg (some read.again) {words with raw := word++forestFreeBoundary::rest,scratch := []})
      (forestFreeCfg restore.after (forestFreePlace part {words with raw := rest,scratch := []} word)) (2*word.length+2) := by
  let read := forestFreeReadPart part
  let restore := forestFreeRestorePart part
  let initial : ForestFreeWords := {words with raw := word++forestFreeBoundary::rest,scratch := []}
  let middle : ForestFreeWords := {words with raw := rest,scratch := word.reverse}
  let ready := forestFreePlace part {words with raw := rest,scratch := []} word
  have start : forestFreeProgram read.again = read.code := by cases part <;> rfl
  have restart : forestFreeProgram restore.again = restore.code := by cases part <;> rfl
  have readRegister : read.initial = forestFreeInitial := by cases part <;> rfl
  have restoreRegister : restore.initial = forestFreeInitial := by cases part <;> rfl
  have next : read.after = some restore.again := by cases part <;> rfl
  have shape : forestFreeTapes initial read.source = word++forestFreeBoundary::rest := by cases part <;> rfl
  have allowed (symbol : ForestFreeSymbol) (present : symbol ∈ word) : read.accept (some symbol) = true := by
    obtain ⟨_,rfl⟩ := symbols symbol present
    cases part <;> rfl
  have stop : read.accept (forestFreeBoundary::rest).head? = false := by cases part <;> rfl
  have scan := read.run start word (forestFreeBoundary::rest) (forestFreeTapes initial) shape allowed stop
  have scanned : read.afterTapes word (forestFreeBoundary::rest) (forestFreeTapes initial) = forestFreeTapes middle := by
    funext slot
    cases part <;> fin_cases slot <;> simp [StackPrefixMove.afterTapes,read,forestFreeReadPart,forestFreeReadKeys,
      forestFreeReadIntrinsic,forestFreeReadEntry,forestFreeMove,forestFreeTapes,initial,middle]
  rw [scanned,next,readRegister] at scan
  have scratch : forestFreeTapes middle restore.source = word.reverse := by cases part <;> rfl
  have delimiter : restore.delimiter = none := by cases part <;> rfl
  have write := restore.runAll restart word.reverse (forestFreeTapes middle) scratch delimiter
  have written : restore.afterTapes word.reverse [] (forestFreeTapes middle) = forestFreeTapes ready := by
    funext slot
    cases part <;> fin_cases slot <;> simp [StackPrefixMove.afterTapes,restore,forestFreeRestorePart,forestFreeRestoreKeys,
      forestFreeRestoreIntrinsic,forestFreeRestoreEntry,forestFreeMove,forestFreeTapes,middle,ready,forestFreePlace]
  rw [written,restoreRegister,List.length_reverse] at write
  have run := forestFreeThen scan write
  change ForestFreeRun (forestFreeCfg (some read.again) initial) (forestFreeCfg restore.after ready)
    (word.length+1+(word.length+1)) at run
  simpa only [initial,ready,show word.length+1+(word.length+1) = 2*word.length+2 by omega] using run

private theorem forestFreeFlags_inner (rows : List SteinerForestFreeRow) (bit : SteinerForestFreeRow → Bool)
    (symbol : ForestFreeSymbol) (present : symbol ∈ forestFreeFlags rows bit) :
    ∃ value : Option Bool, symbol = forestFreeField value := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp present
  exact ⟨some (bit row),rfl⟩

private def forestFreePrepare (rows : List SteinerForestFreeRow) :
    ForestFreeRun (forestFreeCfg (some .readKeys) {raw := encodeSteinerUnaryForestFreeRows rows})
      (forestFreeCfg (some .next)
        {raw := forestFreeFlags rows SteinerForestFreeRow.exit,keys := forestFreeRanks rows,
          intrinsic := forestFreeFlags rows SteinerForestFreeRow.intrinsic,entry := forestFreeFlags rows SteinerForestFreeRow.entry})
      (2*(forestFreeRanks rows).length+4*rows.length+6) := by
  let K := forestFreeRanks rows
  let I := forestFreeFlags rows SteinerForestFreeRow.intrinsic
  let E := forestFreeFlags rows SteinerForestFreeRow.entry
  let X := forestFreeFlags rows SteinerForestFreeRow.exit
  have ranked (symbol : ForestFreeSymbol) (present : symbol ∈ K) : ∃ value, symbol = forestFreeField value := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    exact ⟨value,rfl⟩
  have readKeys := forestFreeSplitPart .keys K (I++forestFreeBoundary::(E++forestFreeBoundary::X)) {} ranked
  have readI := forestFreeSplitPart .intrinsic I (E++forestFreeBoundary::X) {keys := K}
    (forestFreeFlags_inner rows SteinerForestFreeRow.intrinsic)
  have readE := forestFreeSplitPart .entry E X {keys := K,intrinsic := I} (forestFreeFlags_inner rows SteinerForestFreeRow.entry)
  simp only [forestFreePlace,List.append_nil] at readKeys readI readE
  have run := forestFreeThen (forestFreeThen readKeys readI) readE
  change ForestFreeRun (forestFreeCfg (some .readKeys) {raw := encodeSteinerUnaryForestFreeRows rows})
    (forestFreeCfg (some .next) {raw := X,keys := K,intrinsic := I,entry := E})
    (2*K.length+2+(2*I.length+2)+(2*E.length+2)) at run
  simpa only [K,I,E,X,forestFreeFlags,List.length_map,
    show 2*(forestFreeRanks rows).length+2+(2*rows.length+2)+(2*rows.length+2) =
      2*(forestFreeRanks rows).length+4*rows.length+6 by omega] using run

private def forestFreeTallies (count : ℕ) : List ForestFreeSymbol := List.replicate count (forestFreeBit true)
private def forestFreeKeyWord (count : ℕ) : List ForestFreeSymbol := forestFreeTallies count++[forestFreeField none]

private theorem forestFreeRanks_cons (a b : ℕ) (intrinsic entry exit : Bool) (rows : List SteinerForestFreeRow) :
    forestFreeRanks (⟨(a,b),intrinsic,entry,exit⟩::rows) = forestFreeKeyWord a++forestFreeKeyWord b++forestFreeRanks rows := by
  simp only [forestFreeRanks,List.map_cons,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,
    forestFreeKeyWord,forestFreeTallies,forestFreeBit,List.append_assoc,List.cons_append,List.nil_append]

private def forestFreeSave (keep : Bool) (word saved : List ForestFreeSymbol) : List ForestFreeSymbol :=
  if keep then word.reverse++saved else saved

private theorem forestFreeSave_append (keep : Bool) (first second saved : List ForestFreeSymbol) :
    forestFreeSave keep second (forestFreeSave keep first saved) = forestFreeSave keep (first++second) saved := by
  cases keep <;> simp [forestFreeSave,List.reverse_append,List.append_assoc]

private def forestFreeCopyOne (target keep tally : Bool) (rest : List ForestFreeSymbol) (words : ForestFreeWords) :
    let symbol := forestFreeField (if tally then some true else none)
    let state := if tally then ForestFreeLabel.field target keep else if target then .next else .field true keep
    ForestFreeRun (forestFreeCfg (some (.field target keep)) {words with keys := symbol::rest})
      (forestFreeCfg (some state) {words with keys := rest,saved := forestFreeSave keep [symbol] words.saved}) 1 := by
  cases target <;> cases keep <;> cases tally <;> (apply forestFreeOne; apply forestFreeStep <;> rfl)

private def forestFreeCopyField (target keep : Bool) (count : ℕ) (rest : List ForestFreeSymbol) (words : ForestFreeWords) :
    ForestFreeRun (forestFreeCfg (some (.field target keep)) {words with keys := forestFreeKeyWord count++rest})
      (forestFreeCfg (some (if target then .next else .field true keep))
        {words with keys := rest,saved := forestFreeSave keep (forestFreeKeyWord count) words.saved}) (count+1) := by
  induction count generalizing words with
  | zero => exact forestFreeCopyOne target keep false rest words
  | succ count ih =>
    let tail := forestFreeKeyWord count++rest
    have first := forestFreeCopyOne target keep true tail words
    let accumulated : ForestFreeWords := {words with saved := forestFreeSave keep [forestFreeBit true] words.saved}
    have remain := ih accumulated
    change ForestFreeRun (forestFreeCfg (some (.field target keep)) {accumulated with keys := tail})
      (forestFreeCfg (some (if target then .next else .field true keep))
        {words with
          keys := rest
          saved := forestFreeSave keep (forestFreeKeyWord count) (forestFreeSave keep [forestFreeBit true] words.saved)})
      (count+1) at remain
    rw [forestFreeSave_append] at remain
    have run := forestFreeThen first remain
    simpa only [forestFreeKeyWord,forestFreeTallies,forestFreeBit,List.replicate_succ,List.cons_append,List.nil_append,
      tail,ite_true,Nat.add_comm]
      using run

private def forestFreeReadFlags (a : ℕ) (intrinsic entry exit : Bool) (rest : List ForestFreeSymbol) (words : ForestFreeWords) :
    let keys := forestFreeKeyWord a++rest
    ForestFreeRun (forestFreeCfg (some .next)
        {words with
          keys := keys
          intrinsic := forestFreeBit intrinsic::words.intrinsic
          entry := forestFreeBit entry::words.entry
          raw := forestFreeBit exit::words.raw})
      (forestFreeCfg (some (.field false (intrinsic || entry || exit))) {words with keys := keys}) 1 := by
  cases a <;> cases intrinsic <;> cases entry <;> cases exit <;> (apply forestFreeOne; apply forestFreeStep <;> rfl)

private def forestFreeOneRow (a b : ℕ) (intrinsic entry exit : Bool) (rest : List ForestFreeSymbol) (words : ForestFreeWords) :
    let ranks := forestFreeKeyWord a++forestFreeKeyWord b
    let keep := intrinsic || entry || exit
    ForestFreeRun (forestFreeCfg (some .next)
        {words with
          keys := ranks++rest
          intrinsic := forestFreeBit intrinsic::words.intrinsic
          entry := forestFreeBit entry::words.entry
          raw := forestFreeBit exit::words.raw})
      (forestFreeCfg (some .next) {words with keys := rest,saved := forestFreeSave keep ranks words.saved}) (a+b+3) := by
  let keep := intrinsic || entry || exit
  let tail := forestFreeKeyWord b++rest
  let accumulated : ForestFreeWords := {words with saved := forestFreeSave keep (forestFreeKeyWord a) words.saved}
  have state := forestFreeReadFlags a intrinsic entry exit tail words
  have left := forestFreeCopyField false keep a tail words
  have right := forestFreeCopyField true keep b rest accumulated
  change ForestFreeRun (forestFreeCfg (some (.field true keep)) {accumulated with keys := tail})
    (forestFreeCfg (some .next) {words with
      keys := rest
      saved := forestFreeSave keep (forestFreeKeyWord b) (forestFreeSave keep (forestFreeKeyWord a) words.saved)}) (b+1) at right
  rw [forestFreeSave_append] at right
  have run := forestFreeThen (forestFreeThen state left) right
  simpa only [tail,List.append_assoc,show 1+(a+1)+(b+1) = a+b+3 by omega] using run

private def forestFreeRowsRun (rows : List SteinerForestFreeRow) (saved : List ForestFreeSymbol) :
    ForestFreeRun (forestFreeCfg (some .next)
        {raw := forestFreeFlags rows SteinerForestFreeRow.exit,keys := forestFreeRanks rows,
          intrinsic := forestFreeFlags rows SteinerForestFreeRow.intrinsic,entry := forestFreeFlags rows SteinerForestFreeRow.entry,
          saved := saved})
      (forestFreeCfg (some .output) {saved := (steinerUnaryForestFreeRowsAnswer rows).reverse++saved})
      ((forestFreeRanks rows).length+rows.length+1) := by
  induction rows generalizing saved with
  | nil => apply forestFreeOne; apply forestFreeStep <;> rfl
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,intrinsic,entry,exit⟩ := row
    let words : ForestFreeWords := {
      raw := forestFreeFlags rows SteinerForestFreeRow.exit
      intrinsic := forestFreeFlags rows SteinerForestFreeRow.intrinsic
      entry := forestFreeFlags rows SteinerForestFreeRow.entry
      saved := saved}
    have one := forestFreeOneRow a b intrinsic entry exit (forestFreeRanks rows) words
    have more := ih (forestFreeSave (intrinsic || entry || exit) (forestFreeKeyWord a++forestFreeKeyWord b) saved)
    have run := forestFreeThen one more
    have answer : (steinerUnaryForestFreeRowsAnswer (⟨(a,b),intrinsic,entry,exit⟩::rows)).reverse++saved =
        (steinerUnaryForestFreeRowsAnswer rows).reverse++
          forestFreeSave (intrinsic || entry || exit) (forestFreeKeyWord a++forestFreeKeyWord b) saved := by
      unfold steinerUnaryForestFreeRowsAnswer forestFreeSave
      by_cases keep : (intrinsic || entry || exit) = true <;>
        simp [SteinerForestFreeRow.keep,keep,forestFreeRanks_cons,List.reverse_append,List.append_assoc]
    rw [answer,forestFreeRanks_cons]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [forestFreeKeyWord,forestFreeTallies,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,Nat.zero_add]
    omega

private def forestFreeOutputRun (word : List ForestFreeSymbol) :
    ForestFreeRun (forestFreeCfg (some .output) {saved := word.reverse}) (forestFreeCfg none {output := word})
      (word.length+1) := by
  let first := forestFreeTapes {saved := word.reverse}
  have run := forestFreeOutput.runAll (host := forestFreeProgram) rfl word.reverse first rfl rfl
  have tapes : forestFreeOutput.afterTapes word.reverse [] first = forestFreeTapes {output := word} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,forestFreeOutput,forestFreeMove,forestFreeTapes,first]
  rw [tapes,List.length_reverse] at run
  exact run

private theorem forestFreeSelectedLength_le (rows : List SteinerForestFreeRow) :
    (steinerUnaryForestFreeRowsAnswer rows).length ≤ (forestFreeRanks rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,intrinsic,entry,exit⟩ := row
    unfold steinerUnaryForestFreeRowsAnswer at *
    rw [List.filter_cons,forestFreeRanks_cons]
    split
    · simp only [forestFreeRanks_cons,List.length_append]
      omega
    · simp only [List.length_append]
      omega

/-- The row output has at most the length of the supplied input. -/
theorem steinerUnaryForestFreeRowsAnswer_length_le (rows : List SteinerForestFreeRow) :
    (steinerUnaryForestFreeRowsAnswer rows).length ≤ (encodeSteinerUnaryForestFreeRows rows).length := by
  apply (forestFreeSelectedLength_le rows).trans
  simp only [encodeSteinerUnaryForestFreeRows,List.length_append,List.length_cons]
  omega

/-- The initial split, Boolean merge and selected row scan are linear in the input word. -/
def steinerUnaryForestFreeRowsTime (X : ℕ) : ℕ := 4*X

/-- The native machine emits the exact selected key rows with one scan of aligned flags. -/
def steinerUnaryForestFreeRowsMachine_run (rows : List SteinerForestFreeRow) :
    let input := encodeSteinerUnaryForestFreeRows rows
    TM2OutputsInTime steinerUnaryForestFreeRowsMachine input (some (steinerUnaryForestFreeRowsAnswer rows))
      (steinerUnaryForestFreeRowsTime input.length) := by
  let output := steinerUnaryForestFreeRowsAnswer rows
  have prepare := forestFreePrepare rows
  have scan := forestFreeRowsRun rows []
  rw [List.append_nil] at scan
  have finish := forestFreeOutputRun output
  have run := forestFreeThen (forestFreeThen prepare scan) finish
  change ForestFreeRun (initList _ _) (haltList _ _) _
  rw [forestFreeInit,forestFreeHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have size := forestFreeSelectedLength_le rows
  change 2*(forestFreeRanks rows).length+4*rows.length+6+((forestFreeRanks rows).length+rows.length+1)+(output.length+1) ≤
    steinerUnaryForestFreeRowsTime (encodeSteinerUnaryForestFreeRows rows).length
  simp only [steinerUnaryForestFreeRowsTime,encodeSteinerUnaryForestFreeRows,forestFreeFlags,List.length_append,List.length_cons,
    List.length_map,output]
  omega

/-- A fixed native transition polynomial for the complete aligned-column scan. -/
noncomputable def steinerUnaryForestFreeRowsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestFreeRows id steinerUnaryForestFreeRowsAnswer where
  tm := steinerUnaryForestFreeRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X
  outputsFun rows := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryForestFreeRowsTime] using steinerUnaryForestFreeRowsMachine_run rows

/-- The indexed input for one request lists the three original typed free sets in canonical pair order. -/
noncomputable def steinerForestOrderedFreeRows {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    List SteinerForestFreeRow :=
  let labels := steinerForestNetworkIndex n height
  (steinerAllArcQueries (steinerForestNetworkSize n height)).map fun key =>
    let arc := (labels.symm key.1,labels.symm key.2)
    ⟨steinerUnaryArcValues key,decide (arc ∈ forestNetworkZero G height),
      decide (arc ∈ forestNetworkEntries request.1),decide (arc ∈ forestNetworkExits request.2)⟩

private theorem forestFreeRowsSelection {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    ((steinerForestOrderedFreeRows G height request).filter SteinerForestFreeRow.keep).map SteinerForestFreeRow.ranks =
      (steinerUnaryForestWeightedRequest G height request).free.map steinerUnaryArcValues := by
  let labels := steinerForestNetworkIndex n height
  let keys := steinerAllArcQueries (steinerForestNetworkSize n height)
  let instanceRequest := (forestNetworkDemand G height request).relabel labels
  change _ = (keys.filter fun key => decide (key ∈ instanceRequest.free)).map steinerUnaryArcValues
  simp only [steinerForestOrderedFreeRows,List.filter_map,List.map_map]
  apply congrArg (List.map steinerUnaryArcValues)
  apply List.filter_congr
  intro key _
  let arc := (labels.symm key.1,labels.symm key.2)
  have membership : key ∈ instanceRequest.free ↔
      arc ∈ forestNetworkZero G height ∪ forestNetworkEntries request.1 ∪ forestNetworkExits request.2 := mem_map_equiv
  change (decide (arc ∈ forestNetworkZero G height) || decide (arc ∈ forestNetworkEntries request.1) ||
    decide (arc ∈ forestNetworkExits request.2)) = decide (key ∈ instanceRequest.free)
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.or_eq_true,decide_eq_true_eq,Finset.mem_union] using membership.symm

/-- The native selected word is exactly the weighted solver's free rows for this request. -/
theorem steinerUnaryForestFreeRowsAnswer_request {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    steinerUnaryForestFreeRowsAnswer (steinerForestOrderedFreeRows G height request) =
      (encodeSteinerUnaryArcRows ((steinerUnaryForestWeightedRequest G height request).free.map steinerUnaryArcValues)).map
        forestFreeField := by
  unfold steinerUnaryForestFreeRowsAnswer forestFreeRanks
  rw [forestFreeRowsSelection]

/-- The rank payload is identical to the native forest's complete canonical pair enumeration. -/
theorem steinerForestOrderedFreeRows_ranks {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    forestFreeRanks (steinerForestOrderedFreeRows G height request) =
      (steinerUnaryForestPairEnumerationAnswer height n).map forestFreeField := by
  simp only [forestFreeRanks,steinerForestOrderedFreeRows,List.map_map]
  rfl

/-- The intrinsic flags are precisely the native pricing phase's zero column. -/
theorem steinerForestOrderedFreeRows_intrinsic {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    (steinerForestOrderedFreeRows G height request).map SteinerForestFreeRow.intrinsic =
      steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height) := by
  rw [steinerForestOrderedCopiedWeights_zero]
  simp only [steinerForestOrderedFreeRows,List.map_map]
  rfl

/-- The entry column is the exact output from the original source terminal. -/
theorem steinerForestOrderedFreeRows_entry {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    (steinerForestOrderedFreeRows G height request).map (fun row => steinerForestPriceFramesRowSymbol (some row.entry)) =
      steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows ⟨n,height,false,request.1⟩) := by
  simp only [steinerForestOrderedFreeRows,steinerUnaryForestAttachmentRowsAnswer,steinerForestAttachmentBatchRows,List.map_map]
  rfl

/-- The exit column is the exact output from the original sink terminal. -/
theorem steinerForestOrderedFreeRows_exit {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    (steinerForestOrderedFreeRows G height request).map (fun row => steinerForestPriceFramesRowSymbol (some row.exit)) =
      steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows ⟨n,height,true,request.2⟩) := by
  simp only [steinerForestOrderedFreeRows,steinerUnaryForestAttachmentRowsAnswer,steinerForestAttachmentBatchRows,List.map_map]
  rfl

/-- Preserve the free-selector's outer separators while embedding its unary symbols. -/
def steinerForestFreeRowsSymbol : SteinerForestArcHeaderSymbol → Unit ⊕ SteinerForestPriceFramesSymbol
  | .inl () => .inl ()
  | .inr value => .inr (steinerForestPriceFramesRowSymbol value)

/-- The four prepared words are exactly the enumerated ranks and three native output columns. -/
theorem encodeSteinerUnaryForestFreeRows_request_words {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) :
    (encodeSteinerUnaryForestFreeRows (steinerForestOrderedFreeRows G height request)).map steinerForestFreeRowsSymbol =
      (steinerUnaryForestPairEnumerationAnswer height n).map (Sum.inr ∘ steinerForestPriceFramesRowSymbol)++Sum.inl ()::
        ((steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height)).map
            (fun bit => Sum.inr (steinerForestPriceFramesRowSymbol (some bit)))++Sum.inl ()::
          ((steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows ⟨n,height,false,request.1⟩)).map Sum.inr++
            Sum.inl ()::(steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows ⟨n,height,true,request.2⟩)).map Sum.inr)) := by
  let rows := steinerForestOrderedFreeRows G height request
  have intrinsic : (forestFreeFlags rows SteinerForestFreeRow.intrinsic).map steinerForestFreeRowsSymbol =
      ((rows.map SteinerForestFreeRow.intrinsic).map fun bit => Sum.inr (steinerForestPriceFramesRowSymbol (some bit))) := by
    simp only [forestFreeFlags,List.map_map]
    rfl
  have entry : (forestFreeFlags rows SteinerForestFreeRow.entry).map steinerForestFreeRowsSymbol =
      (rows.map (fun row => steinerForestPriceFramesRowSymbol (some row.entry))).map Sum.inr := by
    simp only [forestFreeFlags,List.map_map]
    rfl
  have exit : (forestFreeFlags rows SteinerForestFreeRow.exit).map steinerForestFreeRowsSymbol =
      (rows.map (fun row => steinerForestPriceFramesRowSymbol (some row.exit))).map Sum.inr := by
    simp only [forestFreeFlags,List.map_map]
    rfl
  simp only [encodeSteinerUnaryForestFreeRows,List.map_append,List.map_cons]
  rw [steinerForestOrderedFreeRows_ranks,intrinsic,entry,exit,
    steinerForestOrderedFreeRows_intrinsic,steinerForestOrderedFreeRows_entry,steinerForestOrderedFreeRows_exit]
  simp only [List.map_map]
  rfl

/-- The native merger returns the exact weighted request free keys from the supplied aligned columns. -/
noncomputable def steinerUnaryForestFreeRowsMachine_run_request {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n) :
    let input := encodeSteinerUnaryForestFreeRows (steinerForestOrderedFreeRows G height request)
    TM2OutputsInTime steinerUnaryForestFreeRowsMachine input
      (some ((encodeSteinerUnaryArcRows ((steinerUnaryForestWeightedRequest G height request).free.map steinerUnaryArcValues)).map
        forestFreeField)) (steinerUnaryForestFreeRowsTime input.length) := by
  have run := steinerUnaryForestFreeRowsMachine_run (steinerForestOrderedFreeRows G height request)
  rw [steinerUnaryForestFreeRowsAnswer_request] at run
  exact run

end OnlineReachabilityPreservers
