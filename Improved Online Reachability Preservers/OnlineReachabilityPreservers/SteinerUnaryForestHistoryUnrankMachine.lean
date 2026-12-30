import OnlineReachabilityPreservers.SteinerForestRankFields
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryDivModMachine

/-! Read bounded history labels by successive divisions with the descending block sizes. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The successive sizes of the shorter lexicographic history blocks, in their order of use. -/
def steinerHistoryBlocks (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | h+1 => heightLexBlockCount n h :: steinerHistoryBlocks n h

/-- Each positive history rank gives one quotient label and the remaining smaller history rank. -/
def steinerUnrankHistoryWithBlocks : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _::_, 0 => []
  | base::rest, rank+1 => rank/base :: steinerUnrankHistoryWithBlocks rest (rank%base)

/-- On the canonical block table this is the arithmetic decoder of the bounded history. -/
theorem steinerUnrankHistoryWithBlocks_eq (n h rank : ℕ) :
    steinerUnrankHistoryWithBlocks (steinerHistoryBlocks n h) rank = steinerUnrankHeightHistory n h rank := by
  induction h generalizing rank with
  | zero => rfl
  | succ h ih =>
    cases rank with
    | zero => rfl
    | succ rank =>
      simp only [steinerHistoryBlocks,steinerUnrankHistoryWithBlocks,steinerUnrankHeightHistory,ih]

private abbrev HistorySymbol := Option Bool
private def historyTally : HistorySymbol := some true
private def historyEnd : HistorySymbol := some false
private def historyUnary (count : ℕ) : List HistorySymbol := List.replicate count historyTally

/-- Each label has one terminating mark, so a zero label occupies a mark of its own. -/
def encodeSteinerUnaryHistoryLabels : List ℕ → List (Option Bool)
  | [] => []
  | label::rest => historyUnary label ++ historyEnd :: encodeSteinerUnaryHistoryLabels rest

/-- The rank is first, and then each descending block size has a terminating mark. -/
def encodeSteinerUnaryHistoryUnrank (input : List ℕ × ℕ) : List (Option Bool) :=
  historyUnary input.2 ++ historyEnd :: encodeSteinerUnaryHistoryLabels input.1

/-- The labels are returned in the order of the original bounded history. -/
def steinerUnaryHistoryUnrankAnswer (input : List ℕ × ℕ) : List (Option Bool) :=
  encodeSteinerUnaryHistoryLabels (steinerUnrankHistoryWithBlocks input.1 input.2)

private abbrev HistoryDivMod := steinerUnaryDivModMachine
private instance : Fintype HistoryDivMod.Λ := HistoryDivMod.ΛFin
private instance : Fintype HistoryDivMod.σ := HistoryDivMod.σFin

private inductive HistoryMove where
  | readRank | sendRank | sendBlock | collectLabel | collectRemainder | output
  deriving DecidableEq

private instance : Fintype HistoryMove where
  elems := {.readRank,.sendRank,.sendBlock,.collectLabel,.collectRemainder,.output}
  complete mode := by cases mode <;> decide

private inductive HistoryLabel where
  | move (mode : HistoryMove)
  | check | clearTable | clearRank
  | divide (label : HistoryDivMod.Λ)
  deriving Fintype

private abbrev HistoryRegister := Option HistorySymbol × HistoryDivMod.σ
private abbrev HistoryCode := StackMachineTag.Program (Fin 15) HistorySymbol HistoryLabel HistoryRegister
private abbrev HistoryTapes := Fin 15 → List HistorySymbol

private def historyInitial : HistoryRegister := (none,HistoryDivMod.initialState)
private def historyRecord (seen : Option HistorySymbol) : HistoryRegister := (seen,HistoryDivMod.initialState)
private def historyGoto (label : HistoryLabel) : HistoryCode :=
  load (fun _ => historyInitial) (goto fun _ => label)

private def historySlots : Fin 11 ↪ Fin 15 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) same)

private def historyTag :
    StackMachineTag HistorySymbol HistorySymbol HistoryDivMod.Λ HistoryLabel HistoryDivMod.σ HistoryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .divide
  writeRegister r := (none,r)
  readRegister r := r.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyMoveSource : HistoryMove → Fin 15
  | .readRank | .sendBlock => 11
  | .sendRank => 12
  | .collectLabel | .collectRemainder => 10
  | .output => 13

private def historyMoveDestination : HistoryMove → Fin 15
  | .readRank | .collectRemainder => 12
  | .sendRank | .sendBlock => 6
  | .collectLabel => 13
  | .output => 14

private def historyMoveStop : HistoryMove → Option HistorySymbol
  | .readRank | .sendBlock => some historyEnd
  | .collectLabel => some none
  | .sendRank | .collectRemainder | .output => none

private def historyMoveInsert : HistoryMove → List HistorySymbol
  | .sendRank => [none]
  | .collectLabel => [historyEnd]
  | _ => []

private def historyMoveAfter : HistoryMove → Option HistoryLabel
  | .readRank | .collectRemainder => some .check
  | .sendRank => some (.move .sendBlock)
  | .sendBlock => some (.divide HistoryDivMod.main)
  | .collectLabel => some (.move .collectRemainder)
  | .output => none

private def historyMove (mode : HistoryMove) : StackPrefixMove (Fin 15) HistorySymbol HistoryLabel HistoryRegister where
  source := historyMoveSource mode
  destination := historyMoveDestination mode
  apart := by cases mode <;> decide
  delimiter := historyMoveStop mode
  insert := historyMoveInsert mode
  again := .move mode
  after := historyMoveAfter mode
  initial := historyInitial
  record := historyRecord
  read := Prod.fst
  read_record _ := rfl

private def historyClear (slot : Fin 15) (repeatAt : HistoryLabel) : HistoryCode :=
  pop slot (fun _ seen => historyRecord seen) <|
    branch (fun register => register.1.isSome)
      (historyGoto repeatAt) (historyGoto (.move .output))

private def historyProgram : HistoryLabel → HistoryCode
  | .move mode => (historyMove mode).code
  | .divide label => StackIndexEmbedding.statement historySlots
      (historyTag.returningStatement (.move .collectLabel) (HistoryDivMod.m label))
  | .check =>
    peek 11 (fun _ seen => historyRecord seen) <|
      branch (fun register => register.1.isSome)
        (pop 12 (fun _ seen => historyRecord seen) <|
          branch (fun register => register.1.isSome) (historyGoto (.move .sendRank)) (historyGoto .clearTable))
        (historyGoto .clearRank)
  | .clearTable => historyClear 11 .clearTable
  | .clearRank => historyClear 12 .clearRank

/-- The native history decoder runs the unary division subroutine once per nonempty history step. -/
abbrev steinerUnaryHistoryUnrankMachine : FinTM2 where
  K := Fin 15
  k₀ := 11
  k₁ := 14
  Γ _ := HistorySymbol
  Λ := HistoryLabel
  σ := HistoryRegister
  m := historyProgram
  main := .move .readRank
  initialState := historyInitial

private def historyEmpty : HistoryTapes := fun _ => []
private def historyHeld (table rank archive : List HistorySymbol) : HistoryTapes :=
  Function.update (Function.update (Function.update historyEmpty 11 table) 12 rank) 13 archive

private def historyCfg (label : Option HistoryLabel) (tapes : HistoryTapes) : steinerUnaryHistoryUnrankMachine.Cfg :=
  ⟨label,historyInitial,tapes⟩

private abbrev HistoryRun (a b : steinerUnaryHistoryUnrankMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryHistoryUnrankMachine.step a (some b) clock

private def historyOne {a b : steinerUnaryHistoryUnrankMachine.Cfg}
    (step : steinerUnaryHistoryUnrankMachine.step a = some b) : HistoryRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def historyThen {a b c : steinerUnaryHistoryUnrankMachine.Cfg} {x y : ℕ}
    (first : HistoryRun a b x) (next : HistoryRun b c y) : HistoryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def historyWithin {a b : steinerUnaryHistoryUnrankMachine.Cfg} {x y : ℕ}
    (run : HistoryRun a b x) (fits : x ≤ y) : HistoryRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def historyArrange {first : steinerUnaryHistoryUnrankMachine.Cfg} {label : Option HistoryLabel}
    {tapes assembled : HistoryTapes} {clock : ℕ}
    (run : HistoryRun first (historyCfg label tapes) clock) (same : tapes = assembled) :
    HistoryRun first (historyCfg label assembled) clock := same ▸ run

private def historyMoveUnary (mode : HistoryMove) (count : ℕ) (boundary : List HistorySymbol) (tapes : HistoryTapes)
    (shape : tapes (historyMoveSource mode) = historyUnary count ++ boundary)
    (allowed : (historyMove mode).accept (some historyTally) = true)
    (stop : (historyMove mode).accept boundary.head? = false) :
    HistoryRun (historyCfg (some (.move mode)) tapes)
      (historyCfg (historyMoveAfter mode) (Function.update
        (Function.update tapes (historyMoveDestination mode)
          (historyMoveInsert mode ++ historyUnary count ++ tapes (historyMoveDestination mode)))
        (historyMoveSource mode) boundary.tail)) (count+1) := by
  have run := (historyMove mode).runUnary (host := historyProgram) rfl historyTally count boundary tapes shape allowed stop
  rw [StackPrefixMove.afterTapes,List.reverse_replicate] at run
  exact run

private def historyMoveAllUnary (mode : HistoryMove) (count : ℕ) (tapes : HistoryTapes)
    (shape : tapes (historyMoveSource mode) = historyUnary count)
    (allowed : (historyMove mode).accept (some historyTally) = true) :
    HistoryRun (historyCfg (some (.move mode)) tapes)
      (historyCfg (historyMoveAfter mode) (Function.update
        (Function.update tapes (historyMoveDestination mode)
          (historyMoveInsert mode ++ historyUnary count ++ tapes (historyMoveDestination mode)))
        (historyMoveSource mode) [])) (count+1) :=
  historyMoveUnary mode count [] tapes (by simpa only [List.append_nil] using shape) allowed rfl

private theorem historyCheckStep (table rank archive : List HistorySymbol) :
    steinerUnaryHistoryUnrankMachine.step (historyCfg (some .check) (historyHeld table rank archive)) =
      some (historyCfg
        (some (if table.isEmpty then .clearRank else if rank.isEmpty then .clearTable else .move .sendRank))
        (historyHeld table (if table.isEmpty then rank else rank.tail) archive)) := by
  change some (TM2.stepAux (historyProgram .check) historyInitial (historyHeld table rank archive)) = _
  have tableRead : historyHeld table rank archive 11 = table := rfl
  have rankRead : historyHeld table rank archive 12 = rank := rfl
  have retain : Function.update (historyHeld table rank archive) 12 rank.tail = historyHeld table rank.tail archive := by
    unfold historyHeld
    rw [Function.update_comm (show (13 : Fin 15) ≠ 12 by decide),Function.update_idem]
  simp only [historyProgram,TM2.stepAux,tableRead,rankRead,retain,historyRecord,historyGoto]
  cases table <;> cases rank <;> rfl

private theorem historyClearStep (slot : Fin 15) (label : HistoryLabel)
    (on : historyProgram label = historyClear slot label) (word : List HistorySymbol) (passive : HistoryTapes) :
    steinerUnaryHistoryUnrankMachine.step (historyCfg (some label) (Function.update passive slot word)) =
      some (historyCfg (some (if word.isEmpty then .move .output else label))
        (Function.update passive slot word.tail)) := by
  change some (TM2.stepAux (historyProgram label) historyInitial (Function.update passive slot word)) = _
  simp only [on,historyClear,TM2.stepAux,Function.update_self,Function.update_idem,historyRecord,historyGoto]
  cases word <;> rfl

private def historyClearWord (slot : Fin 15) (label : HistoryLabel)
    (on : historyProgram label = historyClear slot label) (word : List HistorySymbol) (passive : HistoryTapes) :
    HistoryRun (historyCfg (some label) (Function.update passive slot word))
      (historyCfg (some (.move .output)) (Function.update passive slot [])) (word.length+1) := by
  induction word with
  | nil => exact historyOne (historyClearStep slot label on [] passive)
  | cons value word ih =>
    have pop := historyOne (historyClearStep slot label on (value::word) passive)
    simpa only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons,List.length_cons,Nat.add_comm] using
      historyThen pop ih

private def historyClearRankRun (rank archive : List HistorySymbol) :
    HistoryRun (historyCfg (some .clearRank) (historyHeld [] rank archive))
      (historyCfg (some (.move .output)) (historyHeld [] [] archive)) (rank.length+1) := by
  let passive := historyHeld [] [] archive
  have start : Function.update passive 12 rank = historyHeld [] rank archive := by
    funext i
    fin_cases i <;> rfl
  have finish : Function.update passive 12 [] = passive := Function.update_eq_self ..
  have run := historyClearWord 12 .clearRank rfl rank passive
  rw [start,finish] at run
  exact run

private def historyClearTableRun (table archive : List HistorySymbol) :
    HistoryRun (historyCfg (some .clearTable) (historyHeld table [] archive))
      (historyCfg (some (.move .output)) (historyHeld [] [] archive)) (table.length+1) := by
  let passive := historyHeld [] [] archive
  have start : Function.update passive 11 table = historyHeld table [] archive := by
    funext i
    fin_cases i <;> rfl
  have finish : Function.update passive 11 [] = passive := Function.update_eq_self ..
  have run := historyClearWord 11 .clearTable rfl table passive
  rw [start,finish] at run
  exact run

private noncomputable def historyDivide (rank base : ℕ) (table archive : List HistorySymbol) :
    let input := encodeSteinerUnaryDivMod (rank,base)
    let output := steinerUnaryDivModAnswer (rank,base)
    let passive := historyHeld table [] archive
    HistoryRun (historyCfg (some (.divide HistoryDivMod.main)) (Function.update passive 6 input))
      (historyCfg (some (.move .collectLabel)) (Function.update passive 10 output)) (16*input.length+12) := by
  let input := encodeSteinerUnaryDivMod (rank,base)
  let output := steinerUnaryDivModAnswer (rank,base)
  let passive := historyHeld table [] archive
  let next : HistoryLabel := .move .collectLabel
  have quiet (i : Fin 11) : passive (historySlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton historySlots historyTag next passive quiet rfl
    (initList HistoryDivMod input) 6 input (.divide HistoryDivMod.main) historyInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton historySlots historyTag next passive quiet rfl
    (haltList HistoryDivMod output) 10 output next historyInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run historySlots historyTag next passive
    (base := HistoryDivMod.m) (host := historyProgram) (fun _ => rfl) (steinerUnaryDivModMachine_run (rank,base))
  rw [first,last] at run
  exact run

private theorem historyDivisionInput (rank base : ℕ) :
    encodeSteinerUnaryDivMod (rank,base) = historyUnary base ++ none :: historyUnary rank := rfl

private theorem historyDivisionOutput (rank base : ℕ) :
    steinerUnaryDivModAnswer (rank,base) = historyUnary (rank/base) ++ none :: historyUnary (rank%base) := rfl

private theorem historyDivisionLength (rank base : ℕ) : (encodeSteinerUnaryDivMod (rank,base)).length = base+rank+1 := by
  rw [historyDivisionInput]
  simp only [historyUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private def historyReadRank (blocks : List ℕ) (rank : ℕ) :
    HistoryRun (historyCfg (some (.move .readRank)) (Function.update historyEmpty 11
        (encodeSteinerUnaryHistoryUnrank (blocks,rank))))
      (historyCfg (some .check) (historyHeld (encodeSteinerUnaryHistoryLabels blocks) (historyUnary rank) [])) (rank+1) := by
  let raw := Function.update historyEmpty 11 (encodeSteinerUnaryHistoryUnrank (blocks,rank))
  let boundary := historyEnd :: encodeSteinerUnaryHistoryLabels blocks
  refine historyArrange (historyMoveUnary .readRank rank boundary raw rfl rfl rfl) ?_
  funext i
  fin_cases i <;> first | rfl | exact List.append_nil _

private def historyFeed (rank base : ℕ) (table archive : List HistorySymbol) :
    HistoryRun (historyCfg (some (.move .sendRank))
        (historyHeld (historyUnary base ++ historyEnd :: table) (historyUnary rank) archive))
      (historyCfg (some (.divide HistoryDivMod.main)) (Function.update (historyHeld table [] archive) 6
        (encodeSteinerUnaryDivMod (rank,base)))) (rank+base+2) := by
  let remaining := historyUnary base ++ historyEnd :: table
  let start := historyHeld remaining (historyUnary rank) archive
  let divisorPending := Function.update (historyHeld remaining [] archive) 6 (none :: historyUnary rank)
  have transferRank : HistoryRun (historyCfg (some (.move .sendRank)) start)
      (historyCfg (some (.move .sendBlock)) divisorPending) (rank+1) := by
    refine historyArrange (historyMoveAllUnary .sendRank rank start rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact congrArg (List.cons none) (List.append_nil _)
  have transferBlock : HistoryRun (historyCfg (some (.move .sendBlock)) divisorPending)
      (historyCfg (some (.divide HistoryDivMod.main)) (Function.update (historyHeld table [] archive) 6
        (encodeSteinerUnaryDivMod (rank,base)))) (base+1) := by
    refine historyArrange (historyMoveUnary .sendBlock base (historyEnd::table) divisorPending rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  exact historyWithin (historyThen transferRank transferBlock) (by omega)

private def historyCollect (label rest : ℕ) (table archive : List HistorySymbol) :
    HistoryRun (historyCfg (some (.move .collectLabel)) (Function.update (historyHeld table [] archive) 10
        (historyUnary label ++ none :: historyUnary rest)))
      (historyCfg (some .check) (historyHeld table (historyUnary rest) (historyEnd :: (historyUnary label ++ archive))))
      (label+rest+2) := by
  let passive := historyHeld table [] archive
  let output := Function.update passive 10 (historyUnary label ++ none :: historyUnary rest)
  let saved := historyEnd :: (historyUnary label ++ archive)
  let remainderPending := Function.update (historyHeld table [] saved) 10 (historyUnary rest)
  have collectLabel : HistoryRun (historyCfg (some (.move .collectLabel)) output)
      (historyCfg (some (.move .collectRemainder)) remainderPending) (label+1) := by
    refine historyArrange (historyMoveUnary .collectLabel label (none::historyUnary rest) output rfl rfl rfl) ?_
    funext i
    fin_cases i <;> rfl
  have collectRest : HistoryRun (historyCfg (some (.move .collectRemainder)) remainderPending)
      (historyCfg (some .check) (historyHeld table (historyUnary rest) saved)) (rest+1) := by
    refine historyArrange (historyMoveAllUnary .collectRemainder rest remainderPending rfl rfl) ?_
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  exact historyWithin (historyThen collectLabel collectRest) (by omega)

private theorem historyDivisionDigits_le (n d : ℕ) : n/d+n%d ≤ n := by
  by_cases zero : d = 0
  · simp [zero]
  have product : n/d ≤ d*(n/d) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n/d) (show 1 ≤ d by omega)
  exact (Nat.add_le_add_right product _).trans_eq (Nat.div_add_mod n d)

private noncomputable def historyRound (rank base : ℕ) (table archive : List HistorySymbol) :
    HistoryRun (historyCfg (some .check)
        (historyHeld (historyUnary base ++ historyEnd :: table) (historyUnary (rank+1)) archive))
      (historyCfg (some .check) (historyHeld table (historyUnary (rank%base))
        (historyEnd :: (historyUnary (rank/base) ++ archive)))) (18*(rank+base)+33) := by
  let tableFrame := historyUnary base ++ historyEnd :: table
  have nonempty : tableFrame.isEmpty = false := by cases base <;> rfl
  have check := historyOne (historyCheckStep tableFrame (historyUnary (rank+1)) archive)
  simp only [nonempty,historyUnary,List.replicate_succ,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.tail_cons] at check
  have feed := historyFeed rank base table archive
  have divide := historyDivide rank base table archive
  rw [historyDivisionOutput] at divide
  have collect := historyCollect (rank/base) (rank%base) table archive
  have all := historyThen (historyThen (historyThen check feed) divide) collect
  apply historyWithin all
  rw [historyDivisionLength]
  have digits := historyDivisionDigits_le rank base
  omega

private def historyEmit (word : List HistorySymbol) :
    HistoryRun (historyCfg (some (.move .output)) (historyHeld [] [] word.reverse))
      (historyCfg none (Function.update historyEmpty 14 word)) (word.length+1) := by
  let held := historyHeld [] [] word.reverse
  let part := historyMove .output
  have base := part.runAll (host := historyProgram) rfl word.reverse held rfl rfl
  rw [List.length_reverse] at base
  have run : HistoryRun (historyCfg (some (.move .output)) held)
      (historyCfg none (part.afterTapes word.reverse [] held)) (word.length+1) := base
  refine historyArrange run ?_
  funext i
  fin_cases i <;> first | rfl |
    simp [StackPrefixMove.afterTapes,part,held,historyMove,historyHeld,historyMoveSource,
      historyMoveDestination,historyEmpty,historyMoveInsert,Function.update]

private theorem historyFrameConsLength (head : ℕ) (tail : List ℕ) :
    (encodeSteinerUnaryHistoryLabels (head::tail)).length =
      head+(encodeSteinerUnaryHistoryLabels tail).length+1 := by
  simp only [encodeSteinerUnaryHistoryLabels,historyUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem historyInputLength (blocks : List ℕ) (rank : ℕ) :
    (encodeSteinerUnaryHistoryUnrank (blocks,rank)).length = rank+(encodeSteinerUnaryHistoryLabels blocks).length+1 := by
  simp only [encodeSteinerUnaryHistoryUnrank,historyUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem historyFrameFields_le (fields : List ℕ) : fields.length ≤ (encodeSteinerUnaryHistoryLabels fields).length := by
  induction fields with
  | nil => simp [encodeSteinerUnaryHistoryLabels]
  | cons value fields ih =>
    rw [historyFrameConsLength]
    simp only [List.length_cons]
    omega

/-- The emitted label words and their marks together fit within the original unary history rank. -/
theorem steinerUnaryHistoryUnrankAnswer_length_le (input : List ℕ × ℕ) :
    (steinerUnaryHistoryUnrankAnswer input).length ≤ input.2 := by
  rcases input with ⟨blocks,rank⟩
  induction blocks generalizing rank with
  | nil => simp [steinerUnaryHistoryUnrankAnswer,steinerUnrankHistoryWithBlocks,encodeSteinerUnaryHistoryLabels]
  | cons base blocks ih =>
    cases rank with
    | zero => rfl
    | succ rank =>
      change (encodeSteinerUnaryHistoryLabels (rank/base :: steinerUnrankHistoryWithBlocks blocks (rank%base))).length ≤ rank+1
      rw [historyFrameConsLength]
      have suffix := ih (rank%base)
      have digits := historyDivisionDigits_le rank base
      change (encodeSteinerUnaryHistoryLabels (steinerUnrankHistoryWithBlocks blocks (rank%base))).length ≤ rank%base at suffix
      omega

private noncomputable def historyLoop (blocks : List ℕ) (rank : ℕ) (archive : List HistorySymbol) (X : ℕ)
    (fits : rank+(encodeSteinerUnaryHistoryLabels blocks).length ≤ X) :
    HistoryRun (historyCfg (some .check) (historyHeld (encodeSteinerUnaryHistoryLabels blocks) (historyUnary rank) archive))
      (historyCfg (some (.move .output)) (historyHeld [] []
        ((steinerUnaryHistoryUnrankAnswer (blocks,rank)).reverse ++ archive)))
      (blocks.length*(18*X+33)+X+2) := by
  induction blocks generalizing rank archive with
  | nil =>
    have check := historyOne (historyCheckStep [] (historyUnary rank) archive)
    have clear := historyClearRankRun (historyUnary rank) archive
    have run := historyThen check clear
    apply historyWithin run
    change 1+(historyUnary rank).length+1 ≤ 0*(18*X+33)+X+2
    simp only [historyUnary,List.length_replicate] at *
    change rank+0 ≤ X at fits
    omega
  | cons base blocks ih =>
    let tail := encodeSteinerUnaryHistoryLabels blocks
    let whole := historyUnary base ++ historyEnd :: tail
    cases rank with
    | zero =>
      have nonempty : whole.isEmpty = false := by cases base <;> rfl
      have check := historyOne (historyCheckStep whole [] archive)
      simp only [nonempty,Bool.false_eq_true,ite_false,List.isEmpty_nil,ite_true,List.tail_nil] at check
      have clear := historyClearTableRun whole archive
      apply historyWithin (historyThen check clear)
      rw [Nat.zero_add] at fits
      have count : whole.length ≤ X := fits
      omega
    | succ rank =>
      let quotient := rank/base
      let remainder := rank%base
      let saved := historyEnd :: (historyUnary quotient ++ archive)
      rw [historyFrameConsLength] at fits
      have remainder_le : remainder ≤ rank := Nat.mod_le _ _
      have tailFits : remainder+tail.length ≤ X := by
        change rank+1+(base+tail.length+1) ≤ X at fits
        omega
      have round := historyRound rank base tail archive
      have further := ih remainder saved tailFits
      have output : (steinerUnaryHistoryUnrankAnswer (blocks,remainder)).reverse ++ saved =
          (steinerUnaryHistoryUnrankAnswer (base::blocks,rank+1)).reverse ++ archive := by
        let rest := steinerUnaryHistoryUnrankAnswer (blocks,remainder)
        change rest.reverse ++ (historyEnd :: (historyUnary quotient ++ archive)) =
          (historyUnary quotient ++ historyEnd :: rest).reverse ++ archive
        simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.nil_append,List.cons_append,List.reverse_replicate,historyUnary]
      rw [output] at further
      apply historyWithin (historyThen round further)
      have roundFits : rank+base ≤ X := by
        change rank+1+(base+tail.length+1) ≤ X at fits
        omega
      have roundClock := Nat.mul_le_mul_left 18 roundFits
      simp only [List.length_cons,Nat.succ_mul]
      omega

private theorem historyInit (word : List HistorySymbol) :
    initList steinerUnaryHistoryUnrankMachine word =
      historyCfg (some (.move .readRank)) (Function.update historyEmpty 11 word) := by
  apply congrArg (historyCfg (some (.move .readRank)))
  funext i
  fin_cases i <;> rfl

private theorem historyDone (word : List HistorySymbol) :
    haltList steinerUnaryHistoryUnrankMachine word = historyCfg none (Function.update historyEmpty 14 word) := by
  apply congrArg (historyCfg none)
  funext i
  fin_cases i <;> rfl

/-- The machine reads an exact history from its supplied unary rank and descending block table. -/
noncomputable def steinerUnaryHistoryUnrankMachine_run (input : List ℕ × ℕ) :
    let word := encodeSteinerUnaryHistoryUnrank input
    TM2OutputsInTime steinerUnaryHistoryUnrankMachine word (some (steinerUnaryHistoryUnrankAnswer input))
      (18*word.length^2+36*word.length+2) := by
  rcases input with ⟨blocks,rank⟩
  let X := (encodeSteinerUnaryHistoryUnrank (blocks,rank)).length
  let out := steinerUnaryHistoryUnrankAnswer (blocks,rank)
  have size : X = rank+(encodeSteinerUnaryHistoryLabels blocks).length+1 := historyInputLength blocks rank
  have output : out.length ≤ rank := steinerUnaryHistoryUnrankAnswer_length_le (blocks,rank)
  have fields : blocks.length ≤ (encodeSteinerUnaryHistoryLabels blocks).length := historyFrameFields_le blocks
  have beginRun := historyReadRank blocks rank
  have loop := historyLoop blocks rank [] X (by omega)
  simp only [List.append_nil] at loop
  have emit := historyEmit out
  have all := historyThen (historyThen beginRun loop) emit
  change HistoryRun (initList _ _) (haltList _ _) _
  rw [historyInit,historyDone]
  apply historyWithin all
  change rank+1+(blocks.length*(18*X+33)+X+2)+(out.length+1) ≤ 18*X^2+36*X+2
  have grouped : blocks.length*(18*X+33) ≤ 18*X^2+33*X := calc
    _ ≤ X*(18*X+33) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  omega

/-- The native history decoder has a uniform quadratic transition polynomial in its supplied frame. -/
noncomputable def steinerUnaryHistoryUnrankMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryHistoryUnrank id steinerUnaryHistoryUnrankAnswer where
  tm := steinerUnaryHistoryUnrankMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 18*Polynomial.X^2+Polynomial.C 36*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X] using steinerUnaryHistoryUnrankMachine_run input

private theorem historyCanonicalTableLength (n h : ℕ) :
    (encodeSteinerUnaryHistoryLabels (steinerHistoryBlocks n h)).length ≤ h*((n+1)^h+1) := by
  induction h with
  | zero => simp [steinerHistoryBlocks,encodeSteinerUnaryHistoryLabels]
  | succ h ih =>
    rw [steinerHistoryBlocks,historyFrameConsLength,Nat.succ_mul]
    have power : (n+1)^h ≤ (n+1)^(h+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have tail := Nat.mul_le_mul_left h (Nat.add_le_add_right power 1)
    have count := heightLexBlockCount_le_pow n h
    omega

/-- For every valid history rank, the supplied rank and canonical blocks have polynomial size at fixed height. -/
theorem encodeSteinerUnaryHistoryUnrank_index_length_le {n h : ℕ} (rank : Fin (heightLexBlockCount n h)) :
    (encodeSteinerUnaryHistoryUnrank (steinerHistoryBlocks n h,rank.val)).length ≤ (h+1)*((n+1)^h+1) := by
  rw [historyInputLength,Nat.succ_mul]
  have table := historyCanonicalTableLength n h
  have count := rank.isLt.trans_le (heightLexBlockCount_le_pow n h)
  omega

/-- The native machine returns exactly the original labels of every bounded history. -/
noncomputable def steinerUnaryHistoryUnrankMachine_run_history {n h : ℕ} (history : HeightNode (Fin n) h) :
    let rank := (heightNodeLexIndex (Equiv.refl (Fin n)) h history).val
    let input := encodeSteinerUnaryHistoryUnrank (steinerHistoryBlocks n h,rank)
    TM2OutputsInTime steinerUnaryHistoryUnrankMachine input
      (some (encodeSteinerUnaryHistoryLabels (history.val.map Fin.val))) (18*input.length^2+36*input.length+2) := by
  have run := steinerUnaryHistoryUnrankMachine_run (steinerHistoryBlocks n h,
    (heightNodeLexIndex (Equiv.refl (Fin n)) h history).val)
  simpa only [steinerUnaryHistoryUnrankAnswer,steinerUnrankHistoryWithBlocks_eq,steinerUnrankHeightHistory_rank] using run

end OnlineReachabilityPreservers
