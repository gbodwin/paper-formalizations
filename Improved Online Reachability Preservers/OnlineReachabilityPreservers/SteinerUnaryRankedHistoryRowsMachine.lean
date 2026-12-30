import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryCountedCapacityReadMachine
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryBitScanMachine

/-! Assemble ordered history records from one counted capacity table and ranked draws. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The capacity address and low-first draw for a single nonroot prefix. -/
structure SteinerRankedHistoryDraw where
  row : ℕ
  column : ℕ
  draw : List Bool
  deriving DecidableEq

private abbrev RankedHistorySymbol := Unit ⊕ Option Bool
private def rankedHistoryBoundary : RankedHistorySymbol := Sum.inl ()
private def rankedHistoryWire (symbol : Option Bool) : RankedHistorySymbol := Sum.inr symbol
private def rankedHistoryBits (word : List Bool) : List RankedHistorySymbol :=
  (word.map some).map rankedHistoryWire

private def rankedHistoryTally (count : ℕ) : List (Option Bool) := List.replicate count (some true)
private def rankedHistoryRanks (request : SteinerRankedHistoryDraw) : List (Option Bool) :=
  rankedHistoryTally request.row++none::(rankedHistoryTally request.column++[none])

/-- Both the unary ranks and the draw have outer delimiters distinct from table markers. -/
def encodeSteinerUnaryRankedHistoryDraws (requests : List SteinerRankedHistoryDraw) : List (Unit ⊕ Option Bool) :=
  requests.flatMap fun request =>
    (rankedHistoryRanks request).map rankedHistoryWire++rankedHistoryBoundary::
      (rankedHistoryBits request.draw++[rankedHistoryBoundary])

/-- Archive the counted table once and scan the consecutive ranked draw records. -/
def encodeSteinerUnaryRankedHistoryRows (cells : List (List Bool)) (size : ℕ)
    (requests : List SteinerRankedHistoryDraw) : List (Unit ⊕ Option Bool) :=
  (encodeSteinerUnaryCountedCapacityCells cells size).map rankedHistoryWire++rankedHistoryBoundary::
    encodeSteinerUnaryRankedHistoryDraws requests

/-- An absent address contributes the empty word. Every valid copied pair has a present cell. -/
def steinerRankedHistoryCapacityWord (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) : List Bool :=
  (steinerUnaryCountedCapacityReadAnswer cells size request.row request.column).tail.filterMap id

/-- Retrieve each capacity at its supplied address, keeping the draw and record order. -/
def steinerRankedHistoryRows (cells : List (List Bool)) (size : ℕ) (requests : List SteinerRankedHistoryDraw) :
    List (List Bool × List Bool) :=
  requests.map fun request => (steinerRankedHistoryCapacityWord cells size request,request.draw)

/-- The result is the exact row stream consumed by the native history loop. -/
def steinerUnaryRankedHistoryRowsAnswer (cells : List (List Bool)) (size : ℕ) (requests : List SteinerRankedHistoryDraw) :
    List (Unit ⊕ Option Bool) :=
  encodeSteinerUnaryForestHistoryBitScanRows (steinerRankedHistoryRows cells size requests)

private theorem rankedHistoryWire_clean (word : List (Option Bool)) : rankedHistoryBoundary ∉ word.map rankedHistoryWire := by
  simp only [List.mem_map,not_exists,not_and]
  intro symbol present
  simp [rankedHistoryBoundary,rankedHistoryWire]

private theorem rankedHistoryFrame (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) :
    encodeSteinerUnaryCountedCapacityRead cells size request.row request.column =
      rankedHistoryRanks request++encodeSteinerUnaryCountedCapacityCells cells size := by
  simp only [encodeSteinerUnaryCountedCapacityRead,rankedHistoryRanks,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem rankedHistoryReply (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) :
    ((steinerUnaryCountedCapacityReadAnswer cells size request.row request.column).map rankedHistoryWire).tail =
      rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request) := by
  change ((encodeSteinerUnaryBitWordLookupOutput (cells[request.column+size*request.row]?)).map rankedHistoryWire).tail =
    rankedHistoryBits ((encodeSteinerUnaryBitWordLookupOutput (cells[request.column+size*request.row]?)).tail.filterMap id)
  cases found : cells[request.column+size*request.row]? <;>
    simp [encodeSteinerUnaryBitWordLookupOutput,rankedHistoryBits,Function.comp_def]

private theorem rankedHistoryRequests_cons (first : SteinerRankedHistoryDraw) (rest : List SteinerRankedHistoryDraw) :
    encodeSteinerUnaryRankedHistoryDraws (first::rest) =
      (rankedHistoryRanks first).map rankedHistoryWire++rankedHistoryBoundary::
        (rankedHistoryBits first.draw++rankedHistoryBoundary::encodeSteinerUnaryRankedHistoryDraws rest) := by
  simp only [encodeSteinerUnaryRankedHistoryDraws,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]

private theorem rankedHistoryAnswer_cons (cells : List (List Bool)) (size : ℕ)
    (first : SteinerRankedHistoryDraw) (rest : List SteinerRankedHistoryDraw) :
    steinerUnaryRankedHistoryRowsAnswer cells size (first::rest) =
      rankedHistoryBits (steinerRankedHistoryCapacityWord cells size first)++rankedHistoryWire none::
        (rankedHistoryBits first.draw++rankedHistoryBoundary::steinerUnaryRankedHistoryRowsAnswer cells size rest) := by
  simp only [steinerUnaryRankedHistoryRowsAnswer,steinerRankedHistoryRows,List.map_cons,
    encodeSteinerUnaryForestHistoryBitScanRows,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
  change ((_++none::first.draw.map some).map rankedHistoryWire)++_ = _
  simp only [List.map_append,List.map_cons,List.append_assoc,rankedHistoryBits]
  rfl

private abbrev RankedHistoryChild := steinerUnaryCountedCapacityReadMachine
private instance : Fintype RankedHistoryChild.Λ := RankedHistoryChild.ΛFin
private instance : Fintype RankedHistoryChild.σ := RankedHistoryChild.σFin

private inductive RankedHistoryMove where
  | readTable | saveRanks | feedRanks | appendCapacity | readDraw | reverse
  deriving DecidableEq

private instance : Fintype RankedHistoryMove where
  elems := {.readTable,.saveRanks,.feedRanks,.appendCapacity,.readDraw,.reverse}
  complete := by intro part; cases part <;> simp

private inductive RankedHistoryLabel where
  | move (part : RankedHistoryMove) | peek | copy | restore
  | query (label : RankedHistoryChild.Λ) | take | endRow | erase | finish
  deriving Fintype

private abbrev RankedHistoryRegister := Option RankedHistorySymbol × RankedHistoryChild.σ
private abbrev RankedHistoryCode := StackMachineTag.Program (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister

private def rankedHistoryRegister (seen : Option RankedHistorySymbol) : RankedHistoryRegister :=
  (seen,RankedHistoryChild.initialState)
private def rankedHistoryInitial := rankedHistoryRegister none

private def rankedHistoryNext (label : RankedHistoryLabel) : RankedHistoryCode :=
  load (fun _ => rankedHistoryInitial) (goto fun _ => label)

private def rankedHistoryPop (port : Fin 17) (after : RankedHistoryCode) : RankedHistoryCode :=
  pop port (fun _ => rankedHistoryRegister) after

private def rankedHistorySlots : Fin 12 ↪ Fin 17 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 17) 12).toEmbedding

private def rankedHistoryTag : StackMachineTag (Option Bool) RankedHistorySymbol RankedHistoryChild.Λ
    RankedHistoryLabel RankedHistoryChild.σ RankedHistoryRegister where
  writeSymbol := rankedHistoryWire
  readSymbol := Sum.getRight?
  writeLabel := .query
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rankedHistoryMove (source destination : Fin 17) (apart : source ≠ destination)
    (delimiter : Option RankedHistorySymbol) (inserted : List RankedHistorySymbol)
    (part : RankedHistoryMove) (after : RankedHistoryLabel) :
    StackPrefixMove (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := some after
  initial := rankedHistoryInitial
  record := rankedHistoryRegister
  read := Prod.fst
  read_record _ := rfl

private def rankedHistoryTransfer : RankedHistoryMove →
    StackPrefixMove (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister
  | .readTable => rankedHistoryMove 0 13 (by decide) (some rankedHistoryBoundary) [] .readTable .peek
  | .saveRanks => rankedHistoryMove 0 14 (by decide) (some rankedHistoryBoundary) [] .saveRanks (.move .feedRanks)
  | .feedRanks => rankedHistoryMove 14 12 (by decide) none [] .feedRanks (.query RankedHistoryChild.main)
  | .appendCapacity => rankedHistoryMove 12 15 (by decide) none [rankedHistoryWire none] .appendCapacity (.move .readDraw)
  | .readDraw => rankedHistoryMove 0 15 (by decide) (some rankedHistoryBoundary) [] .readDraw .endRow
  | .reverse => rankedHistoryMove 15 16 (by decide) none [] .reverse .finish

private def rankedHistoryCopy : StackWordCopy (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister where
  source := 13
  scratch := 14
  destination := 12
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some (.move .saveRanks)
  initial := rankedHistoryInitial
  record := rankedHistoryRegister
  read := Prod.fst
  read_record _ := rfl

private def rankedHistoryProgram : RankedHistoryLabel → RankedHistoryCode
  | .move part => (rankedHistoryTransfer part).code
  | .peek => rankedHistoryPop 0 (branch (fun r => r.1.isSome)
      (push 0 (fun r => r.1.getD rankedHistoryBoundary) (rankedHistoryNext .copy))
      (rankedHistoryNext .erase))
  | .copy => rankedHistoryCopy.scanCode
  | .restore => rankedHistoryCopy.restorePart.code
  | .query label => StackIndexEmbedding.statement rankedHistorySlots
      (rankedHistoryTag.returningStatement .take (RankedHistoryChild.m label))
  | .take => rankedHistoryPop 12 (rankedHistoryNext (.move .appendCapacity))
  | .endRow => push 15 (fun _ => rankedHistoryBoundary) (rankedHistoryNext .peek)
  | .erase => rankedHistoryPop 13 (branch (fun r => r.1.isSome)
      (rankedHistoryNext .erase) (rankedHistoryNext (.move .reverse)))
  | .finish => halt

/-- Reuse one counted table for an entire native batch of ranked history draws. -/
abbrev steinerUnaryRankedHistoryRowsMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 16
  Γ _ := RankedHistorySymbol
  Λ := RankedHistoryLabel
  σ := RankedHistoryRegister
  m := rankedHistoryProgram
  main := .move .readTable
  initialState := rankedHistoryInitial

private def rankedHistoryTapes (live child table scratch reversed output : List RankedHistorySymbol) :
    Fin 17 → List RankedHistorySymbol :=
  ![live,[],[],[],[],[],[],[],[],[],[],[],child,table,scratch,reversed,output]

private def rankedHistoryCfg (label : Option RankedHistoryLabel) (tapes : Fin 17 → List RankedHistorySymbol) :
    steinerUnaryRankedHistoryRowsMachine.Cfg := ⟨label,rankedHistoryInitial,tapes⟩

private abbrev RankedHistoryRun (a b : steinerUnaryRankedHistoryRowsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryRankedHistoryRowsMachine.step a (some b) clock

private def rankedHistoryOne {a b : steinerUnaryRankedHistoryRowsMachine.Cfg}
    (move : steinerUnaryRankedHistoryRowsMachine.step a = some b) : RankedHistoryRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def rankedHistoryThen {a b c : steinerUnaryRankedHistoryRowsMachine.Cfg} {x y : ℕ}
    (first : RankedHistoryRun a b x) (second : RankedHistoryRun b c y) : RankedHistoryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def rankedHistorySplit
    (part : StackPrefixMove (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister)
    (on : rankedHistoryProgram part.again = part.code) (word remainder : List RankedHistorySymbol)
    (before after : Fin 17 → List RankedHistorySymbol)
    (input : before part.source = word++rankedHistoryBoundary::remainder)
    (clean : rankedHistoryBoundary ∉ word) (boundary : part.delimiter = some rankedHistoryBoundary)
    (shape : part.afterTapes word (rankedHistoryBoundary::remainder) before = after) (initial : part.initial = rankedHistoryInitial) :
    RankedHistoryRun (rankedHistoryCfg (some part.again) before) (rankedHistoryCfg part.after after) (word.length+1) := by
  have allowed (symbol : RankedHistorySymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    have distinct : symbol ≠ rankedHistoryBoundary := fun same => clean (same ▸ member)
    simp only [StackPrefixMove.accept,boundary,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact distinct
  have stop : part.accept (rankedHistoryBoundary::remainder).head? = false := by
    simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := rankedHistoryProgram) on word (rankedHistoryBoundary::remainder) before input allowed stop
  rw [shape,initial] at run
  exact run

private def rankedHistoryMoveAll
    (part : StackPrefixMove (Fin 17) RankedHistorySymbol RankedHistoryLabel RankedHistoryRegister)
    (on : rankedHistoryProgram part.again = part.code) (word : List RankedHistorySymbol)
    (before after : Fin 17 → List RankedHistorySymbol) (input : before part.source = word)
    (boundary : part.delimiter = none) (shape : part.afterTapes word [] before = after) (initial : part.initial = rankedHistoryInitial) :
    RankedHistoryRun (rankedHistoryCfg (some part.again) before) (rankedHistoryCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := rankedHistoryProgram) on word before input boundary
  rw [shape,initial] at run
  exact run

private def rankedHistoryTable (cells : List (List Bool)) (size : ℕ) : List RankedHistorySymbol :=
  (encodeSteinerUnaryCountedCapacityCells cells size).map rankedHistoryWire

private def rankedHistoryStartRun (cells : List (List Bool)) (size : ℕ) (requests : List SteinerRankedHistoryDraw) :
    let table := rankedHistoryTable cells size
    let stream := encodeSteinerUnaryRankedHistoryDraws requests
    RankedHistoryRun
      (rankedHistoryCfg (some (.move .readTable)) (rankedHistoryTapes (table++rankedHistoryBoundary::stream) [] [] [] [] []))
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes stream [] table.reverse [] [] [])) (table.length+1) := by
  let table := rankedHistoryTable cells size
  let stream := encodeSteinerUnaryRankedHistoryDraws requests
  let before := rankedHistoryTapes (table++rankedHistoryBoundary::stream) [] [] [] [] []
  let after := rankedHistoryTapes stream [] table.reverse [] [] []
  let part := rankedHistoryTransfer .readTable
  have shape : part.afterTapes table (rankedHistoryBoundary::stream) before = after := by
    change Function.update (Function.update before (13 : Fin 17) ([]++table.reverse++before 13)) 0 stream = _
    have vacant : before 13 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  exact rankedHistorySplit part rfl table stream before after rfl (rankedHistoryWire_clean _) rfl shape rfl

private def rankedHistoryPeekRun (first : RankedHistorySymbol) (rest table accumulated : List RankedHistorySymbol) :
    RankedHistoryRun (rankedHistoryCfg (some .peek) (rankedHistoryTapes (first::rest) [] table [] accumulated []))
      (rankedHistoryCfg (some .copy) (rankedHistoryTapes (first::rest) [] table [] accumulated [])) 1 := by
  apply rankedHistoryOne
  change some (TM2.stepAux (rankedHistoryProgram .peek) rankedHistoryInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some RankedHistoryLabel.copy) rankedHistoryInitial)
  funext slot
  fin_cases slot <;> rfl

private def rankedHistoryReady (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw)
    (rest accumulated : List RankedHistorySymbol) :
    let table := rankedHistoryTable cells size
    let ranks := (rankedHistoryRanks request).map rankedHistoryWire
    let draws := rankedHistoryBits request.draw++rankedHistoryBoundary::rest
    let packed := (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).map rankedHistoryWire
    RankedHistoryRun
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes (ranks++rankedHistoryBoundary::draws) [] table.reverse [] accumulated []))
      (rankedHistoryCfg (some (.query RankedHistoryChild.main))
        (rankedHistoryTapes draws packed table.reverse [] accumulated []))
      (2*table.length+2*ranks.length+5) := by
  let table := rankedHistoryTable cells size
  let ranks := (rankedHistoryRanks request).map rankedHistoryWire
  let draws := rankedHistoryBits request.draw++rankedHistoryBoundary::rest
  let live := ranks++rankedHistoryBoundary::draws
  let packed := (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).map rankedHistoryWire
  let before := rankedHistoryTapes live [] table.reverse [] accumulated []
  let copied := rankedHistoryTapes live table table.reverse [] accumulated []
  let saved := rankedHistoryTapes draws table table.reverse ranks.reverse accumulated []
  let ready := rankedHistoryTapes draws packed table.reverse [] accumulated []
  have peek : RankedHistoryRun (rankedHistoryCfg (some .peek) before) (rankedHistoryCfg (some .copy) before) 1 := by
    have nonempty : live ≠ [] := by simp [live]
    cases form : live with
    | nil => contradiction
    | cons first rest =>
      unfold before
      rw [form]
      exact rankedHistoryPeekRun first rest table.reverse accumulated
  have copyShape : Function.update before (12 : Fin 17) (table.reverse.reverse++before 12) = copied := by
    have vacant : before 12 = [] := rfl
    rw [vacant,List.reverse_reverse,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have copy := rankedHistoryCopy.run (host := rankedHistoryProgram) rfl rfl table.reverse before rfl rfl
  change RankedHistoryRun (rankedHistoryCfg (some .copy) before)
    (rankedHistoryCfg (some (.move .saveRanks)) (Function.update before 12 (table.reverse.reverse++before 12)))
    (2*table.reverse.length+2) at copy
  rw [copyShape,List.length_reverse] at copy
  let save := rankedHistoryTransfer .saveRanks
  have saveShape : save.afterTapes ranks (rankedHistoryBoundary::draws) copied = saved := by
    change Function.update (Function.update copied (14 : Fin 17) ([]++ranks.reverse++copied 14)) 0 draws = _
    have vacant : copied 14 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  let feed := rankedHistoryTransfer .feedRanks
  have packedShape : packed = ranks++table := by
    change (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).map rankedHistoryWire = _
    rw [rankedHistoryFrame,List.map_append]
    rfl
  have feedShape : feed.afterTapes ranks.reverse [] saved = ready := by
    change Function.update (Function.update saved (12 : Fin 17) ([]++ranks.reverse.reverse++saved 12)) 14 [] = _
    have there : saved 12 = table := rfl
    rw [there,List.nil_append,List.reverse_reverse,← packedShape]
    funext slot
    fin_cases slot <;> rfl
  have split := rankedHistorySplit save rfl ranks draws copied saved rfl (rankedHistoryWire_clean _) rfl saveShape rfl
  have restore := rankedHistoryMoveAll feed rfl ranks.reverse saved ready rfl rfl feedShape rfl
  have run := rankedHistoryThen (rankedHistoryThen (rankedHistoryThen peek copy) split) restore
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(2*table.length+2)+(ranks.length+1)+(ranks.reverse.length+1) ≤ 2*table.length+2*ranks.length+5
  rw [List.length_reverse]
  omega

private noncomputable def rankedHistoryQueryRun (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw)
    (stream accumulated : List RankedHistorySymbol) :
    let table := (rankedHistoryTable cells size).reverse
    let raw := encodeSteinerUnaryCountedCapacityRead cells size request.row request.column
    let reply := steinerUnaryCountedCapacityReadAnswer cells size request.row request.column
    RankedHistoryRun
      (rankedHistoryCfg (some (.query RankedHistoryChild.main))
        (rankedHistoryTapes stream (raw.map rankedHistoryWire) table [] accumulated []))
      (rankedHistoryCfg (some .take) (rankedHistoryTapes stream (reply.map rankedHistoryWire) table [] accumulated []))
      (steinerUnaryCountedCapacityReadClock.eval raw.length) := by
  let table := (rankedHistoryTable cells size).reverse
  let raw := encodeSteinerUnaryCountedCapacityRead cells size request.row request.column
  let reply := steinerUnaryCountedCapacityReadAnswer cells size request.row request.column
  let passive := rankedHistoryTapes stream [] table [] accumulated []
  have vacant (port : Fin 12) : passive (rankedHistorySlots port) = [] := by
    fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankedHistorySlots rankedHistoryTag
    .take passive vacant (initList RankedHistoryChild raw) 0 raw (.query RankedHistoryChild.main)
    rankedHistoryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankedHistorySlots rankedHistoryTag
    .take passive vacant (haltList RankedHistoryChild reply) 0 reply .take
    rankedHistoryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rankedHistorySlots rankedHistoryTag .take passive
    (base := RankedHistoryChild.m) (host := rankedHistoryProgram) (fun _ => rfl)
    (steinerUnaryCountedCapacityReadMachine_run cells size request.row request.column)
  rw [first,last] at run
  have feed : Function.update passive (rankedHistorySlots (0 : Fin 12)) (raw.map rankedHistoryTag.writeSymbol) =
      rankedHistoryTapes stream (raw.map rankedHistoryWire) table [] accumulated [] := by
    funext slot
    fin_cases slot <;> rfl
  have read : Function.update passive (rankedHistorySlots (0 : Fin 12)) (reply.map rankedHistoryTag.writeSymbol) =
      rankedHistoryTapes stream (reply.map rankedHistoryWire) table [] accumulated [] := by
    funext slot
    fin_cases slot <;> rfl
  rw [feed,read] at run
  exact run

private def rankedHistoryRow (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) :
    List RankedHistorySymbol :=
  rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)++rankedHistoryWire none::
    (rankedHistoryBits request.draw++[rankedHistoryBoundary])

private theorem rankedHistoryAnswer_append (cells : List (List Bool)) (size : ℕ)
    (first : SteinerRankedHistoryDraw) (rest : List SteinerRankedHistoryDraw) :
    steinerUnaryRankedHistoryRowsAnswer cells size (first::rest) =
      rankedHistoryRow cells size first++steinerUnaryRankedHistoryRowsAnswer cells size rest := by
  rw [rankedHistoryAnswer_cons]
  simp only [rankedHistoryRow,List.append_assoc,List.cons_append,List.nil_append]

private def rankedHistoryAppendRun (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw)
    (rest accumulated : List RankedHistorySymbol) :
    let table := (rankedHistoryTable cells size).reverse
    let draw := rankedHistoryBits request.draw
    let reply := steinerUnaryCountedCapacityReadAnswer cells size request.row request.column
    let cap := rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)
    RankedHistoryRun
      (rankedHistoryCfg (some .take) (rankedHistoryTapes (draw++rankedHistoryBoundary::rest) (reply.map rankedHistoryWire)
        table [] accumulated []))
      (rankedHistoryCfg (some .peek)
        (rankedHistoryTapes rest [] table [] ((rankedHistoryRow cells size request).reverse++accumulated) []))
      (cap.length+draw.length+4) := by
  let table := (rankedHistoryTable cells size).reverse
  let draw := rankedHistoryBits request.draw
  let reply := steinerUnaryCountedCapacityReadAnswer cells size request.row request.column
  let cap := rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)
  let live := draw++rankedHistoryBoundary::rest
  let before := rankedHistoryTapes live (reply.map rankedHistoryWire) table [] accumulated []
  let taken := rankedHistoryTapes live cap table [] accumulated []
  let copied := rankedHistoryTapes live [] table [] (rankedHistoryWire none::(cap.reverse++accumulated)) []
  let reversed := draw.reverse++(rankedHistoryWire none::(cap.reverse++accumulated))
  let drawn := rankedHistoryTapes rest [] table [] reversed []
  have take : RankedHistoryRun (rankedHistoryCfg (some .take) before)
      (rankedHistoryCfg (some (.move .appendCapacity)) taken) 1 := by
    apply rankedHistoryOne
    change some (TM2.stepAux (rankedHistoryProgram .take) rankedHistoryInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RankedHistoryLabel.move .appendCapacity)) rankedHistoryInitial)
    change Function.update before (12 : Fin 17) (reply.map rankedHistoryWire).tail = taken
    rw [rankedHistoryReply]
    funext slot
    fin_cases slot <;> rfl
  let append := rankedHistoryTransfer .appendCapacity
  have appendShape : append.afterTapes cap [] taken = copied := by
    change Function.update (Function.update taken (15 : Fin 17) ([rankedHistoryWire none]++cap.reverse++taken 15)) 12 [] = _
    have there : taken 15 = accumulated := rfl
    rw [there,List.append_assoc,List.singleton_append]
    funext slot
    fin_cases slot <;> rfl
  let next := rankedHistoryTransfer .readDraw
  have drawShape : next.afterTapes draw (rankedHistoryBoundary::rest) copied = drawn := by
    change Function.update (Function.update copied (15 : Fin 17) ([]++draw.reverse++copied 15)) 0 rest = _
    have there : copied 15 = rankedHistoryWire none::(cap.reverse++accumulated) := rfl
    rw [there,List.nil_append]
    funext slot
    fin_cases slot <;> rfl
  have endRow : RankedHistoryRun (rankedHistoryCfg (some .endRow) drawn)
      (rankedHistoryCfg (some .peek)
        (rankedHistoryTapes rest [] table [] ((rankedHistoryRow cells size request).reverse++accumulated) [])) 1 := by
    apply rankedHistoryOne
    change some (TM2.stepAux (rankedHistoryProgram .endRow) rankedHistoryInitial drawn) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some RankedHistoryLabel.peek) rankedHistoryInitial)
    have shape : (rankedHistoryRow cells size request).reverse++accumulated = rankedHistoryBoundary::reversed := by
      simp only [rankedHistoryRow,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append]
      rfl
    rw [shape]
    funext slot
    fin_cases slot <;> rfl
  have absorb := rankedHistoryMoveAll append rfl cap taken copied rfl rfl appendShape rfl
  have keep := rankedHistorySplit next rfl draw rest copied drawn rfl (rankedHistoryWire_clean _) rfl drawShape rfl
  have run := rankedHistoryThen (rankedHistoryThen (rankedHistoryThen take absorb) keep) endRow
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(cap.length+1)+(draw.length+1)+1 ≤ cap.length+draw.length+4
  omega

private theorem rankedHistoryQueryLength (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) :
    (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).length =
      (rankedHistoryRanks request).length+(rankedHistoryTable cells size).length := by
  rw [rankedHistoryFrame]
  simp only [rankedHistoryTable,List.length_map,List.length_append]

private theorem rankedHistoryCapacityLength (cells : List (List Bool)) (size : ℕ) (request : SteinerRankedHistoryDraw) :
    (rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)).length ≤
      (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).length := by
  rw [← rankedHistoryReply,List.length_tail,List.length_map]
  exact (Nat.sub_le ..).trans (steinerUnaryCountedCapacityReadAnswer_length_le cells size request.row request.column)

private theorem rankedHistoryPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private noncomputable def rankedHistoryRowRun (cells : List (List Bool)) (size limit : ℕ)
    (request : SteinerRankedHistoryDraw) (rest accumulated : List RankedHistorySymbol)
    (fits : (rankedHistoryTable cells size).length+((rankedHistoryRanks request).map rankedHistoryWire).length+
      (rankedHistoryBits request.draw).length ≤ limit) :
    let table := rankedHistoryTable cells size
    let ranks := (rankedHistoryRanks request).map rankedHistoryWire
    let draw := rankedHistoryBits request.draw
    let record := ranks++rankedHistoryBoundary::(draw++rankedHistoryBoundary::rest)
    RankedHistoryRun
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes record [] table.reverse [] accumulated []))
      (rankedHistoryCfg (some .peek)
        (rankedHistoryTapes rest [] table.reverse [] ((rankedHistoryRow cells size request).reverse++accumulated) []))
      (steinerUnaryCountedCapacityReadClock.eval limit+6*limit+10) := by
  let table := rankedHistoryTable cells size
  let ranks := (rankedHistoryRanks request).map rankedHistoryWire
  let draw := rankedHistoryBits request.draw
  let raw := encodeSteinerUnaryCountedCapacityRead cells size request.row request.column
  let cap := rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)
  change table.length+ranks.length+draw.length ≤ limit at fits
  have queryLength : raw.length = ranks.length+table.length := by
    change raw.length = ((rankedHistoryRanks request).map rankedHistoryWire).length+table.length
    rw [List.length_map]
    exact rankedHistoryQueryLength cells size request
  have capFits : cap.length ≤ raw.length := rankedHistoryCapacityLength cells size request
  have queryFits : raw.length ≤ limit := by omega
  have queryTime := rankedHistoryPolyMono steinerUnaryCountedCapacityReadClock queryFits
  change steinerUnaryCountedCapacityReadClock.eval raw.length ≤ steinerUnaryCountedCapacityReadClock.eval limit at queryTime
  have pack := rankedHistoryReady cells size request rest accumulated
  have query := rankedHistoryQueryRun cells size request (draw++rankedHistoryBoundary::rest) accumulated
  have append := rankedHistoryAppendRun cells size request rest accumulated
  have run := rankedHistoryThen (rankedHistoryThen pack query) append
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*table.length+2*ranks.length+5+steinerUnaryCountedCapacityReadClock.eval raw.length+
    (cap.length+draw.length+4) ≤ steinerUnaryCountedCapacityReadClock.eval limit+6*limit+10
  omega

private theorem rankedHistoryRequestLength (request : SteinerRankedHistoryDraw) (rest : List SteinerRankedHistoryDraw) :
    (encodeSteinerUnaryRankedHistoryDraws (request::rest)).length =
      ((rankedHistoryRanks request).map rankedHistoryWire).length+(rankedHistoryBits request.draw).length+
        (encodeSteinerUnaryRankedHistoryDraws rest).length+2 := by
  rw [rankedHistoryRequests_cons]
  simp only [List.length_append,List.length_cons]
  omega

private theorem rankedHistoryRequestCount_le (requests : List SteinerRankedHistoryDraw) :
    requests.length ≤ (encodeSteinerUnaryRankedHistoryDraws requests).length := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
    rw [rankedHistoryRequestLength,List.length_cons]
    omega

private noncomputable def rankedHistoryRowsRun (cells : List (List Bool)) (size limit : ℕ)
    (requests : List SteinerRankedHistoryDraw) (accumulated : List RankedHistorySymbol)
    (fits : (rankedHistoryTable cells size).length+(encodeSteinerUnaryRankedHistoryDraws requests).length ≤ limit) :
    let table := (rankedHistoryTable cells size).reverse
    let stream := encodeSteinerUnaryRankedHistoryDraws requests
    let output := steinerUnaryRankedHistoryRowsAnswer cells size requests
    RankedHistoryRun (rankedHistoryCfg (some .peek) (rankedHistoryTapes stream [] table [] accumulated []))
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table [] (output.reverse++accumulated) []))
      (requests.length*(steinerUnaryCountedCapacityReadClock.eval limit+6*limit+10)) := by
  let table := rankedHistoryTable cells size
  let clock := steinerUnaryCountedCapacityReadClock.eval limit+6*limit+10
  induction requests generalizing accumulated with
  | nil =>
    change RankedHistoryRun (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table.reverse [] accumulated []))
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table.reverse [] accumulated [])) (0*clock)
    rw [Nat.zero_mul]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons request rest ih =>
    let stream := encodeSteinerUnaryRankedHistoryDraws rest
    let ranks := (rankedHistoryRanks request).map rankedHistoryWire
    let draw := rankedHistoryBits request.draw
    let row := rankedHistoryRow cells size request
    have appendLength : (encodeSteinerUnaryRankedHistoryDraws (request::rest)).length =
        ranks.length+draw.length+stream.length+2 := rankedHistoryRequestLength request rest
    change table.length+(encodeSteinerUnaryRankedHistoryDraws (request::rest)).length ≤ limit at fits
    rw [appendLength] at fits
    have headFits : table.length+ranks.length+draw.length ≤ limit := by omega
    have tailFits : table.length+stream.length ≤ limit := by omega
    have first := rankedHistoryRowRun cells size limit request stream accumulated headFits
    have later := ih (row.reverse++accumulated) tailFits
    have run := rankedHistoryThen first later
    change RankedHistoryRun
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes (encodeSteinerUnaryRankedHistoryDraws (request::rest))
        [] table.reverse [] accumulated []))
      (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table.reverse []
        ((steinerUnaryRankedHistoryRowsAnswer cells size (request::rest)).reverse++accumulated) []))
      ((request::rest).length*clock)
    rw [rankedHistoryRequests_cons,rankedHistoryAnswer_append,List.reverse_append,List.append_assoc]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change clock+rest.length*clock ≤ (rest.length+1)*clock
    rw [Nat.add_mul,Nat.one_mul]
    omega

private def rankedHistoryEraseRun (table accumulated : List RankedHistorySymbol) :
    RankedHistoryRun (rankedHistoryCfg (some .erase) (rankedHistoryTapes [] [] table [] accumulated []))
      (rankedHistoryCfg (some (.move .reverse)) (rankedHistoryTapes [] [] [] [] accumulated [])) (table.length+1) := by
  induction table with
  | nil =>
    apply rankedHistoryOne
    change some (TM2.stepAux (rankedHistoryProgram .erase) rankedHistoryInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RankedHistoryLabel.move .reverse)) rankedHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  | cons first rest ih =>
    have remove : RankedHistoryRun
        (rankedHistoryCfg (some .erase) (rankedHistoryTapes [] [] (first::rest) [] accumulated []))
        (rankedHistoryCfg (some .erase) (rankedHistoryTapes [] [] rest [] accumulated [])) 1 := by
      apply rankedHistoryOne
      change some (TM2.stepAux (rankedHistoryProgram .erase) rankedHistoryInitial _) = _
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some RankedHistoryLabel.erase) rankedHistoryInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := rankedHistoryThen remove ih
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_cons]
    omega

private def rankedHistoryFinishRun (table output : List RankedHistorySymbol) :
    RankedHistoryRun (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table [] output.reverse []))
      (haltList steinerUnaryRankedHistoryRowsMachine output) (table.length+output.length+4) := by
  let before := rankedHistoryTapes [] [] table [] output.reverse []
  let reversing := rankedHistoryTapes [] [] [] [] output.reverse []
  let finished := rankedHistoryTapes [] [] [] [] [] output
  let part := rankedHistoryTransfer .reverse
  have peek : RankedHistoryRun (rankedHistoryCfg (some .peek) before) (rankedHistoryCfg (some .erase) before) 1 := by
    apply rankedHistoryOne
    change some (TM2.stepAux (rankedHistoryProgram .peek) rankedHistoryInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some RankedHistoryLabel.erase) rankedHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  have shape : part.afterTapes output.reverse [] reversing = finished := by
    change Function.update (Function.update reversing (16 : Fin 17) ([]++output.reverse.reverse++reversing 16)) 15 [] = _
    have vacant : reversing 16 = [] := rfl
    rw [vacant,List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have erase := rankedHistoryEraseRun table output.reverse
  have reverse := rankedHistoryMoveAll part rfl output.reverse reversing finished rfl rfl shape rfl
  have finish : RankedHistoryRun (rankedHistoryCfg (some .finish) finished)
      (haltList steinerUnaryRankedHistoryRowsMachine output) 1 := by
    apply rankedHistoryOne
    change some (TM2.stepAux (rankedHistoryProgram .finish) rankedHistoryInitial finished) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none rankedHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  have run := rankedHistoryThen (rankedHistoryThen (rankedHistoryThen peek erase) reverse) finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(table.length+1)+(output.reverse.length+1)+1 ≤ table.length+output.length+4
  rw [List.length_reverse]
  omega

private theorem rankedHistoryOutputLength (cells : List (List Bool)) (size limit : ℕ)
    (requests : List SteinerRankedHistoryDraw)
    (fits : (rankedHistoryTable cells size).length+(encodeSteinerUnaryRankedHistoryDraws requests).length ≤ limit) :
    (steinerUnaryRankedHistoryRowsAnswer cells size requests).length ≤ requests.length*(2*limit+2) := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons request rest ih =>
    let table := rankedHistoryTable cells size
    let ranks := (rankedHistoryRanks request).map rankedHistoryWire
    let draw := rankedHistoryBits request.draw
    let cap := rankedHistoryBits (steinerRankedHistoryCapacityWord cells size request)
    let stream := encodeSteinerUnaryRankedHistoryDraws rest
    let tail := steinerUnaryRankedHistoryRowsAnswer cells size rest
    have count : (encodeSteinerUnaryRankedHistoryDraws (request::rest)).length =
        ranks.length+draw.length+stream.length+2 := rankedHistoryRequestLength request rest
    change table.length+(encodeSteinerUnaryRankedHistoryDraws (request::rest)).length ≤ limit at fits
    rw [count] at fits
    have query : (encodeSteinerUnaryCountedCapacityRead cells size request.row request.column).length =
        ranks.length+table.length := by
      change _ = ((rankedHistoryRanks request).map rankedHistoryWire).length+_
      rw [List.length_map]
      exact rankedHistoryQueryLength cells size request
    have capLength : cap.length ≤ ranks.length+table.length := (rankedHistoryCapacityLength cells size request).trans_eq query
    have tailFits : table.length+stream.length ≤ limit := by omega
    have tailLength : tail.length ≤ rest.length*(2*limit+2) := ih tailFits
    rw [rankedHistoryAnswer_cons]
    simp only [List.length_append,List.length_cons]
    change cap.length+(draw.length+(tail.length+1)+1) ≤ (rest.length+1)*(2*limit+2)
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem rankedHistoryInputLength (cells : List (List Bool)) (size : ℕ) (requests : List SteinerRankedHistoryDraw) :
    (encodeSteinerUnaryRankedHistoryRows cells size requests).length =
      (rankedHistoryTable cells size).length+(encodeSteinerUnaryRankedHistoryDraws requests).length+1 := by
  change (rankedHistoryTable cells size++rankedHistoryBoundary::encodeSteinerUnaryRankedHistoryDraws requests).length = _
  simp only [List.length_append,List.length_cons]
  omega

/-- Frame bound for the row stream when used as the input to the history loop. -/
noncomputable def steinerUnaryRankedHistoryRowsFrame : Polynomial ℕ :=
  Polynomial.X*(Polynomial.C 2*Polynomial.X+Polynomial.C 2)

theorem steinerUnaryRankedHistoryRowsAnswer_length_le (cells : List (List Bool)) (size : ℕ)
    (requests : List SteinerRankedHistoryDraw) :
    (steinerUnaryRankedHistoryRowsAnswer cells size requests).length ≤
      steinerUnaryRankedHistoryRowsFrame.eval (encodeSteinerUnaryRankedHistoryRows cells size requests).length := by
  let X := (encodeSteinerUnaryRankedHistoryRows cells size requests).length
  have shape : X = (rankedHistoryTable cells size).length+(encodeSteinerUnaryRankedHistoryDraws requests).length+1 :=
    rankedHistoryInputLength cells size requests
  have fits : (rankedHistoryTable cells size).length+(encodeSteinerUnaryRankedHistoryDraws requests).length ≤ X := by omega
  have count : requests.length ≤ X := (rankedHistoryRequestCount_le requests).trans (by omega)
  have result := rankedHistoryOutputLength cells size X requests fits
  change _ ≤ steinerUnaryRankedHistoryRowsFrame.eval X
  simp only [steinerUnaryRankedHistoryRowsFrame,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  exact result.trans (Nat.mul_le_mul_right _ count)

/-- One polynomial accounts for copying, querying, and restoring the ordered row stream. -/
noncomputable def steinerUnaryRankedHistoryRowsClock : Polynomial ℕ :=
  Polynomial.X*(steinerUnaryCountedCapacityReadClock+Polynomial.C 8*Polynomial.X+Polynomial.C 12)+
    Polynomial.C 2*Polynomial.X+Polynomial.C 5

/-- Archive a single table and natively emit every requested capacity-and-draw record. -/
noncomputable def steinerUnaryRankedHistoryRowsMachine_run (cells : List (List Bool)) (size : ℕ)
    (requests : List SteinerRankedHistoryDraw) :
    let input := encodeSteinerUnaryRankedHistoryRows cells size requests
    TM2OutputsInTime steinerUnaryRankedHistoryRowsMachine input
      (some (steinerUnaryRankedHistoryRowsAnswer cells size requests)) (steinerUnaryRankedHistoryRowsClock.eval input.length) := by
  let input := encodeSteinerUnaryRankedHistoryRows cells size requests
  let table := rankedHistoryTable cells size
  let output := steinerUnaryRankedHistoryRowsAnswer cells size requests
  let X := input.length
  have length : X = table.length+(encodeSteinerUnaryRankedHistoryDraws requests).length+1 :=
    rankedHistoryInputLength cells size requests
  have fits : table.length+(encodeSteinerUnaryRankedHistoryDraws requests).length ≤ X := by omega
  have count : requests.length ≤ X := (rankedHistoryRequestCount_le requests).trans (by omega)
  have start := rankedHistoryStartRun cells size requests
  have rows := rankedHistoryRowsRun cells size X requests [] fits
  change RankedHistoryRun (rankedHistoryCfg (some .peek)
    (rankedHistoryTapes (encodeSteinerUnaryRankedHistoryDraws requests) [] table.reverse [] [] []))
    (rankedHistoryCfg (some .peek) (rankedHistoryTapes [] [] table.reverse [] (output.reverse++[]) [])) _ at rows
  rw [List.append_nil] at rows
  have finish := rankedHistoryFinishRun table.reverse output
  have run := rankedHistoryThen (rankedHistoryThen start rows) finish
  have initial : initList steinerUnaryRankedHistoryRowsMachine input =
      rankedHistoryCfg (some (.move .readTable)) (rankedHistoryTapes input [] [] [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some (RankedHistoryLabel.move .readTable)) rankedHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryRankedHistoryRowsMachine input) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change table.length+1+requests.length*(steinerUnaryCountedCapacityReadClock.eval X+6*X+10)+
    (table.reverse.length+output.length+4) ≤ steinerUnaryRankedHistoryRowsClock.eval X
  rw [List.length_reverse]
  simp only [steinerUnaryRankedHistoryRowsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  have batch := Nat.mul_le_mul_right (steinerUnaryCountedCapacityReadClock.eval X+6*X+10) count
  have frame := rankedHistoryOutputLength cells size X requests fits
  have frame' := frame.trans (Nat.mul_le_mul_right (2*X+2) count)
  change output.length ≤ X*(2*X+2) at frame'
  calc
    _ ≤ X*(steinerUnaryCountedCapacityReadClock.eval X+6*X+10)+X*(2*X+2)+2*X+5 := by omega
    _ = _ := by ring

noncomputable def steinerUnaryRankedHistoryRowsMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ × List SteinerRankedHistoryDraw =>
        encodeSteinerUnaryRankedHistoryRows input.1 input.2.1 input.2.2)
      id (fun input => steinerUnaryRankedHistoryRowsAnswer input.1 input.2.1 input.2.2) where
  tm := steinerUnaryRankedHistoryRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryRankedHistoryRowsClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryRankedHistoryRowsMachine_run input.1 input.2.1 input.2.2

/-- The canonical source and target ranks for each prefix, together with that prefix's draw. -/
def steinerForestOriginalRankedDraws {n : ℕ} (h : ℕ) (root : Fin n) (side : Bool)
    (node : HeightNode (Fin n) h) (draw : HeightNode (Fin n) h → List Bool) : List SteinerRankedHistoryDraw :=
  (List.range node.val.length).map fun index =>
    let point := steinerHeightNodePrefix node (index+1)
    let labels := steinerForestNetworkIndex n h
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy (heightForestLegArc root side point))
    ⟨key.1.val,key.2.val,draw point⟩

/-- On the actual capacity table and canonical ranked draws, the produced rows are the original history. -/
theorem steinerRankedHistoryRows_original {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) (draw : HeightNode (Fin n) h → List Bool) :
    steinerRankedHistoryRows (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
      (steinerForestNetworkSize n h) (steinerForestOriginalRankedDraws h root side node draw) =
      steinerForestHistoryBitRows node (steinerForestOriginalLegCapacityWord h graph arrivals root side) draw := by
  rw [steinerRankedHistoryRows,steinerForestOriginalRankedDraws,List.map_map]
  rfl

end OnlineReachabilityPreservers
