import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestAncestorAddresses
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryPowerMachine

/-! Advance a prefix rank using the native count of its remaining label block. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The operands for a single extension of a bounded history. -/
structure SteinerHistoryRankAdvanceInput where
  remaining : ℕ
  vertices : ℕ
  parent : ℕ
  label : ℕ
  deriving DecidableEq

private abbrev HistoryRankAdvanceSymbol := Option Bool
private abbrev historyRankAdvanceTallies (size : ℕ) : List HistoryRankAdvanceSymbol := List.replicate size (some true)

private def historyRankAdvanceCountInput (input : SteinerHistoryRankAdvanceInput) : List Bool :=
  encodeSteinerUnaryPowerInput input.remaining input.vertices

/-- The native block-count word precedes the unary parent rank and new label. -/
def encodeSteinerUnaryHistoryRankAdvance (input : SteinerHistoryRankAdvanceInput) : List (Option Bool) :=
  (historyRankAdvanceCountInput input).map some++none::
    (historyRankAdvanceTallies input.parent++none::historyRankAdvanceTallies input.label)

/-- The running rank increases by one and the label's remaining block offset. -/
def steinerHistoryRankAdvance (input : SteinerHistoryRankAdvanceInput) : ℕ :=
  input.parent+input.label*heightLexBlockCount input.vertices input.remaining+1

def steinerUnaryHistoryRankAdvanceAnswer (input : SteinerHistoryRankAdvanceInput) : List (Option Bool) :=
  historyRankAdvanceTallies (steinerHistoryRankAdvance input)

theorem steinerHistoryRankAdvance_prefix {n h : ℕ} (node : HeightNode (Fin n) h)
    (depth : ℕ) (fits : depth < node.val.length) :
    let rank := heightNodeLexIndex (Equiv.refl (Fin n)) h
    steinerHistoryRankAdvance ⟨h-depth-1,n,(rank (steinerHeightNodePrefix node depth)).val,node.val[depth].val⟩ =
      (rank (steinerHeightNodePrefix node (depth+1))).val :=
  (steinerHistoryPrefixRank_succ (Equiv.refl (Fin n)) node depth fits).symm

private abbrev HistoryRankAdvanceCount := steinerUnaryHistoryCountMachine
private abbrev HistoryRankAdvanceProduct := steinerUnaryProductMachine
private instance : Fintype HistoryRankAdvanceCount.Λ := HistoryRankAdvanceCount.ΛFin
private instance : Fintype HistoryRankAdvanceCount.σ := HistoryRankAdvanceCount.σFin
private instance : Fintype HistoryRankAdvanceProduct.Λ := HistoryRankAdvanceProduct.ΛFin
private instance : Fintype HistoryRankAdvanceProduct.σ := HistoryRankAdvanceProduct.σFin

private inductive HistoryRankAdvanceMove where
  | saveCount | feedCount | feedBlock | saveParent | readLabel | merge
  deriving DecidableEq

private instance : Fintype HistoryRankAdvanceMove where
  elems := {.saveCount,.feedCount,.feedBlock,.saveParent,.readLabel,.merge}
  complete := by intro part; cases part <;> simp

private inductive HistoryRankAdvanceLabel where
  | move (part : HistoryRankAdvanceMove)
  | count (label : HistoryRankAdvanceCount.Λ) | stamp
  | product (label : HistoryRankAdvanceProduct.Λ) | increment
  deriving Fintype

private abbrev HistoryRankAdvanceRegister :=
  Option HistoryRankAdvanceSymbol × HistoryRankAdvanceCount.σ × HistoryRankAdvanceProduct.σ
private abbrev HistoryRankAdvanceCode := StackMachineTag.Program (Fin 11) HistoryRankAdvanceSymbol
  HistoryRankAdvanceLabel HistoryRankAdvanceRegister

private def historyRankAdvanceRegister (seen : Option HistoryRankAdvanceSymbol) : HistoryRankAdvanceRegister :=
  (seen,HistoryRankAdvanceCount.initialState,HistoryRankAdvanceProduct.initialState)

private def historyRankAdvanceInitial := historyRankAdvanceRegister none

private def historyRankAdvanceCountSlots : Fin 8 ↪ Fin 11 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 11) 8).toEmbedding

private def historyRankAdvanceProductSlots : Fin 5 ↪ Fin 11 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 11) 8).toEmbedding

private def historyRankAdvanceCountTag : StackMachineTag Bool HistoryRankAdvanceSymbol HistoryRankAdvanceCount.Λ
    HistoryRankAdvanceLabel HistoryRankAdvanceCount.σ HistoryRankAdvanceRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .count
  writeRegister state := (none,state,HistoryRankAdvanceProduct.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyRankAdvanceProductTag : StackMachineTag Bool HistoryRankAdvanceSymbol HistoryRankAdvanceProduct.Λ
    HistoryRankAdvanceLabel HistoryRankAdvanceProduct.σ HistoryRankAdvanceRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .product
  writeRegister state := (none,HistoryRankAdvanceCount.initialState,state)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyRankAdvanceMove (source destination : Fin 11) (apart : source ≠ destination)
    (delimiter : Option HistoryRankAdvanceSymbol) (inserted : List HistoryRankAdvanceSymbol)
    (part : HistoryRankAdvanceMove) (after : Option HistoryRankAdvanceLabel) :
    StackPrefixMove (Fin 11) HistoryRankAdvanceSymbol HistoryRankAdvanceLabel HistoryRankAdvanceRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := after
  initial := historyRankAdvanceInitial
  record := historyRankAdvanceRegister
  read := Prod.fst
  read_record _ := rfl

private def historyRankAdvanceTransfer : HistoryRankAdvanceMove →
    StackPrefixMove (Fin 11) HistoryRankAdvanceSymbol HistoryRankAdvanceLabel HistoryRankAdvanceRegister
  | .saveCount => historyRankAdvanceMove 0 9 (by decide) (some none) [] .saveCount (some (.move .feedCount))
  | .feedCount => historyRankAdvanceMove 9 8 (by decide) none [] .feedCount (some (.count HistoryRankAdvanceCount.main))
  | .feedBlock => historyRankAdvanceMove 4 8 (by decide) none [some false] .feedBlock (some (.move .saveParent))
  | .saveParent => historyRankAdvanceMove 0 10 (by decide) (some none) [] .saveParent (some (.move .readLabel))
  | .readLabel => historyRankAdvanceMove 0 8 (by decide) none [] .readLabel (some (.product HistoryRankAdvanceProduct.main))
  | .merge => historyRankAdvanceMove 4 10 (by decide) none [] .merge none

private def historyRankAdvanceProgram : HistoryRankAdvanceLabel → HistoryRankAdvanceCode
  | .move part => (historyRankAdvanceTransfer part).code
  | .count label => StackIndexEmbedding.statement historyRankAdvanceCountSlots
      (historyRankAdvanceCountTag.returningStatement .stamp (HistoryRankAdvanceCount.m label))
  | .stamp => push 8 (fun _ => some false) (goto fun _ => .move .feedBlock)
  | .product label => StackIndexEmbedding.statement historyRankAdvanceProductSlots
      (historyRankAdvanceProductTag.returningStatement .increment (HistoryRankAdvanceProduct.m label))
  | .increment => push 10 (fun _ => some true) (goto fun _ => .move .merge)

/-- One exact native history count and unary product advance the running prefix rank. -/
abbrev steinerUnaryHistoryRankAdvanceMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 10
  Γ _ := HistoryRankAdvanceSymbol
  Λ := HistoryRankAdvanceLabel
  σ := HistoryRankAdvanceRegister
  m := historyRankAdvanceProgram
  main := .move .saveCount
  initialState := historyRankAdvanceInitial

private def historyRankAdvanceTapes (live childResult childInput scratch rank : List HistoryRankAdvanceSymbol) :
    Fin 11 → List HistoryRankAdvanceSymbol :=
  ![live,[],[],[],childResult,[],[],[],childInput,scratch,rank]

private def historyRankAdvanceCfg (label : Option HistoryRankAdvanceLabel)
    (tapes : Fin 11 → List HistoryRankAdvanceSymbol) : steinerUnaryHistoryRankAdvanceMachine.Cfg :=
  ⟨label,historyRankAdvanceInitial,tapes⟩

private abbrev HistoryRankAdvanceRun (a b : steinerUnaryHistoryRankAdvanceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryHistoryRankAdvanceMachine.step a (some b) clock

private def historyRankAdvanceOne {a b : steinerUnaryHistoryRankAdvanceMachine.Cfg}
    (transition : steinerUnaryHistoryRankAdvanceMachine.step a = some b) : HistoryRankAdvanceRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def historyRankAdvanceThen {a b c : steinerUnaryHistoryRankAdvanceMachine.Cfg} {time next : ℕ}
    (first : HistoryRankAdvanceRun a b time) (second : HistoryRankAdvanceRun b c next) : HistoryRankAdvanceRun a c (time+next) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def historyRankAdvanceSplit
    (part : StackPrefixMove (Fin 11) HistoryRankAdvanceSymbol HistoryRankAdvanceLabel HistoryRankAdvanceRegister)
    (on : historyRankAdvanceProgram part.again = part.code) (word : List Bool) (suffix : List HistoryRankAdvanceSymbol)
    (before after : Fin 11 → List HistoryRankAdvanceSymbol)
    (input : before part.source = word.map some++none::suffix)
    (boundary : part.delimiter = some none) (shape : part.afterTapes (word.map some) (none::suffix) before = after)
    (initial : part.initial = historyRankAdvanceInitial) :
    HistoryRankAdvanceRun (historyRankAdvanceCfg (some part.again) before) (historyRankAdvanceCfg part.after after)
      ((word.map some).length+1) := by
  have allowed (letter : HistoryRankAdvanceSymbol) (member : letter ∈ word.map some) : part.accept (some letter) = true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp member
    simp [StackPrefixMove.accept,boundary]
  have stop : part.accept (none::suffix).head? = false := by simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := historyRankAdvanceProgram) on (word.map some) (none::suffix) before input allowed stop
  rw [shape,initial] at run
  exact run

private def historyRankAdvanceMoveAll
    (part : StackPrefixMove (Fin 11) HistoryRankAdvanceSymbol HistoryRankAdvanceLabel HistoryRankAdvanceRegister)
    (on : historyRankAdvanceProgram part.again = part.code) (word : List HistoryRankAdvanceSymbol)
    (before after : Fin 11 → List HistoryRankAdvanceSymbol) (input : before part.source = word)
    (boundary : part.delimiter = none) (shape : part.afterTapes word [] before = after)
    (initial : part.initial = historyRankAdvanceInitial) :
    HistoryRankAdvanceRun (historyRankAdvanceCfg (some part.again) before) (historyRankAdvanceCfg part.after after)
      (word.length+1) := by
  have run := part.runAll (host := historyRankAdvanceProgram) on word before input boundary
  rw [shape,initial] at run
  exact run

private def historyRankAdvanceTail (input : SteinerHistoryRankAdvanceInput) : List HistoryRankAdvanceSymbol :=
  historyRankAdvanceTallies input.parent++none::historyRankAdvanceTallies input.label

private def historyRankAdvanceSaveRun (input : SteinerHistoryRankAdvanceInput) :
    let count := (historyRankAdvanceCountInput input).map some
    let tail := historyRankAdvanceTail input
    HistoryRankAdvanceRun
      (historyRankAdvanceCfg (some (.move .saveCount))
        (historyRankAdvanceTapes (encodeSteinerUnaryHistoryRankAdvance input) [] [] [] []))
      (historyRankAdvanceCfg (some (.count HistoryRankAdvanceCount.main)) (historyRankAdvanceTapes tail [] count [] []))
      (2*count.length+2) := by
  let count := (historyRankAdvanceCountInput input).map some
  let tail := historyRankAdvanceTail input
  let before := historyRankAdvanceTapes (encodeSteinerUnaryHistoryRankAdvance input) [] [] [] []
  let archived := historyRankAdvanceTapes tail [] [] count.reverse []
  let ready := historyRankAdvanceTapes tail [] count [] []
  let save := historyRankAdvanceTransfer .saveCount
  let feed := historyRankAdvanceTransfer .feedCount
  have saveShape : save.afterTapes count (none::tail) before = archived := by
    change Function.update (Function.update before (9 : Fin 11) ([]++count.reverse++before 9)) 0 tail = _
    have vacant : before 9 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext port
    fin_cases port <;> rfl
  have feedShape : feed.afterTapes count.reverse [] archived = ready := by
    change Function.update (Function.update archived (8 : Fin 11) ([]++count.reverse.reverse++archived 8)) 9 [] = _
    have vacant : archived 8 = [] := rfl
    rw [vacant,List.nil_append,List.reverse_reverse,List.append_nil]
    funext port
    fin_cases port <;> rfl
  have first := historyRankAdvanceSplit save rfl (historyRankAdvanceCountInput input) tail before archived rfl rfl saveShape rfl
  have second := historyRankAdvanceMoveAll feed rfl count.reverse archived ready rfl rfl feedShape rfl
  have run := historyRankAdvanceThen first second
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change count.length+1+(count.reverse.length+1) ≤ 2*count.length+2
  rw [List.length_reverse]
  omega

private noncomputable def historyRankAdvanceCountRun (input : SteinerHistoryRankAdvanceInput) :
    let raw := historyRankAdvanceCountInput input
    let tail := historyRankAdvanceTail input
    let block := heightLexBlockCount input.vertices input.remaining
    HistoryRankAdvanceRun (historyRankAdvanceCfg (some (.count HistoryRankAdvanceCount.main))
      (historyRankAdvanceTapes tail [] (raw.map some) [] []))
      (historyRankAdvanceCfg (some .stamp) (historyRankAdvanceTapes tail (historyRankAdvanceTallies block) [] [] []))
      (steinerUnaryHistoryCountTime input.remaining raw.length) := by
  let raw := historyRankAdvanceCountInput input
  let tail := historyRankAdvanceTail input
  let block := heightLexBlockCount input.vertices input.remaining
  let reply := steinerUnaryHistoryCountAnswer input.remaining input.vertices
  let passive := historyRankAdvanceTapes tail [] [] [] []
  have vacant (slot : Fin 8) : passive (historyRankAdvanceCountSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankAdvanceCountSlots historyRankAdvanceCountTag
    .stamp passive vacant (initList HistoryRankAdvanceCount raw) 0 raw (.count HistoryRankAdvanceCount.main)
    historyRankAdvanceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankAdvanceCountSlots historyRankAdvanceCountTag
    .stamp passive vacant (haltList HistoryRankAdvanceCount reply) 4 reply .stamp
    historyRankAdvanceInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime HistoryRankAdvanceCount raw (some reply)
      (steinerUnaryHistoryCountTime input.remaining raw.length) :=
    steinerUnaryHistoryCountMachine_run input.remaining input.vertices
  have run := StackIndexEmbedding.mountedReturn_run historyRankAdvanceCountSlots historyRankAdvanceCountTag .stamp passive
    (base := HistoryRankAdvanceCount.m) (host := historyRankAdvanceProgram) (fun _ => rfl) child
  rw [first,last] at run
  have word : reply.map some = historyRankAdvanceTallies block := by
    change (List.replicate block true).map some = _
    rw [List.map_replicate]
  have feed : Function.update passive (historyRankAdvanceCountSlots (0 : Fin 8)) (raw.map historyRankAdvanceCountTag.writeSymbol) =
      historyRankAdvanceTapes tail [] (raw.map some) [] [] := by
    funext slot
    fin_cases slot <;> rfl
  have take : Function.update passive (historyRankAdvanceCountSlots (4 : Fin 8)) (reply.map historyRankAdvanceCountTag.writeSymbol) =
      historyRankAdvanceTapes tail (historyRankAdvanceTallies block) [] [] [] := by
    change Function.update passive (4 : Fin 11) (reply.map some) = _
    rw [word]
    funext slot
    fin_cases slot <;> rfl
  rw [feed,take] at run
  exact run

private def historyRankAdvanceProductInput (input : SteinerHistoryRankAdvanceInput) : List Bool :=
  encodeSteinerUnaryProductRequests [(input.label,heightLexBlockCount input.vertices input.remaining)]

private theorem historyRankAdvanceProductInput_parts (input : SteinerHistoryRankAdvanceInput) :
    (historyRankAdvanceProductInput input).map some =
      historyRankAdvanceTallies input.label++some false::
        (historyRankAdvanceTallies (heightLexBlockCount input.vertices input.remaining)++[some false]) := by
  change ((List.replicate input.label true++false::(List.replicate
    (heightLexBlockCount input.vertices input.remaining) true++[false]))++[]).map some = _
  simp only [List.append_nil,List.map_append,List.map_cons,List.map_nil,List.map_replicate]

private def historyRankAdvancePackRun (input : SteinerHistoryRankAdvanceInput) :
    let block := heightLexBlockCount input.vertices input.remaining
    let tail := historyRankAdvanceTail input
    let raw := historyRankAdvanceProductInput input
    HistoryRankAdvanceRun
      (historyRankAdvanceCfg (some .stamp) (historyRankAdvanceTapes tail (historyRankAdvanceTallies block) [] [] []))
      (historyRankAdvanceCfg (some (.product HistoryRankAdvanceProduct.main))
        (historyRankAdvanceTapes [] [] (raw.map some) [] (historyRankAdvanceTallies input.parent)))
      (block+input.parent+input.label+4) := by
  let block := heightLexBlockCount input.vertices input.remaining
  let tail := historyRankAdvanceTail input
  let parent := historyRankAdvanceTallies input.parent
  let label := historyRankAdvanceTallies input.label
  let count := historyRankAdvanceTallies block
  let suffix := some false::(count++[some false])
  let raw := historyRankAdvanceProductInput input
  let before := historyRankAdvanceTapes tail count [] [] []
  let stamp := historyRankAdvanceTapes tail count [some false] [] []
  let fed := historyRankAdvanceTapes tail [] suffix [] []
  let archived := historyRankAdvanceTapes label [] suffix [] parent
  let ready := historyRankAdvanceTapes [] [] (raw.map some) [] parent
  have ink : HistoryRankAdvanceRun (historyRankAdvanceCfg (some .stamp) before)
      (historyRankAdvanceCfg (some (.move .feedBlock)) stamp) 1 := by
    apply historyRankAdvanceOne
    change some (TM2.stepAux (historyRankAdvanceProgram .stamp) historyRankAdvanceInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryRankAdvanceLabel.move .feedBlock)) historyRankAdvanceInitial)
    funext port
    fin_cases port <;> rfl
  let feed := historyRankAdvanceTransfer .feedBlock
  have fedShape : feed.afterTapes count [] stamp = fed := by
    change Function.update (Function.update stamp (8 : Fin 11) ([some false]++count.reverse++stamp 8)) 4 [] = _
    have there : stamp 8 = [some false] := rfl
    rw [there,List.append_assoc,List.singleton_append]
    simp only [count,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  let save := historyRankAdvanceTransfer .saveParent
  have savedShape : save.afterTapes parent (none::label) fed = archived := by
    change Function.update (Function.update fed (10 : Fin 11) ([]++parent.reverse++fed 10)) 0 label = _
    have vacant : fed 10 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    simp only [parent,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  let pack := historyRankAdvanceTransfer .readLabel
  have packedShape : pack.afterTapes label [] archived = ready := by
    change Function.update (Function.update archived (8 : Fin 11) ([]++label.reverse++archived 8)) 0 [] = _
    have there : archived 8 = suffix := rfl
    rw [there,List.nil_append]
    have inputShape : raw.map some = label++suffix := historyRankAdvanceProductInput_parts input
    unfold ready
    rw [inputShape]
    simp only [label,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have asWord : (List.replicate input.parent true).map some = parent := by
    change (List.replicate input.parent true).map some = List.replicate input.parent (some true)
    rw [List.map_replicate]
  have second := historyRankAdvanceMoveAll feed rfl count stamp fed rfl rfl fedShape rfl
  have third := historyRankAdvanceSplit save rfl (List.replicate input.parent true) label fed archived
    (by rw [asWord]; rfl) rfl (by rw [asWord]; exact savedShape) rfl
  rw [asWord] at third
  have fourth := historyRankAdvanceMoveAll pack rfl label archived ready rfl rfl packedShape rfl
  have run := historyRankAdvanceThen (historyRankAdvanceThen (historyRankAdvanceThen ink second) third) fourth
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(count.length+1)+(parent.length+1)+(label.length+1) ≤ block+input.parent+input.label+4
  simp only [count,parent,label,List.length_replicate]
  omega

private theorem historyRankAdvanceProductValue (a b : ℕ) : steinerUnaryProductSum [(a,b)] = a*b := by
  simp [steinerUnaryProductSum]

private noncomputable def historyRankAdvanceProductRun (input : SteinerHistoryRankAdvanceInput) :
    let b := heightLexBlockCount input.vertices input.remaining
    let raw := historyRankAdvanceProductInput input
    let parent := historyRankAdvanceTallies input.parent
    HistoryRankAdvanceRun (historyRankAdvanceCfg (some (.product HistoryRankAdvanceProduct.main))
      (historyRankAdvanceTapes [] [] (raw.map some) [] parent))
      (historyRankAdvanceCfg (some .increment) (historyRankAdvanceTapes [] (historyRankAdvanceTallies (input.label*b)) [] [] parent))
      (steinerUnaryProductSteps [(input.label,b)]) := by
  let block := heightLexBlockCount input.vertices input.remaining
  let parent := historyRankAdvanceTallies input.parent
  let raw := historyRankAdvanceProductInput input
  let reply := encodeSteinerUnaryProductCount (steinerUnaryProductSum [(input.label,block)])
  let passive := historyRankAdvanceTapes [] [] [] [] parent
  have vacant (port : Fin 5) : passive (historyRankAdvanceProductSlots port) = [] := by
    fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankAdvanceProductSlots historyRankAdvanceProductTag
    .increment passive vacant (initList HistoryRankAdvanceProduct raw) 0 raw (.product HistoryRankAdvanceProduct.main)
    historyRankAdvanceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankAdvanceProductSlots historyRankAdvanceProductTag
    .increment passive vacant (haltList HistoryRankAdvanceProduct reply) 4 reply .increment
    historyRankAdvanceInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime HistoryRankAdvanceProduct raw (some reply) (steinerUnaryProductSteps [(input.label,block)]) :=
    steinerUnaryProductMachine_run [(input.label,block)]
  have run := StackIndexEmbedding.mountedReturn_run historyRankAdvanceProductSlots historyRankAdvanceProductTag .increment passive
    (base := HistoryRankAdvanceProduct.m) (host := historyRankAdvanceProgram) (fun _ => rfl) child
  rw [first,last] at run
  have word : reply.map some = historyRankAdvanceTallies (input.label*block) := by
    change (List.replicate (steinerUnaryProductSum [(input.label,block)]) true).map some = _
    rw [historyRankAdvanceProductValue,List.map_replicate]
  have feed : Function.update passive (historyRankAdvanceProductSlots (0 : Fin 5)) (raw.map historyRankAdvanceProductTag.writeSymbol) =
      historyRankAdvanceTapes [] [] (raw.map some) [] parent := by
    funext port
    fin_cases port <;> rfl
  have take : Function.update passive (historyRankAdvanceProductSlots (4 : Fin 5)) (reply.map historyRankAdvanceProductTag.writeSymbol) =
      historyRankAdvanceTapes [] (historyRankAdvanceTallies (input.label*block)) [] [] parent := by
    change Function.update passive (4 : Fin 11) (reply.map some) = _
    rw [word]
    funext port
    fin_cases port <;> rfl
  rw [feed,take] at run
  exact run

private def historyRankAdvanceMergeRun (input : SteinerHistoryRankAdvanceInput) :
    let product := input.label*heightLexBlockCount input.vertices input.remaining
    HistoryRankAdvanceRun (historyRankAdvanceCfg (some .increment)
      (historyRankAdvanceTapes [] (historyRankAdvanceTallies product) [] [] (historyRankAdvanceTallies input.parent)))
      (haltList steinerUnaryHistoryRankAdvanceMachine (steinerUnaryHistoryRankAdvanceAnswer input)) (product+2) := by
  let product := input.label*heightLexBlockCount input.vertices input.remaining
  let board := historyRankAdvanceTallies product
  let parent := historyRankAdvanceTallies input.parent
  let before := historyRankAdvanceTapes [] board [] [] parent
  let incremented := historyRankAdvanceTapes [] board [] [] (some true::parent)
  let answer := steinerUnaryHistoryRankAdvanceAnswer input
  have plus : HistoryRankAdvanceRun (historyRankAdvanceCfg (some .increment) before)
      (historyRankAdvanceCfg (some (.move .merge)) incremented) 1 := by
    apply historyRankAdvanceOne
    change some (TM2.stepAux (historyRankAdvanceProgram .increment) historyRankAdvanceInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryRankAdvanceLabel.move .merge)) historyRankAdvanceInitial)
    funext port
    fin_cases port <;> rfl
  let part := historyRankAdvanceTransfer .merge
  have shape : part.afterTapes board [] incremented = (haltList steinerUnaryHistoryRankAdvanceMachine answer).stk := by
    change Function.update (Function.update incremented (10 : Fin 11) ([]++board.reverse++incremented 10)) 4 [] = _
    have there : incremented 10 = some true::parent := rfl
    rw [there,List.nil_append]
    have output : board.reverse++some true::parent = answer := by
      change (List.replicate product (some true : Option Bool)).reverse++List.replicate (input.parent+1) (some true) =
        List.replicate (steinerHistoryRankAdvance input) (some true)
      rw [List.reverse_replicate,← List.replicate_add]
      congr 1
      change product+(input.parent+1) = input.parent+product+1
      omega
    rw [output]
    funext port
    fin_cases port <;> rfl
  have merge := historyRankAdvanceMoveAll part rfl board incremented
    (haltList steinerUnaryHistoryRankAdvanceMachine answer).stk rfl rfl shape rfl
  have run := historyRankAdvanceThen plus merge
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(board.length+1) ≤ product+2
  simp only [board,List.length_replicate]
  omega

private theorem historyRankAdvanceInputLength (input : SteinerHistoryRankAdvanceInput) :
    (encodeSteinerUnaryHistoryRankAdvance input).length =
      (historyRankAdvanceCountInput input).length+input.parent+input.label+2 := by
  simp only [encodeSteinerUnaryHistoryRankAdvance,List.length_append,List.length_cons,List.length_map,List.length_replicate]
  omega

private noncomputable def historyRankAdvanceBlockFrame (h : ℕ) : Polynomial ℕ :=
  (Polynomial.X+Polynomial.C 1)^h

private theorem historyRankAdvanceBlockFrame_eval (h X : ℕ) :
    (historyRankAdvanceBlockFrame h).eval X = (X+1)^h := by
  simp only [historyRankAdvanceBlockFrame,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]

/-- The intermediate history block count fits the fixed-height bound. -/
private theorem historyRankAdvanceBlock_le (h : ℕ) (input : SteinerHistoryRankAdvanceInput) (within : input.remaining ≤ h) :
    heightLexBlockCount input.vertices input.remaining ≤
      (historyRankAdvanceBlockFrame h).eval (encodeSteinerUnaryHistoryRankAdvance input).length := by
  let raw := encodeSteinerUnaryHistoryRankAdvance input
  have length : (historyRankAdvanceCountInput input).length = input.remaining+input.vertices+1 := by
    change (List.replicate input.remaining true++false::List.replicate input.vertices true).length = _
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  have frame := historyRankAdvanceInputLength input
  have fit : input.vertices+1 ≤ raw.length+1 := by
    change raw.length = _ at frame
    omega
  rw [historyRankAdvanceBlockFrame_eval]
  exact (heightLexBlockCount_le_pow input.vertices input.remaining).trans
    ((Nat.pow_le_pow_left fit _).trans (Nat.pow_le_pow_right (by omega) within))

/-- The parent, product, and new unit fit a polynomial at fixed height. -/
noncomputable def steinerUnaryHistoryRankAdvanceFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.X*(historyRankAdvanceBlockFrame h+Polynomial.C 1)+Polynomial.C 1

theorem steinerUnaryHistoryRankAdvanceAnswer_length_le (h : ℕ) (input : SteinerHistoryRankAdvanceInput) (within : input.remaining ≤ h) :
    (steinerUnaryHistoryRankAdvanceAnswer input).length ≤
      (steinerUnaryHistoryRankAdvanceFrame h).eval (encodeSteinerUnaryHistoryRankAdvance input).length := by
  let X := (encodeSteinerUnaryHistoryRankAdvance input).length
  let block := heightLexBlockCount input.vertices input.remaining
  let cap := (historyRankAdvanceBlockFrame h).eval X
  have shape : X = (historyRankAdvanceCountInput input).length+input.parent+input.label+2 := historyRankAdvanceInputLength input
  have blockFits : block ≤ cap := historyRankAdvanceBlock_le h input within
  have fee := Nat.mul_le_mul (show input.label ≤ X by omega) blockFits
  change (List.replicate (input.parent+input.label*block+1) (some true)).length ≤ (steinerUnaryHistoryRankAdvanceFrame h).eval X
  simp only [List.length_replicate,steinerUnaryHistoryRankAdvanceFrame,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C]
  change input.parent+input.label*block+1 ≤ X*(cap+1)+1
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem historyRankAdvanceCountTime_le {remaining height x y : ℕ} (within : remaining ≤ height) (fits : x ≤ y) :
    steinerUnaryHistoryCountTime remaining x ≤ steinerUnaryHistoryCountTime height y := by
  have powered : (x+1)^remaining ≤ (y+1)^height :=
    (Nat.pow_le_pow_left (by omega : x+1 ≤ y+1) _).trans (Nat.pow_le_pow_right (by omega) within)
  simp only [steinerUnaryHistoryCountTime]
  gcongr

/-- At a fixed height the native count and arithmetic have a common polynomial clock. -/
noncomputable def steinerUnaryHistoryRankAdvanceClock (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryHistoryCountMachine_polytime h).time+
    (Polynomial.C 3*Polynomial.X+Polynomial.C 3)*historyRankAdvanceBlockFrame h+
    Polynomial.C 5*Polynomial.X+Polynomial.C 13

noncomputable def steinerUnaryHistoryRankAdvanceMachine_run (h : ℕ) (input : SteinerHistoryRankAdvanceInput)
    (within : input.remaining ≤ h) :
    let raw := encodeSteinerUnaryHistoryRankAdvance input
    TM2OutputsInTime steinerUnaryHistoryRankAdvanceMachine raw
      (some (steinerUnaryHistoryRankAdvanceAnswer input)) ((steinerUnaryHistoryRankAdvanceClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryHistoryRankAdvance input
  let count := historyRankAdvanceCountInput input
  let block := heightLexBlockCount input.vertices input.remaining
  let output := steinerUnaryHistoryRankAdvanceAnswer input
  have save := historyRankAdvanceSaveRun input
  have countBlock := historyRankAdvanceCountRun input
  have pack := historyRankAdvancePackRun input
  have multiply := historyRankAdvanceProductRun input
  have merge := historyRankAdvanceMergeRun input
  have run := historyRankAdvanceThen (historyRankAdvanceThen (historyRankAdvanceThen (historyRankAdvanceThen save countBlock) pack)
    multiply) merge
  have initial : initList steinerUnaryHistoryRankAdvanceMachine raw =
      historyRankAdvanceCfg (some (.move .saveCount)) (historyRankAdvanceTapes raw [] [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some (HistoryRankAdvanceLabel.move .saveCount)) historyRankAdvanceInitial)
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime _ (initList steinerUnaryHistoryRankAdvanceMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  let cap := (historyRankAdvanceBlockFrame h).eval X
  have length : X = count.length+input.parent+input.label+2 := historyRankAdvanceInputLength input
  have countTime : steinerUnaryHistoryCountTime input.remaining count.length ≤ steinerUnaryHistoryCountTime h X :=
    historyRankAdvanceCountTime_le within (by omega)
  have blockFits : block ≤ cap := historyRankAdvanceBlock_le h input within
  have multiplyFits := Nat.mul_le_mul (show input.label ≤ X by omega) blockFits
  change 2*(count.map some).length+2+steinerUnaryHistoryCountTime input.remaining count.length+
    (block+input.parent+input.label+4)+steinerUnaryProductSteps [(input.label,block)]+(input.label*block+2) ≤
      (steinerUnaryHistoryRankAdvanceClock h).eval X
  simp only [List.length_map,steinerUnaryProductSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,steinerUnaryProductPairSteps,steinerUnaryHistoryRankAdvanceClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C,steinerUnaryHistoryCountTime_eval]
  change _ ≤ steinerUnaryHistoryCountTime h X+(3*X+3)*cap+5*X+13
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

noncomputable def steinerUnaryHistoryRankAdvanceMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : {input : SteinerHistoryRankAdvanceInput // input.remaining ≤ h} =>
        encodeSteinerUnaryHistoryRankAdvance input.val)
      id (fun input => steinerUnaryHistoryRankAdvanceAnswer input.val) where
  tm := steinerUnaryHistoryRankAdvanceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryHistoryRankAdvanceClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryHistoryRankAdvanceMachine_run h input.val input.property

end OnlineReachabilityPreservers
