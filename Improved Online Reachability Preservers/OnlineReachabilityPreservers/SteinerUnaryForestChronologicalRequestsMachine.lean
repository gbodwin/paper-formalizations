import OnlineReachabilityPreservers.SteinerUnaryForestRequestPacketMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Reuse the original dimensions and intrinsic free column across the chronological weighted requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ChronologicalRequestSymbol := SteinerForestRequestPacketSymbol
private def chronologicalRequestBoundary : ChronologicalRequestSymbol := Sum.inl (Sum.inl ())
private def chronologicalRequestTally : ChronologicalRequestSymbol := Sum.inl (steinerWeightedSharedTraceFieldSymbol (some true))
private def chronologicalRequestUnary (count : ℕ) : List ChronologicalRequestSymbol := List.replicate count chronologicalRequestTally
private def chronologicalRequestFlags (flags : List Bool) : List ChronologicalRequestSymbol :=
  flags.map (fun flag => Sum.inl (steinerWeightedSharedTraceFieldSymbol (some flag)))

private def chronologicalRequestDimensions (height vertices : ℕ) : List ChronologicalRequestSymbol :=
  chronologicalRequestUnary height++chronologicalRequestBoundary::(chronologicalRequestUnary vertices++[chronologicalRequestBoundary])

private def chronologicalRequestTerminals {n : ℕ} (request : Fin n × Fin n) : List ChronologicalRequestSymbol :=
  chronologicalRequestUnary request.1.val++chronologicalRequestBoundary::(chronologicalRequestUnary request.2.val++[chronologicalRequestBoundary])

/-- Supply dimensions and intrinsic flags once and each arrival as its two original labels. -/
def encodeSteinerUnaryForestChronologicalFields {n : ℕ} (h : ℕ) (requests : List (Fin n × Fin n)) (flags : List Bool) :
    List ChronologicalRequestSymbol :=
  chronologicalRequestDimensions h n++(chronologicalRequestFlags flags++chronologicalRequestBoundary::
    requests.flatMap chronologicalRequestTerminals)

/-- The stored intrinsic flags are the exact ordered zero-price column of the original graph. -/
noncomputable def encodeSteinerUnaryForestChronologicalRequests {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    List ChronologicalRequestSymbol :=
  encodeSteinerUnaryForestChronologicalFields h requests (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h))

/-- Keep one complete weighted request word per original arrival, in the original order. -/
noncomputable def steinerUnaryForestChronologicalRequestsAnswer {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    List ChronologicalRequestSymbol := requests.flatMap (steinerUnaryForestRequestPacketAnswer G h)

/-- Each prefix contributes its exact own words in front of later demand words. -/
theorem steinerUnaryForestChronologicalRequestsAnswer_append {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (first later : List (Fin n × Fin n)) :
    steinerUnaryForestChronologicalRequestsAnswer G h (first++later) =
      steinerUnaryForestChronologicalRequestsAnswer G h first++steinerUnaryForestChronologicalRequestsAnswer G h later := by
  simp only [steinerUnaryForestChronologicalRequestsAnswer,List.flatMap_append]

/-- The native output is exactly the chronological suffix after the shared weighted startup fields. -/
theorem steinerUnaryForestChronologicalRequestsAnswer_suffix {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput G h requests
    (encodeSteinerUnaryWeightedSharedTraceSuffix prepared.paid prepared.requests).map Sum.inl =
      (encodeSteinerUnaryWeightedSharedTraceSuffix prepared.paid []).map Sum.inl++
        steinerUnaryForestChronologicalRequestsAnswer G h requests := by
  dsimp only
  rw [encodeSteinerUnaryWeightedSharedTraceSuffix_requests,List.map_append]
  congr 1
  simp only [steinerUnaryWeightedForestInput,steinerUnaryForestChronologicalRequestsAnswer,List.flatMap_map,
    List.map_flatMap]
  rfl

private theorem chronologicalRequestPacketFields {n : ℕ} (h : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    encodeSteinerUnaryForestRequestPacketFields h n request flags =
      chronologicalRequestDimensions h n++(chronologicalRequestTerminals request++chronologicalRequestFlags flags) := by
  simp only [encodeSteinerUnaryForestRequestPacketFields,encodeSteinerUnaryForestRequestFrames,chronologicalRequestDimensions,
    chronologicalRequestTerminals,chronologicalRequestFlags,List.map_cons,List.map_append,List.map_replicate,List.map_map,
    List.append_assoc,List.cons_append]
  rfl

private abbrev ChronologicalRequestChild := steinerUnaryForestRequestPacketMachine
private instance : Fintype ChronologicalRequestChild.Λ := ChronologicalRequestChild.ΛFin
private instance : Fintype ChronologicalRequestChild.σ := ChronologicalRequestChild.σFin

private inductive ChronologicalRequestLabel where
  | height | vertices | flags | next | copyFlags | restoreFlags
  | source | target | terminals | copyDimensions | restoreDimensions
  | request (state : ChronologicalRequestChild.Λ) | collect | clear | finish
  deriving Fintype

private abbrev ChronologicalRequestRegister := Option ChronologicalRequestSymbol × ChronologicalRequestChild.σ
private abbrev ChronologicalRequestCode := StackMachineTag.Program (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister
private abbrev ChronologicalRequestTapes := Fin 45 → List ChronologicalRequestSymbol

private def chronologicalRequestRecord (value : Option ChronologicalRequestSymbol) : ChronologicalRequestRegister :=
  (value,ChronologicalRequestChild.initialState)
private def chronologicalRequestInitial := chronologicalRequestRecord none
private def chronologicalRequestNext (label : ChronologicalRequestLabel) : ChronologicalRequestCode :=
  load (fun _ => chronologicalRequestInitial) (goto fun _ => label)
private def chronologicalRequestSlots : Fin 38 ↪ Fin 45 := Fin.castLEEmb (by decide)

private def chronologicalRequestTag : StackMachineTag ChronologicalRequestSymbol ChronologicalRequestSymbol
    ChronologicalRequestChild.Λ ChronologicalRequestLabel ChronologicalRequestChild.σ ChronologicalRequestRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .request
  writeRegister state := (none,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chronologicalRequestMove (source destination : Fin 45) (apart : source ≠ destination)
    (delimiter : Option ChronologicalRequestSymbol) (insert : List ChronologicalRequestSymbol)
    (again : ChronologicalRequestLabel) (after : Option ChronologicalRequestLabel) :
    StackPrefixMove (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := chronologicalRequestInitial
  record := chronologicalRequestRecord
  read := Prod.fst
  read_record _ := rfl

private def chronologicalRequestSplit (destination : Fin 45) (apart : (38 : Fin 45) ≠ destination)
    (insert : List ChronologicalRequestSymbol) (again after : ChronologicalRequestLabel) :=
  chronologicalRequestMove 38 destination apart (some chronologicalRequestBoundary) insert again (some after)
private def chronologicalRequestHeight := chronologicalRequestSplit 39 (by decide) [chronologicalRequestBoundary] .height .vertices
private def chronologicalRequestVertices := chronologicalRequestSplit 39 (by decide) [chronologicalRequestBoundary] .vertices .flags
private def chronologicalRequestSaveFlags := chronologicalRequestSplit 40 (by decide) [] .flags .next
private def chronologicalRequestSource := chronologicalRequestSplit 42 (by decide) [chronologicalRequestBoundary] .source .target
private def chronologicalRequestTarget := chronologicalRequestSplit 42 (by decide) [chronologicalRequestBoundary] .target .terminals
private def chronologicalRequestTerminalsMove := chronologicalRequestMove 42 0 (by decide) none [] .terminals (some .copyDimensions)
private def chronologicalRequestCollect := chronologicalRequestMove 37 43 (by decide) none [] .collect (some .next)
private def chronologicalRequestFinish := chronologicalRequestMove 43 44 (by decide) none [] .finish none

private def chronologicalRequestCopy (source : Fin 45) (different : source ≠ 41) (outside : source ≠ 0)
    (scan restore after : ChronologicalRequestLabel) :
    StackWordCopy (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister where
  source := source
  scratch := 41
  destination := 0
  source_scratch := different
  source_destination := outside
  scratch_destination := by decide
  scan := scan
  restore := restore
  after := some after
  initial := chronologicalRequestInitial
  record := chronologicalRequestRecord
  read := Prod.fst
  read_record _ := rfl

private def chronologicalRequestCopyFlags := chronologicalRequestCopy 40 (by decide) (by decide) .copyFlags .restoreFlags .source
private def chronologicalRequestCopyDimensions := chronologicalRequestCopy 39 (by decide) (by decide) .copyDimensions .restoreDimensions
  (.request ChronologicalRequestChild.main)

private def chronologicalRequestProgram : ChronologicalRequestLabel → ChronologicalRequestCode
  | .height => chronologicalRequestHeight.code
  | .vertices => chronologicalRequestVertices.code
  | .flags => chronologicalRequestSaveFlags.code
  | .next => peek 38 (fun _ => chronologicalRequestRecord) <|
    branch (fun state => state.1.isSome) (chronologicalRequestNext .copyFlags) (chronologicalRequestNext .clear)
  | .copyFlags => chronologicalRequestCopyFlags.scanCode
  | .restoreFlags => chronologicalRequestCopyFlags.restorePart.code
  | .source => chronologicalRequestSource.code
  | .target => chronologicalRequestTarget.code
  | .terminals => chronologicalRequestTerminalsMove.code
  | .copyDimensions => chronologicalRequestCopyDimensions.scanCode
  | .restoreDimensions => chronologicalRequestCopyDimensions.restorePart.code
  | .request state => StackIndexEmbedding.statement chronologicalRequestSlots
    (chronologicalRequestTag.returningStatement .collect (ChronologicalRequestChild.m state))
  | .collect => chronologicalRequestCollect.code
  | .clear => pop 39 (fun _ => chronologicalRequestRecord) <|
    branch (fun state => state.1.isSome) (chronologicalRequestNext .clear) <|
      pop 40 (fun _ => chronologicalRequestRecord) <|
        branch (fun state => state.1.isSome) (chronologicalRequestNext .clear) (chronologicalRequestNext .finish)
  | .finish => chronologicalRequestFinish.code

/-- Transfer only the current terminals to the child, reusing the two fixed word archives. -/
abbrev steinerUnaryForestChronologicalRequestsMachine : FinTM2 where
  K := Fin 45
  k₀ := 38
  k₁ := 44
  Γ _ := ChronologicalRequestSymbol
  Λ := ChronologicalRequestLabel
  σ := ChronologicalRequestRegister
  m := chronologicalRequestProgram
  main := .height
  initialState := chronologicalRequestInitial

private structure ChronologicalRequestWords where
  input : List ChronologicalRequestSymbol := []
  packet : List ChronologicalRequestSymbol := []
  raw : List ChronologicalRequestSymbol := []
  dims : List ChronologicalRequestSymbol := []
  flags : List ChronologicalRequestSymbol := []
  terminals : List ChronologicalRequestSymbol := []
  archive : List ChronologicalRequestSymbol := []
  output : List ChronologicalRequestSymbol := []

private def chronologicalRequestTapes (words : ChronologicalRequestWords) (port : Fin 45) : List ChronologicalRequestSymbol :=
  match port.val with
  | 0 => words.input
  | 37 => words.packet
  | 38 => words.raw
  | 39 => words.dims
  | 40 => words.flags
  | 42 => words.terminals
  | 43 => words.archive
  | 44 => words.output
  | _ => []

private def chronologicalRequestCfg (label : Option ChronologicalRequestLabel) (words : ChronologicalRequestWords) :
    steinerUnaryForestChronologicalRequestsMachine.Cfg := ⟨label,chronologicalRequestInitial,chronologicalRequestTapes words⟩

private abbrev ChronologicalRequestRun (a b : steinerUnaryForestChronologicalRequestsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestChronologicalRequestsMachine.step a (some b) clock

private def chronologicalRequestOne {a b : steinerUnaryForestChronologicalRequestsMachine.Cfg}
    (step : steinerUnaryForestChronologicalRequestsMachine.step a = some b) : ChronologicalRequestRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def chronologicalRequestThen {a b c : steinerUnaryForestChronologicalRequestsMachine.Cfg} {x y : ℕ}
    (first : ChronologicalRequestRun a b x) (next : ChronologicalRequestRun b c y) : ChronologicalRequestRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def chronologicalRequestWithin {a b : steinerUnaryForestChronologicalRequestsMachine.Cfg} {x y : ℕ}
    (run : ChronologicalRequestRun a b x) (fits : x ≤ y) : ChronologicalRequestRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem chronologicalRequestCfg_ext {a b : steinerUnaryForestChronologicalRequestsMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ port, a.stk port = b.stk port) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private def chronologicalRequestReady (dims flags remaining archive : List ChronologicalRequestSymbol) : ChronologicalRequestWords :=
  {raw := remaining,dims := dims.reverse,flags := flags.reverse,archive := archive}

private def chronologicalRequestWholeMove
    (part : StackPrefixMove (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister)
    (code : chronologicalRequestProgram part.again = part.code) (plain : part.delimiter = none)
    (reset : part.initial = chronologicalRequestInitial)
    (word : List ChronologicalRequestSymbol) (before after : ChronologicalRequestWords)
    (source : chronologicalRequestTapes before part.source = word)
    (arranged : part.afterTapes word [] (chronologicalRequestTapes before) = chronologicalRequestTapes after) :
    ChronologicalRequestRun (chronologicalRequestCfg (some part.again) before) (chronologicalRequestCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := chronologicalRequestProgram) code word (chronologicalRequestTapes before) source plain
  rw [arranged,reset] at run
  exact run

private def chronologicalRequestFieldMove
    (part : StackPrefixMove (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister)
    (code : chronologicalRequestProgram part.again = part.code) (boundary : part.delimiter = some chronologicalRequestBoundary)
    (reset : part.initial = chronologicalRequestInitial)
    (word remaining : List ChronologicalRequestSymbol) (before after : ChronologicalRequestWords)
    (source : chronologicalRequestTapes before part.source = word++chronologicalRequestBoundary::remaining)
    (inside : ∀ value ∈ word, value ≠ chronologicalRequestBoundary)
    (arranged : part.afterTapes word (chronologicalRequestBoundary::remaining) (chronologicalRequestTapes before) = chronologicalRequestTapes after) :
    ChronologicalRequestRun (chronologicalRequestCfg (some part.again) before) (chronologicalRequestCfg part.after after) (word.length+1) := by
  have allowed (value : ChronologicalRequestSymbol) (present : value ∈ word) : part.accept (some value) = true := by
    simp [StackPrefixMove.accept,boundary,inside value present]
  have stop : part.accept (chronologicalRequestBoundary::remaining).head? = false := by
    simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := chronologicalRequestProgram) code word (chronologicalRequestBoundary::remaining)
    (chronologicalRequestTapes before) source allowed stop
  rw [arranged,reset] at run
  exact run

private theorem chronologicalRequestUnary_nonboundary (count : ℕ) (value : ChronologicalRequestSymbol)
    (present : value ∈ chronologicalRequestUnary count) : value ≠ chronologicalRequestBoundary := by
  obtain rfl := List.eq_of_mem_replicate present
  decide

private theorem chronologicalRequestFlags_nonboundary (flags : List Bool) (value : ChronologicalRequestSymbol)
    (present : value ∈ chronologicalRequestFlags flags) : value ≠ chronologicalRequestBoundary := by
  obtain ⟨flag,_,rfl⟩ := List.mem_map.mp present
  intro wrong
  cases wrong

private theorem chronologicalRequestCombined_reverse (first second : List ChronologicalRequestSymbol) :
    (first++chronologicalRequestBoundary::(second++[chronologicalRequestBoundary])).reverse =
      chronologicalRequestBoundary::(second.reverse++chronologicalRequestBoundary::first.reverse) := by
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,List.cons_append]

private def chronologicalRequestInitialize (h n : ℕ) (flags : List Bool) (remaining : List ChronologicalRequestSymbol) :
    let D := chronologicalRequestDimensions h n
    let Z := chronologicalRequestFlags flags
    ChronologicalRequestRun
      (chronologicalRequestCfg (some .height) {raw := D++(Z++chronologicalRequestBoundary::remaining)})
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z remaining [])) (D.length+Z.length+1) := by
  let D := chronologicalRequestDimensions h n
  let Z := chronologicalRequestFlags flags
  let H := chronologicalRequestUnary h
  let N := chronologicalRequestUnary n
  let mark := chronologicalRequestBoundary
  let lastFields := Z++mark::remaining
  let right := N++mark::lastFields
  let original : ChronologicalRequestWords := {raw := H++mark::right}
  let first : ChronologicalRequestWords := {raw := right,dims := mark::H.reverse}
  let second : ChronologicalRequestWords := {raw := lastFields,dims := D.reverse}
  let final := chronologicalRequestReady D Z remaining []
  have readHeight := chronologicalRequestFieldMove chronologicalRequestHeight rfl rfl rfl H right original first rfl
    (chronologicalRequestUnary_nonboundary h) (by
      funext port
      fin_cases port <;> first | rfl | exact congrArg (List.cons mark) (List.append_nil _))
  have readVertices := chronologicalRequestFieldMove chronologicalRequestVertices rfl rfl rfl N lastFields first second rfl
    (chronologicalRequestUnary_nonboundary n) (by
      funext port
      fin_cases port <;> first | rfl | exact (chronologicalRequestCombined_reverse H N).symm)
  have readFlags := chronologicalRequestFieldMove chronologicalRequestSaveFlags rfl rfl rfl Z remaining second final rfl
    (chronologicalRequestFlags_nonboundary flags) (by
      funext port
      fin_cases port <;> first | rfl | exact List.append_nil _)
  have run := chronologicalRequestThen (chronologicalRequestThen readHeight readVertices) readFlags
  have split : D++lastFields = H++mark::right := by
    simp only [D,chronologicalRequestDimensions,H,N,mark,right,List.append_assoc,List.cons_append,List.nil_append]
  change ChronologicalRequestRun (chronologicalRequestCfg (some .height) {raw := H++mark::right})
    (chronologicalRequestCfg (some .next) final) _ at run
  rw [← split] at run
  apply chronologicalRequestWithin run
  change H.length+1+(N.length+1)+(Z.length+1) ≤ D.length+Z.length+1
  simp only [D,chronologicalRequestDimensions,H,N,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem chronologicalRequestInspect (words : ChronologicalRequestWords) :
    steinerUnaryForestChronologicalRequestsMachine.step (chronologicalRequestCfg (some .next) words) =
      some (chronologicalRequestCfg (some (if words.raw.isEmpty then .clear else .copyFlags)) words) := by
  cases shape : words.raw <;>
    simp [FinTM2.step,steinerUnaryForestChronologicalRequestsMachine,TM2.step,chronologicalRequestCfg,
      chronologicalRequestProgram,TM2.stepAux,chronologicalRequestTapes,chronologicalRequestNext,chronologicalRequestRecord,shape] <;> rfl

private def chronologicalRequestCopyRun
    (part : StackWordCopy (Fin 45) ChronologicalRequestSymbol ChronologicalRequestLabel ChronologicalRequestRegister)
    (scan : chronologicalRequestProgram part.scan = part.scanCode)
    (restore : chronologicalRequestProgram part.restore = part.restorePart.code) (reset : part.initial = chronologicalRequestInitial)
    (word : List ChronologicalRequestSymbol) (before after : ChronologicalRequestWords)
    (source : chronologicalRequestTapes before part.source = word) (space : chronologicalRequestTapes before part.scratch = [])
    (arranged : Function.update (chronologicalRequestTapes before) part.destination
      (word.reverse++chronologicalRequestTapes before part.destination) = chronologicalRequestTapes after) :
    ChronologicalRequestRun (chronologicalRequestCfg (some part.scan) before) (chronologicalRequestCfg part.after after) (2*word.length+2) := by
  have run := part.run (host := chronologicalRequestProgram) scan restore word (chronologicalRequestTapes before) source space
  rw [arranged,reset] at run
  exact run

private def chronologicalRequestLoadPacket {n : ℕ} (h : ℕ) (request : Fin n × Fin n) (flags : List Bool)
    (remaining archive : List ChronologicalRequestSymbol) :
    let D := chronologicalRequestDimensions h n
    let Z := chronologicalRequestFlags flags
    let P := encodeSteinerUnaryForestRequestPacketFields h n request flags
    ChronologicalRequestRun
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z (chronologicalRequestTerminals request++remaining) archive))
      (chronologicalRequestCfg (some (.request ChronologicalRequestChild.main))
        {chronologicalRequestReady D Z remaining archive with input := P}) (2*P.length+6) := by
  let D := chronologicalRequestDimensions h n
  let Z := chronologicalRequestFlags flags
  let P := encodeSteinerUnaryForestRequestPacketFields h n request flags
  let T := chronologicalRequestTerminals request
  let S := chronologicalRequestUnary request.1.val
  let B := chronologicalRequestUnary request.2.val
  let mark := chronologicalRequestBoundary
  let right := B++mark::remaining
  let ready := chronologicalRequestReady D Z (T++remaining) archive
  let withFlags := {ready with input := Z}
  let afterSource := {withFlags with raw := right,terminals := mark::S.reverse}
  let afterTarget := {afterSource with raw := remaining,terminals := T.reverse}
  let withTerminals := {afterTarget with terminals := [],input := T++Z}
  let final := {withTerminals with input := P}
  have inspect := chronologicalRequestOne (chronologicalRequestInspect ready)
  have live : ready.raw.isEmpty = false := by
    change (T++remaining).isEmpty = false
    change ((S++mark::(B++[mark]))++remaining).isEmpty = false
    cases S <;> rfl
  rw [live] at inspect
  have copyFlags := chronologicalRequestCopyRun chronologicalRequestCopyFlags rfl rfl rfl Z.reverse ready withFlags rfl rfl (by
    funext port
    fin_cases port <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse Z))
  have sourceWord : T++remaining = S++mark::right := by
    simp only [T,chronologicalRequestTerminals,S,B,mark,right,List.append_assoc,List.cons_append,List.nil_append]
  have readSource := chronologicalRequestFieldMove chronologicalRequestSource rfl rfl rfl S right withFlags afterSource sourceWord
    (chronologicalRequestUnary_nonboundary request.1.val) (by
      funext port
      fin_cases port <;> first | rfl | exact congrArg (List.cons mark) (List.append_nil _))
  have readTarget := chronologicalRequestFieldMove chronologicalRequestTarget rfl rfl rfl B remaining afterSource afterTarget rfl
    (chronologicalRequestUnary_nonboundary request.2.val) (by
      funext port
      fin_cases port <;> first | rfl | exact (chronologicalRequestCombined_reverse S B).symm)
  have putTerminals := chronologicalRequestWholeMove chronologicalRequestTerminalsMove rfl rfl rfl T.reverse afterTarget withTerminals rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (· ++ Z) (List.reverse_reverse T))
  have packet : P = D++(T++Z) := chronologicalRequestPacketFields h request flags
  have copyDimensions := chronologicalRequestCopyRun chronologicalRequestCopyDimensions rfl rfl rfl D.reverse withTerminals final rfl rfl (by
    funext port
    fin_cases port <;> first | rfl | exact (congrArg (· ++ (T++Z)) (List.reverse_reverse D)).trans packet.symm)
  have read := chronologicalRequestThen (chronologicalRequestThen (chronologicalRequestThen inspect copyFlags) readSource) readTarget
  have run := chronologicalRequestThen (chronologicalRequestThen read putTerminals) copyDimensions
  apply chronologicalRequestWithin run
  have length : T.length = S.length+B.length+2 := by
    change (S++mark::(B++[mark])).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have packetSize : P.length = D.length+T.length+Z.length := by
    rw [packet]
    simp only [List.length_append]
    omega
  simp only [List.length_reverse]
  change 1+(2*Z.length+2)+(S.length+1)+(B.length+1)+(T.length+1)+(2*D.length+2) ≤ 2*P.length+6
  omega

private noncomputable def chronologicalRequestRunChild {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) (request : Fin n × Fin n)
    (remaining archive : List ChronologicalRequestSymbol) :
    let D := chronologicalRequestDimensions height n
    let Z := chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height))
    let raw := encodeSteinerUnaryForestRequestPacket G height request
    let answer := steinerUnaryForestRequestPacketAnswer G height request
    let ready := chronologicalRequestReady D Z remaining archive
    ChronologicalRequestRun (chronologicalRequestCfg (some (.request ChronologicalRequestChild.main)) {ready with input := raw})
      (chronologicalRequestCfg (some .collect) {ready with packet := answer}) ((steinerUnaryForestRequestPacketClock height).eval raw.length) := by
  let D := chronologicalRequestDimensions height n
  let Z := chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height))
  let raw := encodeSteinerUnaryForestRequestPacket G height request
  let answer := steinerUnaryForestRequestPacketAnswer G height request
  let ready := chronologicalRequestReady D Z remaining archive
  let extra := chronologicalRequestTapes ready
  have vacant (port : Fin 38) : extra (chronologicalRequestSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton chronologicalRequestSlots chronologicalRequestTag .collect
    extra vacant rfl (initList ChronologicalRequestChild raw) 0 raw (.request ChronologicalRequestChild.main)
    chronologicalRequestInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton chronologicalRequestSlots chronologicalRequestTag .collect
    extra vacant rfl (haltList ChronologicalRequestChild answer) 37 answer .collect chronologicalRequestInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run chronologicalRequestSlots chronologicalRequestTag .collect extra
    (base := ChronologicalRequestChild.m) (host := chronologicalRequestProgram) (fun _ => rfl)
    (steinerUnaryForestRequestPacketMachine_run G height request)
  rw [first,last] at run
  have start : Function.update extra (chronologicalRequestSlots 0) raw = chronologicalRequestTapes {ready with input := raw} := by
    funext port
    fin_cases port <;> rfl
  have target : Function.update extra (chronologicalRequestSlots 37) answer = chronologicalRequestTapes {ready with packet := answer} := by
    funext port
    fin_cases port <;> rfl
  rw [start,target] at run
  exact run

private def chronologicalRequestSavePacket (D Z remaining past packet : List ChronologicalRequestSymbol) :
    let ready := chronologicalRequestReady D Z remaining past.reverse
    ChronologicalRequestRun (chronologicalRequestCfg (some .collect) {ready with packet := packet})
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z remaining (past++packet).reverse)) (packet.length+1) := by
  let ready := chronologicalRequestReady D Z remaining past.reverse
  apply chronologicalRequestWholeMove chronologicalRequestCollect rfl rfl rfl packet _ _ rfl
  funext port
  fin_cases port <;> first | rfl | exact (List.reverse_append ..).symm

private noncomputable def chronologicalRequestAdvance {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n)
    (remaining past : List ChronologicalRequestSymbol) :
    let D := chronologicalRequestDimensions h n
    let Z := chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h))
    let raw := encodeSteinerUnaryForestRequestPacket G h request
    let packet := steinerUnaryForestRequestPacketAnswer G h request
    ChronologicalRequestRun
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z (chronologicalRequestTerminals request++remaining) past.reverse))
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z remaining (past++packet).reverse))
      ((steinerUnaryForestRequestPacketClock h).eval raw.length+2*raw.length+packet.length+7) := by
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let D := chronologicalRequestDimensions h n
  let Z := chronologicalRequestFlags flags
  let X := (encodeSteinerUnaryForestRequestPacket G h request).length
  let packet := steinerUnaryForestRequestPacketAnswer G h request
  have load := chronologicalRequestLoadPacket h request flags remaining past.reverse
  have child := chronologicalRequestRunChild G h request remaining past.reverse
  have save := chronologicalRequestSavePacket D Z remaining past packet
  have run := chronologicalRequestThen (chronologicalRequestThen load child) save
  apply chronologicalRequestWithin run
  change (2*X+6)+(steinerUnaryForestRequestPacketClock h).eval X+(packet.length+1) ≤ _
  change _ ≤ (steinerUnaryForestRequestPacketClock h).eval X+2*X+packet.length+7
  omega

private theorem chronologicalRequestClearDimensionStep (head : ChronologicalRequestSymbol) (tail flags archive : List ChronologicalRequestSymbol) :
    steinerUnaryForestChronologicalRequestsMachine.step (chronologicalRequestCfg (some .clear) {dims := head::tail,flags := flags,archive := archive}) =
      some (chronologicalRequestCfg (some .clear) {dims := tail,flags := flags,archive := archive}) := by
  apply congrArg some
  apply chronologicalRequestCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private theorem chronologicalRequestClearFlagStep (head : ChronologicalRequestSymbol) (tail archive : List ChronologicalRequestSymbol) :
    steinerUnaryForestChronologicalRequestsMachine.step (chronologicalRequestCfg (some .clear) {flags := head::tail,archive := archive}) =
      some (chronologicalRequestCfg (some .clear) {flags := tail,archive := archive}) := by
  apply congrArg some
  apply chronologicalRequestCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private theorem chronologicalRequestClearDone (archive : List ChronologicalRequestSymbol) :
    steinerUnaryForestChronologicalRequestsMachine.step (chronologicalRequestCfg (some .clear) {archive := archive}) =
      some (chronologicalRequestCfg (some .finish) {archive := archive}) := by
  apply congrArg some
  apply chronologicalRequestCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)

private def chronologicalRequestClear (dims flags archive : List ChronologicalRequestSymbol) :
    ChronologicalRequestRun (chronologicalRequestCfg (some .clear) {dims := dims,flags := flags,archive := archive})
      (chronologicalRequestCfg (some .finish) {archive := archive}) (dims.length+flags.length+1) := by
  induction dims with
  | nil =>
    induction flags with
    | nil => exact chronologicalRequestOne (chronologicalRequestClearDone archive)
    | cons head tail ih =>
      apply chronologicalRequestWithin (chronologicalRequestThen (chronologicalRequestOne (chronologicalRequestClearFlagStep head tail archive)) ih)
      simp only [List.length_nil,List.length_cons]
      omega
  | cons head tail ih =>
    apply chronologicalRequestWithin (chronologicalRequestThen (chronologicalRequestOne (chronologicalRequestClearDimensionStep head tail flags archive)) ih)
    simp only [List.length_cons]
    omega

private def chronologicalRequestFinishRun (D Z answer : List ChronologicalRequestSymbol) :
    ChronologicalRequestRun (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z [] answer.reverse))
      (chronologicalRequestCfg none {output := answer}) (D.length+Z.length+answer.length+3) := by
  let ready := chronologicalRequestReady D Z [] answer.reverse
  have inspect := chronologicalRequestOne (chronologicalRequestInspect ready)
  have clear := chronologicalRequestClear D.reverse Z.reverse answer.reverse
  have write := chronologicalRequestWholeMove chronologicalRequestFinish rfl rfl rfl answer.reverse
    {archive := answer.reverse} {output := answer} rfl (by
      funext port
      fin_cases port <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse answer))
  apply chronologicalRequestWithin (chronologicalRequestThen (chronologicalRequestThen inspect clear) write)
  simp only [List.length_reverse]
  omega

private theorem chronologicalRequestTerminalSize {n : ℕ} (request : Fin n × Fin n) :
    2 ≤ (chronologicalRequestTerminals request).length := by
  simp only [chronologicalRequestTerminals,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem chronologicalRequestArrivalCount {n : ℕ} (requests : List (Fin n × Fin n)) :
    2*requests.length ≤ (requests.flatMap chronologicalRequestTerminals).length := by
  induction requests with
  | nil => rfl
  | cons request rest ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have head := chronologicalRequestTerminalSize request
    omega

private theorem chronologicalRequestMemberSize {n : ℕ} (requests : List (Fin n × Fin n))
    {request : Fin n × Fin n} (present : request ∈ requests) :
    (chronologicalRequestTerminals request).length ≤ (requests.flatMap chronologicalRequestTerminals).length := by
  induction requests with
  | nil => simp at present
  | cons head rest ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp present with equal | here
    · rw [equal]
      omega
    · have fits := ih here
      omega

private theorem chronologicalRequestRawSize {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n)) :
    (encodeSteinerUnaryForestChronologicalRequests G h requests).length = (chronologicalRequestDimensions h n).length+
      (chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h))).length+
      (requests.flatMap chronologicalRequestTerminals).length+1 := by
  simp only [encodeSteinerUnaryForestChronologicalRequests,encodeSteinerUnaryForestChronologicalFields,List.length_append,List.length_cons]
  omega

private theorem chronologicalRequestPacketFits {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n))
    {request : Fin n × Fin n} (present : request ∈ requests) :
    (encodeSteinerUnaryForestRequestPacket G h request).length ≤ (encodeSteinerUnaryForestChronologicalRequests G h requests).length := by
  unfold encodeSteinerUnaryForestRequestPacket
  rw [chronologicalRequestPacketFields,chronologicalRequestRawSize]
  simp only [List.length_append]
  have size := chronologicalRequestMemberSize requests present
  omega

/-- One request word has this fixed-height polynomial length at input size at most `X`. -/
def steinerUnaryForestChronologicalPacketBound (h X : ℕ) : ℕ :=
  let Y := 7*X
  2*((4*Y+1)*(Y+1)^h)+Y^2+4*Y+6

private theorem chronologicalRequestOutput_mono (h : ℕ) : Monotone (steinerUnaryForestChronologicalPacketBound h) := by
  intro a b ordered
  unfold steinerUnaryForestChronologicalPacketBound
  dsimp only
  gcongr

private theorem chronologicalRequestPacket_length_le {n : ℕ} (G : Arcs (Fin n)) (h X : ℕ) (request : Fin n × Fin n)
    (fits : (encodeSteinerUnaryForestRequestPacket G h request).length ≤ X) :
    (steinerUnaryForestRequestPacketAnswer G h request).length ≤ steinerUnaryForestChronologicalPacketBound h X :=
  (steinerUnaryForestRequestPacketAnswer_length_le G h request).trans (chronologicalRequestOutput_mono h fits)

private theorem chronologicalRequestOutputLength {n : ℕ} (G : Arcs (Fin n)) (h X : ℕ) (requests : List (Fin n × Fin n))
    (fits : ∀ request ∈ requests, (encodeSteinerUnaryForestRequestPacket G h request).length ≤ X) :
    (steinerUnaryForestChronologicalRequestsAnswer G h requests).length ≤
      requests.length*steinerUnaryForestChronologicalPacketBound h X := by
  induction requests with
  | nil => simp [steinerUnaryForestChronologicalRequestsAnswer]
  | cons head rest ih =>
    have first := chronologicalRequestPacket_length_le G h X head (fits head (by simp))
    have remaining := ih (fun request present => fits request (List.mem_cons_of_mem _ present))
    simp only [steinerUnaryForestChronologicalRequestsAnswer,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add first remaining |>.trans (Nat.add_comm ..).le

private theorem chronologicalRequestPoly_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro a b ordered
  change clock.eval a ≤ clock.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

private noncomputable def chronologicalRequestPerArrival (h X : ℕ) : ℕ :=
  (steinerUnaryForestRequestPacketClock h).eval X+2*X+steinerUnaryForestChronologicalPacketBound h X+7

private noncomputable def chronologicalRequestLoop {n : ℕ} (G : Arcs (Fin n)) (h X : ℕ) (requests : List (Fin n × Fin n))
    (past unread : List ChronologicalRequestSymbol)
    (fits : ∀ request ∈ requests, (encodeSteinerUnaryForestRequestPacket G h request).length ≤ X) :
    let D := chronologicalRequestDimensions h n
    let Z := chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h))
    let output := steinerUnaryForestChronologicalRequestsAnswer G h requests
    ChronologicalRequestRun
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z (requests.flatMap chronologicalRequestTerminals++unread) past.reverse))
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z unread (past++output).reverse))
      (requests.length*chronologicalRequestPerArrival h X) := by
  let D := chronologicalRequestDimensions h n
  let Z := chronologicalRequestFlags (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h))
  induction requests generalizing past with
  | nil =>
    simp only [steinerUnaryForestChronologicalRequestsAnswer,List.flatMap_nil,List.nil_append,List.append_nil,List.length_nil,Nat.zero_mul]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons head rest ih =>
    let raw := encodeSteinerUnaryForestRequestPacket G h head
    let packet := steinerUnaryForestRequestPacketAnswer G h head
    let left := rest.flatMap chronologicalRequestTerminals++unread
    let more := steinerUnaryForestChronologicalRequestsAnswer G h rest
    have input : raw.length ≤ X := fits head (by simp)
    have output := chronologicalRequestPacket_length_le G h X head input
    have child : (steinerUnaryForestRequestPacketClock h).eval raw.length ≤ (steinerUnaryForestRequestPacketClock h).eval X :=
      chronologicalRequestPoly_mono (steinerUnaryForestRequestPacketClock h) input
    have start := chronologicalRequestAdvance G h head left past
    have first := chronologicalRequestWithin start (show _ ≤ chronologicalRequestPerArrival h X by
      change (steinerUnaryForestRequestPacketClock h).eval raw.length+2*raw.length+packet.length+7 ≤ _
      change packet.length ≤ _ at output
      unfold chronologicalRequestPerArrival
      omega)
    have later := ih (past++packet) (fun request present => fits request (List.mem_cons_of_mem _ present))
    have run := chronologicalRequestThen first later
    have rawWord : (head::rest).flatMap chronologicalRequestTerminals++unread = chronologicalRequestTerminals head++left := by
      simp only [List.flatMap_cons,List.append_assoc,left]
    have ordered : (past++packet)++more = past++steinerUnaryForestChronologicalRequestsAnswer G h (head::rest) := by
      simp only [steinerUnaryForestChronologicalRequestsAnswer,List.flatMap_cons,packet,more,List.append_assoc]
    change ChronologicalRequestRun
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z (chronologicalRequestTerminals head++left) past.reverse))
      (chronologicalRequestCfg (some .next) (chronologicalRequestReady D Z unread ((past++packet)++more).reverse)) _ at run
    rw [← rawWord,ordered] at run
    apply chronologicalRequestWithin run
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- The serialized request suffix has polynomial length in the original compact trace. -/
theorem steinerUnaryForestChronologicalRequestsAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestChronologicalRequests G h requests).length
    (steinerUnaryForestChronologicalRequestsAnswer G h requests).length ≤ X*steinerUnaryForestChronologicalPacketBound h X := by
  let X := (encodeSteinerUnaryForestChronologicalRequests G h requests).length
  have rows := chronologicalRequestArrivalCount requests
  have raw := chronologicalRequestRawSize G h requests
  change X = _ at raw
  have count : requests.length ≤ X := by omega
  exact (chronologicalRequestOutputLength G h X requests (fun _ present => chronologicalRequestPacketFits G h requests present)).trans
    (Nat.mul_le_mul_right _ count)

/-- The native polynomial charges the shared setup, each request, and the final output transfer. -/
noncomputable def steinerUnaryForestChronologicalRequestsClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Y := Polynomial.C 7*X
  let B := Polynomial.C 2*((Polynomial.C 4*Y+Polynomial.C 1)*(Y+Polynomial.C 1)^h)+Y^2+Polynomial.C 4*Y+Polynomial.C 6
  Polynomial.C 2*X+X*(steinerUnaryForestRequestPacketClock h+Polynomial.C 2*X+B+Polynomial.C 7)+X*B+Polynomial.C 4

private theorem chronologicalRequestClock_eval (h X : ℕ) :
    (steinerUnaryForestChronologicalRequestsClock h).eval X =
      2*X+X*chronologicalRequestPerArrival h X+X*steinerUnaryForestChronologicalPacketBound h X+4 := by
  simp only [steinerUnaryForestChronologicalRequestsClock,chronologicalRequestPerArrival,steinerUnaryForestChronologicalPacketBound,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]

/-- An explicit numerical bound for executing the chronological request phase. -/
def steinerUnaryForestChronologicalRequestsTime (h X : ℕ) : ℕ :=
  let B := steinerUnaryForestChronologicalPacketBound h X
  2*X+X*(steinerUnaryForestRequestPacketTime h X+2*X+B+7)+X*B+4

/-- The numerical transition bound evaluates the machine's fixed-height polynomial. -/
theorem steinerUnaryForestChronologicalRequestsClock_eval (h X : ℕ) :
    (steinerUnaryForestChronologicalRequestsClock h).eval X = steinerUnaryForestChronologicalRequestsTime h X := by
  rw [chronologicalRequestClock_eval]
  simp only [chronologicalRequestPerArrival,steinerUnaryForestChronologicalRequestsTime,steinerUnaryForestRequestPacketClock_eval]

/-- Reuse the fixed native flags and dimensions while emitting the exact chronological weighted fields. -/
noncomputable def steinerUnaryForestChronologicalRequestsMachine_run {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestChronologicalRequests G h requests
    TM2OutputsInTime steinerUnaryForestChronologicalRequestsMachine raw (some (steinerUnaryForestChronologicalRequestsAnswer G h requests))
      ((steinerUnaryForestChronologicalRequestsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestChronologicalRequests G h requests
  let X := raw.length
  let answer := steinerUnaryForestChronologicalRequestsAnswer G h requests
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let D := chronologicalRequestDimensions h n
  let Z := chronologicalRequestFlags flags
  let remaining := requests.flatMap chronologicalRequestTerminals
  have prepare := chronologicalRequestInitialize h n flags remaining
  have loop := chronologicalRequestLoop G h X requests [] [] (fun _ present => chronologicalRequestPacketFits G h requests present)
  simp only [List.append_nil,List.nil_append] at loop
  have finish := chronologicalRequestFinishRun D Z answer
  have run := chronologicalRequestThen (chronologicalRequestThen prepare loop) finish
  have source : initList steinerUnaryForestChronologicalRequestsMachine raw = chronologicalRequestCfg (some .height) {raw := raw} := by
    apply chronologicalRequestCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have target : haltList steinerUnaryForestChronologicalRequestsMachine answer = chronologicalRequestCfg none {output := answer} := by
    apply chronologicalRequestCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  change ChronologicalRequestRun (chronologicalRequestCfg (some .height) {raw := raw})
    (chronologicalRequestCfg none {output := answer}) _ at run
  rw [← source,← target] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have input := chronologicalRequestRawSize G h requests
  change X = D.length+Z.length+remaining.length+1 at input
  have rows := chronologicalRequestArrivalCount requests
  change 2*requests.length ≤ remaining.length at rows
  have count : requests.length ≤ X := by omega
  have repeated := Nat.mul_le_mul_right (chronologicalRequestPerArrival h X) count
  have output : answer.length ≤ X*steinerUnaryForestChronologicalPacketBound h X :=
    steinerUnaryForestChronologicalRequestsAnswer_length_le G h requests
  change D.length+Z.length+1+requests.length*chronologicalRequestPerArrival h X+(D.length+Z.length+answer.length+3) ≤
    (steinerUnaryForestChronologicalRequestsClock h).eval X
  rw [chronologicalRequestClock_eval]
  omega

/-- The same fixed-height polynomial covers any chronological list over the original graph. -/
noncomputable def steinerUnaryForestChronologicalRequestsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, Arcs (Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestChronologicalRequests input.2.1 h input.2.2)
      id (fun input => steinerUnaryForestChronologicalRequestsAnswer input.2.1 h input.2.2) where
  tm := steinerUnaryForestChronologicalRequestsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestChronologicalRequestsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestChronologicalRequestsMachine_run input.2.1 h input.2.2

end OnlineReachabilityPreservers
