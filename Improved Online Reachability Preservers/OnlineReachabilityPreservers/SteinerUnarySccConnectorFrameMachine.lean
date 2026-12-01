import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine

/-! Use a component table row and a shared graph word to frame one connector query. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccConnectorFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev SccConnectorFrameWord := List SccConnectorFrameSymbol
private abbrev SccConnectorFrameRegister := Option SccConnectorFrameSymbol
private instance : DecidableEq SccConnectorFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccConnectorFrameSymbol := steinerUnaryGraphShortestPathMachine.Γk₀Fin
private def sccConnectorFrameEnd : SccConnectorFrameSymbol := steinerGraphSeedWordSymbol none
private def sccConnectorFrameTally : SccConnectorFrameSymbol := steinerGraphSeedWordSymbol (some true)
private def sccConnectorFrameKey (rank : ℕ) : SccConnectorFrameWord :=
  List.replicate rank sccConnectorFrameTally++[sccConnectorFrameEnd]

private inductive SccConnectorFramePart where
  | graph | source | target
  deriving DecidableEq
private instance : Fintype SccConnectorFramePart where
  elems := {.graph,.source,.target}
  complete part := by cases part <;> decide

private inductive SccConnectorFrameLabel where
  | capture (target : Bool)
  | copyGraph | restoreGraph
  | prepend (part : SccConnectorFramePart)
  deriving Fintype

private abbrev SccConnectorFrameCode := StackMachineTag.Program (Fin 7) SccConnectorFrameSymbol
  SccConnectorFrameLabel SccConnectorFrameRegister

private def sccConnectorFrameCapture (target : Bool) : StackPrefixMove (Fin 7) SccConnectorFrameSymbol
    SccConnectorFrameLabel SccConnectorFrameRegister where
  source := 0
  destination := if target then 2 else 1
  apart := by cases target <;> decide
  delimiter := some sccConnectorFrameEnd
  insert := [sccConnectorFrameEnd]
  again := .capture target
  after := some (if target then .copyGraph else .capture true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccConnectorFrameCopy : StackWordCopy (Fin 7) SccConnectorFrameSymbol
    SccConnectorFrameLabel SccConnectorFrameRegister where
  source := 3
  scratch := 4
  destination := 5
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyGraph
  restore := .restoreGraph
  after := some (.prepend .graph)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccConnectorFramePort : SccConnectorFramePart → Fin 7
  | .graph => 5
  | .source => 1
  | .target => 2
private def sccConnectorFrameNext : SccConnectorFramePart → Option SccConnectorFrameLabel
  | .graph => some (.prepend .source)
  | .source => some (.prepend .target)
  | .target => none
private def sccConnectorFramePrepend (part : SccConnectorFramePart) : StackPrefixMove (Fin 7) SccConnectorFrameSymbol
    SccConnectorFrameLabel SccConnectorFrameRegister where
  source := sccConnectorFramePort part
  destination := 6
  apart := by cases part <;> decide
  delimiter := none
  insert := []
  again := .prepend part
  after := sccConnectorFrameNext part
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccConnectorFrameProgram : SccConnectorFrameLabel → SccConnectorFrameCode
  | .capture target => (sccConnectorFrameCapture target).code
  | .copyGraph => sccConnectorFrameCopy.scanCode
  | .restoreGraph => sccConnectorFrameCopy.restorePart.code
  | .prepend part => (sccConnectorFramePrepend part).code

/-- Retain the shared graph and create one route input in target, source, graph order. -/
abbrev steinerUnarySccConnectorFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 3
  k₁ := 6
  Γ _ := SccConnectorFrameSymbol
  Λ := SccConnectorFrameLabel
  σ := SccConnectorFrameRegister
  main := .capture false
  initialState := none
  m := sccConnectorFrameProgram

private abbrev SccConnectorFrameHost := steinerUnarySccConnectorFrameMachine
private abbrev SccConnectorFrameTapes := Fin 7 → SccConnectorFrameWord
private structure SccConnectorFrameFields where
  queue : SccConnectorFrameWord := []
  fromVertex : SccConnectorFrameWord := []
  toVertex : SccConnectorFrameWord := []
  graph : SccConnectorFrameWord := []
  copy : SccConnectorFrameWord := []
  output : SccConnectorFrameWord := []
private def sccConnectorFrameTapes (f : SccConnectorFrameFields) : SccConnectorFrameTapes :=
  fun port => if port=0 then f.queue else if port=1 then f.fromVertex else if port=2 then f.toVertex
    else if port=3 then f.graph else if port=5 then f.copy else if port=6 then f.output else []
private def sccConnectorFrameCfg (state : Option SccConnectorFrameLabel) (f : SccConnectorFrameFields) : SccConnectorFrameHost.Cfg :=
  ⟨state,none,sccConnectorFrameTapes f⟩
private abbrev SccConnectorFrameRun (first last : SccConnectorFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccConnectorFrameHost.step first (some last) ticks

/-- Use the shortest-path alphabet for the retained directed graph. -/
def steinerUnarySccConnectorGraphWord {n : ℕ} (graph : List (Fin n × Fin n)) : SccConnectorFrameWord :=
  (encodeSteinerUnaryGraphHopCodes graph).map (fun token => Sum.inr (Sum.inr token))

/-- A component table row and the reusable graph enter on separate tapes. -/
def steinerUnarySccConnectorFrameStart (queue graph : SccConnectorFrameWord) : steinerUnarySccConnectorFrameMachine.Cfg :=
  sccConnectorFrameCfg (some (.capture false)) {queue,graph}

/-- The continuation, original graph and new route input are held on tapes zero, three and six. -/
def steinerUnarySccConnectorFrameHalted (queue graph output : SccConnectorFrameWord) : steinerUnarySccConnectorFrameMachine.Cfg :=
  sccConnectorFrameCfg none {queue,graph,output}

private theorem sccConnectorFrameRow {n : ℕ} (source target : Fin n) :
    encodeSteinerUnaryCutRowStream [(source,target)] = sccConnectorFrameKey source.val++sccConnectorFrameKey target.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,List.map_nil,
    sccConnectorFrameKey,sccConnectorFrameTally,sccConnectorFrameEnd,List.append_assoc,List.cons_append,List.nil_append]

private theorem sccConnectorFrameRoute {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath graph source target =
      sccConnectorFrameKey target.val++(sccConnectorFrameKey source.val++steinerUnarySccConnectorGraphWord graph) := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,steinerUnarySccConnectorGraphWord,
    encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_replicate,
    List.map_cons,List.map_nil,List.append_nil,List.append_assoc,List.cons_append,sccConnectorFrameKey,
    sccConnectorFrameTally,sccConnectorFrameEnd,steinerGraphSeedWordSymbol]
  rfl

private def sccConnectorFrameThen {first middle last : SccConnectorFrameHost.Cfg} {x y : ℕ}
    (before : SccConnectorFrameRun first middle x) (after : SccConnectorFrameRun middle last y) :
    SccConnectorFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def sccConnectorFrameSaved (target : Bool) (f : SccConnectorFrameFields) : SccConnectorFrameWord :=
  if target then f.toVertex else f.fromVertex
private def sccConnectorFrameCaptured (target : Bool) (f : SccConnectorFrameFields)
    (suffix field : SccConnectorFrameWord) : SccConnectorFrameFields :=
  if target then {f with queue := suffix,toVertex := field++f.toVertex}
  else {f with queue := suffix,fromVertex := field++f.fromVertex}

private def sccConnectorFrameCaptureRun (target : Bool) (rank : ℕ) (suffix : SccConnectorFrameWord)
    (f : SccConnectorFrameFields) :
    SccConnectorFrameRun (sccConnectorFrameCfg (some (.capture target)) {f with queue := sccConnectorFrameKey rank++suffix})
      (sccConnectorFrameCfg (sccConnectorFrameCapture target).after
        (sccConnectorFrameCaptured target f suffix (sccConnectorFrameKey rank).reverse)) (rank+1) := by
  let tapes := sccConnectorFrameTapes {f with queue := sccConnectorFrameKey rank++suffix}
  let part := sccConnectorFrameCapture target
  have source : tapes part.source = List.replicate rank sccConnectorFrameTally++sccConnectorFrameEnd::suffix := by
    change (List.replicate rank sccConnectorFrameTally++[sccConnectorFrameEnd])++suffix = _
    simp only [List.append_assoc,List.singleton_append]
  have destination : tapes part.destination = sccConnectorFrameSaved target f := by cases target <;> rfl
  have moved := part.runUnary (host := sccConnectorFrameProgram) rfl sccConnectorFrameTally rank
    (sccConnectorFrameEnd::suffix) tapes source rfl rfl
  change SccConnectorFrameRun
    (sccConnectorFrameCfg (some (.capture target)) {f with queue := sccConnectorFrameKey rank++suffix})
    ⟨part.after,none,Function.update (Function.update tapes part.destination
      ([sccConnectorFrameEnd]++(List.replicate rank sccConnectorFrameTally).reverse++tapes part.destination)) 0 suffix⟩
    (rank+1) at moved
  rw [destination] at moved
  have shape : Function.update (Function.update tapes part.destination
      ([sccConnectorFrameEnd]++(List.replicate rank sccConnectorFrameTally).reverse++sccConnectorFrameSaved target f)) 0 suffix =
      sccConnectorFrameTapes (sccConnectorFrameCaptured target f suffix (sccConnectorFrameKey rank).reverse) := by
    simp only [sccConnectorFrameKey,List.reverse_append,List.reverse_singleton]
    funext port
    cases target <;> fin_cases port <;> rfl
  rw [shape] at moved
  exact moved

private def sccConnectorFrameCopyRun (f : SccConnectorFrameFields) :
    SccConnectorFrameRun (sccConnectorFrameCfg (some .copyGraph) f)
      (sccConnectorFrameCfg (some (.prepend .graph)) {f with copy := f.graph.reverse++f.copy}) (2*f.graph.length+2) := by
  let tapes := sccConnectorFrameTapes f
  have copied := sccConnectorFrameCopy.run (host := sccConnectorFrameProgram) rfl rfl f.graph tapes rfl rfl
  change SccConnectorFrameRun (sccConnectorFrameCfg (some .copyGraph) f)
    ⟨some (.prepend .graph),none,Function.update tapes 5 (f.graph.reverse++f.copy)⟩ (2*f.graph.length+2) at copied
  have same : Function.update tapes 5 (f.graph.reverse++f.copy) =
      sccConnectorFrameTapes {f with copy := f.graph.reverse++f.copy} := by
    funext i
    fin_cases i <;> rfl
  rw [same] at copied
  exact copied

private def sccConnectorFrameLive : SccConnectorFramePart → SccConnectorFrameFields → SccConnectorFrameWord
  | .graph => SccConnectorFrameFields.copy
  | .source => SccConnectorFrameFields.fromVertex
  | .target => SccConnectorFrameFields.toVertex
private def sccConnectorFrameEmpty : SccConnectorFramePart → SccConnectorFrameFields → SccConnectorFrameFields
  | .graph,f => {f with copy := []}
  | .source,f => {f with fromVertex := []}
  | .target,f => {f with toVertex := []}

private def sccConnectorFramePrependRun (part : SccConnectorFramePart) (f : SccConnectorFrameFields) :
    let live := sccConnectorFrameLive part f
    SccConnectorFrameRun (sccConnectorFrameCfg (some (.prepend part)) f)
      (sccConnectorFrameCfg (sccConnectorFrameNext part)
        {sccConnectorFrameEmpty part f with output := live.reverse++f.output}) (live.length+1) := by
  intro live
  let tapes := sccConnectorFrameTapes f
  let step := sccConnectorFramePrepend part
  have source : tapes step.source = live := by cases part <;> rfl
  have moved := step.runAll (host := sccConnectorFrameProgram) rfl live tapes source rfl
  change SccConnectorFrameRun (sccConnectorFrameCfg (some (.prepend part)) f)
    ⟨sccConnectorFrameNext part,none,Function.update (Function.update tapes 6 (live.reverse++f.output)) step.source []⟩
    (live.length+1) at moved
  have same : Function.update (Function.update tapes 6 (live.reverse++f.output)) step.source [] =
      sccConnectorFrameTapes {sccConnectorFrameEmpty part f with output := live.reverse++f.output} := by
    funext i
    cases part <;> fin_cases i <;> rfl
  rw [same] at moved
  exact moved

/-- Charge two scans of the component row and three scans of the graph word. -/
noncomputable def steinerUnarySccConnectorFrameClock : Polynomial ℕ := Polynomial.C 3*Polynomial.X+Polynomial.C 5

/-- Consume exactly one component label row and assemble the exact native route input. -/
noncomputable def steinerUnarySccConnectorFrameMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (source target : Fin n) (suffix : SccConnectorFrameWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let fields := encodeSteinerUnaryCutRowStream [(source,target)]
    let output := encodeSteinerUnaryGraphShortestPath graph source target
    SccConnectorFrameRun (steinerUnarySccConnectorFrameStart (fields++suffix) word)
      (steinerUnarySccConnectorFrameHalted suffix word output) (steinerUnarySccConnectorFrameClock.eval (word.length+fields.length)) := by
  intro word fields output
  let left := sccConnectorFrameKey source.val
  let right := sccConnectorFrameKey target.val
  have leftWidth : left.length = source.val+1 := by simp [left,sccConnectorFrameKey]
  have rightWidth : right.length = target.val+1 := by simp [right,sccConnectorFrameKey]
  have rowShape : fields=left++right := sccConnectorFrameRow source target
  have outShape : output=right++(left++word) := sccConnectorFrameRoute graph source target
  have first := sccConnectorFrameCaptureRun false source.val (right++suffix) {graph := word}
  have second := sccConnectorFrameCaptureRun true target.val suffix {fromVertex := left.reverse,graph := word}
  change SccConnectorFrameRun (steinerUnarySccConnectorFrameStart (left++(right++suffix)) word)
    (sccConnectorFrameCfg (some (.capture true)) {queue := right++suffix,fromVertex := left.reverse++[],graph := word}) _ at first
  rw [List.append_nil,← List.append_assoc,← rowShape] at first
  change SccConnectorFrameRun (sccConnectorFrameCfg (some (.capture true)) {queue := right++suffix,fromVertex := left.reverse,graph := word})
    (sccConnectorFrameCfg (some .copyGraph) {queue := suffix,fromVertex := left.reverse,toVertex := right.reverse++[],graph := word}) _ at second
  rw [List.append_nil] at second
  let ready : SccConnectorFrameFields := {queue := suffix,fromVertex := left.reverse,toVertex := right.reverse,graph := word}
  have copy := sccConnectorFrameCopyRun ready
  change SccConnectorFrameRun (sccConnectorFrameCfg (some .copyGraph) ready)
    (sccConnectorFrameCfg (some (.prepend .graph)) {ready with copy := word.reverse++[]}) _ at copy
  rw [List.append_nil] at copy
  have graphWord := sccConnectorFramePrependRun .graph {ready with copy := word.reverse}
  change SccConnectorFrameRun (sccConnectorFrameCfg (some (.prepend .graph)) {ready with copy := word.reverse})
    (sccConnectorFrameCfg (some (.prepend .source)) {ready with output := word.reverse.reverse++[]}) (word.reverse.length+1) at graphWord
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at graphWord
  have sourceWord := sccConnectorFramePrependRun .source {ready with output := word}
  change SccConnectorFrameRun (sccConnectorFrameCfg (some (.prepend .source)) {ready with output := word})
    (sccConnectorFrameCfg (some (.prepend .target)) {ready with fromVertex := [],output := left.reverse.reverse++word})
    (left.reverse.length+1) at sourceWord
  rw [List.reverse_reverse,List.length_reverse] at sourceWord
  have targetWord := sccConnectorFramePrependRun .target {ready with fromVertex := [],output := left++word}
  change SccConnectorFrameRun (sccConnectorFrameCfg (some (.prepend .target)) {ready with fromVertex := [],output := left++word})
    (steinerUnarySccConnectorFrameHalted suffix word (right.reverse.reverse++(left++word))) (right.reverse.length+1) at targetWord
  rw [List.reverse_reverse,List.length_reverse,← outShape] at targetWord
  have run := sccConnectorFrameThen (sccConnectorFrameThen (sccConnectorFrameThen (sccConnectorFrameThen
    (sccConnectorFrameThen first second) copy) graphWord) sourceWord) targetWord
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccConnectorFrameClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    rowShape,List.length_append]
  change (source.val+1)+(target.val+1)+(2*word.length+2)+(word.length+1)+(left.length+1)+(right.length+1) ≤ _
  omega

end OnlineReachabilityPreservers
