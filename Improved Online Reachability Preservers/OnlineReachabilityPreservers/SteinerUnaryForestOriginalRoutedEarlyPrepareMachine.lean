import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoutedInputMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Separate the accepted early requests for native replay and retain the other phase fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev RoutedEarlySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RoutedEarlyWord := List RoutedEarlySymbol
private def routedEarlyBoundary : RoutedEarlySymbol := Sum.inl ()

/-- The five fields returned by the complete native routing step. -/
structure SteinerForestOriginalRoutedEarlyFrame where
  graph : RoutedEarlyWord
  tape : RoutedEarlyWord
  phases : RoutedEarlyWord
  early : RoutedEarlyWord
  following : RoutedEarlyWord

/-- Reassemble the exact routed reply before the early replay begins. -/
def encodeSteinerForestOriginalRoutedEarlyFrame (frame : SteinerForestOriginalRoutedEarlyFrame) : RoutedEarlyWord :=
  frame.graph++routedEarlyBoundary::(frame.tape++routedEarlyBoundary::
    (frame.phases++routedEarlyBoundary::(frame.early++routedEarlyBoundary::frame.following)))

/-- The archive contains the original encoded graph and finite tape. -/
def steinerForestOriginalRoutedEarlyContext (frame : SteinerForestOriginalRoutedEarlyFrame) : RoutedEarlyWord :=
  frame.graph++routedEarlyBoundary::(frame.tape++[routedEarlyBoundary])

/-- The early replay receives the original context and just the accepted early demands. -/
def steinerForestOriginalRoutedEarlyReplayInput (frame : SteinerForestOriginalRoutedEarlyFrame) : RoutedEarlyWord :=
  steinerForestOriginalRoutedEarlyContext frame++frame.early

/-- The delimiters are disjoint from the four preceding field contents. -/
def SteinerForestOriginalRoutedEarlyFrame.WellFormed (frame : SteinerForestOriginalRoutedEarlyFrame) : Prop :=
  routedEarlyBoundary ∉ frame.graph ∧ routedEarlyBoundary ∉ frame.tape ∧
    routedEarlyBoundary ∉ frame.phases ∧ routedEarlyBoundary ∉ frame.early

/-- The routed original input carries the exact early replay word, phases, and late remainder. -/
def steinerForestOriginalRoutedEarlyFrame {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    { frame : SteinerForestOriginalRoutedEarlyFrame // frame.WellFormed ∧
      encodeSteinerForestOriginalRoutedEarlyFrame frame = steinerForestOriginalRoutedInputAnswer graph arrivals tape ∧
      steinerForestOriginalRoutedEarlyReplayInput frame =
        encodeSteinerForestOriginalReplayContextSetup graph tape ((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)) } := by
  let cutoff := steinerEarlyCutoff n
  let trace := distinctNonselfTrace arrivals
  let flags := (steinerForestOriginalStreamRoutes cutoff [] arrivals).map (fun route => steinerOriginalDemandPhaseFlag route.1)
  let early := (trace.take cutoff).flatMap steinerForestOriginalRoundArrivalWord
  let late := (trace.drop cutoff).flatMap steinerForestOriginalRoundArrivalWord
  let frontier := encodeSteinerForestOriginalNextArrival trace.reverse (cutoff-trace.length) []
  obtain ⟨graphWord,⟨tapeWord,safeGraph,safeTape,archiveShape,_⟩⟩ := steinerForestOriginalRoutedInputFields graph arrivals tape
  change encodeSteinerForestOriginalReplayContextSetup graph tape [] =
    graphWord++routedEarlyBoundary::(tapeWord++[routedEarlyBoundary]) at archiveShape
  let frame : SteinerForestOriginalRoutedEarlyFrame := ⟨graphWord,tapeWord,flags,early,late++routedEarlyBoundary::frontier⟩
  have flagsSafe : routedEarlyBoundary ∉ flags := by
    intro present
    obtain ⟨⟨phase,_⟩,_,same⟩ := List.mem_map.mp present
    cases phase <;> cases same
  have earlySafe : routedEarlyBoundary ∉ early := by
    intro present
    obtain ⟨demand,_,inside⟩ := List.mem_flatMap.mp present
    exact steinerForestOriginalRoundArrivalWord_safe demand inside
  have phaseShape := steinerForestOriginalArrivalStreamAnswer_start cutoff arrivals
  change steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals =
    flags++routedEarlyBoundary::(early++routedEarlyBoundary::(late++routedEarlyBoundary::frontier)) at phaseShape
  refine ⟨frame,⟨safeGraph,safeTape,flagsSafe,earlySafe⟩,?_,?_⟩
  · change encodeSteinerForestOriginalRoutedEarlyFrame frame =
      encodeSteinerForestOriginalReplayContextSetup graph tape []++steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals
    simp only [encodeSteinerForestOriginalRoutedEarlyFrame,frame,phaseShape,archiveShape,
      List.append_assoc,List.cons_append,List.nil_append]
  · have archiveAppend : encodeSteinerForestOriginalReplayContextSetup graph tape []++early =
      encodeSteinerForestOriginalReplayContextSetup graph tape (trace.take cutoff) := by
      simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,early,List.flatMap_nil,
        List.append_assoc,List.cons_append,List.nil_append]
    change (graphWord++routedEarlyBoundary::(tapeWord++[routedEarlyBoundary]))++early = _
    rw [← archiveShape]
    exact archiveAppend

/-- The replay word is formed by deleting the other fields from the original routing reply. -/
theorem steinerForestOriginalRoutedEarlyReplayInput_length_le (frame : SteinerForestOriginalRoutedEarlyFrame) :
    (steinerForestOriginalRoutedEarlyReplayInput frame).length ≤ (encodeSteinerForestOriginalRoutedEarlyFrame frame).length := by
  simp only [steinerForestOriginalRoutedEarlyReplayInput,steinerForestOriginalRoutedEarlyContext,
    encodeSteinerForestOriginalRoutedEarlyFrame,List.length_cons,List.length_append,List.length_nil]
  omega

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RoutedEarlySymbol := steinerUnaryForestOriginalRoutedInputMachine.Γk₀Fin

private inductive RoutedEarlyMove where
  | graph | tape | phases | early | following | feed
  deriving DecidableEq
private instance : Fintype RoutedEarlyMove where
  elems := {.graph,.tape,.phases,.early,.following,.feed}
  complete part := by cases part <;> decide

private inductive RoutedEarlyLabel where
  | move (part : RoutedEarlyMove)
  | copy | restore
  deriving Fintype

private abbrev RoutedEarlyRegister := Option RoutedEarlySymbol
private abbrev RoutedEarlyCode := StackMachineTag.Program (Fin 6) RoutedEarlySymbol RoutedEarlyLabel RoutedEarlyRegister

private def routedEarlyTransfer (source destination : Fin 6) (apart : source ≠ destination)
    (delimiter : Option RoutedEarlySymbol) (insert : RoutedEarlyWord) (part : RoutedEarlyMove) (after : RoutedEarlyLabel) :
    StackPrefixMove (Fin 6) RoutedEarlySymbol RoutedEarlyLabel RoutedEarlyRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := some after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def routedEarlyPart : RoutedEarlyMove → StackPrefixMove (Fin 6) RoutedEarlySymbol RoutedEarlyLabel RoutedEarlyRegister
  | .graph => routedEarlyTransfer 0 1 (by decide) (some routedEarlyBoundary) [routedEarlyBoundary] .graph (.move .tape)
  | .tape => routedEarlyTransfer 0 1 (by decide) (some routedEarlyBoundary) [routedEarlyBoundary] .tape (.move .phases)
  | .phases => routedEarlyTransfer 0 2 (by decide) (some routedEarlyBoundary) [routedEarlyBoundary] .phases (.move .early)
  | .early => routedEarlyTransfer 0 3 (by decide) (some routedEarlyBoundary) [] .early (.move .following)
  | .following => routedEarlyTransfer 0 4 (by decide) none [] .following (.move .feed)
  | .feed => routedEarlyTransfer 3 0 (by decide) none [] .feed .copy

private def routedEarlyCopy : StackWordCopy (Fin 6) RoutedEarlySymbol RoutedEarlyLabel RoutedEarlyRegister where
  source := 1
  scratch := 5
  destination := 0
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def routedEarlyProgram : RoutedEarlyLabel → RoutedEarlyCode
  | .move part => (routedEarlyPart part).code
  | .copy => routedEarlyCopy.scanCode
  | .restore => routedEarlyCopy.restorePart.code

/-- Prepare the early replay on tape zero, preserving the context, flags and late remainder on separate tapes. -/
abbrev steinerUnaryForestOriginalRoutedEarlyPrepareMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := RoutedEarlySymbol
  Λ := RoutedEarlyLabel
  main := .move .graph
  σ := RoutedEarlyRegister
  initialState := none
  m := routedEarlyProgram

private abbrev RoutedEarlyHost := steinerUnaryForestOriginalRoutedEarlyPrepareMachine
private def routedEarlyTapes (live context phases early following : RoutedEarlyWord) : Fin 6 → RoutedEarlyWord :=
  fun slot => if slot = 0 then live else if slot = 1 then context else if slot = 2 then phases
    else if slot = 3 then early else if slot = 4 then following else []

private def routedEarlyCfg (label : Option RoutedEarlyLabel) (live context phases early following : RoutedEarlyWord) :
    RoutedEarlyHost.Cfg :=
  ⟨label,none,routedEarlyTapes live context phases early following⟩

/-- The prepared early input is live, with separate reversed archives for context, flags and the late remainder. -/
def steinerForestOriginalRoutedEarlyPreparedTapes (frame : SteinerForestOriginalRoutedEarlyFrame) : Fin 6 → RoutedEarlyWord :=
  routedEarlyTapes (steinerForestOriginalRoutedEarlyReplayInput frame) (steinerForestOriginalRoutedEarlyContext frame).reverse
    (frame.phases++[routedEarlyBoundary]).reverse [] frame.following.reverse

private abbrev RoutedEarlyRun (first last : RoutedEarlyHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime RoutedEarlyHost.step first (some last) ticks

private def routedEarlyThen {first middle last : RoutedEarlyHost.Cfg} {x y : ℕ}
    (before : RoutedEarlyRun first middle x) (after : RoutedEarlyRun middle last y) :
    RoutedEarlyRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem routedEarlySetLive (live context phases early following word : RoutedEarlyWord) :
    Function.update (routedEarlyTapes live context phases early following) 0 word = routedEarlyTapes word context phases early following := by
  funext slot
  fin_cases slot <;> rfl

private theorem routedEarlySetContext (live context phases early following word : RoutedEarlyWord) :
    Function.update (routedEarlyTapes live context phases early following) 1 word = routedEarlyTapes live word phases early following := by
  funext slot
  fin_cases slot <;> rfl

private theorem routedEarlySetPhases (live context phases early following word : RoutedEarlyWord) :
    Function.update (routedEarlyTapes live context phases early following) 2 word = routedEarlyTapes live context word early following := by
  funext slot
  fin_cases slot <;> rfl

private theorem routedEarlySetEarly (live context phases early following word : RoutedEarlyWord) :
    Function.update (routedEarlyTapes live context phases early following) 3 word = routedEarlyTapes live context phases word following := by
  funext slot
  fin_cases slot <;> rfl

private theorem routedEarlySetFollowing (live context phases early following word : RoutedEarlyWord) :
    Function.update (routedEarlyTapes live context phases early following) 4 word = routedEarlyTapes live context phases early word := by
  funext slot
  fin_cases slot <;> rfl

private def routedEarlySaveContext (second : Bool) (word live context : RoutedEarlyWord)
    (safe : routedEarlyBoundary ∉ word) :
    let part := if second then RoutedEarlyMove.tape else .graph
    let next := if second then RoutedEarlyMove.phases else .tape
    RoutedEarlyRun (routedEarlyCfg (some (.move part)) (word++routedEarlyBoundary::live) context [] [] [])
      (routedEarlyCfg (some (.move next)) live (routedEarlyBoundary::(word.reverse++context)) [] [] []) (word.length+1) := by
  let tapes := routedEarlyTapes (word++routedEarlyBoundary::live) context [] [] []
  have allowed (value : RoutedEarlySymbol) (present : value ∈ word) :
      decide (some value ≠ some routedEarlyBoundary) = true :=
    decide_eq_true (fun same => safe (Option.some.inj same ▸ present))
  cases second
  · change RoutedEarlyRun (routedEarlyCfg (some (.move .graph)) (word++routedEarlyBoundary::live) context [] [] [])
      (routedEarlyCfg (some (.move .tape)) live (routedEarlyBoundary::(word.reverse++context)) [] [] []) (word.length+1)
    have moved := (routedEarlyPart .graph).run (host := routedEarlyProgram) rfl word (routedEarlyBoundary::live)
      tapes rfl (fun v present => allowed v present) rfl
    change RoutedEarlyRun (routedEarlyCfg (some (.move .graph)) (word++routedEarlyBoundary::live) context [] [] [])
      ⟨some (.move .tape),none,Function.update (Function.update tapes 1 ([routedEarlyBoundary]++word.reverse++context)) 0 live⟩
      (word.length+1) at moved
    simpa only [routedEarlyCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,routedEarlySetContext,routedEarlySetLive] using moved
  · change RoutedEarlyRun (routedEarlyCfg (some (.move .tape)) (word++routedEarlyBoundary::live) context [] [] [])
      (routedEarlyCfg (some (.move .phases)) live (routedEarlyBoundary::(word.reverse++context)) [] [] []) (word.length+1)
    have moved := (routedEarlyPart .tape).run (host := routedEarlyProgram) rfl word (routedEarlyBoundary::live)
      tapes rfl (fun v present => allowed v present) rfl
    change RoutedEarlyRun (routedEarlyCfg (some (.move .tape)) (word++routedEarlyBoundary::live) context [] [] [])
      ⟨some (.move .phases),none,Function.update (Function.update tapes 1 ([routedEarlyBoundary]++word.reverse++context)) 0 live⟩
      (word.length+1) at moved
    simpa only [routedEarlyCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,routedEarlySetContext,routedEarlySetLive] using moved

private def routedEarlySavePhases (word live context : RoutedEarlyWord) (safe : routedEarlyBoundary ∉ word) :
    RoutedEarlyRun (routedEarlyCfg (some (.move .phases)) (word++routedEarlyBoundary::live) context [] [] [])
      (routedEarlyCfg (some (.move .early)) live context (routedEarlyBoundary::word.reverse) [] []) (word.length+1) := by
  let tapes := routedEarlyTapes (word++routedEarlyBoundary::live) context [] [] []
  have allowed (value : RoutedEarlySymbol) (present : value ∈ word) :
      (routedEarlyPart .phases).accept (some value) = true := decide_eq_true (fun same => safe (Option.some.inj same ▸ present))
  have moved := (routedEarlyPart .phases).run (host := routedEarlyProgram) rfl word (routedEarlyBoundary::live) tapes rfl allowed rfl
  change RoutedEarlyRun (routedEarlyCfg (some (.move .phases)) (word++routedEarlyBoundary::live) context [] [] [])
    ⟨some (.move .early),none,Function.update (Function.update tapes 2 ([routedEarlyBoundary]++word.reverse++[])) 0 live⟩
    (word.length+1) at moved
  simpa only [routedEarlyCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,List.append_nil,routedEarlySetPhases,
    routedEarlySetLive] using moved

private def routedEarlySaveEarly (word live context phases : RoutedEarlyWord) (safe : routedEarlyBoundary ∉ word) :
    RoutedEarlyRun (routedEarlyCfg (some (.move .early)) (word++routedEarlyBoundary::live) context phases [] [])
      (routedEarlyCfg (some (.move .following)) live context phases word.reverse []) (word.length+1) := by
  let tapes := routedEarlyTapes (word++routedEarlyBoundary::live) context phases [] []
  have allowed (value : RoutedEarlySymbol) (present : value ∈ word) :
      (routedEarlyPart .early).accept (some value) = true := decide_eq_true (fun same => safe (Option.some.inj same ▸ present))
  have moved := (routedEarlyPart .early).run (host := routedEarlyProgram) rfl word (routedEarlyBoundary::live) tapes rfl allowed rfl
  change RoutedEarlyRun (routedEarlyCfg (some (.move .early)) (word++routedEarlyBoundary::live) context phases [] [])
    ⟨some (.move .following),none,Function.update (Function.update tapes 3 ([]++word.reverse++[])) 0 live⟩ (word.length+1) at moved
  simpa only [routedEarlyCfg,tapes,List.nil_append,List.append_nil,routedEarlySetEarly,routedEarlySetLive] using moved

private def routedEarlyArchiveFollowing (word context phases early : RoutedEarlyWord) :
    RoutedEarlyRun (routedEarlyCfg (some (.move .following)) word context phases early [])
      (routedEarlyCfg (some (.move .feed)) [] context phases early word.reverse) (word.length+1) := by
  let tapes := routedEarlyTapes word context phases early []
  have moved := (routedEarlyPart .following).runAll (host := routedEarlyProgram) rfl word tapes rfl rfl
  change RoutedEarlyRun (routedEarlyCfg (some (.move .following)) word context phases early [])
    ⟨some (.move .feed),none,Function.update (Function.update tapes 4 ([]++word.reverse++[])) 0 []⟩ (word.length+1) at moved
  simpa only [routedEarlyCfg,tapes,List.nil_append,List.append_nil,routedEarlySetFollowing,routedEarlySetLive] using moved

private def routedEarlyFeed (word context phases following : RoutedEarlyWord) :
    RoutedEarlyRun (routedEarlyCfg (some (.move .feed)) [] context phases word.reverse following)
      (routedEarlyCfg (some .copy) word context phases [] following) (word.length+1) := by
  let tapes := routedEarlyTapes [] context phases word.reverse following
  have moved := (routedEarlyPart .feed).runAll (host := routedEarlyProgram) rfl word.reverse tapes rfl rfl
  change RoutedEarlyRun (routedEarlyCfg (some (.move .feed)) [] context phases word.reverse following)
    ⟨some .copy,none,Function.update (Function.update tapes 0 ([]++word.reverse.reverse++[])) 3 []⟩ (word.reverse.length+1) at moved
  simpa only [routedEarlyCfg,tapes,List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,routedEarlySetLive,
    routedEarlySetEarly] using moved

private def routedEarlyCopyRun (word live phases following : RoutedEarlyWord) :
    RoutedEarlyRun (routedEarlyCfg (some .copy) live word.reverse phases [] following)
      (routedEarlyCfg none (word++live) word.reverse phases [] following) (2*word.length+2) := by
  let tapes := routedEarlyTapes live word.reverse phases [] following
  have copied := routedEarlyCopy.run (host := routedEarlyProgram) rfl rfl word.reverse tapes rfl rfl
  change RoutedEarlyRun (routedEarlyCfg (some .copy) live word.reverse phases [] following)
    ⟨none,none,Function.update tapes 0 (word.reverse.reverse++live)⟩ (2*word.reverse.length+2) at copied
  simpa only [routedEarlyCfg,tapes,List.reverse_reverse,List.length_reverse,routedEarlySetLive] using copied

/-- Prepare the exact replay word and archives in at most three transitions per input symbol. -/
def steinerUnaryForestOriginalRoutedEarlyPrepareMachine_run (frame : SteinerForestOriginalRoutedEarlyFrame)
    (safe : frame.WellFormed) :
    let input := encodeSteinerForestOriginalRoutedEarlyFrame frame
    EvalsToInTime steinerUnaryForestOriginalRoutedEarlyPrepareMachine.step
      (initList steinerUnaryForestOriginalRoutedEarlyPrepareMachine input)
      (some ⟨none,none,steinerForestOriginalRoutedEarlyPreparedTapes frame⟩) (3*input.length) := by
  intro input
  obtain ⟨safeGraph,safeTape,safePhases,safeEarly⟩ := safe
  let context := steinerForestOriginalRoutedEarlyContext frame
  let phaseFrame := frame.phases++[routedEarlyBoundary]
  let phases := frame.phases++routedEarlyBoundary::(frame.early++routedEarlyBoundary::frame.following)
  have contextFlip : context.reverse = routedEarlyBoundary::(frame.tape.reverse++routedEarlyBoundary::frame.graph.reverse) := by
    simp only [context,steinerForestOriginalRoutedEarlyContext,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.append_assoc,List.cons_append]
  have phasesFlip : phaseFrame.reverse = routedEarlyBoundary::frame.phases.reverse := by
    simp only [phaseFrame,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have graph := routedEarlySaveContext false frame.graph (frame.tape++routedEarlyBoundary::phases) [] safeGraph
  have tape := routedEarlySaveContext true frame.tape phases (routedEarlyBoundary::frame.graph.reverse) safeTape
  have flags := routedEarlySavePhases frame.phases (frame.early++routedEarlyBoundary::frame.following) context.reverse safePhases
  have early := routedEarlySaveEarly frame.early frame.following context.reverse phaseFrame.reverse safeEarly
  have following := routedEarlyArchiveFollowing frame.following context.reverse phaseFrame.reverse frame.early.reverse
  have feed := routedEarlyFeed frame.early context.reverse phaseFrame.reverse frame.following.reverse
  have copied := routedEarlyCopyRun context frame.early phaseFrame.reverse frame.following.reverse
  simp only [List.append_nil] at graph
  rw [← contextFlip] at tape
  rw [← phasesFlip] at flags
  have joined := routedEarlyThen (routedEarlyThen (routedEarlyThen (routedEarlyThen
    (routedEarlyThen (routedEarlyThen graph tape) flags) early) following) feed) copied
  change RoutedEarlyRun (routedEarlyCfg (some (.move .graph)) input [] [] [] [])
    ⟨none,none,steinerForestOriginalRoutedEarlyPreparedTapes frame⟩
    (frame.graph.length+1+(frame.tape.length+1)+(frame.phases.length+1)+(frame.early.length+1)+
      (frame.following.length+1)+(frame.early.length+1)+(2*context.length+2)) at joined
  have start : routedEarlyCfg (some (.move .graph)) input [] [] [] [] = initList RoutedEarlyHost input := by
    apply congrArg (TM2.Cfg.mk (some (RoutedEarlyLabel.move .graph)) none)
    funext slot
    fin_cases slot <;> rfl
  rw [start] at joined
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [input,context,encodeSteinerForestOriginalRoutedEarlyFrame,steinerForestOriginalRoutedEarlyContext,
    List.length_append,List.length_cons,List.length_nil]
  omega

/-- Prepare native replay directly from the actual result of routing the original graph, tape and arrivals. -/
def steinerUnaryForestOriginalRoutedEarlyPrepareMachine_run_routed {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := steinerForestOriginalRoutedInputAnswer graph arrivals tape
    let frame := steinerForestOriginalRoutedEarlyFrame graph arrivals tape
    EvalsToInTime steinerUnaryForestOriginalRoutedEarlyPrepareMachine.step
      (initList steinerUnaryForestOriginalRoutedEarlyPrepareMachine input)
      (some ⟨none,none,steinerForestOriginalRoutedEarlyPreparedTapes frame.val⟩) (3*input.length) := by
  intro input frame
  have result := steinerUnaryForestOriginalRoutedEarlyPrepareMachine_run frame.val frame.property.1
  have exactInput : encodeSteinerForestOriginalRoutedEarlyFrame frame.val = input := frame.property.2.1
  simpa only [exactInput] using result

end OnlineReachabilityPreservers
