import OnlineReachabilityPreservers.SteinerUnaryForestOriginalClassifiedArrivalMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalUnreadGateMachine

/-! Route the original chronological stream, keeping a phase per arrival and both accepted lists. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalStreamSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalStreamWord := List OriginalStreamSymbol
private abbrev OriginalStreamGate := steinerUnaryForestOriginalUnreadGateMachine
private abbrev OriginalStreamArrival := steinerUnaryForestOriginalClassifiedArrivalMachine
private abbrev OriginalStreamRoute (n : ℕ) := SteinerOriginalDemandPhase × (Fin n × Fin n)
private def originalStreamBoundary : OriginalStreamSymbol := Sum.inl ()
private def originalStreamRows {n : ℕ} (arrivals : List (Fin n × Fin n)) : OriginalStreamWord :=
  arrivals.flatMap steinerForestOriginalRoundArrivalWord

private def originalStreamPhase {n : ℕ} (cutoff : ℕ) (past : List (Fin n × Fin n))
    (demand : Fin n × Fin n) : SteinerOriginalDemandPhase :=
  let seen := distinctNonselfTrace past
  (steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand seen.reverse) (cutoff-seen.length)).1

/-- Record the decision on each original arrival, computing it from the preceding prefix. -/
def steinerForestOriginalStreamRoutes {n : ℕ} (cutoff : ℕ) (past : List (Fin n × Fin n)) :
    List (Fin n × Fin n) → List (OriginalStreamRoute n)
  | [] => []
  | demand::later => (originalStreamPhase cutoff past demand,demand)::
      steinerForestOriginalStreamRoutes cutoff (past++[demand]) later

/-- Read the requests emitted for the chosen phase, in original arrival order. -/
def steinerForestOriginalStreamPhaseRows {n : ℕ} (phase : SteinerOriginalDemandPhase) (routes : List (OriginalStreamRoute n)) :
    List (Fin n × Fin n) :=
  routes.filterMap fun row => if row.1 = phase then some row.2 else none

/-- Appending future arrivals leaves the existing phase decisions intact. -/
theorem steinerForestOriginalStreamRoutes_append {n : ℕ} (cutoff : ℕ) (past arrivals future : List (Fin n × Fin n)) :
    steinerForestOriginalStreamRoutes cutoff past (arrivals++future) =
      steinerForestOriginalStreamRoutes cutoff past arrivals++steinerForestOriginalStreamRoutes cutoff (past++arrivals) future := by
  induction arrivals generalizing past with
  | nil => simp [steinerForestOriginalStreamRoutes]
  | cons demand later ih =>
    simp [steinerForestOriginalStreamRoutes,ih,List.append_assoc]

/-- The new early and late rows are exactly the increments of the paper's two prefix lists. -/
theorem steinerForestOriginalStreamRoutes_trace {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) :
    let start := distinctNonselfTrace past
    let finish := distinctNonselfTrace (past++arrivals)
    let routes := steinerForestOriginalStreamRoutes cutoff past arrivals
    finish.take cutoff = start.take cutoff++steinerForestOriginalStreamPhaseRows .early routes ∧
    finish.drop cutoff = start.drop cutoff++steinerForestOriginalStreamPhaseRows .late routes := by
  induction arrivals generalizing past with
  | nil => simp [steinerForestOriginalStreamRoutes,steinerForestOriginalStreamPhaseRows]
  | cons demand later ih =>
    let phase := originalStreamPhase cutoff past demand
    let more := steinerForestOriginalStreamRoutes cutoff (past++[demand]) later
    obtain ⟨earlyLater,lateLater⟩ := ih (past++[demand])
    obtain ⟨_,earlyNext,lateNext⟩ := steinerForestOriginalClassifiedArrivalAnswer_trace cutoff demand past []
    change (distinctNonselfTrace (past++[demand])).take cutoff =
      (distinctNonselfTrace past).take cutoff++(if phase = .early then [demand] else []) at earlyNext
    change (distinctNonselfTrace (past++[demand])).drop cutoff =
      (distinctNonselfTrace past).drop cutoff++(if phase = .late then [demand] else []) at lateNext
    change (distinctNonselfTrace (past++demand::later)).take cutoff =
        (distinctNonselfTrace past).take cutoff++steinerForestOriginalStreamPhaseRows .early ((phase,demand)::more) ∧
      (distinctNonselfTrace (past++demand::later)).drop cutoff =
        (distinctNonselfTrace past).drop cutoff++steinerForestOriginalStreamPhaseRows .late ((phase,demand)::more)
    rw [show past++demand::later = (past++[demand])++later by simp,earlyLater,lateLater,earlyNext,lateNext]
    constructor
    · by_cases chosen : phase = .early <;> simp [steinerForestOriginalStreamPhaseRows,chosen,more,List.append_assoc]
    · by_cases chosen : phase = .late <;> simp [steinerForestOriginalStreamPhaseRows,chosen,more,List.append_assoc]

/-- Resume with the compact history of the already revealed prefix and the unread list. -/
def encodeSteinerForestOriginalArrivalStream {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) : OriginalStreamWord :=
  let seen := distinctNonselfTrace past
  encodeSteinerForestOriginalNextArrival seen.reverse (cutoff-seen.length) (originalStreamRows arrivals)

private structure OriginalStreamLog where
  early : OriginalStreamWord
  late : OriginalStreamWord
  flags : OriginalStreamWord

private def originalStreamEmpty : OriginalStreamLog := ⟨[],[],[]⟩
private def originalStreamLogSize (log : OriginalStreamLog) : ℕ := log.early.length+log.late.length+log.flags.length

private def originalStreamAdd {n : ℕ} (log : OriginalStreamLog) (phase : SteinerOriginalDemandPhase)
    (demand : Fin n × Fin n) : OriginalStreamLog :=
  let row := steinerForestOriginalRoundArrivalWord demand
  ⟨log.early++(if phase = .early then row else []),log.late++(if phase = .late then row else []),
    log.flags++[steinerOriginalDemandPhaseFlag phase]⟩

private def originalStreamAppendRoutes {n : ℕ} (log : OriginalStreamLog) (routes : List (OriginalStreamRoute n)) : OriginalStreamLog :=
  ⟨log.early++originalStreamRows (steinerForestOriginalStreamPhaseRows .early routes),
    log.late++originalStreamRows (steinerForestOriginalStreamPhaseRows .late routes),
    log.flags++routes.map (fun route => steinerOriginalDemandPhaseFlag route.1)⟩

private theorem originalStreamAppendRoutes_cons {n : ℕ} (log : OriginalStreamLog) (phase : SteinerOriginalDemandPhase)
    (demand : Fin n × Fin n) (routes : List (OriginalStreamRoute n)) :
    originalStreamAppendRoutes log ((phase,demand)::routes) = originalStreamAppendRoutes (originalStreamAdd log phase demand) routes := by
  cases phase <;> simp [originalStreamAppendRoutes,originalStreamAdd,originalStreamRows,
    steinerForestOriginalStreamPhaseRows,List.append_assoc]

private def originalStreamAssembled (log : OriginalStreamLog) (frontier : OriginalStreamWord) : OriginalStreamWord :=
  log.flags++originalStreamBoundary::(log.early++originalStreamBoundary::(log.late++originalStreamBoundary::frontier))

/-- Give all arrival phases, the new early and late rows, and the final compact frontier. -/
def steinerForestOriginalArrivalStreamAnswer {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) : OriginalStreamWord :=
  originalStreamAssembled (originalStreamAppendRoutes originalStreamEmpty (steinerForestOriginalStreamRoutes cutoff past arrivals))
    (encodeSteinerForestOriginalArrivalStream cutoff (past++arrivals) [])

/-- Starting from an empty history emits exactly the chronological early and late lists. -/
theorem steinerForestOriginalArrivalStreamAnswer_start {n : ℕ} (cutoff : ℕ) (arrivals : List (Fin n × Fin n)) :
    let trace := distinctNonselfTrace arrivals
    let flags := (steinerForestOriginalStreamRoutes cutoff [] arrivals).map (fun route => steinerOriginalDemandPhaseFlag route.1)
    steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals =
      flags++(Sum.inl ())::(originalStreamRows (trace.take cutoff)++(Sum.inl ())::
      (originalStreamRows (trace.drop cutoff)++(Sum.inl ())::encodeSteinerForestOriginalNextArrival trace.reverse (cutoff-trace.length) [])) := by
  intro trace flags
  obtain ⟨early,late⟩ := steinerForestOriginalStreamRoutes_trace cutoff [] arrivals
  have empty : distinctNonselfTrace ([] : List (Fin n × Fin n)) = [] := rfl
  simp only [List.nil_append,empty,List.take_nil,List.drop_nil] at early late
  simp only [steinerForestOriginalArrivalStreamAnswer,originalStreamAssembled,originalStreamAppendRoutes,originalStreamEmpty,
    List.nil_append,← early,← late]
  rfl

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalStreamSymbol := OriginalStreamArrival.Γk₀Fin
private instance : Fintype OriginalStreamGate.Λ := OriginalStreamGate.ΛFin
private instance : Fintype OriginalStreamArrival.Λ := OriginalStreamArrival.ΛFin
private instance : Fintype OriginalStreamGate.σ := OriginalStreamGate.σFin
private instance : Fintype OriginalStreamArrival.σ := OriginalStreamArrival.σFin
private instance : Fintype SteinerOriginalDemandPhase where
  elems := {.ignored,.early,.late}
  complete phase := by cases phase <;> decide

private inductive OriginalStreamOutput where
  | late | early | flags
  deriving DecidableEq
private instance : Fintype OriginalStreamOutput where
  elems := {.late,.early,.flags}
  complete field := by cases field <;> decide

private inductive OriginalStreamLabel where
  | gate (label : OriginalStreamGate.Λ)
  | inspect
  | arrival (label : OriginalStreamArrival.Λ)
  | select
  | collect (phase : SteinerOriginalDemandPhase)
  | assemble (field : OriginalStreamOutput)
  deriving Fintype

private abbrev OriginalStreamRegister := Option OriginalStreamSymbol × OriginalStreamGate.σ × OriginalStreamArrival.σ
private abbrev OriginalStreamCode := StackMachineTag.Program (Fin 11) OriginalStreamSymbol OriginalStreamLabel OriginalStreamRegister
private def originalStreamRegister (mark : Option OriginalStreamSymbol) : OriginalStreamRegister :=
  (mark,OriginalStreamGate.initialState,OriginalStreamArrival.initialState)
private def originalStreamInitial := originalStreamRegister none
private def originalStreamGateEntry : OriginalStreamLabel := .gate OriginalStreamGate.main
private def originalStreamArrivalEntry : OriginalStreamLabel := .arrival OriginalStreamArrival.main
private def originalStreamGateSlots : Fin 2 ↪ Fin 11 := Fin.castLEEmb (by decide)
private def originalStreamArrivalSlots : Fin 8 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def originalStreamGateTag : StackMachineTag OriginalStreamSymbol OriginalStreamSymbol
    OriginalStreamGate.Λ OriginalStreamLabel OriginalStreamGate.σ OriginalStreamRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .gate
  writeRegister r := (none,r,OriginalStreamArrival.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalStreamArrivalTag : StackMachineTag OriginalStreamSymbol OriginalStreamSymbol
    OriginalStreamArrival.Λ OriginalStreamLabel OriginalStreamArrival.σ OriginalStreamRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .arrival
  writeRegister r := (none,OriginalStreamGate.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalStreamMove (source destination : Fin 11) (apart : source ≠ destination)
    (delimiter : Option OriginalStreamSymbol) (insert : OriginalStreamWord) (again : OriginalStreamLabel)
    (after : Option OriginalStreamLabel) : StackPrefixMove (Fin 11) OriginalStreamSymbol OriginalStreamLabel OriginalStreamRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := originalStreamInitial
  record := originalStreamRegister
  read := Prod.fst
  read_record _ := rfl

private def originalStreamCollect (phase : SteinerOriginalDemandPhase) :
    StackPrefixMove (Fin 11) OriginalStreamSymbol OriginalStreamLabel OriginalStreamRegister :=
  let slot : Fin 11 := if phase = .late then 9 else 8
  originalStreamMove 0 slot (by cases phase <;> decide) (some originalStreamBoundary) [] (.collect phase)
    (some originalStreamGateEntry)

private def originalStreamAssemble : OriginalStreamOutput →
    StackPrefixMove (Fin 11) OriginalStreamSymbol OriginalStreamLabel OriginalStreamRegister
  | .late => originalStreamMove 9 0 (by decide) none [originalStreamBoundary] (.assemble .late) (some (.assemble .early))
  | .early => originalStreamMove 8 0 (by decide) none [originalStreamBoundary] (.assemble .early) (some (.assemble .flags))
  | .flags => originalStreamMove 10 0 (by decide) none [] (.assemble .flags) none

private def originalStreamNext (label : OriginalStreamLabel) : OriginalStreamCode :=
  load (fun _ => originalStreamInitial) (goto fun _ => label)
private def originalStreamMark (phase : SteinerOriginalDemandPhase) : OriginalStreamCode :=
  push 10 (fun _ => steinerOriginalDemandPhaseFlag phase) (originalStreamNext (.collect phase))

private def originalStreamProgram : OriginalStreamLabel → OriginalStreamCode
  | .gate label => StackIndexEmbedding.statement originalStreamGateSlots
      (originalStreamGateTag.returningStatement .inspect (OriginalStreamGate.m label))
  | .inspect => pop 0 (fun _ => originalStreamRegister) <|
      branch (fun r => decide (r.1 = some (steinerForestOriginalUnreadFlag true)))
        (originalStreamNext originalStreamArrivalEntry)
        (push 0 (fun _ => originalStreamBoundary) (originalStreamNext (.assemble .late)))
  | .arrival label => StackIndexEmbedding.statement originalStreamArrivalSlots
      (originalStreamArrivalTag.returningStatement .select (OriginalStreamArrival.m label))
  | .select => pop 0 (fun _ => originalStreamRegister) <|
      branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .early)))
        (originalStreamMark .early) <|
        branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .late)))
          (originalStreamMark .late) (originalStreamMark .ignored)
  | .collect phase => (originalStreamCollect phase).code
  | .assemble field => (originalStreamAssemble field).code

/-- Classify exactly the supplied original arrivals, with the accepted early and late rows in chronological order. -/
abbrev steinerUnaryForestOriginalArrivalStreamMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalStreamSymbol
  Λ := OriginalStreamLabel
  main := originalStreamGateEntry
  σ := OriginalStreamRegister
  initialState := originalStreamInitial
  m := originalStreamProgram

private abbrev OriginalStreamHost := steinerUnaryForestOriginalArrivalStreamMachine
private def originalStreamTapes (live early late flags : OriginalStreamWord) : Fin 11 → OriginalStreamWord :=
  fun slot => if slot = 0 then live else if slot = 8 then early else if slot = 9 then late else if slot = 10 then flags else []

private theorem originalStreamLive (live early late flags : OriginalStreamWord) :
    originalStreamTapes live early late flags 0 = live := rfl
private theorem originalStreamEarly (live early late flags : OriginalStreamWord) :
    originalStreamTapes live early late flags 8 = early := rfl
private theorem originalStreamLate (live early late flags : OriginalStreamWord) :
    originalStreamTapes live early late flags 9 = late := rfl

private def originalStreamCfg (label : Option OriginalStreamLabel) (live : OriginalStreamWord) (log : OriginalStreamLog) :
    OriginalStreamHost.Cfg :=
  ⟨label,originalStreamInitial,originalStreamTapes live log.early.reverse log.late.reverse log.flags.reverse⟩

private abbrev OriginalStreamRun (first last : OriginalStreamHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalStreamHost.step first (some last) ticks

private def originalStreamThen {first middle last : OriginalStreamHost.Cfg} {x y : ℕ}
    (before : OriginalStreamRun first middle x) (after : OriginalStreamRun middle last y) : OriginalStreamRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalStreamSetLive (live early late flags word : OriginalStreamWord) :
    Function.update (originalStreamTapes live early late flags) 0 word = originalStreamTapes word early late flags := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalStreamSetEarly (live early late flags word : OriginalStreamWord) :
    Function.update (originalStreamTapes live early late flags) 8 word = originalStreamTapes live word late flags := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalStreamSetLate (live early late flags word : OriginalStreamWord) :
    Function.update (originalStreamTapes live early late flags) 9 word = originalStreamTapes live early word flags := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalStreamSetFlags (live early late flags word : OriginalStreamWord) :
    Function.update (originalStreamTapes live early late flags) 10 word = originalStreamTapes live early late word := by
  funext slot
  fin_cases slot <;> rfl

private def originalStreamConfigAt {K L R : Type} [DecidableEq K] (port : K) (register : R)
    (label : Option L) (word : OriginalStreamWord) : TM2.Cfg (fun _ : K => OriginalStreamSymbol) L R :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def originalStreamMount {K L R : Type} [DecidableEq K]
    (slot : K ↪ Fin 11) (port : K) (atZero : slot port = 0)
    (base : L → StackMachineTag.Program K OriginalStreamSymbol L R)
    (tag : StackMachineTag OriginalStreamSymbol OriginalStreamSymbol L OriginalStreamLabel R OriginalStreamRegister)
    (write : tag.writeSymbol = id) (childEntry : L) (childRegister : R)
    (register : tag.writeRegister childRegister = originalStreamInitial) (ret : OriginalStreamLabel)
    (on : ∀ label, originalStreamProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label)))
    (log : OriginalStreamLog) (vacant : ∀ k, (originalStreamCfg none [] log).stk (slot k) = [])
    {input output : OriginalStreamWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (originalStreamConfigAt port childRegister (some childEntry) input)
      (some (originalStreamConfigAt port childRegister none output)) ticks) :
    OriginalStreamRun (originalStreamCfg (some (tag.writeLabel childEntry)) input log)
      (originalStreamCfg (some ret) output log) ticks := by
  let extra := (originalStreamCfg none [] log).stk
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (originalStreamConfigAt port childRegister (some childEntry) input) port input (tag.writeLabel childEntry)
    originalStreamInitial rfl register (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (originalStreamConfigAt port childRegister none output) port output ret originalStreamInitial rfl register (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret extra on run
  rw [start,stop,atZero] at lifted
  change OriginalStreamRun _ _ ticks at lifted
  simpa only [extra,originalStreamCfg,originalStreamSetLive] using lifted

private def originalStreamInspectRun (present : Bool) (live : OriginalStreamWord) (log : OriginalStreamLog) :
    OriginalStreamRun (originalStreamCfg (some .inspect) (steinerForestOriginalUnreadFlag present::live) log)
      (if present then originalStreamCfg (some originalStreamArrivalEntry) live log
       else originalStreamCfg (some (.assemble .late)) (originalStreamBoundary::live) log) 1 := by
  cases present
  · refine ⟨⟨1,?_⟩,le_rfl⟩
    change OriginalStreamHost.step (originalStreamCfg (some .inspect) _ log) = some _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (OriginalStreamLabel.assemble .late)) originalStreamInitial)
    funext slot
    fin_cases slot <;> rfl
  · refine ⟨⟨1,?_⟩,le_rfl⟩
    change OriginalStreamHost.step (originalStreamCfg (some .inspect) _ log) = some _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some originalStreamArrivalEntry) originalStreamInitial)
    funext slot
    fin_cases slot <;> rfl

private def originalStreamAddFlag (log : OriginalStreamLog) (phase : SteinerOriginalDemandPhase) : OriginalStreamLog :=
  { log with flags := log.flags++[steinerOriginalDemandPhaseFlag phase] }

private def originalStreamSelectRun (phase : SteinerOriginalDemandPhase) (live : OriginalStreamWord) (log : OriginalStreamLog) :
    OriginalStreamRun (originalStreamCfg (some .select) (steinerOriginalDemandPhaseFlag phase::live) log)
      (originalStreamCfg (some (.collect phase)) live (originalStreamAddFlag log phase)) 1 := by
  let flag := steinerOriginalDemandPhaseFlag phase
  let tapes := (originalStreamCfg (some .select) (flag::live) log).stk
  have next : originalStreamCfg (some (.collect phase)) live (originalStreamAddFlag log phase) =
    ⟨some (.collect phase),originalStreamInitial,Function.update (Function.update tapes 0 live) 10 (flag::tapes 10)⟩ := by
    simp only [tapes,originalStreamCfg,originalStreamAddFlag,originalStreamSetLive,originalStreamSetFlags,List.reverse_append,
      List.reverse_singleton,List.singleton_append]
    rfl
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change OriginalStreamHost.step (originalStreamCfg (some .select) (steinerOriginalDemandPhaseFlag phase::live) log) = some _
  rw [next]
  cases phase <;> rfl

private def originalStreamCollectWord (phase : SteinerOriginalDemandPhase) (word live : OriginalStreamWord)
    (log : OriginalStreamLog) (safe : originalStreamBoundary ∉ word) :
    OriginalStreamRun (originalStreamCfg (some (.collect phase)) (word++originalStreamBoundary::live) log)
      (originalStreamCfg (some originalStreamGateEntry) live
        (if phase = .late then { log with late := log.late++word } else { log with early := log.early++word }))
      (word.length+1) := by
  let tapes := (originalStreamCfg (some (.collect phase)) (word++originalStreamBoundary::live) log).stk
  have permitted (symbol : OriginalStreamSymbol) (present : symbol ∈ word) :
      (originalStreamCollect phase).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalStreamCollect,originalStreamMove,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have moved := (originalStreamCollect phase).run (host := originalStreamProgram)
    rfl word (originalStreamBoundary::live) tapes rfl permitted rfl
  change OriginalStreamRun _ _ (word.length+1) at moved
  cases phase <;>
    simpa [StackPrefixMove.afterTapes,originalStreamCollect,originalStreamMove,tapes,originalStreamCfg,
      originalStreamEarly,originalStreamLate,originalStreamSetLive,originalStreamSetEarly,originalStreamSetLate,
      List.reverse_append] using moved

private def originalStreamCollectRun {n : ℕ} (phase : SteinerOriginalDemandPhase) (demand : Fin n × Fin n)
    (live : OriginalStreamWord) (log : OriginalStreamLog) :
    let word := originalStreamRows (steinerForestOriginalPhaseAccepted phase demand)
    OriginalStreamRun (originalStreamCfg (some (.collect phase)) (word++originalStreamBoundary::live) (originalStreamAddFlag log phase))
      (originalStreamCfg (some originalStreamGateEntry) live (originalStreamAdd log phase demand)) (word.length+1) := by
  intro word
  have safe : originalStreamBoundary ∉ word := by
    intro present
    obtain ⟨row,_,inside⟩ := List.mem_flatMap.mp present
    exact steinerForestOriginalRoundArrivalWord_safe row inside
  have moved := originalStreamCollectWord phase word live (originalStreamAddFlag log phase) safe
  cases phase <;> simpa [word,originalStreamRows,steinerForestOriginalPhaseAccepted,originalStreamAdd,originalStreamAddFlag] using moved

private def originalStreamFinishRun (frontier : OriginalStreamWord) (log : OriginalStreamLog) :
    OriginalStreamRun (originalStreamCfg (some (.assemble .late)) (originalStreamBoundary::frontier) log)
      (originalStreamCfg none (originalStreamAssembled log frontier) originalStreamEmpty) (originalStreamLogSize log+3) := by
  rcases log with ⟨early,late,flags⟩
  let framedLate := originalStreamBoundary::(late++originalStreamBoundary::frontier)
  let framedEarly := originalStreamBoundary::(early++framedLate)
  let lateTapes := originalStreamTapes (originalStreamBoundary::frontier) early.reverse late.reverse flags.reverse
  let earlyTapes := originalStreamTapes framedLate early.reverse [] flags.reverse
  let flagTapes := originalStreamTapes framedEarly [] [] flags.reverse
  have lateRun := (originalStreamAssemble .late).runAll (host := originalStreamProgram) rfl late.reverse lateTapes rfl rfl
  have earlyRun := (originalStreamAssemble .early).runAll (host := originalStreamProgram) rfl early.reverse earlyTapes rfl rfl
  have flagsRun := (originalStreamAssemble .flags).runAll (host := originalStreamProgram) rfl flags.reverse flagTapes rfl rfl
  change OriginalStreamRun _ _ (late.reverse.length+1) at lateRun
  change OriginalStreamRun _ _ (early.reverse.length+1) at earlyRun
  change OriginalStreamRun _ _ (flags.reverse.length+1) at flagsRun
  have lateDone : OriginalStreamRun ⟨some (.assemble .late),originalStreamInitial,lateTapes⟩
      ⟨some (.assemble .early),originalStreamInitial,earlyTapes⟩ (late.length+1) := by
    simpa only [StackPrefixMove.afterTapes,originalStreamAssemble,originalStreamMove,lateTapes,earlyTapes,framedLate,
      List.reverse_reverse,List.length_reverse,List.nil_append,List.singleton_append,List.cons_append,
      List.tail_nil,originalStreamLive,originalStreamSetLive,originalStreamSetLate] using lateRun
  have earlyDone : OriginalStreamRun ⟨some (.assemble .early),originalStreamInitial,earlyTapes⟩
      ⟨some (.assemble .flags),originalStreamInitial,flagTapes⟩ (early.length+1) := by
    simpa only [StackPrefixMove.afterTapes,originalStreamAssemble,originalStreamMove,earlyTapes,flagTapes,framedEarly,
      List.reverse_reverse,List.length_reverse,List.nil_append,List.singleton_append,List.cons_append,
      List.tail_nil,originalStreamLive,originalStreamSetLive,originalStreamSetEarly] using earlyRun
  have flagsDone : OriginalStreamRun ⟨some (.assemble .flags),originalStreamInitial,flagTapes⟩
      (originalStreamCfg none (originalStreamAssembled ⟨early,late,flags⟩ frontier) originalStreamEmpty) (flags.length+1) := by
    simpa only [StackPrefixMove.afterTapes,originalStreamAssemble,originalStreamMove,flagTapes,framedEarly,framedLate,
      originalStreamCfg,originalStreamAssembled,originalStreamEmpty,List.reverse_nil,List.reverse_reverse,List.length_reverse,
      List.nil_append,List.tail_nil,originalStreamLive,originalStreamSetLive,originalStreamSetFlags] using flagsRun
  have joined := originalStreamThen (originalStreamThen lateDone earlyDone) flagsDone
  simpa only [lateTapes,originalStreamCfg,originalStreamLogSize,show late.length+1+(early.length+1)+(flags.length+1) =
    early.length+late.length+flags.length+3 by omega] using joined

private noncomputable def originalStreamGateRun {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n))
    (log : OriginalStreamLog) :
    let seen := distinctNonselfTrace past
    let input := encodeSteinerForestOriginalArrivalStream cutoff past arrivals
    OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) input log)
      (originalStreamCfg (some .inspect) (steinerForestOriginalUnreadFlag (!arrivals.isEmpty)::input) log)
      (2*(originalStreamRows seen.reverse).length+2*(cutoff-seen.length)+6) := by
  intro seen input
  let unread := originalStreamRows arrivals
  have vacant (k : Fin 2) : (originalStreamCfg none [] log).stk (originalStreamGateSlots k) = [] := by
    fin_cases k <;> rfl
  have ran := originalStreamMount originalStreamGateSlots 0 rfl OriginalStreamGate.m originalStreamGateTag rfl
    OriginalStreamGate.main OriginalStreamGate.initialState rfl .inspect (fun _ => rfl) log vacant
    (steinerUnaryForestOriginalUnreadGateMachine_run seen.reverse (cutoff-seen.length) unread)
  change OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) input log)
    (originalStreamCfg (some .inspect) (steinerForestOriginalUnreadFlag (!unread.isEmpty)::input) log) _ at ran
  have empty : unread.isEmpty = arrivals.isEmpty := steinerForestOriginalRoundArrivals_isEmpty arrivals
  rw [empty] at ran
  exact ran

private theorem originalStreamInputNext_size {n : ℕ} (cutoff : ℕ) (past later : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    (encodeSteinerForestOriginalArrivalStream cutoff (past++[demand]) later).length ≤
      (encodeSteinerForestOriginalArrivalStream cutoff past (demand::later)).length := by
  let seen := distinctNonselfTrace past
  let next := distinctNonselfTrace (past++[demand])
  let word := steinerForestOriginalRoundArrivalWord demand
  let tail := originalStreamRows later
  change (encodeSteinerForestOriginalNextArrival next.reverse (cutoff-next.length) tail).length ≤
    (encodeSteinerForestOriginalNextArrival seen.reverse (cutoff-seen.length) (word++tail)).length
  rw [encodeSteinerForestOriginalNextArrival_length,encodeSteinerForestOriginalNextArrival_length,List.length_append]
  have grows := steinerForestOriginalDemandFresh_append demand past
  change next = if steinerForestOriginalDemandFresh demand seen then seen++[demand] else seen at grows
  cases fresh : steinerForestOriginalDemandFresh demand seen with
  | false =>
    have same : next = seen := by simpa [fresh] using grows
    rw [same]
    omega
  | true =>
    have added : next = seen++[demand] := by simpa only [fresh,ite_true] using grows
    rw [added]
    simp only [List.length_append,List.length_singleton,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons]
    have remaining : cutoff-(seen.length+1) ≤ cutoff-seen.length := by omega
    change word.length+(originalStreamRows seen.reverse).length+(cutoff-(seen.length+1))+tail.length+2 ≤
      (originalStreamRows seen.reverse).length+(cutoff-seen.length)+(word.length+tail.length)+2
    omega

private noncomputable def originalStreamOneRun {n : ℕ} (cutoff span : ℕ) (past later : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (log : OriginalStreamLog)
    (fits : (encodeSteinerForestOriginalArrivalStream cutoff past (demand::later)).length ≤ span) :
    let phase := originalStreamPhase cutoff past demand
    OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry)
      (encodeSteinerForestOriginalArrivalStream cutoff past (demand::later)) log)
      (originalStreamCfg (some originalStreamGateEntry) (encodeSteinerForestOriginalArrivalStream cutoff (past++[demand]) later)
        (originalStreamAdd log phase demand)) (30*span) := by
  intro phase
  let prior := distinctNonselfTrace past
  let quota := cutoff-prior.length
  let word := steinerForestOriginalRoundArrivalWord demand
  let unread := originalStreamRows later
  let accepted := originalStreamRows (steinerForestOriginalPhaseAccepted phase demand)
  let input := encodeSteinerForestOriginalArrivalStream cutoff past (demand::later)
  let next := encodeSteinerForestOriginalArrivalStream cutoff (past++[demand]) later
  let framed := (encodeSteinerForestOriginalNextArrival prior.reverse quota word).length
  have gate := originalStreamGateRun cutoff past (demand::later) log
  change OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) input log)
    (originalStreamCfg (some .inspect) (steinerForestOriginalUnreadFlag true::input) log) _ at gate
  have openGate := originalStreamInspectRun true input log
  have vacant (k : Fin 8) : (originalStreamCfg none [] log).stk (originalStreamArrivalSlots k) = [] := by
    fin_cases k <;> rfl
  have classify := originalStreamMount originalStreamArrivalSlots 0 rfl OriginalStreamArrival.m originalStreamArrivalTag rfl
    OriginalStreamArrival.main OriginalStreamArrival.initialState rfl .select (fun _ => rfl) log vacant
    (steinerUnaryForestOriginalClassifiedArrivalMachine_run demand prior.reverse quota unread)
  change OriginalStreamRun (originalStreamCfg (some originalStreamArrivalEntry) input log)
    (originalStreamCfg (some .select) (steinerForestOriginalClassifiedArrivalAnswer demand prior.reverse quota unread) log)
    (steinerUnaryForestOriginalClassifiedArrivalClock.eval framed) at classify
  have frame := (steinerForestOriginalClassifiedArrivalAnswer_trace cutoff demand past unread).1
  change steinerForestOriginalClassifiedArrivalAnswer demand prior.reverse quota unread =
    steinerOriginalDemandPhaseFlag phase::(accepted++originalStreamBoundary::next) at frame
  rw [frame] at classify
  have mark := originalStreamSelectRun phase (accepted++originalStreamBoundary::next) log
  have collect := originalStreamCollectRun phase demand next log
  have joined := originalStreamThen (originalStreamThen (originalStreamThen (originalStreamThen gate openGate) classify) mark) collect
  have inspectedLength := encodeSteinerForestOriginalNextArrival_length prior.reverse quota word
  change framed = (originalStreamRows prior.reverse).length+quota+word.length+2 at inspectedLength
  have inputLength := encodeSteinerForestOriginalNextArrival_length prior.reverse quota (word++unread)
  change input.length = (originalStreamRows prior.reverse).length+quota+(word++unread).length+2 at inputLength
  have fieldLength : accepted.length ≤ word.length := by
    change (originalStreamRows (steinerForestOriginalPhaseAccepted phase demand)).length ≤ word.length
    cases phase <;> simp [steinerForestOriginalPhaseAccepted,originalStreamRows,word]
  change OriginalStreamRun _ _ (2*(originalStreamRows prior.reverse).length+2*quota+6+1+
    steinerUnaryForestOriginalClassifiedArrivalClock.eval framed+1+(accepted.length+1)) at joined
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  change input.length ≤ span at fits
  simp only [steinerUnaryForestOriginalClassifiedArrivalClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    inspectedLength,List.length_append] at inputLength ⊢
  omega

private noncomputable def originalStreamLoop {n : ℕ} (cutoff span : ℕ) (past arrivals : List (Fin n × Fin n))
    (log : OriginalStreamLog) (fits : (encodeSteinerForestOriginalArrivalStream cutoff past arrivals).length ≤ span) :
    let finished := originalStreamAppendRoutes log (steinerForestOriginalStreamRoutes cutoff past arrivals)
    OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) (encodeSteinerForestOriginalArrivalStream cutoff past arrivals) log)
      (originalStreamCfg none (originalStreamAssembled finished (encodeSteinerForestOriginalArrivalStream cutoff (past++arrivals) []))
        originalStreamEmpty) ((arrivals.length+1)*(30*span)+originalStreamLogSize finished+3) := by
  induction arrivals generalizing past log with
  | nil =>
    let prior := distinctNonselfTrace past
    let quota := cutoff-prior.length
    let frontier := encodeSteinerForestOriginalArrivalStream cutoff past []
    have gate := originalStreamGateRun cutoff past [] log
    change OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) frontier log)
      (originalStreamCfg (some .inspect) (steinerForestOriginalUnreadFlag false::frontier) log)
      (2*(originalStreamRows prior.reverse).length+2*quota+6) at gate
    have openGate := originalStreamInspectRun false frontier log
    have assemble := originalStreamFinishRun frontier log
    have joined := originalStreamThen (originalStreamThen gate openGate) assemble
    have unchanged : originalStreamAppendRoutes log (steinerForestOriginalStreamRoutes cutoff past []) = log := by
      cases log
      simp [originalStreamAppendRoutes,steinerForestOriginalStreamRoutes,steinerForestOriginalStreamPhaseRows,originalStreamRows]
    simp only [unchanged,List.append_nil,List.length_nil,Nat.zero_add,one_mul]
    refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
    have size := encodeSteinerForestOriginalNextArrival_length prior.reverse quota []
    change frontier.length = (originalStreamRows prior.reverse).length+quota+[].length+2 at size
    change frontier.length ≤ span at fits
    simp only [List.length_nil] at size
    omega
  | cons demand later ih =>
    let phase := originalStreamPhase cutoff past demand
    let nextPast := past++[demand]
    let nextLog := originalStreamAdd log phase demand
    have nextFits : (encodeSteinerForestOriginalArrivalStream cutoff nextPast later).length ≤ span :=
      (originalStreamInputNext_size cutoff past later demand).trans fits
    have one := originalStreamOneRun cutoff span past later demand log fits
    have rest := ih nextPast nextLog nextFits
    have joined := originalStreamThen one rest
    have chronology : past++demand::later = nextPast++later := by simp [nextPast]
    have finalLog : originalStreamAppendRoutes log (steinerForestOriginalStreamRoutes cutoff past (demand::later)) =
        originalStreamAppendRoutes nextLog (steinerForestOriginalStreamRoutes cutoff nextPast later) :=
      originalStreamAppendRoutes_cons log phase demand _
    simp only [chronology,finalLog]
    refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
    simp only [List.length_cons,Nat.add_mul]
    omega

private theorem originalStreamLogSize_add {n : ℕ} (log : OriginalStreamLog) (phase : SteinerOriginalDemandPhase)
    (demand : Fin n × Fin n) :
    originalStreamLogSize (originalStreamAdd log phase demand) ≤
      originalStreamLogSize log+(steinerForestOriginalRoundArrivalWord demand).length+1 := by
  cases phase <;> simp [originalStreamLogSize,originalStreamAdd,List.length_append] <;> omega

private theorem originalStreamLogSize_end {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) (log : OriginalStreamLog) :
    originalStreamLogSize (originalStreamAppendRoutes log (steinerForestOriginalStreamRoutes cutoff past arrivals)) ≤
      originalStreamLogSize log+(originalStreamRows arrivals).length+arrivals.length := by
  induction arrivals generalizing past log with
  | nil =>
    simp [originalStreamAppendRoutes,steinerForestOriginalStreamRoutes,steinerForestOriginalStreamPhaseRows,originalStreamRows]
  | cons demand later ih =>
    let phase := originalStreamPhase cutoff past demand
    let nextLog := originalStreamAdd log phase demand
    let more := steinerForestOriginalStreamRoutes cutoff (past++[demand]) later
    change originalStreamLogSize (originalStreamAppendRoutes log ((phase,demand)::more)) ≤
      originalStreamLogSize log+(steinerForestOriginalRoundArrivalWord demand++originalStreamRows later).length+(later.length+1)
    rw [originalStreamAppendRoutes_cons]
    have bound := ih (past++[demand]) nextLog
    have growth := originalStreamLogSize_add log phase demand
    change originalStreamLogSize (originalStreamAppendRoutes nextLog more) ≤ _ at bound
    change originalStreamLogSize nextLog ≤ _ at growth
    change originalStreamLogSize (originalStreamAppendRoutes nextLog more) ≤ _
    simp only [List.length_append]
    omega

private theorem originalStreamRows_length_le {n : ℕ} (arrivals : List (Fin n × Fin n)) :
    arrivals.length ≤ (originalStreamRows arrivals).length := by
  induction arrivals with
  | nil => rfl
  | cons demand later ih =>
    change later.length+1 ≤ (steinerForestOriginalRoundArrivalWord demand++originalStreamRows later).length
    simp only [List.length_append,steinerForestOriginalRoundArrivalWord_length]
    omega

/-- The number of inspected symbols over the whole supplied stream is bounded by a quadratic in its input word length. -/
noncomputable def steinerUnaryForestOriginalArrivalStreamClock : Polynomial ℕ :=
  Polynomial.C 30*Polynomial.X^2+Polynomial.C 32*Polynomial.X+Polynomial.C 3

/-- Execute the complete native routing loop, including the empty list and a resumed chronological prefix. -/
noncomputable def steinerUnaryForestOriginalArrivalStreamMachine_run {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) :
    let input := encodeSteinerForestOriginalArrivalStream cutoff past arrivals
    let output := steinerForestOriginalArrivalStreamAnswer cutoff past arrivals
    TM2OutputsInTime steinerUnaryForestOriginalArrivalStreamMachine input (some output)
      (steinerUnaryForestOriginalArrivalStreamClock.eval input.length) := by
  intro input output
  let finished := originalStreamAppendRoutes originalStreamEmpty (steinerForestOriginalStreamRoutes cutoff past arrivals)
  have loop := originalStreamLoop cutoff input.length past arrivals originalStreamEmpty le_rfl
  change OriginalStreamRun (originalStreamCfg (some originalStreamGateEntry) input originalStreamEmpty)
    (originalStreamCfg none output originalStreamEmpty) ((arrivals.length+1)*(30*input.length)+originalStreamLogSize finished+3) at loop
  have start : originalStreamCfg (some originalStreamGateEntry) input originalStreamEmpty = initList OriginalStreamHost input := by
    apply congrArg (TM2.Cfg.mk (some originalStreamGateEntry) originalStreamInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalStreamCfg none output originalStreamEmpty = haltList OriginalStreamHost output := by
    apply congrArg (TM2.Cfg.mk none originalStreamInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at loop
  have inputBound := encodeSteinerForestOriginalNextArrival_length (distinctNonselfTrace past).reverse
    (cutoff-(distinctNonselfTrace past).length) (originalStreamRows arrivals)
  change input.length = _ at inputBound
  have letters : (originalStreamRows arrivals).length ≤ input.length := by omega
  have count : arrivals.length ≤ input.length := (originalStreamRows_length_le arrivals).trans letters
  have outputBound := originalStreamLogSize_end cutoff past arrivals originalStreamEmpty
  change originalStreamLogSize finished ≤ 0+(originalStreamRows arrivals).length+arrivals.length at outputBound
  have countWork := Nat.mul_le_mul_right (30*input.length) (Nat.succ_le_succ count)
  change (arrivals.length+1)*(30*input.length) ≤ (input.length+1)*(30*input.length) at countWork
  refine ⟨loop.toEvalsTo,loop.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalArrivalStreamClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  rw [show 30*input.length^2+32*input.length+3 = (input.length+1)*(30*input.length)+2*input.length+3 by ring]
  omega

private theorem originalStreamFinalFrontier_length_le {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) :
    (encodeSteinerForestOriginalArrivalStream cutoff (past++arrivals) []).length ≤
      (encodeSteinerForestOriginalArrivalStream cutoff past arrivals).length := by
  induction arrivals generalizing past with
  | nil => simp only [List.append_nil,le_refl]
  | cons demand later ih =>
    rw [show past++demand::later = (past++[demand])++later by simp]
    exact (ih (past++[demand])).trans (originalStreamInputNext_size cutoff past later demand)

/-- The complete routing reply retains a bounded frontier and at most two new symbols per input symbol, plus delimiters. -/
theorem steinerForestOriginalArrivalStreamAnswer_length_le {n : ℕ} (cutoff : ℕ) (past arrivals : List (Fin n × Fin n)) :
    (steinerForestOriginalArrivalStreamAnswer cutoff past arrivals).length ≤
      3*(encodeSteinerForestOriginalArrivalStream cutoff past arrivals).length+3 := by
  let input := encodeSteinerForestOriginalArrivalStream cutoff past arrivals
  let frontier := encodeSteinerForestOriginalArrivalStream cutoff (past++arrivals) []
  let finished := originalStreamAppendRoutes originalStreamEmpty (steinerForestOriginalStreamRoutes cutoff past arrivals)
  have frontierBound : frontier.length ≤ input.length := originalStreamFinalFrontier_length_le cutoff past arrivals
  have inputSize := encodeSteinerForestOriginalNextArrival_length (distinctNonselfTrace past).reverse
    (cutoff-(distinctNonselfTrace past).length) (originalStreamRows arrivals)
  change input.length = _ at inputSize
  have count := originalStreamRows_length_le arrivals
  have logBound := originalStreamLogSize_end cutoff past arrivals originalStreamEmpty
  change originalStreamLogSize finished ≤ 0+(originalStreamRows arrivals).length+arrivals.length at logBound
  change (originalStreamAssembled finished frontier).length ≤ 3*input.length+3
  simp only [originalStreamAssembled,List.length_append,List.length_cons]
  unfold originalStreamLogSize at logBound
  omega

end OnlineReachabilityPreservers
