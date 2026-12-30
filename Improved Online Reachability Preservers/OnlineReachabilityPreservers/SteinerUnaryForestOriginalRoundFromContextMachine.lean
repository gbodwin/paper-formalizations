import OnlineReachabilityPreservers.SteinerUnaryForestOriginalScheduledRoundMachine

namespace OnlineReachabilityPreservers

/-- The graph scheduler's own row symbols install directly in the original round input. -/
def steinerForestOriginalScheduledRoundScheduleWire (row : SteinerUnaryRoundingRowSymbol) :
    SteinerForestScheduledLegEndpointSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl row))))))

/-- The native graph-derived schedule is the exact live suffix of the original rounding input. -/
theorem encodeSteinerForestOriginalScheduledRound_from_scheduler {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,steinerForestOriginalRoundingJobs h graph.toFinset⟩ =
      steinerForestOriginalScheduledRoundContext h graph arrivals tape++
        (steinerUnaryForestOriginalRoundingJobsAnswer h graph).map steinerForestOriginalScheduledRoundScheduleWire := by
  rw [encodeSteinerForestOriginalScheduledJob_parts,steinerForestScheduledJobDispatchContinuation,
    encodeSteinerForestRoundingJobStream_original]
  simp only [List.map_map]
  rfl


open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalRoundSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalRoundScheduler (h : ℕ) := steinerUnaryForestOriginalRoundingJobsMachine h
private abbrev OriginalRoundLoop (h : ℕ) := steinerUnaryForestOriginalScheduledRoundMachine h
private abbrev RoundSchedulerLabel := (OriginalRoundScheduler 0).Λ
private abbrev RoundSchedulerRegister := (OriginalRoundScheduler 0).σ
private abbrev RoundLoopLabel := (OriginalRoundLoop 0).Λ
private abbrev RoundLoopRegister := (OriginalRoundLoop 0).σ

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalRoundSymbol := (OriginalRoundLoop 0).Γk₀Fin
private instance : Fintype RoundSchedulerLabel := (OriginalRoundScheduler 0).ΛFin
private instance : Fintype RoundSchedulerRegister := (OriginalRoundScheduler 0).σFin
private instance : Fintype RoundLoopLabel := (OriginalRoundLoop 0).ΛFin
private instance : Fintype RoundLoopRegister := (OriginalRoundLoop 0).σFin

private def roundFromContextGraphWire (atom : SteinerUnaryRoundingRowSymbol) : OriginalRoundSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def roundFromContextReadGraph : OriginalRoundSymbol → Option SteinerUnaryRoundingRowSymbol
  | .inr (.inl (.inr (.inr token))) => some token
  | _ => none

private abbrev roundFromContextGraphAtom := steinerForestOriginalScheduledJobGraphAtom

private inductive RoundFromContextMove where
  | feedGraph | emitJobs | restore
  deriving DecidableEq
private instance : Fintype RoundFromContextMove where
  elems := {.feedGraph,.emitJobs,.restore}
  complete move := by cases move <;> decide

private inductive RoundFromContextLabel where
  | scan | retag | finish
  | move (phase : RoundFromContextMove)
  | schedule (label : RoundSchedulerLabel)
  | round (label : RoundLoopLabel)
  deriving Fintype

private abbrev RoundFromContextRegister := Option OriginalRoundSymbol × RoundSchedulerRegister × RoundLoopRegister
private abbrev RoundFromContextCode :=
  StackMachineTag.Program (Fin 99) OriginalRoundSymbol RoundFromContextLabel RoundFromContextRegister
private def roundFromContextRegister (seen : Option OriginalRoundSymbol) : RoundFromContextRegister :=
  (seen,(OriginalRoundScheduler 0).initialState,(OriginalRoundLoop 0).initialState)
private def roundFromContextInitial := roundFromContextRegister none
private def roundFromContextScheduleEntry : RoundFromContextLabel := .schedule (OriginalRoundScheduler 0).main
private def roundFromContextLoopEntry : RoundFromContextLabel := .round (OriginalRoundLoop 0).main
private def roundFromContextScheduleSlots : Fin 29 ↪ Fin 99 := Fin.castLEEmb (by decide)
private def roundFromContextLoopSlots : Fin 97 ↪ Fin 99 := Fin.castLEEmb (by decide)

private def roundFromContextScheduleTag : StackMachineTag SteinerUnaryRoundingRowSymbol OriginalRoundSymbol
    RoundSchedulerLabel RoundFromContextLabel RoundSchedulerRegister RoundFromContextRegister where
  writeSymbol := roundFromContextGraphWire
  readSymbol := roundFromContextReadGraph
  writeRegister r := (none,r,(OriginalRoundLoop 0).initialState)
  readRegister r := r.2.1
  writeLabel := .schedule
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundFromContextLoopTag : StackMachineTag OriginalRoundSymbol OriginalRoundSymbol
    RoundLoopLabel RoundFromContextLabel RoundLoopRegister RoundFromContextRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(OriginalRoundScheduler 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundFromContextMove (source destination : Fin 99) (apart : source ≠ destination)
    (phase : RoundFromContextMove) (next : RoundFromContextLabel) :
    StackPrefixMove (Fin 99) OriginalRoundSymbol RoundFromContextLabel RoundFromContextRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := .move phase
  after := some next
  initial := roundFromContextInitial
  record := roundFromContextRegister
  read := Prod.fst
  read_record _ := rfl

private def roundFromContextPart : RoundFromContextMove →
    StackPrefixMove (Fin 99) OriginalRoundSymbol RoundFromContextLabel RoundFromContextRegister
  | .feedGraph => roundFromContextMove 97 5 (by decide) .feedGraph roundFromContextScheduleEntry
  | .emitJobs => roundFromContextMove 97 0 (by decide) .emitJobs (.move .restore)
  | .restore => roundFromContextMove 98 0 (by decide) .restore roundFromContextLoopEntry

private def roundFromContextNext (label : RoundFromContextLabel) : RoundFromContextCode :=
  load (fun _ => roundFromContextInitial) (goto fun _ => label)

private def roundFromContextSeenGraph (r : RoundFromContextRegister) : Option OriginalRoundSymbol :=
  (r.1.bind roundFromContextGraphAtom).map roundFromContextGraphWire
private def roundFromContextSeenJob (r : RoundFromContextRegister) : Option OriginalRoundSymbol :=
  (r.1.bind roundFromContextReadGraph).map steinerForestOriginalScheduledRoundScheduleWire

private def roundFromContextProgram (h : ℕ) : RoundFromContextLabel → RoundFromContextCode
  | .scan => pop 0 (fun _ => roundFromContextRegister) <|
      branch (fun r => r.1.isSome)
        (push 98 (fun r => r.1.getD default) <|
          branch (fun r => (roundFromContextSeenGraph r).isSome)
            (push 97 (fun r => (roundFromContextSeenGraph r).getD default) (roundFromContextNext .scan))
            (roundFromContextNext .scan))
        (roundFromContextNext (.move .feedGraph))
  | .move phase => (roundFromContextPart phase).code
  | .schedule label => StackIndexEmbedding.statement roundFromContextScheduleSlots
      (roundFromContextScheduleTag.returningStatement .retag ((OriginalRoundScheduler h).m label))
  | .retag => pop 8 (fun _ => roundFromContextRegister) <|
      branch (fun r => (roundFromContextSeenJob r).isSome)
        (push 97 (fun r => (roundFromContextSeenJob r).getD default) (roundFromContextNext .retag))
        (roundFromContextNext (.move .emitJobs))
  | .round label => StackIndexEmbedding.statement roundFromContextLoopSlots
      (roundFromContextLoopTag.returningStatement .finish ((OriginalRoundLoop h).m label))
  | .finish => halt

/-- Generate jobs from the original graph field and run the resulting original round. -/
abbrev steinerUnaryForestOriginalRoundFromContextMachine (h : ℕ) : FinTM2 where
  K := Fin 99
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalRoundSymbol
  Λ := RoundFromContextLabel
  σ := RoundFromContextRegister
  m := roundFromContextProgram h
  main := .scan
  initialState := roundFromContextInitial

private abbrev RoundFromContextHost := steinerUnaryForestOriginalRoundFromContextMachine

private noncomputable def roundFromContextInputBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+steinerUnaryForestOriginalRoundingJobsSize h

/-- Scheduling, copying, and one full native round have a uniform polynomial bound at fixed height. -/
noncomputable def steinerUnaryForestOriginalRoundFromContextClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRoundingJobsClock h+
    (steinerUnaryForestOriginalScheduledRoundClock h).comp (roundFromContextInputBound h)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 2*steinerUnaryForestOriginalRoundingJobsSize h+Polynomial.C 6


private structure RoundFromContextTapes where
  active : List OriginalRoundSymbol := []
  graph : List OriginalRoundSymbol := []
  jobs : List OriginalRoundSymbol := []
  pending : List OriginalRoundSymbol := []
  context : List OriginalRoundSymbol := []

private def RoundFromContextTapes.stack (tapes : RoundFromContextTapes) : Fin 99 → List OriginalRoundSymbol :=
  Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => []) 98 tapes.context)
    97 tapes.pending) 8 tapes.jobs) 5 tapes.graph) 0 tapes.active
private def roundFromContextCfg (h : ℕ) (label : Option RoundFromContextLabel) (tapes : RoundFromContextTapes) : (RoundFromContextHost h).Cfg :=
  ⟨label,roundFromContextInitial,tapes.stack⟩
private abbrev RoundFromContextRun {h : ℕ} (a b : (RoundFromContextHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (RoundFromContextHost h).step a (some b) time
private def roundFromContextThen {h : ℕ} {a b c : (RoundFromContextHost h).Cfg} {x y : ℕ} (first : RoundFromContextRun (h := h) a b x)
    (second : RoundFromContextRun (h := h) b c y) : RoundFromContextRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def roundFromContextTick {h : ℕ} {a b : (RoundFromContextHost h).Cfg} (step : (RoundFromContextHost h).step a = some b) :
    RoundFromContextRun (h := h) a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem RoundFromContextTapes.readActive (tapes : RoundFromContextTapes) : tapes.stack 0 = tapes.active :=
  Function.update_self ..
private theorem RoundFromContextTapes.readJobs (tapes : RoundFromContextTapes) : tapes.stack 8 = tapes.jobs := by
  simp only [stack,Function.update_of_ne (by decide : (8 : Fin 99) ≠ 0),Function.update_of_ne (by decide : (8 : Fin 99) ≠ 5),
    Function.update_self]
private theorem RoundFromContextTapes.readPending (tapes : RoundFromContextTapes) : tapes.stack 97 = tapes.pending := by
  simp only [stack,Function.update_of_ne (by decide : (97 : Fin 99) ≠ 0),Function.update_of_ne (by decide : (97 : Fin 99) ≠ 5),
    Function.update_of_ne (by decide : (97 : Fin 99) ≠ 8),Function.update_self]
private theorem RoundFromContextTapes.readContext (tapes : RoundFromContextTapes) : tapes.stack 98 = tapes.context := by
  simp only [stack,Function.update_of_ne (by decide : (98 : Fin 99) ≠ 0),Function.update_of_ne (by decide : (98 : Fin 99) ≠ 5),
    Function.update_of_ne (by decide : (98 : Fin 99) ≠ 8),Function.update_of_ne (by decide : (98 : Fin 99) ≠ 97),
    Function.update_self]

private theorem RoundFromContextTapes.setActive (tapes : RoundFromContextTapes) (word : List OriginalRoundSymbol) :
    Function.update tapes.stack 0 word = ({tapes with active := word} : RoundFromContextTapes).stack := by
  simp only [stack,Function.update_idem]
private theorem RoundFromContextTapes.setGraph (tapes : RoundFromContextTapes) (word : List OriginalRoundSymbol) :
    Function.update tapes.stack 5 word = ({tapes with graph := word} : RoundFromContextTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 99) ≠ 5),Function.update_idem]
private theorem RoundFromContextTapes.setJobs (tapes : RoundFromContextTapes) (word : List OriginalRoundSymbol) :
    Function.update tapes.stack 8 word = ({tapes with jobs := word} : RoundFromContextTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 99) ≠ 8),Function.update_comm (by decide : (5 : Fin 99) ≠ 8),Function.update_idem]
private theorem RoundFromContextTapes.setPending (tapes : RoundFromContextTapes) (word : List OriginalRoundSymbol) :
    Function.update tapes.stack 97 word = ({tapes with pending := word} : RoundFromContextTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 99) ≠ 97),Function.update_comm (by decide : (5 : Fin 99) ≠ 97),
    Function.update_comm (by decide : (8 : Fin 99) ≠ 97),Function.update_idem]
private theorem RoundFromContextTapes.setContext (tapes : RoundFromContextTapes) (word : List OriginalRoundSymbol) :
    Function.update tapes.stack 98 word = ({tapes with context := word} : RoundFromContextTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 99) ≠ 98),Function.update_comm (by decide : (5 : Fin 99) ≠ 98),
    Function.update_comm (by decide : (8 : Fin 99) ≠ 98),Function.update_comm (by decide : (97 : Fin 99) ≠ 98),
    Function.update_idem]

private def roundFromContextScanRun (h : ℕ) (word graph context : List OriginalRoundSymbol) :
    let read := (word.filterMap roundFromContextGraphAtom).map roundFromContextGraphWire
    RoundFromContextRun (h := h) (roundFromContextCfg h (some .scan) {active := word,pending := graph,context := context})
      (roundFromContextCfg h (some (.move .feedGraph)) {pending := read.reverse++graph,context := word.reverse++context})
      (word.length+1) := by
  induction word generalizing graph context with
  | nil =>
    simp only [List.filterMap_nil,List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
    apply roundFromContextTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RoundFromContextLabel.move .feedGraph)) roundFromContextInitial)
    exact RoundFromContextTapes.setActive {pending := graph,context := context} []
  | cons letter word ih =>
    let next := ((roundFromContextGraphAtom letter).map roundFromContextGraphWire).toList++graph
    have tick : RoundFromContextRun (h := h)
        (roundFromContextCfg h (some .scan) {active := letter::word,pending := graph,context := context})
        (roundFromContextCfg h (some .scan) {active := word,pending := next,context := letter::context}) 1 := by
      apply roundFromContextTick (h := h)
      change some (TM2.stepAux (roundFromContextProgram h .scan) roundFromContextInitial
        ({active := letter::word,pending := graph,context := context} : RoundFromContextTapes).stack) = _
      simp only [roundFromContextProgram,TM2.stepAux,RoundFromContextTapes.readActive,List.head?_cons,List.tail_cons,
        roundFromContextRegister,Option.isSome_some,Bool.cond_true,Option.getD_some,RoundFromContextTapes.setActive,
        RoundFromContextTapes.readContext,RoundFromContextTapes.setContext,roundFromContextSeenGraph,Option.bind_some,next]
      cases roundFromContextGraphAtom letter with
      | none => rfl
      | some atom =>
        simp only [Option.map_some,Option.isSome_some,Bool.cond_true,Option.getD_some,RoundFromContextTapes.readPending,
          RoundFromContextTapes.setPending,Option.toList_some,List.singleton_append]
        rfl
    have run := roundFromContextThen tick (ih next (letter::context))
    have read : (((letter::word).filterMap roundFromContextGraphAtom).map roundFromContextGraphWire).reverse++graph =
        ((word.filterMap roundFromContextGraphAtom).map roundFromContextGraphWire).reverse++next := by
      cases seen : roundFromContextGraphAtom letter <;> simp [next,seen,List.append_assoc]
    dsimp only
    rw [read]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using run

private def roundFromContextFeedRun (h : ℕ) (graph context : List OriginalRoundSymbol) :
    RoundFromContextRun (h := h) (roundFromContextCfg h (some (.move .feedGraph)) {pending := graph.reverse,context := context})
      (roundFromContextCfg h (some roundFromContextScheduleEntry) {graph := graph,context := context}) (graph.length+1) := by
  let tapes : RoundFromContextTapes := {pending := graph.reverse,context := context}
  have run := (roundFromContextPart .feedGraph).runAll (host := roundFromContextProgram h) rfl graph.reverse
    tapes.stack tapes.readPending rfl
  have after : (roundFromContextPart .feedGraph).afterTapes graph.reverse [] tapes.stack =
      ({graph := graph,context := context} : RoundFromContextTapes).stack := by
    change Function.update (Function.update tapes.stack 5 ([]++graph.reverse.reverse++[])) 97 [] = _
    simp only [tapes,List.nil_append,List.append_nil,List.reverse_reverse,RoundFromContextTapes.setGraph,RoundFromContextTapes.setPending]
  rw [after,List.length_reverse] at run
  exact run

private def roundFromContextRetagRun (h : ℕ) (rows : List SteinerUnaryRoundingRowSymbol) (acc context : List OriginalRoundSymbol) :
    let tagged := rows.map roundFromContextGraphWire
    let ready := rows.map steinerForestOriginalScheduledRoundScheduleWire
    RoundFromContextRun (h := h) (roundFromContextCfg h (some .retag) {jobs := tagged,pending := acc,context := context})
      (roundFromContextCfg h (some (.move .emitJobs)) {pending := ready.reverse++acc,context := context}) (rows.length+1) := by
  induction rows generalizing acc with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
    apply roundFromContextTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RoundFromContextLabel.move .emitJobs)) roundFromContextInitial)
    exact RoundFromContextTapes.setJobs {pending := acc,context := context} []
  | cons row rows ih =>
    let letter := steinerForestOriginalScheduledRoundScheduleWire row
    let word := rows.map roundFromContextGraphWire
    have one : RoundFromContextRun (h := h)
        (roundFromContextCfg h (some .retag) {jobs := roundFromContextGraphWire row::word,pending := acc,context := context})
        (roundFromContextCfg h (some .retag) {jobs := word,pending := letter::acc,context := context}) 1 := by
      apply roundFromContextTick (h := h)
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some RoundFromContextLabel.retag) roundFromContextInitial)
      rw [RoundFromContextTapes.setJobs,RoundFromContextTapes.readPending,RoundFromContextTapes.setPending]
      rfl
    have run := roundFromContextThen one (ih (letter::acc))
    simpa only [word,letter,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using run

private def roundFromContextFrame (h : ℕ) (rows context : List OriginalRoundSymbol) :
    RoundFromContextRun (h := h) (roundFromContextCfg h (some (.move .emitJobs)) {pending := rows.reverse,context := context.reverse})
      (roundFromContextCfg h (some roundFromContextLoopEntry) {active := context++rows}) (rows.length+context.length+2) := by
  let before : RoundFromContextTapes := {pending := rows.reverse,context := context.reverse}
  let ready : RoundFromContextTapes := {active := rows,context := context.reverse}
  have feed := (roundFromContextPart .emitJobs).runAll (host := roundFromContextProgram h) rfl rows.reverse
    before.stack before.readPending rfl
  have fed : (roundFromContextPart .emitJobs).afterTapes rows.reverse [] before.stack = ready.stack := by
    change Function.update (Function.update before.stack 0 ([]++rows.reverse.reverse++[])) 97 [] = _
    simp only [before,ready,List.nil_append,List.append_nil,List.reverse_reverse,
      RoundFromContextTapes.setActive,RoundFromContextTapes.setPending]
  rw [fed,List.length_reverse] at feed
  have restore := (roundFromContextPart .restore).runAll (host := roundFromContextProgram h) rfl context.reverse
    ready.stack ready.readContext rfl
  have restored : (roundFromContextPart .restore).afterTapes context.reverse [] ready.stack =
      ({active := context++rows} : RoundFromContextTapes).stack := by
    change Function.update (Function.update ready.stack 0 ([]++context.reverse.reverse++rows)) 98 [] = _
    simp only [ready,List.nil_append,List.reverse_reverse,RoundFromContextTapes.setActive,RoundFromContextTapes.setContext]
  rw [restored,List.length_reverse] at restore
  have a : RoundFromContextRun (h := h) (roundFromContextCfg h (some (.move .emitJobs)) before)
      (roundFromContextCfg h (some (.move .restore)) ready) (rows.length+1) := feed
  have b : RoundFromContextRun (h := h) (roundFromContextCfg h (some (.move .restore)) ready)
      (roundFromContextCfg h (some roundFromContextLoopEntry) {active := context++rows}) (context.length+1) := restore
  simpa only [show rows.length+1+(context.length+1) = rows.length+context.length+2 by omega] using roundFromContextThen a b


/-- The original graph word is present in the immutable context, before generating the schedule. -/
theorem steinerForestOriginalScheduledRoundContext_graph {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    (steinerForestOriginalScheduledRoundContext h graph arrivals tape).filterMap steinerForestOriginalScheduledJobGraphAtom =
      encodeSteinerUnaryGraphHopCodes graph := by
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let stream := steinerForestScheduledJobDispatchContinuation n []
  let wire (token : SteinerForestScheduledJobChoiceSymbol) : OriginalRoundSymbol := Sum.inr (Sum.inr token)
  have raw : encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,[]⟩ = context++stream.map wire :=
    encodeSteinerForestOriginalScheduledJob_parts h graph arrivals tape []
  have none : (stream.map wire).filterMap steinerForestOriginalScheduledJobGraphAtom = [] := by
    simp only [stream,steinerForestScheduledJobDispatchContinuation,List.map_map,List.filterMap_map]
    change (encodeSteinerForestRoundingJobStream ⟨n,[]⟩).filterMap (fun _ => none) = []
    exact List.filterMap_none _
  have found := steinerForestOriginalScheduledJob_graphAtoms h graph arrivals tape ⟨n,[]⟩
  rw [raw,List.filterMap_append,none,List.append_nil] at found
  exact found

private theorem roundFromContextOnlyContext (context : List OriginalRoundSymbol) :
    ({context := context} : RoundFromContextTapes).stack = Function.update (fun _ => []) 98 context := by
  funext slot
  by_cases here : slot = 98
  · subst slot
    exact RoundFromContextTapes.readContext {context := context}
  · simp [RoundFromContextTapes.stack,Function.update_apply,here]

private noncomputable def roundFromContextScheduleRun (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (context : List OriginalRoundSymbol) :
    let input := encodeSteinerUnaryGraphHopCodes graph
    let output := steinerUnaryForestOriginalRoundingJobsAnswer h graph
    RoundFromContextRun (h := h) (roundFromContextCfg h (some roundFromContextScheduleEntry)
      {graph := input.map roundFromContextGraphWire,context := context})
      (roundFromContextCfg h (some .retag) {jobs := output.map roundFromContextGraphWire,context := context})
      ((steinerUnaryForestOriginalRoundingJobsClock h).eval input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes graph
  let output := steinerUnaryForestOriginalRoundingJobsAnswer h graph
  let extra := ({context := context} : RoundFromContextTapes).stack
  have empty (slot : Fin 29) : extra (roundFromContextScheduleSlots slot) = [] := by
    change ({context := context} : RoundFromContextTapes).stack (roundFromContextScheduleSlots slot) = []
    rw [roundFromContextOnlyContext]
    apply Function.update_of_ne
    intro same
    have value : slot.val = 98 := congrArg Fin.val same
    omega
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton roundFromContextScheduleSlots roundFromContextScheduleTag .retag extra empty
    (initList (OriginalRoundScheduler h) input) 5 input roundFromContextScheduleEntry roundFromContextInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton roundFromContextScheduleSlots roundFromContextScheduleTag .retag extra empty
    (haltList (OriginalRoundScheduler h) output) 8 output .retag roundFromContextInitial rfl rfl (fun _ => rfl)
  have native := steinerUnaryForestOriginalRoundingJobsMachine_run h graph
  have run := StackIndexEmbedding.mountedReturn_run roundFromContextScheduleSlots roundFromContextScheduleTag .retag extra
    (base := (OriginalRoundScheduler h).m) (host := roundFromContextProgram h) (fun _ => rfl) native
  rw [begin,finish,show roundFromContextScheduleSlots 5 = 5 from rfl,show roundFromContextScheduleSlots 8 = 8 from rfl,
    RoundFromContextTapes.setGraph,RoundFromContextTapes.setJobs] at run
  exact run

private noncomputable def roundFromContextLoopRun (h : ℕ) {input output : List OriginalRoundSymbol} {time : ℕ}
    (native : TM2OutputsInTime (OriginalRoundLoop h) input (some output) time) :
    RoundFromContextRun (h := h) (roundFromContextCfg h (some roundFromContextLoopEntry) {active := input})
      (roundFromContextCfg h none {active := output}) (time+1) := by
  let extra := ({} : RoundFromContextTapes).stack
  have empty (slot : Fin 97) : extra (roundFromContextLoopSlots slot) = [] := by
    change ({} : RoundFromContextTapes).stack (roundFromContextLoopSlots slot) = []
    simp only [RoundFromContextTapes.stack,Function.update_eq_self]
  have begin := StackIndexEmbedding.mountedReturn_singleton roundFromContextLoopSlots roundFromContextLoopTag .finish extra empty rfl
    (initList (OriginalRoundLoop h) input) 0 input roundFromContextLoopEntry roundFromContextInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton roundFromContextLoopSlots roundFromContextLoopTag .finish extra empty rfl
    (haltList (OriginalRoundLoop h) output) 0 output .finish roundFromContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundFromContextLoopSlots roundFromContextLoopTag .finish extra
    (base := (OriginalRoundLoop h).m) (host := roundFromContextProgram h) (fun _ => rfl) native
  rw [begin,finish,show roundFromContextLoopSlots 0 = 0 from rfl,RoundFromContextTapes.setActive,RoundFromContextTapes.setActive] at run
  have last : RoundFromContextRun (h := h) (roundFromContextCfg h (some .finish) {active := output})
      (roundFromContextCfg h none {active := output}) 1 := roundFromContextTick (h := h) rfl
  exact roundFromContextThen run last

private theorem roundFromContextSingleton (h : ℕ) (label : Option RoundFromContextLabel) (word : List OriginalRoundSymbol) :
    roundFromContextCfg h label {active := word} = ⟨label,roundFromContextInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label roundFromContextInitial)
  rw [RoundFromContextTapes.stack,Function.update_eq_self,Function.update_eq_self,Function.update_eq_self,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 99 => []) 0 word slot

private theorem roundFromContextEval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1200000 in
private noncomputable def roundFromContextCompose (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (output : List OriginalRoundSymbol)
    (native : let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,steinerForestOriginalRoundingJobs h graph.toFinset⟩
      TM2OutputsInTime (OriginalRoundLoop h) raw (some output) ((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length)) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime (RoundFromContextHost h) context (some output) ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length) := by
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let nativeGraph := encodeSteinerUnaryGraphHopCodes graph
  let graphWord := nativeGraph.map roundFromContextGraphWire
  let schedule := steinerUnaryForestOriginalRoundingJobsAnswer h graph
  let jobs := schedule.map steinerForestOriginalScheduledRoundScheduleWire
  let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,steinerForestOriginalRoundingJobs h graph.toFinset⟩
  let X := context.length
  have actual := steinerForestOriginalScheduledRoundContext_graph h graph arrivals tape
  change context.filterMap roundFromContextGraphAtom = nativeGraph at actual
  have scan := roundFromContextScanRun h context [] []
  dsimp only at scan
  rw [actual,List.append_nil,List.append_nil] at scan
  have feed := roundFromContextFeedRun h graphWord context.reverse
  have generate := roundFromContextScheduleRun h graph context.reverse
  have retag := roundFromContextRetagRun h schedule [] context.reverse
  dsimp only at retag
  rw [List.append_nil] at retag
  have frame := roundFromContextFrame h jobs context
  have input : raw = context++jobs := encodeSteinerForestOriginalScheduledRound_from_scheduler h graph arrivals tape
  rw [← input] at frame
  have work := roundFromContextLoopRun h native
  have run := roundFromContextThen (roundFromContextThen (roundFromContextThen
    (roundFromContextThen (roundFromContextThen scan feed) generate) retag) frame) work
  rw [roundFromContextSingleton,roundFromContextSingleton] at run
  have graphFits : nativeGraph.length ≤ X := by
    rw [← actual]
    exact List.length_filterMap_le _ _
  have scheduleFits : schedule.length ≤ (steinerUnaryForestOriginalRoundingJobsSize h).eval X :=
    (steinerUnaryForestOriginalRoundingJobsAnswer_length_le h graph).trans
      (roundFromContextEval_mono (steinerUnaryForestOriginalRoundingJobsSize h) graphFits)
  have inputFits : raw.length ≤ (roundFromContextInputBound h).eval X := by
    rw [input,List.length_append]
    simp only [jobs,List.length_map,roundFromContextInputBound,Polynomial.eval_add,Polynomial.eval_X]
    exact Nat.add_le_add le_rfl scheduleFits
  have first := roundFromContextEval_mono (steinerUnaryForestOriginalRoundingJobsClock h) graphFits
  have second := roundFromContextEval_mono (steinerUnaryForestOriginalScheduledRoundClock h) inputFits
  change (steinerUnaryForestOriginalRoundingJobsClock h).eval nativeGraph.length ≤
    (steinerUnaryForestOriginalRoundingJobsClock h).eval X at first
  change (steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length ≤
    (steinerUnaryForestOriginalScheduledRoundClock h).eval ((roundFromContextInputBound h).eval X) at second
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change X+1+(graphWord.length+1)+(steinerUnaryForestOriginalRoundingJobsClock h).eval nativeGraph.length+(schedule.length+1)+
    (jobs.length+X+2)+((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length+1) ≤
    (steinerUnaryForestOriginalRoundFromContextClock h).eval X
  simp only [graphWord,jobs,List.length_map,steinerUnaryForestOriginalRoundFromContextClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]
  omega

/-- The original graph and arrival context natively generate and run the precise schedule, on every finite tape. -/
noncomputable def steinerUnaryForestOriginalRoundFromContextMachine_run {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let output := steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []
    TM2OutputsInTime (RoundFromContextHost h) context (some output)
      ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length) :=
  roundFromContextCompose h graph arrivals tape _ (steinerUnaryForestOriginalScheduledRoundMachine_run_original h graph arrivals tape)

/-- Complete decoding yields exactly the original round's route rows, from the graph-derived schedule. -/
noncomputable def steinerUnaryForestOriginalRoundFromContextMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let rows := jobs.attach.flatMap fun job =>
      steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals decoded.1.1 job.val job.property
    let output := steinerForestScheduledJobRouteRowsAnswer (rows.map steinerUnaryArcValues) [] .finished []
    TM2OutputsInTime (RoundFromContextHost h) context (some output)
      ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length) :=
  roundFromContextCompose h graph arrivals tape _
    (steinerUnaryForestOriginalScheduledRoundMachine_run_decoded h graph arrivals tape enough read)

noncomputable def steinerUnaryForestOriginalRoundFromContextSize (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (RoundFromContextHost h))*steinerUnaryForestOriginalRoundFromContextClock h

/-- The original round output has polynomial length in the original fixed context. -/
theorem steinerForestOriginalRoundFromContextAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    (steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []).length ≤
      (steinerUnaryForestOriginalRoundFromContextSize h).eval context.length := by
  intro context jobs
  simpa only [steinerUnaryForestOriginalRoundFromContextSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le (RoundFromContextHost h)
      (steinerUnaryForestOriginalRoundFromContextMachine_run h graph arrivals tape)

end OnlineReachabilityPreservers
