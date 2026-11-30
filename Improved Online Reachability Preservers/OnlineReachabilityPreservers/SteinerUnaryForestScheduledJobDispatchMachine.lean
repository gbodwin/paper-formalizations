import OnlineReachabilityPreservers.SteinerUnaryForestRawScheduledLegPathMachine

/-! Expand an accepted job and preserve the raw schedule on all decision outcomes. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev JobDispatchSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev JobDispatchWorker := steinerUnaryForestRawScheduledLegPathMachine
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype JobDispatchSymbol := JobDispatchWorker.Γk₀Fin
private instance : Fintype JobDispatchWorker.Λ := JobDispatchWorker.ΛFin
private instance : Fintype JobDispatchWorker.σ := JobDispatchWorker.σFin
private instance : Fintype SteinerForestScheduledTierOutcome where
  elems := {.finished,.sampleShort,.decodeShort,.decided false,.decided true}
  complete kind := by cases kind with
    | decided accepted => cases accepted <;> decide
    | _ => decide

private def jobDispatchGraphWire (token : SteinerUnaryCappedRowsSymbol) : JobDispatchSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))
private def jobDispatchChoiceWire (token : SteinerForestScheduledJobChoiceSymbol) : JobDispatchSymbol :=
  Sum.inr (Sum.inr token)
private def jobDispatchRowWire (token : SteinerForestRoundingJobLegSymbol) : SteinerForestScheduledJobChoiceSymbol :=
  Sum.inr (Sum.inr (Sum.inr token))
private def jobDispatchBoundary : JobDispatchSymbol := Sum.inl ()
private def jobDispatchStop : JobDispatchSymbol := jobDispatchChoiceWire (jobDispatchRowWire (Sum.inl false))
private def jobDispatchMark (kind : SteinerForestScheduledTierOutcome) : JobDispatchSymbol :=
  jobDispatchChoiceWire (Sum.inl (some kind))

/-- The original graph word precedes the exact answer from the scheduled-job checker. -/
def encodeSteinerForestScheduledJobDispatch {n : ℕ} (graph : List (Fin n × Fin n))
    (reply : List SteinerForestScheduledJobChoiceSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map jobDispatchGraphWire++
    jobDispatchBoundary::reply.map jobDispatchChoiceWire

/-- The bytes after each job carry its original vertex count and all later raw rows. -/
def steinerForestScheduledJobDispatchContinuation (n : ℕ) (rest : List SteinerForestRoundingJob) :
    List SteinerForestScheduledJobChoiceSymbol :=
  (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map jobDispatchRowWire

/-- A successful selection includes its original path. Each other job result carries its status and the same continuation. -/
def steinerForestScheduledJobDispatchAnswer {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) (kind : SteinerForestScheduledTierOutcome) :
    List SteinerForestScheduledLegEndpointSymbol :=
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
  let later := steinerForestScheduledJobDispatchContinuation n rest
  jobDispatchMark chosen::
    (if chosen = .decided true then
      let vertex := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
      let arc := heightForestLegArc (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex)
      steinerForestScheduledLegPathAnswer graph (heightForestLabel arc.1) (heightForestLabel arc.2) later
    else jobDispatchBoundary::later.map jobDispatchChoiceWire)

private inductive JobDispatchLabel where
  | saveGraph | inspect | returnGraph
  | route (label : JobDispatchWorker.Λ)
  | eraseGraph (kind : SteinerForestScheduledTierOutcome)
  | skipLeg (kind : SteinerForestScheduledTierOutcome)
  | accept | invalid
  deriving Fintype

private abbrev JobDispatchRegister := Option JobDispatchSymbol × JobDispatchWorker.σ
private abbrev JobDispatchCode := StackMachineTag.Program (Fin 37) JobDispatchSymbol JobDispatchLabel JobDispatchRegister
private def jobDispatchRegister (seen : Option JobDispatchSymbol) : JobDispatchRegister := (seen,JobDispatchWorker.initialState)
private def jobDispatchInitial := jobDispatchRegister none
private def jobDispatchRouteEntry : JobDispatchLabel := .route JobDispatchWorker.main
private def jobDispatchSlots : Fin 36 ↪ Fin 37 := Fin.castLEEmb (by decide)
private def jobDispatchTag : StackMachineTag JobDispatchSymbol JobDispatchSymbol JobDispatchWorker.Λ JobDispatchLabel
    JobDispatchWorker.σ JobDispatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def jobDispatchSave : StackPrefixMove (Fin 37) JobDispatchSymbol JobDispatchLabel JobDispatchRegister where
  source := 0
  destination := 36
  apart := by decide
  delimiter := some jobDispatchBoundary
  insert := []
  again := .saveGraph
  after := some .inspect
  initial := jobDispatchInitial
  record := jobDispatchRegister
  read := Prod.fst
  read_record _ := rfl

private def jobDispatchReturn : StackPrefixMove (Fin 37) JobDispatchSymbol JobDispatchLabel JobDispatchRegister where
  source := 36
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .returnGraph
  after := some jobDispatchRouteEntry
  initial := jobDispatchInitial
  record := jobDispatchRegister
  read := Prod.fst
  read_record _ := rfl

private def jobDispatchNext (label : JobDispatchLabel) : JobDispatchCode :=
  load (fun _ => jobDispatchInitial) (goto fun _ => label)
private def jobDispatchPut (token : JobDispatchSymbol) (rest : JobDispatchCode) : JobDispatchCode :=
  push 0 (fun _ => token) rest
private def jobDispatchHalt : JobDispatchCode := load (fun _ => jobDispatchInitial) halt
private def jobDispatchPop (slot : Fin 37) (rest : JobDispatchCode) : JobDispatchCode :=
  pop slot (fun _ => jobDispatchRegister) rest
private def jobDispatchMiss : Option JobDispatchSymbol → JobDispatchLabel
  | some (.inr (.inr (.inl (some kind)))) => .eraseGraph kind
  | _ => .invalid

private def jobDispatchProgram : JobDispatchLabel → JobDispatchCode
  | .saveGraph => jobDispatchSave.code
  | .returnGraph => jobDispatchReturn.code
  | .route label => StackIndexEmbedding.statement jobDispatchSlots
      (jobDispatchTag.returningStatement .accept (JobDispatchWorker.m label))
  | .inspect => jobDispatchPop 0 <|
      branch (fun r => decide (r.1 = some (jobDispatchMark (.decided true))))
        (jobDispatchPut (jobDispatchMark (.decided true)) (jobDispatchPut jobDispatchBoundary (jobDispatchNext .returnGraph)))
        (goto fun r => jobDispatchMiss r.1)
  | .eraseGraph kind => jobDispatchPop 36 <|
      branch (fun r => r.1.isSome) (jobDispatchNext (.eraseGraph kind))
        (if kind = .finished then jobDispatchPut (jobDispatchMark .finished) jobDispatchHalt
          else jobDispatchNext (.skipLeg kind))
  | .skipLeg kind => jobDispatchPop 0 <|
      branch (fun r => decide (r.1 = some jobDispatchStop))
        (jobDispatchPut jobDispatchBoundary (jobDispatchPut (jobDispatchMark kind) jobDispatchHalt))
        (branch (fun r => r.1.isNone) (jobDispatchNext .invalid) (jobDispatchNext (.skipLeg kind)))
  | .accept => jobDispatchPut (jobDispatchMark (.decided true)) jobDispatchHalt
  | .invalid => jobDispatchHalt

/-- Dispatch the exact selected route and distinguish rejection, both seed failures, and completion. -/
abbrev steinerUnaryForestScheduledJobDispatchMachine : FinTM2 where
  K := Fin 37
  k₀ := 0
  k₁ := 0
  Γ _ := JobDispatchSymbol
  Λ := JobDispatchLabel
  σ := JobDispatchRegister
  m := jobDispatchProgram
  main := .saveGraph
  initialState := jobDispatchInitial

private abbrev JobDispatchHost := steinerUnaryForestScheduledJobDispatchMachine
private def jobDispatchTapes (word held : List JobDispatchSymbol) : Fin 37 → List JobDispatchSymbol :=
  Function.update (Function.update (fun _ => []) 36 held) 0 word
private def jobDispatchCfg (label : Option JobDispatchLabel) (seen : Option JobDispatchSymbol)
    (word held : List JobDispatchSymbol) : JobDispatchHost.Cfg :=
  ⟨label,jobDispatchRegister seen,jobDispatchTapes word held⟩
private abbrev JobDispatchRun (a b : JobDispatchHost.Cfg) (time : ℕ) := EvalsToInTime JobDispatchHost.step a (some b) time
private def jobDispatchThen {a b c : JobDispatchHost.Cfg} {x y : ℕ} (first : JobDispatchRun a b x)
    (second : JobDispatchRun b c y) : JobDispatchRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def jobDispatchTick {a b : JobDispatchHost.Cfg} (step : JobDispatchHost.step a = some b) : JobDispatchRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private theorem jobDispatchSingleton (label : Option JobDispatchLabel) (word : List JobDispatchSymbol) :
    jobDispatchCfg label none word [] =
      ⟨label,jobDispatchInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label jobDispatchInitial)
  rw [jobDispatchTapes,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 37 => []) 0 word slot

private def jobDispatchSaveRun (graph : List SteinerUnaryCappedRowsSymbol) (reply : List JobDispatchSymbol) :
    let word := graph.map jobDispatchGraphWire
    JobDispatchRun (jobDispatchCfg (some .saveGraph) none (word++jobDispatchBoundary::reply) [])
      (jobDispatchCfg (some .inspect) none reply word.reverse) (graph.length+1) := by
  let word := graph.map jobDispatchGraphWire
  let raw := word++jobDispatchBoundary::reply
  let tapes := jobDispatchTapes raw []
  have allowed (token : JobDispatchSymbol) (present : token ∈ word) :
      jobDispatchSave.accept (some token) = true := by
    obtain ⟨letter,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := jobDispatchSave.run (host := jobDispatchProgram) rfl word (jobDispatchBoundary::reply) tapes rfl allowed rfl
  have after : jobDispatchSave.afterTapes word (jobDispatchBoundary::reply) tapes = jobDispatchTapes reply word.reverse := by
    change Function.update (Function.update tapes 36 ([]++word.reverse++[])) 0 reply = _
    simp only [tapes,jobDispatchTapes,List.nil_append,List.append_nil,Function.update_comm (by decide : (36 : Fin 37) ≠ 0),
      Function.update_idem]
  rw [after] at run
  change JobDispatchRun (jobDispatchCfg (some .saveGraph) none raw [])
    (jobDispatchCfg (some .inspect) none reply word.reverse) (word.length+1) at run
  simpa only [word,List.length_map] using run

private def jobDispatchReturnRun (graph suffix : List JobDispatchSymbol) :
    JobDispatchRun (jobDispatchCfg (some .returnGraph) none suffix graph.reverse)
      (jobDispatchCfg (some jobDispatchRouteEntry) none (graph++suffix) []) (graph.length+1) := by
  let tapes := jobDispatchTapes suffix graph.reverse
  have run := jobDispatchReturn.runAll (host := jobDispatchProgram) rfl graph.reverse tapes rfl rfl
  have after : jobDispatchReturn.afterTapes graph.reverse [] tapes = jobDispatchTapes (graph++suffix) [] := by
    change Function.update (Function.update tapes 0 ([]++graph.reverse.reverse++suffix)) 36 [] = _
    simp only [tapes,jobDispatchTapes,List.nil_append,List.reverse_reverse,Function.update_comm (by decide : (36 : Fin 37) ≠ 0),
      Function.update_idem]
  rw [after,List.length_reverse] at run
  exact run

private def jobDispatchInspectSelected (reply graph : List JobDispatchSymbol) :
    JobDispatchRun (jobDispatchCfg (some .inspect) none (jobDispatchMark (.decided true)::reply) graph)
      (jobDispatchCfg (some .returnGraph) none (jobDispatchBoundary::jobDispatchMark (.decided true)::reply) graph) 1 := by
  apply jobDispatchTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some JobDispatchLabel.returnGraph) jobDispatchInitial)
  simp only [jobDispatchTapes,Function.update_self,Function.update_idem,List.tail_cons]

private theorem jobDispatchMark_injective : Function.Injective jobDispatchMark := by
  intro a b equality
  exact Option.some.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj equality)))

private def jobDispatchInspectOther (kind : SteinerForestScheduledTierOutcome)
    (other : kind ≠ .decided true) (reply graph : List JobDispatchSymbol) :
    JobDispatchRun (jobDispatchCfg (some .inspect) none (jobDispatchMark kind::reply) graph)
      (jobDispatchCfg (some (.eraseGraph kind)) (some (jobDispatchMark kind)) reply graph) 1 := by
  have ordinary : decide (some (jobDispatchMark kind) = some (jobDispatchMark (.decided true))) = false := by
    apply decide_eq_false
    exact fun equal => other (jobDispatchMark_injective (Option.some.inj equal))
  apply jobDispatchTick
  change some (TM2.stepAux (jobDispatchProgram .inspect) jobDispatchInitial
    (jobDispatchTapes (jobDispatchMark kind::reply) graph)) = _
  simp only [jobDispatchProgram,jobDispatchPop,TM2.stepAux,jobDispatchTapes,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,jobDispatchRegister]
  rw [ordinary]
  rfl

private def jobDispatchEraseRun (kind : SteinerForestScheduledTierOutcome) (active graph : List JobDispatchSymbol)
    (seen : Option JobDispatchSymbol) :
    let label := if kind = .finished then none else some (.skipLeg kind : JobDispatchLabel)
    let out := if kind = .finished then jobDispatchMark .finished::active else active
    JobDispatchRun (jobDispatchCfg (some (.eraseGraph kind)) seen active graph)
      (jobDispatchCfg label none out []) (graph.length+1) := by
  induction graph generalizing seen with
  | nil =>
    by_cases finished : kind = .finished
    · subst kind
      simp only [List.length_nil,Nat.zero_add]
      apply jobDispatchTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (none : Option JobDispatchLabel) jobDispatchInitial)
      simp only [jobDispatchTapes,List.tail_nil,Function.update_of_ne (by decide : (0 : Fin 37) ≠ 36),
        Function.update_self,Function.update_comm (by decide : (36 : Fin 37) ≠ 0),Function.update_idem,ite_true]
    · simp only [ite_eq_right finished,List.length_nil,Nat.zero_add]
      apply jobDispatchTick
      change some (TM2.stepAux (jobDispatchProgram (.eraseGraph kind)) (jobDispatchRegister seen)
        (jobDispatchTapes active [])) = _
      simp only [jobDispatchProgram,jobDispatchPop,jobDispatchNext,TM2.stepAux,jobDispatchTapes,
        Function.update_self,Function.update_comm (by decide : (36 : Fin 37) ≠ 0),Function.update_idem,
        List.head?_nil,List.tail_nil,jobDispatchRegister,Option.isSome_none,Bool.cond_false,ite_eq_right finished,
        jobDispatchCfg,jobDispatchInitial]
      rfl
  | cons token graph ih =>
    have one : JobDispatchRun (jobDispatchCfg (some (.eraseGraph kind)) seen active (token::graph))
        (jobDispatchCfg (some (.eraseGraph kind)) none active graph) 1 := by
      apply jobDispatchTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (JobDispatchLabel.eraseGraph kind)) jobDispatchInitial)
      simp only [jobDispatchTapes,Function.update_of_ne (by decide : (36 : Fin 37) ≠ 0),
        Function.update_self,Function.update_comm (by decide : (36 : Fin 37) ≠ 0),Function.update_idem,List.tail_cons]
    simpa only [List.length_cons,Nat.add_comm] using jobDispatchThen one (ih none)

private def jobDispatchSkipRun (kind : SteinerForestScheduledTierOutcome) (word later : List JobDispatchSymbol)
    (valid : ∀ token ∈ word, token ≠ jobDispatchStop) :
    JobDispatchRun (jobDispatchCfg (some (.skipLeg kind)) none (word++jobDispatchStop::later) [])
      (jobDispatchCfg none none (jobDispatchMark kind::jobDispatchBoundary::later) []) (word.length+1) := by
  induction word with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.zero_add]
    apply jobDispatchTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option JobDispatchLabel) jobDispatchInitial)
    simp only [jobDispatchTapes,Function.update_self,Function.update_idem,List.tail_cons]
  | cons token word ih =>
    have more : decide (some token = some jobDispatchStop) = false := by
      apply decide_eq_false
      exact fun same => valid token List.mem_cons_self (Option.some.inj same)
    have one : JobDispatchRun (jobDispatchCfg (some (.skipLeg kind)) none (token::(word++jobDispatchStop::later)) [])
        (jobDispatchCfg (some (.skipLeg kind)) none (word++jobDispatchStop::later) []) 1 := by
      apply jobDispatchTick
      change some (TM2.stepAux (jobDispatchProgram (.skipLeg kind)) jobDispatchInitial
        (jobDispatchTapes (token::(word++jobDispatchStop::later)) [])) = _
      simp only [jobDispatchProgram,jobDispatchPop,jobDispatchNext,TM2.stepAux,jobDispatchTapes,Function.update_self,
        Function.update_idem,List.head?_cons,List.tail_cons,jobDispatchRegister,more,Bool.cond_false,Option.isNone_some]
      rfl
    have run := jobDispatchThen one (ih (fun token member => valid token (List.mem_cons_of_mem _ member)))
    simpa only [List.cons_append,List.length_cons,Nat.add_comm] using run

private noncomputable def jobDispatchRouteRun {input output : List JobDispatchSymbol} {time : ℕ}
    (native : TM2OutputsInTime JobDispatchWorker input (some output) time) :
    JobDispatchRun (jobDispatchCfg (some jobDispatchRouteEntry) none input [])
      (jobDispatchCfg none none (jobDispatchMark (.decided true)::output) []) (time+1) := by
  let extra : Fin 37 → List JobDispatchSymbol := fun _ => []
  have vacant (slot : Fin 36) : extra (jobDispatchSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_singleton jobDispatchSlots jobDispatchTag .accept extra vacant rfl
    (initList JobDispatchWorker input) 0 input jobDispatchRouteEntry jobDispatchInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton jobDispatchSlots jobDispatchTag .accept extra vacant rfl
    (haltList JobDispatchWorker output) 0 output .accept jobDispatchInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run jobDispatchSlots jobDispatchTag .accept extra
    (base := JobDispatchWorker.m) (host := jobDispatchProgram) (fun _ => rfl) native
  rw [begin,finish] at run
  change EvalsToInTime JobDispatchHost.step
    (⟨some jobDispatchRouteEntry,jobDispatchInitial,Function.update (fun _ => []) 0 input⟩ : JobDispatchHost.Cfg)
    (some ⟨some .accept,jobDispatchInitial,Function.update (fun _ => []) 0 output⟩) time at run
  have setStack (word : List JobDispatchSymbol) : Function.update (fun _ : Fin 37 => []) 0 word =
      fun slot => if slot = 0 then word else [] := by
    funext slot
    exact Function.update_apply (fun _ : Fin 37 => []) 0 word slot
  rw [setStack,setStack,← jobDispatchSingleton,← jobDispatchSingleton] at run
  have mark : JobDispatchRun (jobDispatchCfg (some .accept) none output [])
      (jobDispatchCfg none none (jobDispatchMark (.decided true)::output) []) 1 := by
    apply jobDispatchTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option JobDispatchLabel) jobDispatchInitial)
    simp only [jobDispatchTapes,Function.update_self,Function.update_idem]
  exact jobDispatchThen run mark

/-- One dispatch adds linear work to the native selected-path bound. -/
noncomputable def steinerUnaryForestScheduledJobDispatchClock : Polynomial ℕ :=
  steinerUnaryForestRawScheduledLegPathClock+Polynomial.C 2*Polynomial.X+Polynomial.C 4

private noncomputable def jobDispatchPreparedSelected {n : ℕ} (graph : List (Fin n × Fin n))
    (rest : List SteinerForestScheduledJobChoiceSymbol) (output : List JobDispatchSymbol)
    (native : TM2OutputsInTime JobDispatchWorker (encodeSteinerForestScheduledJobDispatch graph (Sum.inl (some (.decided true))::rest))
      (some output) (steinerUnaryForestRawScheduledLegPathClock.eval
        (encodeSteinerForestScheduledJobDispatch graph (Sum.inl (some (.decided true))::rest)).length)) :
    let raw := encodeSteinerForestScheduledJobDispatch graph (Sum.inl (some (.decided true))::rest)
    TM2OutputsInTime JobDispatchHost raw (some (jobDispatchMark (.decided true)::output))
      (steinerUnaryForestScheduledJobDispatchClock.eval raw.length) := by
  let graphRaw := encodeSteinerUnaryGraphHopCodes graph
  let word := graphRaw.map jobDispatchGraphWire
  let mark := jobDispatchMark (.decided true)
  let reply := rest.map jobDispatchChoiceWire
  let raw := encodeSteinerForestScheduledJobDispatch graph (Sum.inl (some (.decided true))::rest)
  have save := jobDispatchSaveRun graphRaw (mark::reply)
  have inspect := jobDispatchInspectSelected reply word.reverse
  have restore := jobDispatchReturnRun word (jobDispatchBoundary::mark::reply)
  have route := jobDispatchRouteRun native
  change JobDispatchRun (jobDispatchCfg (some jobDispatchRouteEntry) none (word++jobDispatchBoundary::mark::reply) [])
    (jobDispatchCfg none none (mark::output) []) (steinerUnaryForestRawScheduledLegPathClock.eval raw.length+1) at route
  have run := jobDispatchThen (jobDispatchThen (jobDispatchThen save inspect) restore) route
  rw [jobDispatchSingleton,jobDispatchSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change graphRaw.length+1+1+(word.length+1)+(steinerUnaryForestRawScheduledLegPathClock.eval raw.length+1) ≤
    steinerUnaryForestScheduledJobDispatchClock.eval raw.length
  have count : raw.length = graphRaw.length+reply.length+2 := by
    simp only [raw,encodeSteinerForestScheduledJobDispatch,graphRaw,reply,List.length_append,List.length_cons,List.length_map]
    omega
  simp only [word,List.length_map,steinerUnaryForestScheduledJobDispatchClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

private def jobDispatchPreparedSkipped {n : ℕ} (graph : List (Fin n × Fin n)) (kind : SteinerForestScheduledTierOutcome)
    (other : kind ≠ .decided true) (isJob : kind ≠ .finished) (word later : List SteinerForestScheduledJobChoiceSymbol)
    (valid : ∀ token ∈ word, jobDispatchChoiceWire token ≠ jobDispatchStop) :
    let raw := encodeSteinerForestScheduledJobDispatch graph
      (Sum.inl (some kind)::(word++jobDispatchRowWire (Sum.inl false)::later))
    TM2OutputsInTime JobDispatchHost raw (some (jobDispatchMark kind::jobDispatchBoundary::later.map jobDispatchChoiceWire))
      (steinerUnaryForestScheduledJobDispatchClock.eval raw.length) := by
  let graphRaw := encodeSteinerUnaryGraphHopCodes graph
  let graphWord := graphRaw.map jobDispatchGraphWire
  let fields := word.map jobDispatchChoiceWire
  let tail := later.map jobDispatchChoiceWire
  let live := fields++jobDispatchStop::tail
  let raw := encodeSteinerForestScheduledJobDispatch graph
    (Sum.inl (some kind)::(word++jobDispatchRowWire (Sum.inl false)::later))
  have save := jobDispatchSaveRun graphRaw (jobDispatchMark kind::live)
  have inspect := jobDispatchInspectOther kind other live graphWord.reverse
  have erase := jobDispatchEraseRun kind live graphWord.reverse (some (jobDispatchMark kind))
  simp only [ite_eq_right isJob] at erase
  have admissible (token : JobDispatchSymbol) (present : token ∈ fields) : token ≠ jobDispatchStop := by
    obtain ⟨symbol,mem,rfl⟩ := List.mem_map.mp present
    exact valid symbol mem
  have skip := jobDispatchSkipRun kind fields tail admissible
  have run := jobDispatchThen (jobDispatchThen (jobDispatchThen save inspect) erase) skip
  rw [jobDispatchSingleton,jobDispatchSingleton] at run
  have shape : raw = graphWord++jobDispatchBoundary::jobDispatchMark kind::live := by
    simp only [raw,encodeSteinerForestScheduledJobDispatch,graphWord,graphRaw,List.map_cons,List.map_append]
    rfl
  rw [← shape] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change graphRaw.length+1+1+(graphWord.reverse.length+1)+(fields.length+1) ≤
    steinerUnaryForestScheduledJobDispatchClock.eval raw.length
  have count : raw.length = graphRaw.length+word.length+later.length+3 := by
    simp only [raw,encodeSteinerForestScheduledJobDispatch,graphRaw,List.length_append,List.length_cons,List.length_map]
    omega
  simp only [graphWord,fields,List.length_map,List.length_reverse,steinerUnaryForestScheduledJobDispatchClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The dedicated finished marker is passed through after the graph is cleared. -/
def steinerUnaryForestScheduledJobDispatchMachine_run_finished {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerForestScheduledJobDispatch graph [Sum.inl (some .finished)]
    TM2OutputsInTime JobDispatchHost raw (some [jobDispatchMark .finished])
      (steinerUnaryForestScheduledJobDispatchClock.eval raw.length) := by
  let graphRaw := encodeSteinerUnaryGraphHopCodes graph
  let word := graphRaw.map jobDispatchGraphWire
  let raw := encodeSteinerForestScheduledJobDispatch graph [Sum.inl (some .finished)]
  have save := jobDispatchSaveRun graphRaw [jobDispatchMark .finished]
  have inspect := jobDispatchInspectOther .finished (by decide) [] word.reverse
  have erase : JobDispatchRun (jobDispatchCfg (some (.eraseGraph .finished)) (some (jobDispatchMark .finished)) [] word.reverse)
      (jobDispatchCfg none none [jobDispatchMark .finished] []) (word.reverse.length+1) := by
    have native := jobDispatchEraseRun .finished [] word.reverse (some (jobDispatchMark .finished))
    dsimp only at native
    rw [ite_eq_left rfl,ite_eq_left rfl] at native
    exact native
  have run := jobDispatchThen (jobDispatchThen save inspect) erase
  rw [jobDispatchSingleton,jobDispatchSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change graphRaw.length+1+1+(word.reverse.length+1) ≤ steinerUnaryForestScheduledJobDispatchClock.eval raw.length
  have count : raw.length = graphRaw.length+2 := by
    simp only [raw,encodeSteinerForestScheduledJobDispatch,graphRaw,List.length_append,List.length_cons,List.length_map,List.length_nil]
  simp only [word,List.length_map,List.length_reverse,steinerUnaryForestScheduledJobDispatchClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem jobDispatchChoiceParts {n : ℕ} (h : ℕ) (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob)
    (kind : SteinerForestScheduledTierOutcome) :
    let coords := steinerForestScheduledTierCoordinates h G job member
    let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
    let fields := jobDispatchRowWire (Sum.inl true)::
      (encodeSteinerForestSeedLegCoordinates coords).map (jobDispatchRowWire ∘ fun token => Sum.inr (Sum.inr token))
    steinerForestScheduledJobChoiceAnswer h kind coords ⟨n,job::rest⟩ =
      Sum.inl (some chosen)::(fields++jobDispatchRowWire (Sum.inl false)::steinerForestScheduledJobDispatchContinuation n rest) := by
  intro coords chosen fields
  rw [steinerForestScheduledJobChoiceAnswer,steinerForestRoundingJobLegAnswer_original h G job member rest]
  simp only [steinerForestScheduledJobDispatchContinuation,fields,List.map_cons,List.map_append,List.map_map,List.cons_append]
  rfl

private theorem jobDispatchChoiceSelected (kind : SteinerForestScheduledTierOutcome) (coords : SteinerForestSeedLegCoordinates)
    (chosen : steinerForestScheduledJobChoice kind (!coords.labels.isEmpty) = .decided true) :
    kind = .decided true ∧ coords.labels ≠ [] := by
  cases kind with
  | decided accepted =>
    cases accepted with
    | false => cases chosen
    | true =>
      refine ⟨rfl,?_⟩
      intro empty
      simp [steinerForestScheduledJobChoice,empty] at chosen
  | finished => cases chosen
  | sampleShort => cases chosen
  | decodeShort => cases chosen

private theorem jobDispatchChoiceIsJob (kind : SteinerForestScheduledTierOutcome) (isJob : kind ≠ .finished) (history : Bool) :
    steinerForestScheduledJobChoice kind history ≠ .finished := by
  cases kind with
  | finished => exact isJob
  | sampleShort => simp [steinerForestScheduledJobChoice]
  | decodeShort => simp [steinerForestScheduledJobChoice]
  | decided accepted => simp [steinerForestScheduledJobChoice]

/-- Dispatch an original job reply with exact native path expansion or exact untouched continuation. -/
noncomputable def steinerUnaryForestScheduledJobDispatchMachine_run_original {n : ℕ} (h : ℕ)
    (graph : List (Fin n × Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (kind : SteinerForestScheduledTierOutcome) (isJob : kind ≠ .finished) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let raw := encodeSteinerForestScheduledJobDispatch graph (steinerForestScheduledJobChoiceAnswer h kind coords ⟨n,job::rest⟩)
    TM2OutputsInTime JobDispatchHost raw (some (steinerForestScheduledJobDispatchAnswer h graph job member rest kind))
      (steinerUnaryForestScheduledJobDispatchClock.eval raw.length) := by
  intro coords raw
  let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
  let later := steinerForestScheduledJobDispatchContinuation n rest
  let fields := jobDispatchRowWire (Sum.inl true)::
    (encodeSteinerForestSeedLegCoordinates coords).map (jobDispatchRowWire ∘ fun token => Sum.inr (Sum.inr token))
  have frame : steinerForestScheduledJobChoiceAnswer h kind coords ⟨n,job::rest⟩ =
      Sum.inl (some chosen)::(fields++jobDispatchRowWire (Sum.inl false)::later) :=
    jobDispatchChoiceParts h graph.toFinset job member rest kind
  let vertex := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
  let arc := heightForestLegArc (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex)
  let output := steinerForestScheduledLegPathAnswer graph (heightForestLabel arc.1) (heightForestLabel arc.2) later
  by_cases selected : chosen = .decided true
  · obtain ⟨kindTrue,nonempty⟩ := jobDispatchChoiceSelected kind coords selected
    have route := steinerUnaryForestRawScheduledLegPathMachine_run_original h graph job member rest nonempty
    change TM2OutputsInTime JobDispatchWorker
      (encodeSteinerForestScheduledJobDispatch graph (steinerForestScheduledJobChoiceAnswer h (.decided true) coords ⟨n,job::rest⟩))
      (some output) _ at route
    rw [← kindTrue,frame,selected] at route
    have run := jobDispatchPreparedSelected graph (fields++jobDispatchRowWire (Sum.inl false)::later) output route
    have answer : steinerForestScheduledJobDispatchAnswer h graph job member rest kind = jobDispatchMark (.decided true)::output := by
      change jobDispatchMark chosen::(if chosen = .decided true then output else jobDispatchBoundary::later.map jobDispatchChoiceWire) = _
      rw [ite_eq_left selected,selected]
    rw [answer,show raw = encodeSteinerForestScheduledJobDispatch graph
      (Sum.inl (some (.decided true))::(fields++jobDispatchRowWire (Sum.inl false)::later)) by dsimp only [raw]; rw [frame,selected]]
    exact run
  · have valid (token : SteinerForestScheduledJobChoiceSymbol) (present : token ∈ fields) :
        jobDispatchChoiceWire token ≠ jobDispatchStop := by
      rcases List.mem_cons.mp present with rfl|present
      · decide
      · obtain ⟨letter,_,rfl⟩ := List.mem_map.mp present
        intro equal
        cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj equal))))
    have run := jobDispatchPreparedSkipped graph chosen selected (jobDispatchChoiceIsJob kind isJob _) fields later valid
    have answer : steinerForestScheduledJobDispatchAnswer h graph job member rest kind =
        jobDispatchMark chosen::jobDispatchBoundary::later.map jobDispatchChoiceWire := by
      change jobDispatchMark chosen::(if chosen = .decided true then output else jobDispatchBoundary::later.map jobDispatchChoiceWire) = _
      rw [ite_eq_right selected]
    rw [answer,show raw = encodeSteinerForestScheduledJobDispatch graph
      (Sum.inl (some chosen)::(fields++jobDispatchRowWire (Sum.inl false)::later)) by dsimp only [raw]; rw [frame]]
    exact run

/-- A single bound covers the tagged path, any preserved schedule, and the finished result. -/
noncomputable def steinerUnaryForestScheduledJobDispatchSize : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound JobDispatchHost)*steinerUnaryForestScheduledJobDispatchClock

theorem steinerForestScheduledJobDispatchAnswer_length_le {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) (kind : SteinerForestScheduledTierOutcome) (isJob : kind ≠ .finished) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let raw := encodeSteinerForestScheduledJobDispatch graph (steinerForestScheduledJobChoiceAnswer h kind coords ⟨n,job::rest⟩)
    (steinerForestScheduledJobDispatchAnswer h graph job member rest kind).length ≤
      steinerUnaryForestScheduledJobDispatchSize.eval raw.length := by
  simpa only [steinerUnaryForestScheduledJobDispatchSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le JobDispatchHost
      (steinerUnaryForestScheduledJobDispatchMachine_run_original h graph job member rest kind isJob)

end OnlineReachabilityPreservers
