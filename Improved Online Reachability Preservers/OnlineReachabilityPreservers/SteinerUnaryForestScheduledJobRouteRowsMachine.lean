import OnlineReachabilityPreservers.SteinerUnaryForestOriginalScheduledJobMachine

namespace OnlineReachabilityPreservers

/-- The ordered original rows purchased by one job include each link of its canonical route. -/
noncomputable def steinerForestOriginalRoundingJobRoute (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (arrivals : List (Fin n × Fin n)) (sample : EarlyRoundSample G h) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) : List (Fin n × Fin n) :=
  match steinerForestOriginalRoundingJobDecision h G arrivals sample job member with
  | none => []
  | some (a,b) => (routePath G (heightForestLabel a) (heightForestLabel b)).getD []

/-- Concatenating route rows and deduplicating gives exactly the source union, for any suffix of original jobs. -/
theorem steinerForestOriginalRoundingRoutes_eq (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (arrivals : List (Fin n × Fin n)) (sample : EarlyRoundSample G h)
    (jobs : List {job // job ∈ steinerForestOriginalRoundingJobs h G}) :
    letI := Classical.decEq (HeightForestVertex (Fin n) h)
    (jobs.flatMap fun job => steinerForestOriginalRoundingJobRoute h G arrivals sample job.val job.property).toFinset =
      expandHeightForest G
        ((jobs.filterMap fun job => steinerForestOriginalRoundingJobDecision h G arrivals sample job.val job.property).toFinset) := by
  classical
  ext edge
  simp only [List.mem_toFinset,List.mem_flatMap,expandHeightForest,expandLabelledLinks,Finset.mem_biUnion,List.mem_filterMap,pathArcs]
  constructor
  · rintro ⟨job,present,used⟩
    cases selected : steinerForestOriginalRoundingJobDecision h G arrivals sample job.val job.property with
    | none => simp [steinerForestOriginalRoundingJobRoute,selected] at used
    | some arc =>
      exact ⟨arc,⟨job,present,selected⟩,by simpa [steinerForestOriginalRoundingJobRoute,selected] using used⟩
  · rintro ⟨arc,⟨job,present,selected⟩,used⟩
    exact ⟨job,present,by simpa [steinerForestOriginalRoundingJobRoute,selected] using used⟩

/-- The full enumeration expands to precisely the graph of the original early round. -/
theorem steinerForestOriginalRoundingRoutes_round (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (arrivals : List (Fin n × Fin n)) (sample : EarlyRoundSample G h) :
    ((steinerForestOriginalRoundingJobs h G).attach.flatMap
      fun job => steinerForestOriginalRoundingJobRoute h G arrivals sample job.val job.property).toFinset =
      expandHeightForest G (earlyMetricAt G h arrivals sample) := by
  rw [steinerForestOriginalRoundingRoutes_eq]
  have expanded := steinerForestOriginalRoundingJobDecisions_expands h G arrivals sample
  rw [← expanded]
  unfold steinerForestOriginalRoundingJobDecisions
  congr 1
  ext leg
  simp only [List.mem_toFinset]


open StateTransition Turing Turing.TM2.Stmt

private abbrev JobRouteRowSymbol := SteinerForestScheduledLegEndpointSymbol
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype JobRouteRowSymbol := steinerUnaryForestScheduledJobDispatchMachine.Γk₀Fin
private instance : Fintype SteinerForestScheduledTierOutcome where
  elems := {.finished,.sampleShort,.decodeShort,.decided false,.decided true}
  complete kind := by cases kind with
    | decided accepted => cases accepted <;> decide
    | _ => decide

private def jobRouteRowBoundary : JobRouteRowSymbol := Sum.inl ()
private def jobRouteRowChoice (token : SteinerForestScheduledJobChoiceSymbol) : JobRouteRowSymbol := Sum.inr (Sum.inr token)
private def jobRouteRowMark (kind : SteinerForestScheduledTierOutcome) : JobRouteRowSymbol := jobRouteRowChoice (Sum.inl (some kind))
private def jobRouteRowRoute (token : SteinerGraphSeedStartSymbol) : JobRouteRowSymbol := Sum.inr (Sum.inl token)
private def jobRouteRowSuccess : JobRouteRowSymbol := jobRouteRowRoute (Sum.inl ())
private def jobRouteRowAtom (token : Option Bool) : JobRouteRowSymbol := jobRouteRowRoute (steinerGraphSeedWordSymbol token)

/-- Place the earlier accumulated arc rows before the latest exact dispatch reply. -/
def encodeSteinerForestScheduledJobRouteRows (prior : List (ℕ × ℕ)) (reply : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryArcRows prior).map jobRouteRowAtom++jobRouteRowBoundary::reply

/-- A job contributes only its arc rows. Its outcome and later work stay available. -/
def steinerForestScheduledJobRouteRowsAnswer (prior fresh : List (ℕ × ℕ)) (kind : SteinerForestScheduledTierOutcome)
    (later : List SteinerForestScheduledJobChoiceSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  jobRouteRowMark kind::((encodeSteinerUnaryArcRows (prior++fresh)).map jobRouteRowAtom++
    jobRouteRowBoundary::later.map jobRouteRowChoice)

private inductive JobRouteRowLabel where
  | save | inspect | invalid
  | rows (kind : SteinerForestScheduledTierOutcome)
  | restore (kind : SteinerForestScheduledTierOutcome)
  deriving Fintype

private abbrev JobRouteRowRegister := Option JobRouteRowSymbol
private abbrev JobRouteRowCode := StackMachineTag.Program (Fin 2) JobRouteRowSymbol JobRouteRowLabel JobRouteRowRegister

private def jobRouteRowSave : StackPrefixMove (Fin 2) JobRouteRowSymbol JobRouteRowLabel JobRouteRowRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some jobRouteRowBoundary
  insert := []
  again := .save
  after := some .inspect
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def jobRouteRowRestore (kind : SteinerForestScheduledTierOutcome) :
    StackPrefixMove (Fin 2) JobRouteRowSymbol JobRouteRowLabel JobRouteRowRegister where
  source := 1
  destination := 0
  apart := by decide
  delimiter := none
  insert := [jobRouteRowMark kind]
  again := .restore kind
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def jobRouteRowNext (label : JobRouteRowLabel) : JobRouteRowCode := load (fun _ => none) (goto fun _ => label)
private def jobRouteRowPutBoundary (rest : JobRouteRowCode) : JobRouteRowCode := push 0 (fun _ => jobRouteRowBoundary) rest
private def jobRouteRowPop (rest : JobRouteRowCode) : JobRouteRowCode := pop 0 (fun _ => id) rest

private def jobRouteRowKind : Option JobRouteRowSymbol → Option SteinerForestScheduledTierOutcome
  | some (.inr (.inr (.inl (some kind)))) => some kind
  | _ => none

private def jobRouteRowProgram : JobRouteRowLabel → JobRouteRowCode
  | .save => jobRouteRowSave.code
  | .inspect => jobRouteRowPop <|
      branch (fun r => decide (jobRouteRowKind r = some .finished))
        (jobRouteRowPutBoundary (jobRouteRowNext (.restore .finished)))
        (goto fun r => (jobRouteRowKind r).elim .invalid .rows)
  | .rows kind => jobRouteRowPop <|
      branch (fun r => decide (r = some jobRouteRowBoundary))
        (jobRouteRowPutBoundary (jobRouteRowNext (.restore kind)))
        (branch (fun r => decide (r = some jobRouteRowSuccess))
          (jobRouteRowNext (.rows kind))
          (branch Option.isSome (push 1 (fun r => r.getD default) (jobRouteRowNext (.rows kind))) (jobRouteRowNext .invalid)))
  | .restore kind => (jobRouteRowRestore kind).code
  | .invalid => load (fun _ => none) halt

/-- Accumulate just the purchased arc rows, leaving the exact outcome and next schedule available. -/
abbrev steinerUnaryForestScheduledJobRouteRowsMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := JobRouteRowSymbol
  Λ := JobRouteRowLabel
  σ := JobRouteRowRegister
  m := jobRouteRowProgram
  main := .save
  initialState := none

private abbrev JobRouteRowHost := steinerUnaryForestScheduledJobRouteRowsMachine
private def jobRouteRowTapes (live held : List JobRouteRowSymbol) : Fin 2 → List JobRouteRowSymbol :=
  Function.update (Function.update (fun _ => []) 1 held) 0 live
private def jobRouteRowCfg (label : Option JobRouteRowLabel) (seen : Option JobRouteRowSymbol)
    (live held : List JobRouteRowSymbol) : JobRouteRowHost.Cfg :=
  ⟨label,seen,jobRouteRowTapes live held⟩
private abbrev JobRouteRowRun (a b : JobRouteRowHost.Cfg) (time : ℕ) :=
  EvalsToInTime JobRouteRowHost.step a (some b) time
private def jobRouteRowThen {a b c : JobRouteRowHost.Cfg} {x y : ℕ} (first : JobRouteRowRun a b x)
    (second : JobRouteRowRun b c y) : JobRouteRowRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def jobRouteRowTick {a b : JobRouteRowHost.Cfg} (step : JobRouteRowHost.step a = some b) : JobRouteRowRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private theorem jobRouteRowLive (live held : List JobRouteRowSymbol) :
    jobRouteRowTapes live held 0 = live := Function.update_self ..
private theorem jobRouteRowHeld (live held : List JobRouteRowSymbol) :
    jobRouteRowTapes live held 1 = held := by
  simp only [jobRouteRowTapes,Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),Function.update_self]
private theorem jobRouteRowSetLive (live held word : List JobRouteRowSymbol) :
    Function.update (jobRouteRowTapes live held) 0 word = jobRouteRowTapes word held := by
  simp only [jobRouteRowTapes,Function.update_idem]
private theorem jobRouteRowSetHeld (live held word : List JobRouteRowSymbol) :
    Function.update (jobRouteRowTapes live held) 1 word = jobRouteRowTapes live word := by
  unfold jobRouteRowTapes
  rw [Function.update_comm (by decide : (0 : Fin 2) ≠ 1),Function.update_idem]

private lemma jobRouteRowSingleton (label : Option JobRouteRowLabel) (word : List JobRouteRowSymbol) :
    jobRouteRowCfg label none word [] = ⟨label,none,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label none)
  rw [jobRouteRowTapes,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 2 => []) 0 word slot

private def jobRouteRowSaveRun (prior : List (Option Bool)) (reply : List JobRouteRowSymbol) :
    let word := prior.map jobRouteRowAtom
    JobRouteRowRun (jobRouteRowCfg (some .save) none (word++jobRouteRowBoundary::reply) [])
      (jobRouteRowCfg (some .inspect) none reply word.reverse) (prior.length+1) := by
  let word := prior.map jobRouteRowAtom
  let raw := word++jobRouteRowBoundary::reply
  let tapes := jobRouteRowTapes raw []
  have valid (token : JobRouteRowSymbol) (present : token ∈ word) : jobRouteRowSave.accept (some token) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := jobRouteRowSave.run (host := jobRouteRowProgram) rfl word (jobRouteRowBoundary::reply) tapes rfl valid rfl
  have after : jobRouteRowSave.afterTapes word (jobRouteRowBoundary::reply) tapes = jobRouteRowTapes reply word.reverse := by
    change Function.update (Function.update tapes 1 ([]++word.reverse++[])) 0 reply = _
    simp only [tapes,List.nil_append,List.append_nil,jobRouteRowSetHeld,jobRouteRowSetLive]
  rw [after] at run
  change JobRouteRowRun (jobRouteRowCfg (some .save) none raw [])
    (jobRouteRowCfg (some .inspect) none reply word.reverse) (word.length+1) at run
  simpa only [word,List.length_map] using run

private def jobRouteRowRestoreRun (kind : SteinerForestScheduledTierOutcome) (rows later : List JobRouteRowSymbol) :
    JobRouteRowRun (jobRouteRowCfg (some (.restore kind)) none (jobRouteRowBoundary::later) rows.reverse)
      (jobRouteRowCfg none none (jobRouteRowMark kind::(rows++jobRouteRowBoundary::later)) []) (rows.length+1) := by
  let tapes := jobRouteRowTapes (jobRouteRowBoundary::later) rows.reverse
  have run := (jobRouteRowRestore kind).runAll (host := jobRouteRowProgram) rfl rows.reverse tapes
    (jobRouteRowHeld (jobRouteRowBoundary::later) rows.reverse) rfl
  have after : (jobRouteRowRestore kind).afterTapes rows.reverse [] tapes =
      jobRouteRowTapes (jobRouteRowMark kind::(rows++jobRouteRowBoundary::later)) [] := by
    change Function.update (Function.update tapes 0 ([jobRouteRowMark kind]++rows.reverse.reverse++jobRouteRowBoundary::later)) 1 [] = _
    simp only [tapes,List.cons_append,List.nil_append,List.reverse_reverse,jobRouteRowSetLive,jobRouteRowSetHeld]
  rw [after,List.length_reverse] at run
  exact run


private def jobRouteRowInspect (kind : SteinerForestScheduledTierOutcome) (other : kind ≠ .finished)
    (live held : List JobRouteRowSymbol) :
    JobRouteRowRun (jobRouteRowCfg (some .inspect) none (jobRouteRowMark kind::live) held)
      (jobRouteRowCfg (some (.rows kind)) (some (jobRouteRowMark kind)) live held) 1 := by
  have found : jobRouteRowKind (some (jobRouteRowMark kind)) = some kind := rfl
  have ongoing : decide (some kind = some .finished) = false :=
    decide_eq_false (fun equal => other (Option.some.inj equal))
  apply jobRouteRowTick
  change some (TM2.stepAux (jobRouteRowProgram .inspect) none (jobRouteRowTapes (jobRouteRowMark kind::live) held)) = _
  simp only [jobRouteRowProgram,jobRouteRowPop,TM2.stepAux,jobRouteRowLive,List.head?_cons,List.tail_cons,id_eq,
    jobRouteRowSetLive,found,ongoing,Bool.cond_false]
  rfl

private def jobRouteRowInspectFinish (held : List JobRouteRowSymbol) :
    JobRouteRowRun (jobRouteRowCfg (some .inspect) none [jobRouteRowMark .finished] held)
      (jobRouteRowCfg (some (.restore .finished)) none [jobRouteRowBoundary] held) 1 := by
  apply jobRouteRowTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (JobRouteRowLabel.restore .finished)) none)
  rw [jobRouteRowSetLive,jobRouteRowLive,jobRouteRowSetLive]
  rfl

private def jobRouteRowReadAtoms (kind : SteinerForestScheduledTierOutcome) (atoms : List (Option Bool))
    (later held : List JobRouteRowSymbol) (seen : Option JobRouteRowSymbol) :
    JobRouteRowRun (jobRouteRowCfg (some (.rows kind)) seen ((atoms.map jobRouteRowAtom)++jobRouteRowBoundary::later) held)
      (jobRouteRowCfg (some (.restore kind)) none (jobRouteRowBoundary::later) ((atoms.map jobRouteRowAtom).reverse++held))
      (atoms.length+1) := by
  induction atoms generalizing held seen with
  | nil =>
    simp only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
    apply jobRouteRowTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (JobRouteRowLabel.restore kind)) none)
    rw [jobRouteRowSetLive,jobRouteRowLive,jobRouteRowSetLive]
    rfl
  | cons atom atoms ih =>
    let carry := (atoms.map jobRouteRowAtom)++jobRouteRowBoundary::later
    have one : JobRouteRowRun (jobRouteRowCfg (some (.rows kind)) seen (jobRouteRowAtom atom::carry) held)
        (jobRouteRowCfg (some (.rows kind)) none carry (jobRouteRowAtom atom::held)) 1 := by
      apply jobRouteRowTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (JobRouteRowLabel.rows kind)) none)
      rw [jobRouteRowSetLive,jobRouteRowHeld,jobRouteRowSetHeld]
      rfl
    have continued := ih (jobRouteRowAtom atom::held) none
    have run := jobRouteRowThen one continued
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_comm,carry,List.nil_append] using run

private def jobRouteRowReadPath (kind : SteinerForestScheduledTierOutcome) (path : Option (List (ℕ × ℕ)))
    (later held : List JobRouteRowSymbol) (seen : Option JobRouteRowSymbol) :
    let payload := (encodeSteinerUnaryScoredPathAnswer path).map jobRouteRowRoute
    let atoms := encodeSteinerUnaryArcRows (path.getD [])
    JobRouteRowRun (jobRouteRowCfg (some (.rows kind)) seen (payload++jobRouteRowBoundary::later) held)
      (jobRouteRowCfg (some (.restore kind)) none (jobRouteRowBoundary::later) ((atoms.map jobRouteRowAtom).reverse++held))
      (payload.length+1) := by
  cases path with
  | none => exact jobRouteRowReadAtoms kind [] later held seen
  | some path =>
    let atoms := encodeSteinerUnaryArcRows path
    let word := (atoms.map jobRouteRowAtom)++jobRouteRowBoundary::later
    have first : JobRouteRowRun (jobRouteRowCfg (some (.rows kind)) seen (jobRouteRowSuccess::word) held)
        (jobRouteRowCfg (some (.rows kind)) none word held) 1 := by
      apply jobRouteRowTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (JobRouteRowLabel.rows kind)) none)
      rw [jobRouteRowSetLive]
      rfl
    have run := jobRouteRowThen first (jobRouteRowReadAtoms kind atoms later held none)
    have shape : (encodeSteinerUnaryScoredPathAnswer (some path)).map jobRouteRowRoute =
        jobRouteRowSuccess::atoms.map jobRouteRowAtom := by
      simp only [encodeSteinerUnaryScoredPathAnswer,List.map_cons,List.map_map]
      rfl
    dsimp only
    rw [shape]
    simp only [Option.getD_some,List.cons_append,List.length_cons,List.length_map]
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

private theorem jobRouteRowArcWords_append (prior fresh : List (ℕ × ℕ)) :
    encodeSteinerUnaryArcRows (prior++fresh) = encodeSteinerUnaryArcRows prior++encodeSteinerUnaryArcRows fresh := by
  simp only [encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues,List.flatMap_append]

/-- Transfer the exact returned path and retain the original continuation in linear time. -/
def steinerUnaryForestScheduledJobRouteRowsMachine_run_path (prior : List (ℕ × ℕ)) (path : Option (List (ℕ × ℕ)))
    (kind : SteinerForestScheduledTierOutcome) (other : kind ≠ .finished) (later : List SteinerForestScheduledJobChoiceSymbol) :
    let reply := jobRouteRowMark kind::((encodeSteinerUnaryScoredPathAnswer path).map jobRouteRowRoute++
      jobRouteRowBoundary::later.map jobRouteRowChoice)
    let raw := encodeSteinerForestScheduledJobRouteRows prior reply
    TM2OutputsInTime JobRouteRowHost raw (some (steinerForestScheduledJobRouteRowsAnswer prior (path.getD []) kind later))
      (2*raw.length+4) := by
  intro reply raw
  let initial := encodeSteinerUnaryArcRows prior
  let extra := encodeSteinerUnaryArcRows (path.getD [])
  let payload := (encodeSteinerUnaryScoredPathAnswer path).map jobRouteRowRoute
  let tail := later.map jobRouteRowChoice
  let saved := initial.map jobRouteRowAtom
  let added := extra.map jobRouteRowAtom
  have save := jobRouteRowSaveRun initial reply
  have tick := jobRouteRowInspect kind other (payload++jobRouteRowBoundary::tail) saved.reverse
  have read := jobRouteRowReadPath kind path tail saved.reverse (some (jobRouteRowMark kind))
  have returnRows := jobRouteRowRestoreRun kind (saved++added) tail
  rw [List.reverse_append] at returnRows
  have run := jobRouteRowThen (jobRouteRowThen (jobRouteRowThen save tick) read) returnRows
  rw [jobRouteRowSingleton,jobRouteRowSingleton] at run
  have output : steinerForestScheduledJobRouteRowsAnswer prior (path.getD []) kind later =
      jobRouteRowMark kind::((saved++added)++jobRouteRowBoundary::tail) := by
    unfold steinerForestScheduledJobRouteRowsAnswer
    rw [jobRouteRowArcWords_append,List.map_append]
  rw [output]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change initial.length+1+1+(payload.length+1)+((saved++added).length+1) ≤ 2*raw.length+4
  have fits : extra.length ≤ payload.length := by
    cases path with
    | none => exact Nat.zero_le _
    | some rows => simp only [extra,payload,Option.getD_some,encodeSteinerUnaryScoredPathAnswer,List.length_map,List.length_cons,Nat.le_add_right]
  have length : raw.length = initial.length+payload.length+tail.length+3 := by
    dsimp only [raw,reply,encodeSteinerForestScheduledJobRouteRows,initial,payload,tail]
    simp only [List.length_map,List.length_append,List.length_cons]
    omega
  simp only [saved,added,List.length_append,List.length_map]
  omega

/-- Completion returns the earlier purchases under the distinct finished status. -/
def steinerUnaryForestScheduledJobRouteRowsMachine_run_finished (prior : List (ℕ × ℕ)) :
    let raw := encodeSteinerForestScheduledJobRouteRows prior [jobRouteRowMark .finished]
    TM2OutputsInTime JobRouteRowHost raw (some (steinerForestScheduledJobRouteRowsAnswer prior [] .finished [])) (2*raw.length+4) := by
  let initial := encodeSteinerUnaryArcRows prior
  let word := initial.map jobRouteRowAtom
  let raw := encodeSteinerForestScheduledJobRouteRows prior [jobRouteRowMark .finished]
  have save := jobRouteRowSaveRun initial [jobRouteRowMark .finished]
  have finish := jobRouteRowInspectFinish word.reverse
  have restore := jobRouteRowRestoreRun .finished word []
  have run := jobRouteRowThen (jobRouteRowThen save finish) restore
  rw [jobRouteRowSingleton,jobRouteRowSingleton] at run
  have answer : steinerForestScheduledJobRouteRowsAnswer prior [] .finished [] =
      jobRouteRowMark .finished::(word++[jobRouteRowBoundary]) := by
    simp only [steinerForestScheduledJobRouteRowsAnswer,List.append_nil,List.map_nil,word,initial]
  rw [answer]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change initial.length+1+1+(word.length+1) ≤ 2*raw.length+4
  have length : raw.length = initial.length+2 := by
    simp only [raw,encodeSteinerForestScheduledJobRouteRows,List.length_append,List.length_map,
      List.length_cons,List.length_nil,initial]
  simp only [word,List.length_map]
  omega


/-- These are the original ordered shortest-path rows after applying the actual history test. -/
def steinerForestScheduledJobRouteRowsOriginalPath {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (kind : SteinerForestScheduledTierOutcome) : Option (List (ℕ × ℕ)) :=
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let outcome := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
  if outcome = .decided true then
    let vertex := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
    let arc := heightForestLegArc (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex)
    (routePath graph.toFinset (heightForestLabel arc.1) (heightForestLabel arc.2)).map (List.map steinerUnaryArcValues)
  else none

private theorem jobRouteRowOriginalReply {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) (kind : SteinerForestScheduledTierOutcome) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let outcome := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
    let path := steinerForestScheduledJobRouteRowsOriginalPath h graph job member kind
    let later := steinerForestScheduledJobDispatchContinuation n rest
    steinerForestScheduledJobDispatchAnswer h graph job member rest kind =
      jobRouteRowMark outcome::((encodeSteinerUnaryScoredPathAnswer path).map jobRouteRowRoute++
        jobRouteRowBoundary::later.map jobRouteRowChoice) := by
  intro coords outcome path later
  dsimp only [path,steinerForestScheduledJobRouteRowsOriginalPath,steinerForestScheduledJobDispatchAnswer]
  by_cases selected : outcome = .decided true
  · simp only [outcome,coords] at selected
    rw [ite_eq_left selected,ite_eq_left selected]
    rfl
  · simp only [outcome,coords] at selected
    rw [ite_eq_right selected,ite_eq_right selected]
    rfl

/-- The accumulated original arc rows use the live dispatch reply without any change to the later jobs. -/
def steinerUnaryForestScheduledJobRouteRowsMachine_run_original {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) (kind : SteinerForestScheduledTierOutcome) (isJob : kind ≠ .finished)
    (prior : List (ℕ × ℕ)) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let outcome := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
    let path := steinerForestScheduledJobRouteRowsOriginalPath h graph job member kind
    let later := steinerForestScheduledJobDispatchContinuation n rest
    let raw := encodeSteinerForestScheduledJobRouteRows prior (steinerForestScheduledJobDispatchAnswer h graph job member rest kind)
    TM2OutputsInTime JobRouteRowHost raw (some (steinerForestScheduledJobRouteRowsAnswer prior (path.getD []) outcome later))
      (2*raw.length+4) := by
  intro coords outcome path later raw
  have active : outcome ≠ .finished := by
    change steinerForestScheduledJobChoice kind (!coords.labels.isEmpty) ≠ .finished
    cases kind <;> simp [steinerForestScheduledJobChoice] at isJob ⊢
  have prepared := steinerUnaryForestScheduledJobRouteRowsMachine_run_path prior path outcome active later
  dsimp only [raw]
  rw [jobRouteRowOriginalReply]
  exact prepared


/-- With a complete source decision, the collected rows are exactly its original route in the native arc alphabet. -/
theorem steinerForestScheduledJobRouteRowsOriginalPath_decoded {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample graph.toFinset h) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) :
    let chosen := (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals samples job member).isSome
    (steinerForestScheduledJobRouteRowsOriginalPath h graph job member (.decided chosen)).getD [] =
      (steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals samples job member).map steinerUnaryArcValues := by
  classical
  let G := graph.toFinset
  let data := steinerForestOriginalRoundingJobData h G job member
  let node := heightForestHistory data.2.2
  let root := heightForestRoot data.2.2
  let side := heightForestSide data.2.2
  let sample := samples data.1 root data.2.1
  let arc := heightForestLegArc root side node
  let route := routePath G (heightForestLabel arc.1) (heightForestLabel arc.2)
  let coords := steinerForestScheduledTierCoordinates h G job member
  let accepts := node.val ≠ [] ∧ sample.1.val < 2^data.2.1.val ∧
    forestLegSelected G (forestFractionalRun G h arrivals).1 (forestScale G h) root data.2.1 sample side node
  have decision : steinerForestOriginalRoundingJobDecision h G arrivals samples job member =
      if accepts then some arc else none := rfl
  dsimp only
  unfold steinerForestOriginalRoundingJobRoute
  change (steinerForestScheduledJobRouteRowsOriginalPath h graph job member
    (.decided (steinerForestOriginalRoundingJobDecision h G arrivals samples job member).isSome)).getD [] = _
  by_cases accepted : accepts
  · have selected : steinerForestOriginalRoundingJobDecision h G arrivals samples job member = some arc :=
      decision.trans (ite_eq_left accepted)
    have nonempty : coords.labels ≠ [] := fun empty => accepted.1 (List.map_eq_nil_iff.mp empty)
    have history : (!coords.labels.isEmpty) = true := by
      cases labels : coords.labels with
      | nil => exact (nonempty labels).elim
      | cons head tail => rfl
    rw [selected]
    change (if (.decided (true && !coords.labels.isEmpty) : SteinerForestScheduledTierOutcome) = .decided true
      then route.map (List.map steinerUnaryArcValues) else none).getD [] = (route.getD []).map steinerUnaryArcValues
    rw [history]
    cases route <;> rfl
  · have rejected : steinerForestOriginalRoundingJobDecision h G arrivals samples job member = none :=
      decision.trans (ite_eq_right accepted)
    rw [rejected]
    rfl

end OnlineReachabilityPreservers
