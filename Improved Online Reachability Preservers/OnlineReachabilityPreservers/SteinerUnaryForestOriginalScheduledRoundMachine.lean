import OnlineReachabilityPreservers.SteinerUnaryForestScheduledJobRouteRowsMachine

/-! The original fixed context is reused for every job in one early round. -/

namespace OnlineReachabilityPreservers

private abbrev RoundJobSymbol := SteinerForestScheduledLegEndpointSymbol

private def roundJobFixedWire (token : SteinerForestOriginalRankedTierSymbol) : RoundJobSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl token))))))
private def roundJobFixedBoundary : RoundJobSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
private def roundJobChoiceWire (token : SteinerForestScheduledJobChoiceSymbol) : RoundJobSymbol :=
  Sum.inr (Sum.inr token)

/-- The exact immutable prefix carried while the schedule advances. -/
def steinerForestOriginalScheduledRoundContext {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) : List SteinerForestScheduledLegEndpointSymbol :=
  (steinerForestOriginalTierPacketHead h graph arrivals).map roundJobFixedWire++
  roundJobFixedBoundary::((steinerForestOriginalTierPacketTail graph tape).map roundJobFixedWire++[roundJobFixedBoundary])

/-- The original input factorizes into an unchanged context and the current raw schedule. -/
theorem encodeSteinerForestOriginalScheduledJob_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (jobs : List SteinerForestRoundingJob) :
    encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩ =
      steinerForestOriginalScheduledRoundContext h graph arrivals tape++
        (steinerForestScheduledJobDispatchContinuation n jobs).map roundJobChoiceWire := by
  let head := steinerForestOriginalTierPacketHead h graph arrivals
  let tail := steinerForestOriginalTierPacketTail graph tape
  let rows := encodeSteinerForestRoundingJobStream ⟨n,jobs⟩
  let fixed : SteinerForestOriginalRankedTierSymbol → SteinerForestScheduledTierFrameSymbol :=
    fun token => Sum.inr (Sum.inl (Sum.inr (Sum.inl token)))
  let tagged : SteinerForestRoundingJobLegSymbol → SteinerForestScheduledTierFrameSymbol :=
    fun token => Sum.inr (Sum.inr token)
  change (((head.map fixed++Sum.inl ()::(tail.map fixed++[Sum.inl ()]))++rows.map tagged).map
    (Sum.inr : SteinerForestScheduledTierFrameSymbol → SteinerForestScheduledJobChoiceSymbol)).map roundJobChoiceWire = _
  simp only [List.map_append,List.map_cons,List.map_map,steinerForestOriginalScheduledRoundContext,
    steinerForestScheduledJobDispatchContinuation]
  rfl

private theorem roundJobRoundingRows_bound (rows : List (List (Option Bool))) :
    rows.length ≤ (encodeSteinerUnaryRoundingRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    simp only [encodeSteinerUnaryRoundingRows,List.flatMap_cons,List.length_cons,List.length_append,List.length_map,
      List.length_nil] at ih ⊢
    omega

/-- Each record contributes at least one symbol, bounding the iteration count by the original input. -/
theorem steinerForestOriginalScheduledJob_count_le_input {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (jobs : List SteinerForestRoundingJob) :
    jobs.length ≤ (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩).length := by
  rw [encodeSteinerForestOriginalScheduledJob_parts]
  have rows := roundJobRoundingRows_bound (jobs.map encodeSteinerForestRoundingJob)
  simp only [steinerForestScheduledJobDispatchContinuation,encodeSteinerForestRoundingJobStream,List.length_append,
    List.length_map,List.length_replicate,List.length_cons] at rows ⊢
  omega

/-- Reading the first job decreases the serialized input while retaining the fixed context. -/
theorem steinerForestOriginalScheduledJob_tail_input_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (job : SteinerForestRoundingJob) (rest : List SteinerForestRoundingJob) :
    (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,rest⟩).length ≤
      (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,job::rest⟩).length := by
  rw [encodeSteinerForestOriginalScheduledJob_parts,encodeSteinerForestOriginalScheduledJob_parts]
  simp only [steinerForestScheduledJobDispatchContinuation,encodeSteinerForestRoundingJobStream,List.length_append,
    List.length_replicate,List.length_map,List.length_cons,List.map_cons,encodeSteinerUnaryRoundingRows,
    List.flatMap_cons,List.length_nil]
  omega

/-- Process the exact original job stream and retain earlier purchases if either decoder runs short. -/
noncomputable def steinerForestOriginalScheduledRoundCollect {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) : List {j // j ∈ steinerForestOriginalRoundingJobs h graph.toFinset} →
      List (ℕ × ℕ) → List SteinerForestScheduledLegEndpointSymbol
  | [], prior => steinerForestScheduledJobRouteRowsAnswer prior [] .finished []
  | job::rest, prior =>
    let kind := steinerForestOriginalScheduledJobOutcome h graph arrivals tape job.val job.property
    match kind with
    | .decided _ =>
      let bought := steinerForestScheduledJobRouteRowsOriginalPath h graph job.val job.property kind
      steinerForestOriginalScheduledRoundCollect h graph arrivals tape rest (prior++bought.getD [])
    | .finished => steinerForestScheduledJobRouteRowsAnswer prior [] .finished []
    | .sampleShort | .decodeShort =>
      steinerForestScheduledJobRouteRowsAnswer prior [] kind (steinerForestScheduledJobDispatchContinuation n (rest.map Subtype.val))

/-- Every job in a successfully decoded round uses the same original samples and the source rounding test. -/
theorem steinerForestOriginalScheduledJobOutcome_full {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member =
      .decided (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals decoded.1.1 job member).isSome := by
  unfold steinerForestOriginalScheduledJobOutcome
  dsimp only
  rw [ite_eq_right (Nat.not_lt_of_ge enough)]
  change (decodeCompleteSteinerSeed graph.toFinset h
    (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
    (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h))).elim _ _ = _
  rw [read]
  rfl

/-- On the fixed successful decode, the whole schedule produces exactly the ordered source rows. -/
theorem steinerForestOriginalScheduledRoundCollect_full {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded)
    (jobs : List {j // j ∈ steinerForestOriginalRoundingJobs h graph.toFinset}) (prior : List (ℕ × ℕ)) :
    steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs prior =
      steinerForestScheduledJobRouteRowsAnswer (prior++(jobs.flatMap (fun job =>
        steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals decoded.1.1 job.val job.property)).map steinerUnaryArcValues)
        [] .finished [] := by
  induction jobs generalizing prior with
  | nil => simp only [steinerForestOriginalScheduledRoundCollect,List.flatMap_nil,List.map_nil,List.append_nil]
  | cons job rest ih =>
    rw [steinerForestOriginalScheduledRoundCollect,
      steinerForestOriginalScheduledJobOutcome_full h graph arrivals tape enough job.val job.property read]
    simp only [steinerForestScheduledJobRouteRowsOriginalPath_decoded]
    simpa only [List.flatMap_cons,List.map_append,List.append_assoc] using
      ih (prior++(steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals decoded.1.1 job.val job.property).map steinerUnaryArcValues)


open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundJobWorker (h : ℕ) := steinerUnaryForestOriginalScheduledJobMachine h
private abbrev RoundJobCollector := steinerUnaryForestScheduledJobRouteRowsMachine
private abbrev RoundJobWorkerLabel := (RoundJobWorker 0).Λ
private abbrev RoundJobWorkerRegister := (RoundJobWorker 0).σ
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RoundJobSymbol := RoundJobCollector.Γk₀Fin
private instance : Fintype RoundJobWorkerLabel := (RoundJobWorker 0).ΛFin
private instance : Fintype RoundJobWorkerRegister := (RoundJobWorker 0).σFin
private instance : Fintype RoundJobCollector.Λ := RoundJobCollector.ΛFin
private instance : Fintype RoundJobCollector.σ := RoundJobCollector.σFin

private def roundJobBoundary : RoundJobSymbol := Sum.inl ()
private def roundJobMark (kind : SteinerForestScheduledTierOutcome) : RoundJobSymbol :=
  roundJobChoiceWire (Sum.inl (some kind))
private def roundJobArcAtom (token : Option Bool) : RoundJobSymbol :=
  Sum.inr (Sum.inl (steinerGraphSeedWordSymbol token))
private def roundJobArcWord (arcs : List (ℕ × ℕ)) : List RoundJobSymbol :=
  (encodeSteinerUnaryArcRows arcs).map roundJobArcAtom

private inductive RoundJobMove where
  | takeHead | takeTail | restoreContext | feedPurchases | savePurchases
  deriving DecidableEq
private instance : Fintype RoundJobMove where
  elems := {.takeHead,.takeTail,.restoreContext,.feedPurchases,.savePurchases}
  complete phase := by cases phase <;> decide

private inductive RoundJobLabel where
  | move (phase : RoundJobMove)
  | emitContext | separate | inspect | finish
  | worker (label : RoundJobWorkerLabel)
  | collect (label : RoundJobCollector.Λ)
  deriving Fintype

private abbrev RoundJobRegister := Option RoundJobSymbol × RoundJobWorkerRegister × RoundJobCollector.σ
private abbrev RoundJobCode := StackMachineTag.Program (Fin 97) RoundJobSymbol RoundJobLabel RoundJobRegister
private def roundJobRegister (seen : Option RoundJobSymbol) : RoundJobRegister :=
  (seen,(RoundJobWorker 0).initialState,RoundJobCollector.initialState)
private def roundJobInitial := roundJobRegister none
private def roundJobWorkerEntry : RoundJobLabel := .worker (RoundJobWorker 0).main
private def roundJobCollectEntry : RoundJobLabel := .collect RoundJobCollector.main
private def roundJobWorkerSlots : Fin 94 ↪ Fin 97 := Fin.castLEEmb (by decide)
private def roundJobCollectSlots : Fin 2 ↪ Fin 97 := Fin.castLEEmb (by decide)

private def roundJobWorkerTag : StackMachineTag RoundJobSymbol RoundJobSymbol RoundJobWorkerLabel RoundJobLabel
    RoundJobWorkerRegister RoundJobRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,RoundJobCollector.initialState)
  readRegister r := r.2.1
  writeLabel := .worker
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundJobCollectTag : StackMachineTag RoundJobSymbol RoundJobSymbol RoundJobCollector.Λ RoundJobLabel
    RoundJobCollector.σ RoundJobRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(RoundJobWorker 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .collect
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundJobTransfer (source destination : Fin 97) (apart : source ≠ destination) (delimiter : Option RoundJobSymbol)
    (insert : List RoundJobSymbol) (phase : RoundJobMove) (next : RoundJobLabel) :
    StackPrefixMove (Fin 97) RoundJobSymbol RoundJobLabel RoundJobRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some next
  initial := roundJobInitial
  record := roundJobRegister
  read := Prod.fst
  read_record _ := rfl

private def roundJobPart : RoundJobMove → StackPrefixMove (Fin 97) RoundJobSymbol RoundJobLabel RoundJobRegister
  | .takeHead => roundJobTransfer 0 94 (by decide) (some roundJobFixedBoundary) [roundJobFixedBoundary] .takeHead (.move .takeTail)
  | .takeTail => roundJobTransfer 0 94 (by decide) (some roundJobFixedBoundary) [roundJobFixedBoundary] .takeTail .emitContext
  | .restoreContext => roundJobTransfer 96 94 (by decide) none [] .restoreContext roundJobWorkerEntry
  | .feedPurchases => roundJobTransfer 95 0 (by decide) none [] .feedPurchases roundJobCollectEntry
  | .savePurchases => roundJobTransfer 0 95 (by decide) (some roundJobBoundary) [] .savePurchases .emitContext

private def roundJobNext (label : RoundJobLabel) : RoundJobCode := load (fun _ => roundJobInitial) (goto fun _ => label)

private def roundJobIsDecision : Option RoundJobSymbol → Bool
  | some (.inr (.inr (.inl (some (.decided _))))) => true
  | _ => false

private def roundJobProgram (h : ℕ) : RoundJobLabel → RoundJobCode
  | .move phase => (roundJobPart phase).code
  | .emitContext => pop 94 (fun _ => roundJobRegister) <|
      branch (fun r => r.1.isSome)
        (push 0 (fun r => r.1.getD default) (push 96 (fun r => r.1.getD default) (roundJobNext .emitContext)))
        (roundJobNext (.move .restoreContext))
  | .worker label => StackIndexEmbedding.statement roundJobWorkerSlots
      (roundJobWorkerTag.returningStatement .separate ((RoundJobWorker h).m label))
  | .separate => push 0 (fun _ => roundJobBoundary) (roundJobNext (.move .feedPurchases))
  | .collect label => StackIndexEmbedding.statement roundJobCollectSlots
      (roundJobCollectTag.returningStatement .inspect (RoundJobCollector.m label))
  | .inspect => peek 0 (fun _ => roundJobRegister) <|
      branch (fun r => roundJobIsDecision r.1)
        (pop 0 (fun _ => roundJobRegister) (roundJobNext (.move .savePurchases))) (roundJobNext .finish)
  | .finish => pop 94 (fun _ => roundJobRegister) <|
      branch (fun r => r.1.isSome) (roundJobNext .finish) (load (fun _ => roundJobInitial) halt)

/-- Reuse one original context, adjudicate each raw job, and carry the purchased arc rows forward. -/
abbrev steinerUnaryForestOriginalScheduledRoundMachine (h : ℕ) : FinTM2 where
  K := Fin 97
  k₀ := 0
  k₁ := 0
  Γ _ := RoundJobSymbol
  Λ := RoundJobLabel
  σ := RoundJobRegister
  m := roundJobProgram h
  main := .move .takeHead
  initialState := roundJobInitial

private abbrev RoundJobHost := steinerUnaryForestOriginalScheduledRoundMachine

private structure RoundJobTapes where
  active : List RoundJobSymbol
  context : List RoundJobSymbol := []
  purchases : List RoundJobSymbol := []
  copied : List RoundJobSymbol := []

private def RoundJobTapes.stack (tapes : RoundJobTapes) : Fin 97 → List RoundJobSymbol :=
  Function.update (Function.update (Function.update (Function.update (fun _ => []) 96 tapes.copied)
    95 tapes.purchases) 94 tapes.context) 0 tapes.active

private def roundJobCfg (h : ℕ) (label : Option RoundJobLabel) (tapes : RoundJobTapes) : (RoundJobHost h).Cfg :=
  ⟨label,roundJobInitial,tapes.stack⟩

private abbrev RoundJobRun {h : ℕ} (a b : (RoundJobHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (RoundJobHost h).step a (some b) time

private def roundJobThen {h : ℕ} {a b c : (RoundJobHost h).Cfg} {x y : ℕ} (first : RoundJobRun (h := h) a b x)
    (second : RoundJobRun (h := h) b c y) : RoundJobRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundJobTick {h : ℕ} {a b : (RoundJobHost h).Cfg} (step : (RoundJobHost h).step a = some b) :
    RoundJobRun (h := h) a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem RoundJobTapes.readActive (tapes : RoundJobTapes) : tapes.stack 0 = tapes.active := Function.update_self ..
private theorem RoundJobTapes.readContext (tapes : RoundJobTapes) : tapes.stack 94 = tapes.context := by
  simp only [stack,Function.update_of_ne (by decide : (94 : Fin 97) ≠ 0),Function.update_self]
private theorem RoundJobTapes.readPurchases (tapes : RoundJobTapes) : tapes.stack 95 = tapes.purchases := by
  simp only [stack,Function.update_of_ne (by decide : (95 : Fin 97) ≠ 0),Function.update_of_ne (by decide : (95 : Fin 97) ≠ 94),
    Function.update_self]
private theorem RoundJobTapes.readCopied (tapes : RoundJobTapes) : tapes.stack 96 = tapes.copied := by
  simp only [stack,Function.update_of_ne (by decide : (96 : Fin 97) ≠ 0),Function.update_of_ne (by decide : (96 : Fin 97) ≠ 94),
    Function.update_of_ne (by decide : (96 : Fin 97) ≠ 95),Function.update_self]

private theorem RoundJobTapes.setActive (tapes : RoundJobTapes) (word : List RoundJobSymbol) :
    Function.update tapes.stack 0 word = (⟨word,tapes.context,tapes.purchases,tapes.copied⟩ : RoundJobTapes).stack := by
  simp only [stack,Function.update_idem]
private theorem RoundJobTapes.setContext (tapes : RoundJobTapes) (word : List RoundJobSymbol) :
    Function.update tapes.stack 94 word = (⟨tapes.active,word,tapes.purchases,tapes.copied⟩ : RoundJobTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 97) ≠ 94),Function.update_idem]
private theorem RoundJobTapes.setPurchases (tapes : RoundJobTapes) (word : List RoundJobSymbol) :
    Function.update tapes.stack 95 word = (⟨tapes.active,tapes.context,word,tapes.copied⟩ : RoundJobTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 97) ≠ 95),Function.update_comm (by decide : (94 : Fin 97) ≠ 95),
    Function.update_idem]
private theorem RoundJobTapes.setCopied (tapes : RoundJobTapes) (word : List RoundJobSymbol) :
    Function.update tapes.stack 96 word = (⟨tapes.active,tapes.context,tapes.purchases,word⟩ : RoundJobTapes).stack := by
  unfold stack
  rw [Function.update_comm (by decide : (0 : Fin 97) ≠ 96),Function.update_comm (by decide : (94 : Fin 97) ≠ 96),
    Function.update_comm (by decide : (95 : Fin 97) ≠ 96),Function.update_idem]

private def roundJobTakeFields (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (jobs : List SteinerForestRoundingJob) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let schedule := (steinerForestScheduledJobDispatchContinuation n jobs).map roundJobChoiceWire
    RoundJobRun (h := h) (roundJobCfg h (some (.move .takeHead)) ⟨raw,[],[],[]⟩)
      (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,[],[]⟩) context.length := by
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let schedule := (steinerForestScheduledJobDispatchContinuation n jobs).map roundJobChoiceWire
  let head := (steinerForestOriginalTierPacketHead h graph arrivals).map roundJobFixedWire
  let tail := (steinerForestOriginalTierPacketTail graph tape).map roundJobFixedWire
  let tailState := tail++roundJobFixedBoundary::schedule
  let raw := head++roundJobFixedBoundary::tailState
  let held := roundJobFixedBoundary::head.reverse
  let front : RoundJobTapes := ⟨raw,[],[],[]⟩
  let middle : RoundJobTapes := ⟨tailState,held,[],[]⟩
  have one := (roundJobPart .takeHead).run (host := roundJobProgram h) rfl head (roundJobFixedBoundary::tailState)
    front.stack front.readActive (fun token member => by
      obtain ⟨atom,_,rfl⟩ := List.mem_map.mp member
      rfl) rfl
  have oneTapes : (roundJobPart .takeHead).afterTapes head (roundJobFixedBoundary::tailState) front.stack = middle.stack := by
    change Function.update (Function.update front.stack 94 ([roundJobFixedBoundary]++head.reverse++front.context)) 0 tailState = _
    simp only [front,middle,RoundJobTapes.setContext,RoundJobTapes.setActive,List.append_nil,List.cons_append,List.nil_append,held]
  rw [oneTapes] at one
  have two := (roundJobPart .takeTail).run (host := roundJobProgram h) rfl tail (roundJobFixedBoundary::schedule)
     middle.stack middle.readActive (fun token member => by
       obtain ⟨atom,_,rfl⟩ := List.mem_map.mp member
       rfl) rfl
  have twoTapes : (roundJobPart .takeTail).afterTapes tail (roundJobFixedBoundary::schedule) middle.stack =
      (⟨schedule,context.reverse,[],[]⟩ : RoundJobTapes).stack := by
    change Function.update (Function.update middle.stack 94 ([roundJobFixedBoundary]++tail.reverse++held)) 0 schedule = _
    simp only [middle,RoundJobTapes.setContext,RoundJobTapes.setActive,context,steinerForestOriginalScheduledRoundContext,
      head,tail,held,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc]
  rw [twoTapes] at two
  have run := roundJobThen (h := h)
    (show RoundJobRun (h := h) (roundJobCfg h (some (.move .takeHead)) front)
      (roundJobCfg h (some (.move .takeTail)) middle) (head.length+1) from one)
    (show RoundJobRun (h := h) (roundJobCfg h (some (.move .takeTail)) middle)
      (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,[],[]⟩) (tail.length+1) from two)
  have input : encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩ = raw := by
    rw [encodeSteinerForestOriginalScheduledJob_parts]
    simp only [steinerForestOriginalScheduledRoundContext,raw,head,tail,tailState,schedule,List.append_assoc,
      List.cons_append,List.nil_append]
  have time : context.length = head.length+1+(tail.length+1) := by
    simp only [context,steinerForestOriginalScheduledRoundContext,head,tail,List.length_append,List.length_cons,List.length_nil]
    omega
  dsimp only
  rw [input,show (steinerForestOriginalScheduledRoundContext h graph arrivals tape).length = _ from time]
  exact run


private def roundJobCopyContext (h : ℕ) (word live purchases copied : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨live,word,purchases,copied⟩)
      (roundJobCfg h (some (.move .restoreContext)) ⟨word.reverse++live,[],purchases,word.reverse++copied⟩)
      (word.length+1) := by
  induction word generalizing live copied with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add]
    apply roundJobTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RoundJobLabel.move .restoreContext)) roundJobInitial)
    rw [RoundJobTapes.setContext]
    rfl
  | cons token word ih =>
    have one : RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨live,token::word,purchases,copied⟩)
        (roundJobCfg h (some .emitContext) ⟨token::live,word,purchases,token::copied⟩) 1 := by
      apply roundJobTick (h := h)
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some RoundJobLabel.emitContext) roundJobInitial)
      rw [RoundJobTapes.setContext,RoundJobTapes.readActive,RoundJobTapes.setActive,
        RoundJobTapes.readCopied,RoundJobTapes.setCopied]
      rfl
    have run := roundJobThen one (ih (token::live) (token::copied))
    simpa only [List.reverse_cons,List.length_cons,List.append_assoc,List.cons_append,List.nil_append,Nat.add_comm] using run

private def roundJobInstall (h : ℕ) (context schedule purchases : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,purchases,[]⟩)
      (roundJobCfg h (some roundJobWorkerEntry) ⟨context++schedule,context.reverse,purchases,[]⟩)
      (2*context.length+2) := by
  have copy := roundJobCopyContext h context.reverse schedule purchases []
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at copy
  let tapes : RoundJobTapes := ⟨context++schedule,[],purchases,context⟩
  have restore := (roundJobPart .restoreContext).runAll (host := roundJobProgram h) rfl context tapes.stack tapes.readCopied rfl
  have after : (roundJobPart .restoreContext).afterTapes context [] tapes.stack =
      (⟨context++schedule,context.reverse,purchases,[]⟩ : RoundJobTapes).stack := by
    change Function.update (Function.update tapes.stack 94 ([]++context.reverse++[])) 96 [] = _
    simp only [tapes,List.nil_append,List.append_nil,RoundJobTapes.setContext,RoundJobTapes.setCopied]
  rw [after] at restore
  have stage : RoundJobRun (h := h) (roundJobCfg h (some (.move .restoreContext)) tapes)
      (roundJobCfg h (some roundJobWorkerEntry) ⟨context++schedule,context.reverse,purchases,[]⟩) (context.length+1) := restore
  simpa only [show context.length+1+(context.length+1) = 2*context.length+2 by omega] using roundJobThen copy stage

private theorem RoundJobTapes.vacant (tapes : RoundJobTapes) (slot : Fin 97) (nonzero : slot ≠ 0) (bound : slot.val < 94) :
    tapes.stack slot = [] := by
  have noContext : slot ≠ 94 := fun equality => by have eq := congrArg Fin.val equality; omega
  have noPurchases : slot ≠ 95 := fun equality => by have eq := congrArg Fin.val equality; omega
  have noCopy : slot ≠ 96 := fun equality => by have eq := congrArg Fin.val equality; omega
  simp only [stack,Function.update_of_ne nonzero,Function.update_of_ne noContext,Function.update_of_ne noPurchases,
    Function.update_of_ne noCopy]

private noncomputable def roundJobMountWorker (h : ℕ) {input reply : List RoundJobSymbol} {time : ℕ}
    (native : TM2OutputsInTime (RoundJobWorker h) input (some reply) time) (context purchases : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some roundJobWorkerEntry) ⟨input,context,purchases,[]⟩)
      (roundJobCfg h (some .separate) ⟨reply,context,purchases,[]⟩) time := by
  let tapes : RoundJobTapes := ⟨[],context,purchases,[]⟩
  have available (slot : Fin 94) : tapes.stack (roundJobWorkerSlots slot) = [] := by
    by_cases main : slot = 0
    · subst slot
      exact tapes.readActive
    · apply tapes.vacant
      · exact roundJobWorkerSlots.injective.ne main
      · exact slot.isLt
  have begin := StackIndexEmbedding.mountedReturn_singleton roundJobWorkerSlots roundJobWorkerTag .separate tapes.stack available rfl
    (initList (RoundJobWorker h) input) 0 input roundJobWorkerEntry roundJobInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton roundJobWorkerSlots roundJobWorkerTag .separate tapes.stack available rfl
    (haltList (RoundJobWorker h) reply) 0 reply .separate roundJobInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundJobWorkerSlots roundJobWorkerTag .separate tapes.stack
    (base := (RoundJobWorker h).m) (host := roundJobProgram h) (fun _ => rfl) native
  rw [begin,finish,show roundJobWorkerSlots 0 = 0 from rfl,RoundJobTapes.setActive,RoundJobTapes.setActive] at run
  exact run

private def roundJobFrameCollector (h : ℕ) (prior reply context : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some .separate) ⟨reply,context,prior.reverse,[]⟩)
      (roundJobCfg h (some roundJobCollectEntry) ⟨prior++roundJobBoundary::reply,context,[],[]⟩) (prior.length+2) := by
  let live := roundJobBoundary::reply
  let tapes : RoundJobTapes := ⟨live,context,prior.reverse,[]⟩
  have delimiter : RoundJobRun (h := h) (roundJobCfg h (some .separate) ⟨reply,context,prior.reverse,[]⟩)
      (roundJobCfg h (some (.move .feedPurchases)) tapes) 1 := by
    apply roundJobTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RoundJobLabel.move .feedPurchases)) roundJobInitial)
    rw [RoundJobTapes.readActive,RoundJobTapes.setActive]
  have transfer := (roundJobPart .feedPurchases).runAll (host := roundJobProgram h) rfl prior.reverse tapes.stack tapes.readPurchases rfl
  have transferred : (roundJobPart .feedPurchases).afterTapes prior.reverse [] tapes.stack =
      (⟨prior++live,context,[],[]⟩ : RoundJobTapes).stack := by
    change Function.update (Function.update tapes.stack 0 ([]++prior.reverse.reverse++live)) 95 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,RoundJobTapes.setActive,RoundJobTapes.setPurchases]
  rw [transferred,List.length_reverse] at transfer
  have feed : RoundJobRun (h := h) (roundJobCfg h (some (.move .feedPurchases)) tapes)
      (roundJobCfg h (some roundJobCollectEntry) ⟨prior++live,context,[],[]⟩) (prior.length+1) := transfer
  simpa only [live,show 1+(prior.length+1) = prior.length+2 by omega] using roundJobThen delimiter feed

private noncomputable def roundJobMountCollector (h : ℕ) {input output : List RoundJobSymbol} {time : ℕ}
    (native : TM2OutputsInTime RoundJobCollector input (some output) time) (context : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some roundJobCollectEntry) ⟨input,context,[],[]⟩)
      (roundJobCfg h (some .inspect) ⟨output,context,[],[]⟩) time := by
  let tapes : RoundJobTapes := ⟨[],context,[],[]⟩
  have available (slot : Fin 2) : tapes.stack (roundJobCollectSlots slot) = [] := by
    by_cases main : slot = 0
    · subst slot
      exact tapes.readActive
    · apply tapes.vacant
      · exact roundJobCollectSlots.injective.ne main
      · have bound := slot.isLt
        change slot.val < 94
        omega
  have begin := StackIndexEmbedding.mountedReturn_singleton roundJobCollectSlots roundJobCollectTag .inspect tapes.stack available rfl
    (initList RoundJobCollector input) 0 input roundJobCollectEntry roundJobInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton roundJobCollectSlots roundJobCollectTag .inspect tapes.stack available rfl
    (haltList RoundJobCollector output) 0 output .inspect roundJobInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundJobCollectSlots roundJobCollectTag .inspect tapes.stack
    (base := RoundJobCollector.m) (host := roundJobProgram h) (fun _ => rfl) native
  rw [begin,finish,show roundJobCollectSlots 0 = 0 from rfl,RoundJobTapes.setActive,RoundJobTapes.setActive] at run
  exact run

private def roundJobContinue (h : ℕ) (accepted : Bool) (rows : List (ℕ × ℕ)) (context schedule : List RoundJobSymbol) :
    let word := roundJobArcWord rows
    let out := roundJobMark (.decided accepted)::(word++roundJobBoundary::schedule)
    RoundJobRun (h := h) (roundJobCfg h (some .inspect) ⟨out,context,[],[]⟩)
      (roundJobCfg h (some .emitContext) ⟨schedule,context,word.reverse,[]⟩) (word.length+2) := by
  intro word out
  let suffix := roundJobBoundary::schedule
  let live := word++suffix
  let tapes : RoundJobTapes := ⟨live,context,[],[]⟩
  have removeMark : RoundJobRun (h := h) (roundJobCfg h (some .inspect) ⟨out,context,[],[]⟩)
      (roundJobCfg h (some (.move .savePurchases)) tapes) 1 := by
    apply roundJobTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RoundJobLabel.move .savePurchases)) roundJobInitial)
    rw [RoundJobTapes.setActive]
    rfl
  have valid (letter : RoundJobSymbol) (present : letter ∈ word) : (roundJobPart .savePurchases).accept (some letter) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp present
    rfl
  have transfer := (roundJobPart .savePurchases).run (host := roundJobProgram h) rfl word suffix tapes.stack tapes.readActive valid rfl
  have transferred : (roundJobPart .savePurchases).afterTapes word suffix tapes.stack =
      (⟨schedule,context,word.reverse,[]⟩ : RoundJobTapes).stack := by
    change Function.update (Function.update tapes.stack 95 ([]++word.reverse++[])) 0 schedule = _
    simp only [tapes,List.nil_append,List.append_nil,RoundJobTapes.setPurchases,RoundJobTapes.setActive]
  rw [transferred] at transfer
  have collecting : RoundJobRun (h := h) (roundJobCfg h (some (.move .savePurchases)) tapes)
      (roundJobCfg h (some .emitContext) ⟨schedule,context,word.reverse,[]⟩) (word.length+1) := transfer
  simpa only [show 1+(word.length+1) = word.length+2 by omega] using roundJobThen removeMark collecting

private def roundJobEraseContext (h : ℕ) (word output : List RoundJobSymbol) :
    RoundJobRun (h := h) (roundJobCfg h (some .finish) ⟨output,word,[],[]⟩)
      (roundJobCfg h none ⟨output,[],[],[]⟩) (word.length+1) := by
  induction word with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    apply roundJobTick (h := h)
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option RoundJobLabel) roundJobInitial)
    rw [RoundJobTapes.setContext]
    rfl
  | cons letter word ih =>
    have one : RoundJobRun (h := h) (roundJobCfg h (some .finish) ⟨output,letter::word,[],[]⟩)
        (roundJobCfg h (some .finish) ⟨output,word,[],[]⟩) 1 := by
      apply roundJobTick (h := h)
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some RoundJobLabel.finish) roundJobInitial)
      rw [RoundJobTapes.setContext]
      rfl
    simpa only [List.length_cons,Nat.add_comm] using roundJobThen one ih

private def roundJobStop (h : ℕ) (kind : SteinerForestScheduledTierOutcome)
    (terminal : ∀ verdict, kind ≠ .decided verdict) (body context : List RoundJobSymbol) :
    let word := roundJobMark kind::body
    RoundJobRun (h := h) (roundJobCfg h (some .inspect) ⟨word,context,[],[]⟩)
      (roundJobCfg h none ⟨word,[],[],[]⟩) (context.length+2) := by
  intro word
  have stop : roundJobIsDecision (some (roundJobMark kind)) = false := by
    cases kind with
    | decided verdict => exact (terminal verdict rfl).elim
    | finished => rfl
    | sampleShort => rfl
    | decodeShort => rfl
  have one : RoundJobRun (h := h) (roundJobCfg h (some .inspect) ⟨word,context,[],[]⟩)
      (roundJobCfg h (some .finish) ⟨word,context,[],[]⟩) 1 := by
    apply roundJobTick (h := h)
    change some (TM2.stepAux (roundJobProgram h .inspect) roundJobInitial
      (⟨word,context,[],[]⟩ : RoundJobTapes).stack) = _
    simp only [roundJobProgram,TM2.stepAux,RoundJobTapes.readActive,word,List.head?_cons,roundJobRegister,stop,Bool.cond_false]
    rfl
  simpa only [show 1+(context.length+1) = context.length+2 by omega] using roundJobThen one (roundJobEraseContext h context word)


private noncomputable def roundJobStage (h : ℕ) (context schedule : List RoundJobSymbol) (prior : List (ℕ × ℕ))
    {reply output : List RoundJobSymbol} {time : ℕ}
    (worker : TM2OutputsInTime (RoundJobWorker h) (context++schedule) (some reply) time)
    (collect : let word := encodeSteinerForestScheduledJobRouteRows prior reply
      TM2OutputsInTime RoundJobCollector word (some output) (2*word.length+4)) :
    let previous := roundJobArcWord prior
    RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,previous.reverse,[]⟩)
      (roundJobCfg h (some .inspect) ⟨output,context.reverse,[],[]⟩)
      (2*context.length+2+time+(previous.length+2)+(2*(previous.length+reply.length+1)+4)) := by
  let previous := roundJobArcWord prior
  let framed := encodeSteinerForestScheduledJobRouteRows prior reply
  have install := roundJobInstall h context schedule previous.reverse
  have check := roundJobMountWorker h worker context.reverse previous.reverse
  have present := roundJobFrameCollector h previous reply context.reverse
  have returned := roundJobMountCollector h collect context.reverse
  have run := roundJobThen (roundJobThen (roundJobThen install check) present) returned
  have length : framed.length = previous.length+reply.length+1 := by
    change (previous++roundJobBoundary::reply).length = _
    simp only [List.length_append,List.length_cons]
    omega
  change RoundJobRun (h := h) _ _
    (2*context.length+2+time+(previous.length+2)+(2*framed.length+4)) at run
  rw [length] at run
  exact run

private theorem roundJobPurchases_append (prior added : List (ℕ × ℕ)) :
    (roundJobArcWord (prior++added)).length = (roundJobArcWord prior).length+(roundJobArcWord added).length := by
  simp [roundJobArcWord,encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues,List.flatMap_append]

private theorem roundJobNewWord_bounded {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) (kind : SteinerForestScheduledTierOutcome) :
    (roundJobArcWord ((steinerForestScheduledJobRouteRowsOriginalPath h graph job member kind).getD [])).length ≤
      (steinerForestScheduledJobDispatchAnswer h graph job member rest kind).length := by
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let mark := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
  let vertex := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
  let arc := heightForestLegArc (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex)
  let path := (routePath graph.toFinset (heightForestLabel arc.1) (heightForestLabel arc.2)).map (List.map steinerUnaryArcValues)
  let continuation := steinerForestScheduledJobDispatchContinuation n rest
  change (roundJobArcWord ((if mark = .decided true then path else none).getD [])).length ≤
    (roundJobMark mark::(if mark = .decided true then steinerForestScheduledLegPathAnswer graph
      (heightForestLabel arc.1) (heightForestLabel arc.2) continuation
      else roundJobBoundary::continuation.map roundJobChoiceWire)).length
  by_cases chosen : mark = .decided true
  · rw [ite_eq_left chosen,ite_eq_left chosen]
    change (roundJobArcWord (path.getD [])).length ≤
      (roundJobMark mark::((encodeSteinerUnaryScoredPathAnswer path).map (fun token => Sum.inr (Sum.inl token))++
        roundJobBoundary::continuation.map roundJobChoiceWire)).length
    cases path with
    | none => exact Nat.zero_le _
    | some rows =>
      simp only [roundJobArcWord,Option.getD_some,encodeSteinerUnaryScoredPathAnswer,List.length_map,List.length_cons,
        List.length_append]
      omega
  · rw [ite_eq_right chosen]
    exact Nat.zero_le _

private theorem roundJobOutcome_isJob {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) :
    steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member ≠ .finished := by
  have possible {α : Type} (word : Option α) (test : α → Bool) :
      (word.elim .decodeShort (fun datum => SteinerForestScheduledTierOutcome.decided (test datum))) ≠ .finished := by
    cases word <;> simp [Option.elim]
  unfold steinerForestOriginalScheduledJobOutcome
  dsimp only
  split
  · decide
  · exact possible _ _

private theorem roundJobEval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def roundJobSize (h : ℕ) : Polynomial ℕ := steinerUnaryForestOriginalScheduledJobSize h+Polynomial.C 1
private noncomputable def roundJobBuffer (h : ℕ) : Polynomial ℕ := Polynomial.X*roundJobSize h

private noncomputable def roundJobPerIteration (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalScheduledJobClock h+
    Polynomial.C 4*roundJobBuffer h+Polynomial.C 3*Polynomial.X+Polynomial.C 2*roundJobSize h+Polynomial.C 12

/-- The loop performs at most one native update per job, followed by a finished check. -/
noncomputable def steinerUnaryForestOriginalScheduledRoundClock (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+(Polynomial.X+Polynomial.C 1)*roundJobPerIteration h


private theorem roundJobStepCost (h X context prior reply worker extra : ℕ)
    (contextFits : context ≤ X) (priorFits : prior ≤ (roundJobBuffer h).eval X)
    (replyFits : reply ≤ (roundJobSize h).eval X)
    (workerFits : worker ≤ (steinerUnaryForestOriginalScheduledJobClock h).eval X)
    (extraFits : extra ≤ (roundJobBuffer h).eval X+X+2) :
    2*context+2+worker+(prior+2)+(2*(prior+reply+1)+4)+extra ≤ (roundJobPerIteration h).eval X := by
  simp only [roundJobPerIteration,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem roundJobContext_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (jobs : List SteinerForestRoundingJob) :
    (steinerForestOriginalScheduledRoundContext h graph arrivals tape).length ≤
      (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩).length := by
  rw [encodeSteinerForestOriginalScheduledJob_parts,List.length_append]
  exact Nat.le_add_right ..

set_option maxHeartbeats 2000000 in
private noncomputable def roundJobLoop {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (jobs : List {j // j ∈ steinerForestOriginalRoundingJobs h graph.toFinset}) (prior : List (ℕ × ℕ)) (X : ℕ)
    (inputFits : (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs.map Subtype.val⟩).length ≤ X)
    (room : (roundJobArcWord prior).length+jobs.length*(roundJobSize h).eval X ≤ (roundJobBuffer h).eval X) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let schedule := (steinerForestScheduledJobDispatchContinuation n (jobs.map Subtype.val)).map roundJobChoiceWire
    let output := steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs prior
    RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,(roundJobArcWord prior).reverse,[]⟩)
      (roundJobCfg h none ⟨output,[],[],[]⟩) ((roundJobPerIteration h).eval X*(jobs.length+1)) := by
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let bound := (roundJobSize h).eval X
  let capacity := (roundJobBuffer h).eval X
  let each := (roundJobPerIteration h).eval X
  have contextFits := (roundJobContext_length_le h graph arrivals tape (jobs.map Subtype.val)).trans inputFits
  change context.length ≤ X at contextFits
  have capPos : 1 ≤ bound := by
    simp only [bound,roundJobSize,Polynomial.eval_add,Polynomial.eval_C]
    omega
  induction jobs generalizing prior with
  | nil =>
    let schedule := (steinerForestScheduledJobDispatchContinuation n []).map roundJobChoiceWire
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,[]⟩
    let reply := [roundJobMark .finished]
    have first : TM2OutputsInTime (RoundJobWorker h) raw (some reply)
        ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) :=
      steinerUnaryForestOriginalScheduledJobMachine_run_finished h graph arrivals tape
    have input : raw = context++schedule := encodeSteinerForestOriginalScheduledJob_parts h graph arrivals tape []
    have firstReady : TM2OutputsInTime (RoundJobWorker h) (context++schedule) (some reply)
        ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) := by
      rw [← input]
      exact first
    have last := steinerUnaryForestScheduledJobRouteRowsMachine_run_finished prior
    have stage := roundJobStage h context schedule prior firstReady last
    have shape : steinerForestScheduledJobRouteRowsAnswer prior [] .finished [] =
        roundJobMark .finished::(roundJobArcWord prior++[roundJobBoundary]) := by
      simp only [steinerForestScheduledJobRouteRowsAnswer,List.append_nil,List.map_nil,roundJobArcWord]
      rfl
    dsimp only at stage
    rw [shape] at stage
    have stop := roundJobStop h .finished (by intro verdict impossible; cases impossible)
      (roundJobArcWord prior++[roundJobBoundary]) context.reverse
    have run := roundJobThen stage stop
    have beforeFits : (roundJobArcWord prior).length ≤ capacity := by
      simpa only [capacity,List.length_nil,Nat.zero_mul,Nat.add_zero] using room
    have cost := roundJobStepCost h X context.length (roundJobArcWord prior).length reply.length
      ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) (context.reverse.length+2)
      contextFits beforeFits capPos (roundJobEval_mono _ inputFits) (by
        simp only [List.length_reverse]
        omega)
    have time : (roundJobPerIteration h).eval X*(([] : List {j // j ∈ steinerForestOriginalRoundingJobs h graph.toFinset}).length+1) = each := by
      simp only [List.length_nil,Nat.zero_add,Nat.mul_one,each]
    dsimp only
    rw [time,steinerForestOriginalScheduledRoundCollect,shape]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans cost⟩
  | cons job rest ih =>
    let later := rest.map Subtype.val
    let schedule := (steinerForestScheduledJobDispatchContinuation n (job.val::later)).map roundJobChoiceWire
    let nextSchedule := (steinerForestScheduledJobDispatchContinuation n later).map roundJobChoiceWire
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,job.val::later⟩
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job.val job.property
    let kind := steinerForestOriginalScheduledJobOutcome h graph arrivals tape job.val job.property
    let chosen := steinerForestScheduledJobChoice kind (!coords.labels.isEmpty)
    let reply := steinerForestScheduledJobDispatchAnswer h graph job.val job.property later kind
    let added := (steinerForestScheduledJobRouteRowsOriginalPath h graph job.val job.property kind).getD []
    let out := steinerForestScheduledJobRouteRowsAnswer prior added chosen (steinerForestScheduledJobDispatchContinuation n later)
    have kindOk : kind ≠ .finished := roundJobOutcome_isJob h graph arrivals tape job.val job.property
    have first : TM2OutputsInTime (RoundJobWorker h) raw (some reply)
        ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) :=
      steinerUnaryForestOriginalScheduledJobMachine_run h graph arrivals tape job.val job.property later
    have frame : raw = context++schedule := encodeSteinerForestOriginalScheduledJob_parts h graph arrivals tape (job.val::later)
    have firstReady : TM2OutputsInTime (RoundJobWorker h) (context++schedule) (some reply)
        ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) := by
      rw [← frame]
      exact first
    have last := steinerUnaryForestScheduledJobRouteRowsMachine_run_original h graph job.val job.property later kind kindOk prior
    have stage := roundJobStage h context schedule prior firstReady last
    have lastReplySize : reply.length ≤ bound := by
      have boundAtRaw := steinerForestOriginalScheduledJobAnswer_length_le h graph arrivals tape job.val job.property later
      have small := boundAtRaw.trans (roundJobEval_mono (steinerUnaryForestOriginalScheduledJobSize h) inputFits)
      simp only [bound,roundJobSize,Polynomial.eval_add,Polynomial.eval_C]
      exact small.trans (Nat.le_succ _)
    have priorFits : (roundJobArcWord prior).length ≤ capacity := by
      change (roundJobArcWord prior).length+(job::rest).length*bound ≤ capacity at room
      omega
    have stepLimit : ∀ (extra : ℕ), extra ≤ capacity+X+2 →
        2*context.length+2+(steinerUnaryForestOriginalScheduledJobClock h).eval raw.length+((roundJobArcWord prior).length+2)+
          (2*((roundJobArcWord prior).length+reply.length+1)+4)+extra ≤ each := by
      intro extra extraFits
      exact roundJobStepCost h X _ _ _ _ _ contextFits priorFits lastReplySize
        (roundJobEval_mono _ inputFits) extraFits
    by_cases yieldsDecision : ∃ verdict, kind = .decided verdict
    · let verdict := Classical.choose yieldsDecision
      have matched : kind = .decided verdict := Classical.choose_spec yieldsDecision
      let more := prior++added
      have suffixFits : (encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,later⟩).length ≤ X :=
        (steinerForestOriginalScheduledJob_tail_input_le h graph arrivals tape job.val later).trans inputFits
      have newFits : (roundJobArcWord added).length ≤ bound :=
        (roundJobNewWord_bounded h graph job.val job.property later kind).trans lastReplySize
      have roomNext : (roundJobArcWord more).length+rest.length*bound ≤ capacity := by
        change (roundJobArcWord prior).length+(job::rest).length*bound ≤ capacity at room
        change (roundJobArcWord (prior++added)).length+rest.length*bound ≤ capacity
        rw [roundJobPurchases_append]
        simp only [List.length_cons,Nat.succ_mul] at room
        omega
      have moreFits : (roundJobArcWord more).length ≤ capacity := by omega
      have found : chosen = .decided (verdict && !coords.labels.isEmpty) := by
        dsimp only [chosen]
        rw [matched]
        rfl
      have result : out = roundJobMark (.decided (verdict && !coords.labels.isEmpty))::
          (roundJobArcWord more++roundJobBoundary::nextSchedule) := by
        change roundJobMark chosen::(roundJobArcWord more++roundJobBoundary::nextSchedule) = _
        rw [found]
      have step := roundJobContinue h (verdict && !coords.labels.isEmpty) more context.reverse nextSchedule
      change RoundJobRun (h := h) (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,(roundJobArcWord prior).reverse,[]⟩)
        (roundJobCfg h (some .inspect) ⟨out,context.reverse,[],[]⟩) _ at stage
      rw [result] at stage
      have single := roundJobThen stage step
      have remain := ih more suffixFits roomNext
      have current : RoundJobRun (h := h)
          (roundJobCfg h (some .emitContext) ⟨schedule,context.reverse,(roundJobArcWord prior).reverse,[]⟩)
          (roundJobCfg h (some .emitContext) ⟨nextSchedule,context.reverse,(roundJobArcWord more).reverse,[]⟩) each :=
        ⟨single.toEvalsTo,single.steps_le_m.trans (stepLimit ((roundJobArcWord more).length+2) (by omega))⟩
      have run := roundJobThen current remain
      have model : steinerForestOriginalScheduledRoundCollect h graph arrivals tape (job::rest) prior =
          steinerForestOriginalScheduledRoundCollect h graph arrivals tape rest more := by
        rw [steinerForestOriginalScheduledRoundCollect,show steinerForestOriginalScheduledJobOutcome h graph arrivals tape job.val job.property = kind from rfl]
        dsimp only
        rw [matched]
        unfold more added
        rw [matched]
      have ticks : each+each*(rest.length+1) = each*((job::rest).length+1) := by
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      change RoundJobRun (h := h) _ _ (each+each*(rest.length+1)) at run
      rw [ticks] at run
      dsimp only
      rw [model]
      exact run
    · have terminal (verdict : Bool) : kind ≠ .decided verdict := fun equal => yieldsDecision ⟨verdict,equal⟩
      have same : chosen = kind := by
        dsimp only [chosen]
        cases observed : kind with
        | decided value => exact (terminal value observed).elim
        | finished => rfl
        | sampleShort => rfl
        | decodeShort => rfl
      have empty : added = [] := by
        change (if chosen = .decided true then _ else none : Option (List (ℕ × ℕ))).getD [] = []
        rw [same,ite_eq_right (terminal true)]
        rfl
      have result : out = roundJobMark kind::(roundJobArcWord prior++roundJobBoundary::nextSchedule) := by
        change roundJobMark chosen::(roundJobArcWord (prior++added)++roundJobBoundary::nextSchedule) = _
        rw [same,empty,List.append_nil]
      have model : steinerForestOriginalScheduledRoundCollect h graph arrivals tape (job::rest) prior = out := by
        rw [steinerForestOriginalScheduledRoundCollect,
          show steinerForestOriginalScheduledJobOutcome h graph arrivals tape job.val job.property = kind from rfl]
        dsimp only
        cases observed : kind with
        | finished => exact (kindOk observed).elim
        | decided value => exact (terminal value observed).elim
        | sampleShort =>
          unfold out
          rw [empty,same,observed]
        | decodeShort =>
          unfold out
          rw [empty,same,observed]
      have stop := roundJobStop h kind terminal (roundJobArcWord prior++roundJobBoundary::nextSchedule) context.reverse
      change RoundJobRun (h := h) _ (roundJobCfg h (some .inspect) ⟨out,context.reverse,[],[]⟩) _ at stage
      rw [result] at stage
      have run := roundJobThen stage stop
      have cap := stepLimit (context.reverse.length+2) (by simp only [List.length_reverse]; omega)
      have enough : each ≤ each*((job::rest).length+1) := by
        calc
          each = each*1 := (Nat.mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      dsimp only
      rw [model,result]
      exact ⟨run.toEvalsTo,run.steps_le_m.trans (cap.trans enough)⟩

private theorem roundJobSingleton (h : ℕ) (label : Option RoundJobLabel) (word : List RoundJobSymbol) :
    roundJobCfg h label ⟨word,[],[],[]⟩ =
      ⟨label,roundJobInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label roundJobInitial)
  rw [RoundJobTapes.stack,Function.update_eq_self,Function.update_eq_self,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 97 => []) 0 word slot

set_option maxHeartbeats 1200000 in
/-- The whole live raw schedule computes its exact finite-tape rounding result within a fixed-height polynomial clock. -/
noncomputable def steinerUnaryForestOriginalScheduledRoundMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (jobs : List {j // j ∈ steinerForestOriginalRoundingJobs h graph.toFinset}) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs.map Subtype.val⟩
    let out := steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs []
    TM2OutputsInTime (RoundJobHost h) raw (some out) ((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length) := by
  intro raw out
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let X := raw.length
  have jobCount : jobs.length ≤ X := by
    have fit := steinerForestOriginalScheduledJob_count_le_input h graph arrivals tape (jobs.map Subtype.val)
    rwa [List.length_map] at fit
  have enough : (roundJobArcWord []).length+jobs.length*(roundJobSize h).eval X ≤ (roundJobBuffer h).eval X := by
    change 0+jobs.length*(roundJobSize h).eval X ≤ (roundJobBuffer h).eval X
    simp only [Nat.zero_add,roundJobBuffer,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ jobCount
  have prepare := roundJobTakeFields h graph arrivals tape (jobs.map Subtype.val)
  have collect := roundJobLoop h graph arrivals tape jobs [] X le_rfl enough
  have run := roundJobThen prepare collect
  rw [roundJobSingleton,roundJobSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have contextFits : context.length ≤ X := roundJobContext_length_le h graph arrivals tape (jobs.map Subtype.val)
  have loopFits := Nat.mul_le_mul_left ((roundJobPerIteration h).eval X) (Nat.add_le_add_right jobCount 1)
  change context.length+(roundJobPerIteration h).eval X*(jobs.length+1) ≤
    (steinerUnaryForestOriginalScheduledRoundClock h).eval X
  simp only [steinerUnaryForestOriginalScheduledRoundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  rw [Nat.mul_comm (X+1)]
  exact Nat.add_le_add contextFits loopFits

set_option maxHeartbeats 1200000 in
/-- The loop runs every graph-derived job in the original trial, tier, and copied-rank order. -/
noncomputable def steinerUnaryForestOriginalScheduledRoundMachine_run_original {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩
    let out := steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []
    TM2OutputsInTime (RoundJobHost h) raw (some out) ((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length) := by
  intro jobs raw out
  let attached := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs.attach.map Subtype.val⟩
  have same : attached = raw := by
    change encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs.attach.map Subtype.val⟩ =
      encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩
    rw [List.attach_map_subtype_val jobs]
  have run := steinerUnaryForestOriginalScheduledRoundMachine_run h graph arrivals tape jobs.attach
  change TM2OutputsInTime (RoundJobHost h) attached (some out)
    ((steinerUnaryForestOriginalScheduledRoundClock h).eval attached.length) at run
  rw [same] at run
  exact run


set_option maxHeartbeats 1200000 in
/-- On a complete decode the native schedule returns precisely the accumulated source route rows. -/
noncomputable def steinerUnaryForestOriginalScheduledRoundMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩
    let rows := jobs.attach.flatMap fun job =>
      steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals decoded.1.1 job.val job.property
    let out := steinerForestScheduledJobRouteRowsAnswer (rows.map steinerUnaryArcValues) [] .finished []
    TM2OutputsInTime (RoundJobHost h) raw (some out) ((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length) := by
  intro jobs raw rows out
  have native := steinerUnaryForestOriginalScheduledRoundMachine_run_original h graph arrivals tape
  change TM2OutputsInTime (RoundJobHost h) raw
    (some (steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []))
    ((steinerUnaryForestOriginalScheduledRoundClock h).eval raw.length) at native
  rw [steinerForestOriginalScheduledRoundCollect_full h graph arrivals tape enough read jobs.attach [],List.nil_append] at native
  exact native

/-- The whole original schedule has polynomial output length at fixed forest height. -/
noncomputable def steinerUnaryForestOriginalScheduledRoundSize (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (RoundJobHost h))*steinerUnaryForestOriginalScheduledRoundClock h

theorem steinerForestOriginalScheduledRoundAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,jobs⟩
    (steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []).length ≤
      (steinerUnaryForestOriginalScheduledRoundSize h).eval raw.length := by
  simpa only [steinerUnaryForestOriginalScheduledRoundSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le (RoundJobHost h)
      (steinerUnaryForestOriginalScheduledRoundMachine_run_original h graph arrivals tape)

end OnlineReachabilityPreservers
