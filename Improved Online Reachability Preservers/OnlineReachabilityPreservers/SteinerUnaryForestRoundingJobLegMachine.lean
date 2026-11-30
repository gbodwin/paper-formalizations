import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoundingJobsMachine

/-! Decode the first live scheduled job and retain the remaining schedule. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The vertex count and the ordered list of jobs still to process. -/
structure SteinerForestRoundingJobStream where
  vertices : ℕ
  jobs : List SteinerForestRoundingJob
  deriving DecidableEq

/-- The raw schedule and decoded coordinates have separate tags. -/
abbrev SteinerForestRoundingJobLegSymbol := Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)

private abbrev JobLegSymbol := SteinerForestRoundingJobLegSymbol
private def jobLegScheduleWire (token : SteinerUnaryRoundingRowSymbol) : JobLegSymbol := Sum.inr (Sum.inl token)
private def jobLegWire (token : SteinerSeedLowCellLookupSymbol) : JobLegSymbol := Sum.inr (Sum.inr token)
private def jobLegScheduleTally : JobLegSymbol := jobLegScheduleWire (Sum.inr (some true))
private def jobLegScheduleHeader : JobLegSymbol := jobLegScheduleWire (Sum.inl true)
private def jobLegScheduleField : JobLegSymbol := jobLegScheduleWire (Sum.inr none)
private def jobLegScheduleEnd : JobLegSymbol := jobLegScheduleWire (Sum.inl false)
private def jobLegTally : JobLegSymbol := jobLegWire (Sum.inr (steinerGraphSeedWordSymbol (some true)))
private def jobLegCoordinateField : JobLegSymbol := jobLegWire (Sum.inl ())
private def jobLegVertexField : JobLegSymbol := jobLegWire (steinerForestSeedPositionRankWire (Sum.inl ()))
private def jobLegFound : JobLegSymbol := Sum.inl true
private def jobLegStop : JobLegSymbol := Sum.inl false
private abbrev jobLegTallies (symbol : JobLegSymbol) (count : ℕ) := List.replicate count symbol

/-- The raw graph schedule is tagged for delivery to the job decoder. -/
def encodeSteinerForestRoundingJobStream (input : SteinerForestRoundingJobStream) : List SteinerForestRoundingJobLegSymbol :=
  jobLegTallies jobLegScheduleTally input.vertices++jobLegScheduleHeader::
    (encodeSteinerUnaryRoundingRows (input.jobs.map encodeSteinerForestRoundingJob)).map jobLegScheduleWire

/-- This stream is exactly the native graph scheduler's output under its input tag. -/
theorem encodeSteinerForestRoundingJobStream_original {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerForestRoundingJobStream ⟨n,steinerForestOriginalRoundingJobs h graph.toFinset⟩ =
      (steinerUnaryForestOriginalRoundingJobsAnswer h graph).map jobLegScheduleWire := by
  simp only [encodeSteinerForestRoundingJobStream,steinerUnaryForestOriginalRoundingJobsAnswer,steinerUnaryForestRoundingJobsAnswer,
    List.map_append,List.map_cons]
  change _ = (List.replicate n (Sum.inr (some true) : SteinerUnaryRoundingRowSymbol)).map jobLegScheduleWire++
    jobLegScheduleHeader::(encodeSteinerUnaryRoundingRows ((steinerForestOriginalRoundingJobs h graph.toFinset).map encodeSteinerForestRoundingJob)).map jobLegScheduleWire
  rw [List.map_replicate]
  rfl

/-- One decoded leg and the original schedule with that job removed, or a finished marker. -/
def steinerForestRoundingJobLegAnswer (h : ℕ) (input : SteinerForestRoundingJobStream) : List SteinerForestRoundingJobLegSymbol :=
  match input.jobs with
  | [] => [jobLegStop]
  | job::rest =>
    let leg := steinerUnaryForestRoundingLegAnswer h ⟨input.vertices,job.trial,job.tier,job.rank⟩
    jobLegFound::(leg.map jobLegWire++jobLegStop::encodeSteinerForestRoundingJobStream ⟨input.vertices,rest⟩)

private abbrev JobLegDecoder := steinerUnaryForestRoundingLegMachine
private instance : Fintype JobLegDecoder.Λ := JobLegDecoder.ΛFin
private instance : Fintype JobLegDecoder.σ := JobLegDecoder.σFin

private inductive JobLegTransfer where
  | insertVertices | restorePacket | restoreCount | saveLeg | emitLeg
  deriving DecidableEq

private instance : Fintype JobLegTransfer where
  elems := {.insertVertices,.restorePacket,.restoreCount,.saveLeg,.emitLeg}
  complete part := by cases part <;> decide

private inductive JobLegLabel where
  | loadCount | beginJob | clearCount | trial | tier | rank | tailHeader | separate
  | move (part : JobLegTransfer) | decode (label : JobLegDecoder.Λ)
  deriving Fintype

private abbrev JobLegRegister := Option JobLegSymbol × JobLegDecoder.σ
private abbrev JobLegCode := StackMachineTag.Program (Fin 29) JobLegSymbol JobLegLabel JobLegRegister

private def jobLegRegister (seen : Option JobLegSymbol) : JobLegRegister := (seen,JobLegDecoder.initialState)
private def jobLegInitial := jobLegRegister none
private def jobLegDecodeEntry : JobLegLabel := .decode JobLegDecoder.main
private def jobLegSlots : Fin 25 ↪ Fin 29 where
  toFun slot := ⟨slot.val+1,by omega⟩
  inj' := by
    intro left right equal
    apply Fin.ext
    have values := congrArg Fin.val equal
    change left.val+1 = right.val+1 at values
    omega

private def jobLegTag : StackMachineTag SteinerSeedLowCellLookupSymbol JobLegSymbol JobLegDecoder.Λ JobLegLabel JobLegDecoder.σ JobLegRegister where
  writeSymbol := jobLegWire
  readSymbol
    | .inr (.inr term) => some term
    | _ => none
  writeRegister reg := (none,reg)
  readRegister := Prod.snd
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def jobLegMove (source destination : Fin 29) (apart : source ≠ destination) (insert : List JobLegSymbol)
    (part : JobLegTransfer) (after : Option JobLegLabel) : StackPrefixMove (Fin 29) JobLegSymbol JobLegLabel JobLegRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := insert
  again := .move part
  after := after
  initial := jobLegInitial
  record := jobLegRegister
  read := Prod.fst
  read_record _ := rfl

private def jobLegTransfer (h : ℕ) : JobLegTransfer → StackPrefixMove (Fin 29) JobLegSymbol JobLegLabel JobLegRegister
  | .insertVertices => jobLegMove 27 28 (by decide) (jobLegVertexField::(jobLegTallies jobLegTally h++[jobLegVertexField])) .insertVertices (some .rank)
  | .restorePacket => jobLegMove 28 18 (by decide) [] .restorePacket (some jobLegDecodeEntry)
  | .restoreCount => jobLegMove 26 0 (by decide) [] .restoreCount (some .separate)
  | .saveLeg => jobLegMove 22 28 (by decide) [] .saveLeg (some (.move .emitLeg))
  | .emitLeg => jobLegMove 28 0 (by decide) [jobLegFound] .emitLeg none

private def jobLegNext (label : JobLegLabel) : JobLegCode := load (fun _ => jobLegInitial) (goto fun _ => label)
private def jobLegPut (port : Fin 29) (token : JobLegSymbol) (rest : JobLegCode) : JobLegCode := push port (fun _ => token) rest
private def jobLegPop (port : Fin 29) (rest : JobLegCode) : JobLegCode := pop port (fun _ => jobLegRegister) rest

private def jobLegRead (again after : JobLegLabel) (boundary : Option JobLegSymbol) : JobLegCode :=
  jobLegPop 0 <| branch (fun r => decide (r.1 = some jobLegScheduleTally))
    (jobLegPut 28 jobLegTally (jobLegNext again)) (boundary.elim (jobLegNext after) (fun token => jobLegPut 28 token (jobLegNext after)))

private def jobLegProgram (h : ℕ) : JobLegLabel → JobLegCode
  | .loadCount => jobLegPop 0 <| branch (fun r => decide (r.1 = some jobLegScheduleTally))
      (jobLegPut 26 jobLegScheduleTally (jobLegPut 27 jobLegTally (jobLegNext .loadCount))) (jobLegNext .beginJob)
  | .beginJob => peek 0 (fun _ => jobLegRegister) <| branch (fun r => r.1.isSome) (jobLegNext .trial) (jobLegNext .clearCount)
  | .clearCount => jobLegPop 26 <| branch (fun r => r.1.isSome)
      (jobLegPop 27 (jobLegNext .clearCount)) (jobLegPut 0 jobLegStop (load (fun _ => jobLegInitial) halt))
  | .trial => jobLegRead .trial .tier (some jobLegCoordinateField)
  | .tier => jobLegRead .tier (.move .insertVertices) (some jobLegCoordinateField)
  | .rank => jobLegRead .rank (.move .restorePacket) none
  | .move part => (jobLegTransfer h part).code
  | .decode label => StackIndexEmbedding.statement jobLegSlots (jobLegTag.returningStatement .tailHeader (JobLegDecoder.m label))
  | .tailHeader => jobLegPut 0 jobLegScheduleHeader (jobLegNext (.move .restoreCount))
  | .separate => jobLegPut 0 jobLegStop (jobLegNext (.move .saveLeg))

/-- Decode one job, keep the original vertex count and leave the remaining rows in order. -/
abbrev steinerUnaryForestRoundingJobLegMachine (h : ℕ) : FinTM2 where
  K := Fin 29
  k₀ := 0
  k₁ := 0
  Γ _ := JobLegSymbol
  Λ := JobLegLabel
  σ := JobLegRegister
  m := jobLegProgram h
  initialState := jobLegInitial
  main := .loadCount

private def jobLegTapes (fields : List (Fin 29 × List JobLegSymbol)) : Fin 29 → List JobLegSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def jobLegCfg (h : ℕ) (label : Option JobLegLabel) (fields : List (Fin 29 × List JobLegSymbol)) :
    (steinerUnaryForestRoundingJobLegMachine h).Cfg := ⟨label,jobLegInitial,jobLegTapes fields⟩

private abbrev JobLegRun {h : ℕ} (a b : (steinerUnaryForestRoundingJobLegMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestRoundingJobLegMachine h).step a (some b) time

private def jobLegThen {h : ℕ} {a b c : (steinerUnaryForestRoundingJobLegMachine h).Cfg} {x y : ℕ}
    (first : JobLegRun (h := h) a b x) (second : JobLegRun (h := h) b c y) : JobLegRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def jobLegTick (h : ℕ) (label : JobLegLabel) (next : Option JobLegLabel) (a b : List (Fin 29 × List JobLegSymbol))
    (step : TM2.stepAux (jobLegProgram h label) jobLegInitial (jobLegTapes a) = jobLegCfg h next b) :
    JobLegRun (h := h) (jobLegCfg h (some label) a) (jobLegCfg h next b) 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private def jobLegMoveWord (h : ℕ) (phase : JobLegTransfer) (word : List JobLegSymbol) (a b : List (Fin 29 × List JobLegSymbol))
    (input : jobLegTapes a (jobLegTransfer h phase).source = word)
    (output : (jobLegTransfer h phase).afterTapes word [] (jobLegTapes a) = jobLegTapes b) :
    JobLegRun (h := h) (jobLegCfg h (some (.move phase)) a) (jobLegCfg h (jobLegTransfer h phase).after b) (word.length+1) := by
  let part := jobLegTransfer h phase
  have active : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = jobLegInitial := by cases phase <;> rfl
  have termination : part.delimiter = none := by cases phase <;> rfl
  have code : jobLegProgram h part.again = part.code := by rw [active]; rfl
  have moved := part.runAll (host := jobLegProgram h) code word (jobLegTapes a) input termination
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at moved
  exact moved

private def jobLegLoadCount (h count used : ℕ) (rows : List JobLegSymbol) :
    JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,jobLegTallies jobLegScheduleTally count++jobLegScheduleHeader::rows),
      (26,jobLegTallies jobLegScheduleTally used),(27,jobLegTallies jobLegTally used)])
      (jobLegCfg h (some .beginJob) [(0,rows),(26,jobLegTallies jobLegScheduleTally (used+count)),(27,jobLegTallies jobLegTally (used+count))]) (count+1) := by
  induction count generalizing used with
  | zero =>
    refine jobLegTick h .loadCount _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some JobLegLabel.beginJob) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    let rest := jobLegTallies jobLegScheduleTally count++jobLegScheduleHeader::rows
    have tick : JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,jobLegScheduleTally::rest),
        (26,jobLegTallies jobLegScheduleTally used),(27,jobLegTallies jobLegTally used)])
        (jobLegCfg h (some .loadCount) [(0,rest),(26,jobLegTallies jobLegScheduleTally (used+1)),(27,jobLegTallies jobLegTally (used+1))]) 1 := by
      refine jobLegTick h .loadCount _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some JobLegLabel.loadCount) jobLegInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := jobLegThen tick (ih (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def jobLegClearCount (h count : ℕ) :
    JobLegRun (h := h) (jobLegCfg h (some .clearCount) [(26,jobLegTallies jobLegScheduleTally count),(27,jobLegTallies jobLegTally count)])
      (jobLegCfg h none [(0,[jobLegStop])]) (count+1) := by
  induction count with
  | zero =>
    refine jobLegTick h .clearCount _ _ _ ?_
    apply congrArg (TM2.Cfg.mk none jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    have tick : JobLegRun (h := h) (jobLegCfg h (some .clearCount) [(26,jobLegTallies jobLegScheduleTally (count+1)),
        (27,jobLegTallies jobLegTally (count+1))])
        (jobLegCfg h (some .clearCount) [(26,jobLegTallies jobLegScheduleTally count),(27,jobLegTallies jobLegTally count)]) 1 := by
      refine jobLegTick h .clearCount _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some JobLegLabel.clearCount) jobLegInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := jobLegThen tick ih
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private inductive JobLegField where
  | trial | tier | rank

private def jobLegFieldLabel : JobLegField → JobLegLabel
  | .trial => .trial
  | .tier => .tier
  | .rank => .rank

private def jobLegFieldAfter : JobLegField → JobLegLabel
  | .trial => .tier
  | .tier => .move .insertVertices
  | .rank => .move .restorePacket

private def jobLegFieldDelimiter : JobLegField → JobLegSymbol
  | .trial | .tier => jobLegScheduleField
  | .rank => jobLegScheduleEnd

private def jobLegFieldPrefix : JobLegField → List JobLegSymbol
  | .trial | .tier => [jobLegCoordinateField]
  | .rank => []

private def jobLegReadField (h : ℕ) (phase : JobLegField) (count used : ℕ) (tail vertices copied prior : List JobLegSymbol) :
    JobLegRun (h := h) (jobLegCfg h (some (jobLegFieldLabel phase))
      [(0,jobLegTallies jobLegScheduleTally count++jobLegFieldDelimiter phase::tail),(26,vertices),(27,copied),(28,jobLegTallies jobLegTally used++prior)])
      (jobLegCfg h (some (jobLegFieldAfter phase))
        [(0,tail),(26,vertices),(27,copied),(28,jobLegFieldPrefix phase++jobLegTallies jobLegTally (used+count)++prior)]) (count+1) := by
  induction count generalizing used with
  | zero =>
    refine jobLegTick h (jobLegFieldLabel phase) _ _ _ ?_
    cases phase <;> apply congrArg (TM2.Cfg.mk _ jobLegInitial)
    all_goals funext slot; fin_cases slot <;> rfl
  | succ count ih =>
    let rest := jobLegTallies jobLegScheduleTally count++jobLegFieldDelimiter phase::tail
    have tick : JobLegRun (h := h) (jobLegCfg h (some (jobLegFieldLabel phase))
        [(0,jobLegScheduleTally::rest),(26,vertices),(27,copied),(28,jobLegTallies jobLegTally used++prior)])
        (jobLegCfg h (some (jobLegFieldLabel phase))
          [(0,rest),(26,vertices),(27,copied),(28,jobLegTallies jobLegTally (used+1)++prior)]) 1 := by
      refine jobLegTick h (jobLegFieldLabel phase) _ _ _ ?_
      cases phase <;> apply congrArg (TM2.Cfg.mk _ jobLegInitial)
      all_goals funext slot; fin_cases slot <;> rfl
    have run := jobLegThen tick (ih (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem jobLegScheduleRows_cons (job : SteinerForestRoundingJob) (rest : List SteinerForestRoundingJob) :
    (encodeSteinerUnaryRoundingRows ((job::rest).map encodeSteinerForestRoundingJob)).map jobLegScheduleWire =
      jobLegTallies jobLegScheduleTally job.trial++jobLegScheduleField::(jobLegTallies jobLegScheduleTally job.tier++
        jobLegScheduleField::(jobLegTallies jobLegScheduleTally job.rank++jobLegScheduleEnd::
          (encodeSteinerUnaryRoundingRows (rest.map encodeSteinerForestRoundingJob)).map jobLegScheduleWire)) := by
  simp only [encodeSteinerUnaryRoundingRows,List.map_cons,List.flatMap_cons,List.map_flatMap,List.map_append,List.map_nil,
    encodeSteinerForestRoundingJob,steinerUnaryRoundingPrefixRow,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private def jobLegTailRows (jobs : List SteinerForestRoundingJob) : List JobLegSymbol :=
  (encodeSteinerUnaryRoundingRows (jobs.map encodeSteinerForestRoundingJob)).map jobLegScheduleWire

private theorem jobLegStreamLength (vertices : ℕ) (job : SteinerForestRoundingJob) (rest : List SteinerForestRoundingJob) :
    (encodeSteinerForestRoundingJobStream ⟨vertices,job::rest⟩).length =
      vertices+job.trial+job.tier+job.rank+(jobLegTailRows rest).length+4 := by
  unfold encodeSteinerForestRoundingJobStream
  rw [jobLegScheduleRows_cons]
  simp only [jobLegTailRows,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem jobLegPacketShape (h vertices : ℕ) (job : SteinerForestRoundingJob) :
    (encodeSteinerUnaryForestRoundingLeg h ⟨vertices,job.trial,job.tier,job.rank⟩).map jobLegWire =
      jobLegTallies jobLegTally job.trial++jobLegCoordinateField::(jobLegTallies jobLegTally job.tier++jobLegCoordinateField::
        (jobLegTallies jobLegTally vertices++jobLegVertexField::(jobLegTallies jobLegTally h++jobLegVertexField::jobLegTallies jobLegTally job.rank))) := by
  let tally : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
  let retag : Option Bool → SteinerSeedLowCellLookupSymbol := fun
    | none => Sum.inl ()
    | some true => tally
    | some false => steinerForestSeedPositionRankWire (Sum.inl ())
  change (List.replicate job.trial tally++Sum.inl ()::(List.replicate job.tier tally++Sum.inl ()::
    (List.replicate vertices (some true)++some false::(List.replicate h (some true)++some false::List.replicate job.rank (some true))).map retag)).map jobLegWire = _
  simp only [List.map_append,List.map_cons,List.map_replicate,tally,retag]
  rfl

private theorem jobLegPacketSize (h vertices : ℕ) (job : SteinerForestRoundingJob) :
    (encodeSteinerUnaryForestRoundingLeg h ⟨vertices,job.trial,job.tier,job.rank⟩).length =
      vertices+job.trial+job.tier+job.rank+h+4 := by
  have length := congrArg List.length (jobLegPacketShape h vertices job)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate] at length
  omega

private theorem jobLegTalliesReverse (symbol : JobLegSymbol) (count : ℕ) : (jobLegTallies symbol count).reverse = jobLegTallies symbol count := by
  simp only [List.reverse_replicate]

private def jobLegLoad (h vertices : ℕ) (jobs : List SteinerForestRoundingJob) :
    JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,encodeSteinerForestRoundingJobStream ⟨vertices,jobs⟩)])
      (jobLegCfg h (some .beginJob) [(0,jobLegTailRows jobs),(26,jobLegTallies jobLegScheduleTally vertices),(27,jobLegTallies jobLegTally vertices)])
      (vertices+1) := by
  let raw := encodeSteinerForestRoundingJobStream ⟨vertices,jobs⟩
  let rows := jobLegTailRows jobs
  have run := jobLegLoadCount h vertices 0 rows
  rw [Nat.zero_add] at run
  have init : jobLegCfg h (some .loadCount) [(0,raw),(26,[]),(27,[])] = jobLegCfg h (some .loadCount) [(0,raw)] := by
    apply congrArg (TM2.Cfg.mk (some JobLegLabel.loadCount) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  change JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,raw),(26,[]),(27,[])]) _ _ at run
  rw [init] at run
  exact run

private def jobLegPrepare (h vertices : ℕ) (job : SteinerForestRoundingJob) (rest : List SteinerForestRoundingJob) :
    let input := encodeSteinerForestRoundingJobStream ⟨vertices,job::rest⟩
    let packet := encodeSteinerUnaryForestRoundingLeg h ⟨vertices,job.trial,job.tier,job.rank⟩
    JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,input)])
      (jobLegCfg h (some jobLegDecodeEntry) [(18,packet.map jobLegWire),(0,jobLegTailRows rest),(26,jobLegTallies jobLegScheduleTally vertices)])
      (3*input.length+h+7) := by
  let input := encodeSteinerForestRoundingJobStream ⟨vertices,job::rest⟩
  let packet := encodeSteinerUnaryForestRoundingLeg h ⟨vertices,job.trial,job.tier,job.rank⟩
  let later := jobLegTailRows rest
  let n := jobLegTallies jobLegScheduleTally vertices
  let copy := jobLegTallies jobLegTally vertices
  let trial := jobLegTallies jobLegTally job.trial
  let tier := jobLegTallies jobLegTally job.tier
  let history := jobLegTallies jobLegTally h
  let rank := jobLegTallies jobLegTally job.rank
  let rankField := jobLegTallies jobLegScheduleTally job.rank++jobLegScheduleEnd::later
  let tierField := jobLegTallies jobLegScheduleTally job.tier++jobLegScheduleField::rankField
  let trialField := jobLegTallies jobLegScheduleTally job.trial++jobLegScheduleField::tierField
  let reversedTrial := jobLegCoordinateField::trial
  let reversedTier := jobLegCoordinateField::(tier++reversedTrial)
  let reversedHeader := jobLegVertexField::(history++jobLegVertexField::(copy++reversedTier))
  let reversed := rank++reversedHeader
  have load := jobLegLoad h vertices (job::rest)
  have source : jobLegTailRows (job::rest) = trialField := jobLegScheduleRows_cons job rest
  rw [source] at load
  have begin : JobLegRun (h := h) (jobLegCfg h (some .beginJob) [(0,trialField),(26,n),(27,copy)])
      (jobLegCfg h (some .trial) [(0,trialField),(26,n),(27,copy),(28,[])]) 1 := by
    refine jobLegTick h .beginJob _ _ _ ?_
    have nonempty : trialField ≠ [] := by simp [trialField]
    obtain ⟨first,tail,shape⟩ := List.exists_cons_of_ne_nil nonempty
    rw [shape]
    apply congrArg (TM2.Cfg.mk (some JobLegLabel.trial) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  have readTrial := jobLegReadField h .trial job.trial 0 tierField n copy []
  have readTier := jobLegReadField h .tier job.tier 0 rankField n copy reversedTrial
  simp only [Nat.zero_add,List.append_nil] at readTrial readTier
  let beforeVertices : List (Fin 29 × List JobLegSymbol) := [(0,rankField),(26,n),(27,copy),(28,reversedTier)]
  let afterVertices : List (Fin 29 × List JobLegSymbol) := [(0,rankField),(26,n),(27,[]),(28,reversedHeader)]
  have verticesMove := jobLegMoveWord h .insertVertices copy beforeVertices afterVertices rfl (by
    change Function.update (Function.update (jobLegTapes beforeVertices) 28
      ((jobLegVertexField::(history++[jobLegVertexField]))++copy.reverse++reversedTier)) 27 [] = _
    simp only [show copy.reverse = copy from jobLegTalliesReverse _ _,List.append_assoc,List.cons_append]
    funext slot
    fin_cases slot <;> rfl)
  have readRank := jobLegReadField h .rank job.rank 0 later n [] reversedHeader
  simp only [Nat.zero_add] at readRank
  let beforePacket : List (Fin 29 × List JobLegSymbol) := [(0,later),(26,n),(27,[]),(28,reversed)]
  have exactPacket : reversed.reverse = packet.map jobLegWire := by
    rw [jobLegPacketShape]
    simp only [reversed,reversedHeader,reversedTier,reversedTrial,rank,history,copy,trial,tier,List.reverse_append,
      List.reverse_cons,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append]
  have sendPacket := jobLegMoveWord h .restorePacket reversed beforePacket [(18,packet.map jobLegWire),(0,later),(26,n)] rfl (by
    change Function.update (Function.update (jobLegTapes beforePacket) 18 ([]++reversed.reverse++[])) 28 [] = _
    simp only [List.nil_append,List.append_nil,exactPacket]
    funext slot
    fin_cases slot <;> rfl)
  have run := jobLegThen (jobLegThen (jobLegThen (jobLegThen (jobLegThen (jobLegThen load begin) readTrial) readTier) verticesMove) readRank) sendPacket
  have inputSize : input.length = vertices+job.trial+job.tier+job.rank+later.length+4 := jobLegStreamLength vertices job rest
  have packetSize : packet.length = vertices+job.trial+job.tier+job.rank+h+4 := jobLegPacketSize h vertices job
  have reversedSize : reversed.length = packet.length := by
    have size := congrArg List.length exactPacket
    simpa only [List.length_reverse,List.length_map] using size
  have countSize : copy.length = vertices := List.length_replicate
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change vertices+1+1+(job.trial+1)+(job.tier+1)+(copy.length+1)+(job.rank+1)+(reversed.length+1) ≤ 3*input.length+h+7
  omega

private noncomputable def jobLegRunDecoder (h vertices : ℕ) (job : SteinerForestRoundingJob) (later : List JobLegSymbol) :
    let index : SteinerForestRoundingLegIndex := ⟨vertices,job.trial,job.tier,job.rank⟩
    let packet := encodeSteinerUnaryForestRoundingLeg h index
    let leg := steinerUnaryForestRoundingLegAnswer h index
    let n := jobLegTallies jobLegScheduleTally vertices
    JobLegRun (h := h) (jobLegCfg h (some jobLegDecodeEntry) [(18,packet.map jobLegWire),(0,later),(26,n)])
      (jobLegCfg h (some .tailHeader) [(22,leg.map jobLegWire),(0,later),(26,n)]) ((steinerUnaryForestRoundingLegClock h).eval packet.length) := by
  let index : SteinerForestRoundingLegIndex := ⟨vertices,job.trial,job.tier,job.rank⟩
  let packet := encodeSteinerUnaryForestRoundingLeg h index
  let leg := steinerUnaryForestRoundingLegAnswer h index
  let n := jobLegTallies jobLegScheduleTally vertices
  let extra := jobLegTapes [(0,later),(26,n)]
  have vacant (slot : Fin 25) : extra (jobLegSlots slot) = [] := by fin_cases slot <;> rfl
  have input := StackIndexEmbedding.mountedReturn_mappedSingleton jobLegSlots jobLegTag .tailHeader extra vacant
    (initList JobLegDecoder packet) 17 packet jobLegDecodeEntry jobLegInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_mappedSingleton jobLegSlots jobLegTag .tailHeader extra vacant
    (haltList JobLegDecoder leg) 21 leg .tailHeader jobLegInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime JobLegDecoder packet (some leg) ((steinerUnaryForestRoundingLegClock h).eval packet.length) :=
    steinerUnaryForestRoundingLegMachine_run h index
  have run := StackIndexEmbedding.mountedReturn_run jobLegSlots jobLegTag .tailHeader extra
    (base := JobLegDecoder.m) (host := jobLegProgram h) (fun _ => rfl) child
  rw [input,output] at run
  exact run

private def jobLegFinish (h vertices : ℕ) (leg : List SteinerSeedLowCellLookupSymbol) (rest : List SteinerForestRoundingJob) :
    let word := leg.map jobLegWire
    let later := jobLegTailRows rest
    let n := jobLegTallies jobLegScheduleTally vertices
    let keep := encodeSteinerForestRoundingJobStream ⟨vertices,rest⟩
    JobLegRun (h := h) (jobLegCfg h (some .tailHeader) [(22,word),(0,later),(26,n)])
      (jobLegCfg h none [(0,jobLegFound::(word++jobLegStop::keep))]) (vertices+2*leg.length+5) := by
  let word := leg.map jobLegWire
  let later := jobLegTailRows rest
  let n := jobLegTallies jobLegScheduleTally vertices
  let keep := encodeSteinerForestRoundingJobStream ⟨vertices,rest⟩
  let withHeader : List (Fin 29 × List JobLegSymbol) := [(22,word),(0,jobLegScheduleHeader::later),(26,n)]
  let kept : List (Fin 29 × List JobLegSymbol) := [(22,word),(0,keep)]
  let separated : List (Fin 29 × List JobLegSymbol) := [(22,word),(0,jobLegStop::keep)]
  let saved : List (Fin 29 × List JobLegSymbol) := [(0,jobLegStop::keep),(28,word.reverse)]
  have header : JobLegRun (h := h) (jobLegCfg h (some .tailHeader) [(22,word),(0,later),(26,n)])
      (jobLegCfg h (some (.move .restoreCount)) withHeader) 1 := by
    refine jobLegTick h .tailHeader _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (JobLegLabel.move .restoreCount)) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  have restored := jobLegMoveWord h .restoreCount n withHeader kept rfl (by
    change Function.update (Function.update (jobLegTapes withHeader) 0 ([]++n.reverse++jobLegScheduleHeader::later)) 26 [] = _
    simp only [List.nil_append,show n.reverse = n from jobLegTalliesReverse _ _]
    funext slot
    fin_cases slot <;> rfl)
  have separator : JobLegRun (h := h) (jobLegCfg h (some .separate) kept)
      (jobLegCfg h (some (.move .saveLeg)) separated) 1 := by
    refine jobLegTick h .separate _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (JobLegLabel.move .saveLeg)) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  have save := jobLegMoveWord h .saveLeg word separated saved rfl (by
    change Function.update (Function.update (jobLegTapes separated) 28 ([]++word.reverse++[])) 22 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl)
  have emit := jobLegMoveWord h .emitLeg word.reverse saved [(0,jobLegFound::(word++jobLegStop::keep))] rfl (by
    change Function.update (Function.update (jobLegTapes saved) 0 ([jobLegFound]++word.reverse.reverse++jobLegStop::keep)) 28 [] = _
    simp only [List.singleton_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl)
  have run := jobLegThen (jobLegThen (jobLegThen (jobLegThen header restored) separator) save) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(n.length+1)+1+(word.length+1)+(word.reverse.length+1) ≤ vertices+2*leg.length+5
  simp only [n,word,List.length_replicate,List.length_map,List.length_reverse]
  omega

private def jobLegRunEmpty (h vertices : ℕ) :
    JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,encodeSteinerForestRoundingJobStream ⟨vertices,[]⟩)])
      (jobLegCfg h none [(0,[jobLegStop])]) (2*vertices+3) := by
  let n := jobLegTallies jobLegScheduleTally vertices
  let copied := jobLegTallies jobLegTally vertices
  have load := jobLegLoad h vertices []
  have endOfRows : JobLegRun (h := h) (jobLegCfg h (some .beginJob) [(0,[]),(26,n),(27,copied)])
      (jobLegCfg h (some .clearCount) [(26,n),(27,copied)]) 1 := by
    refine jobLegTick h .beginJob _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some JobLegLabel.clearCount) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  have run := jobLegThen (jobLegThen load endOfRows) (jobLegClearCount h vertices)
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem jobLegPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

/-- The decoder input adds at most the fixed height to the schedule input length. -/
noncomputable def steinerUnaryForestRoundingJobLegClock (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestRoundingLegClock h).comp (Polynomial.X+Polynomial.C h)+Polynomial.C 6*Polynomial.X+Polynomial.C (3*h+12)

private noncomputable def jobLegRunStream (h : ℕ) (input : SteinerForestRoundingJobStream) :
    let raw := encodeSteinerForestRoundingJobStream input
    let out := steinerForestRoundingJobLegAnswer h input
    JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,raw)]) (jobLegCfg h none [(0,out)])
      ((steinerUnaryForestRoundingJobLegClock h).eval raw.length) := by
  obtain ⟨vertices,jobs⟩ := input
  cases jobs with
  | nil =>
    let raw := encodeSteinerForestRoundingJobStream ⟨vertices,[]⟩
    have run := jobLegRunEmpty h vertices
    have length : raw.length = vertices+1 := by
      change (jobLegTallies jobLegScheduleTally vertices++[jobLegScheduleHeader]).length = _
      simp only [List.length_append,List.length_replicate,List.length_singleton]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 2*vertices+3 ≤ (steinerUnaryForestRoundingJobLegClock h).eval raw.length
    simp only [steinerUnaryForestRoundingJobLegClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  | cons job rest =>
    let raw := encodeSteinerForestRoundingJobStream ⟨vertices,job::rest⟩
    let index : SteinerForestRoundingLegIndex := ⟨vertices,job.trial,job.tier,job.rank⟩
    let packet := encodeSteinerUnaryForestRoundingLeg h index
    let leg := steinerUnaryForestRoundingLegAnswer h index
    let later := jobLegTailRows rest
    have prepared := jobLegPrepare h vertices job rest
    have decoded := jobLegRunDecoder h vertices job later
    have finished := jobLegFinish h vertices leg rest
    have run := jobLegThen (jobLegThen prepared decoded) finished
    have rawLength : raw.length = vertices+job.trial+job.tier+job.rank+later.length+4 := jobLegStreamLength vertices job rest
    have packetLength : packet.length = vertices+job.trial+job.tier+job.rank+h+4 := jobLegPacketSize h vertices job
    have length : leg.length ≤ packet.length := steinerUnaryForestRoundingLegAnswer_length_le h index
    have earlier := jobLegPolyMono (steinerUnaryForestRoundingLegClock h) (show packet.length ≤ raw.length+h by omega)
    change (steinerUnaryForestRoundingLegClock h).eval packet.length ≤ (steinerUnaryForestRoundingLegClock h).eval (raw.length+h) at earlier
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 3*raw.length+h+7+(steinerUnaryForestRoundingLegClock h).eval packet.length+(vertices+2*leg.length+5) ≤
      (steinerUnaryForestRoundingJobLegClock h).eval raw.length
    simp only [steinerUnaryForestRoundingJobLegClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega

/-- Decode exactly the first job and preserve the entire following schedule. -/
noncomputable def steinerUnaryForestRoundingJobLegMachine_run (h : ℕ) (input : SteinerForestRoundingJobStream) :
    let raw := encodeSteinerForestRoundingJobStream input
    TM2OutputsInTime (steinerUnaryForestRoundingJobLegMachine h) raw (some (steinerForestRoundingJobLegAnswer h input))
      ((steinerUnaryForestRoundingJobLegClock h).eval raw.length) := by
  let raw := encodeSteinerForestRoundingJobStream input
  let out := steinerForestRoundingJobLegAnswer h input
  let host := steinerUnaryForestRoundingJobLegMachine h
  have run := jobLegRunStream h input
  have start : jobLegCfg h (some .loadCount) [(0,raw)] = initList host raw := by
    apply congrArg (TM2.Cfg.mk (some JobLegLabel.loadCount) jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : jobLegCfg h none [(0,out)] = haltList host out := by
    apply congrArg (TM2.Cfg.mk none jobLegInitial)
    funext slot
    fin_cases slot <;> rfl
  change JobLegRun (h := h) (jobLegCfg h (some .loadCount) [(0,raw)]) (jobLegCfg h none [(0,out)]) _ at run
  rw [start,stop] at run
  exact run

/-- At an original scheduled job the returned leg has exactly the typed coordinates. -/
theorem steinerForestRoundingJobLegAnswer_original (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob) :
    let vertex := (steinerForestOriginalRoundingJobData h G job member).2.2
    steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩ =
      jobLegFound::((encodeSteinerForestSeedLegCoordinates ⟨job.trial,(heightForestRoot vertex).val,job.tier,heightForestSide vertex,
        (heightForestHistory vertex).val.map Fin.val⟩).map jobLegWire++jobLegStop::encodeSteinerForestRoundingJobStream ⟨n,rest⟩) := by
  intro vertex
  change jobLegFound::((steinerUnaryForestRoundingLegAnswer h ⟨n,job.trial,job.tier,job.rank⟩).map jobLegWire++
    jobLegStop::encodeSteinerForestRoundingJobStream ⟨n,rest⟩) = _
  rw [steinerForestRoundingJob_coordinates job member]
  rfl

/-- The native run returns the original coordinates and the unchanged later jobs. -/
noncomputable def steinerUnaryForestRoundingJobLegMachine_run_original (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) (rest : List SteinerForestRoundingJob) :
    let vertex := (steinerForestOriginalRoundingJobData h G job member).2.2
    let raw := encodeSteinerForestRoundingJobStream ⟨n,job::rest⟩
    let leg := encodeSteinerForestSeedLegCoordinates ⟨job.trial,(heightForestRoot vertex).val,job.tier,heightForestSide vertex,
      (heightForestHistory vertex).val.map Fin.val⟩
    TM2OutputsInTime (steinerUnaryForestRoundingJobLegMachine h) raw
      (some (jobLegFound::(leg.map jobLegWire++jobLegStop::encodeSteinerForestRoundingJobStream ⟨n,rest⟩)))
      ((steinerUnaryForestRoundingJobLegClock h).eval raw.length) := by
  intro vertex raw leg
  have run := steinerUnaryForestRoundingJobLegMachine_run h ⟨n,job::rest⟩
  change TM2OutputsInTime (steinerUnaryForestRoundingJobLegMachine h) raw
    (some (steinerForestRoundingJobLegAnswer h ⟨n,job::rest⟩)) _ at run
  rw [steinerForestRoundingJobLegAnswer_original h G job member rest] at run
  exact run

noncomputable def steinerUnaryForestRoundingJobLegMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime encodeSteinerForestRoundingJobStream id (steinerForestRoundingJobLegAnswer h) where
  tm := steinerUnaryForestRoundingJobLegMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRoundingJobLegClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRoundingJobLegMachine_run h input

/-- Keeping the count and continuation adds at most a linear number of symbols. -/
theorem steinerForestRoundingJobLegAnswer_length_le (h : ℕ) (input : SteinerForestRoundingJobStream) :
    (steinerForestRoundingJobLegAnswer h input).length ≤ 2*(encodeSteinerForestRoundingJobStream input).length+h+3 := by
  obtain ⟨vertices,jobs⟩ := input
  cases jobs with
  | nil =>
    change 1 ≤ 2*(jobLegTallies jobLegScheduleTally vertices++[jobLegScheduleHeader]).length+h+3
    omega
  | cons job rest =>
    let index : SteinerForestRoundingLegIndex := ⟨vertices,job.trial,job.tier,job.rank⟩
    let leg := steinerUnaryForestRoundingLegAnswer h index
    have length := steinerUnaryForestRoundingLegAnswer_length_le h index
    have packetLength : (encodeSteinerUnaryForestRoundingLeg h index).length = vertices+job.trial+job.tier+job.rank+h+4 := jobLegPacketSize h vertices job
    rw [jobLegStreamLength]
    change (jobLegFound::(leg.map jobLegWire++jobLegStop::(jobLegTallies jobLegScheduleTally vertices++
      jobLegScheduleHeader::jobLegTailRows rest))).length ≤ _
    simp only [List.length_cons,List.length_append,List.length_map,List.length_replicate]
    change leg.length ≤ (encodeSteinerUnaryForestRoundingLeg h index).length at length
    omega

end OnlineReachabilityPreservers
