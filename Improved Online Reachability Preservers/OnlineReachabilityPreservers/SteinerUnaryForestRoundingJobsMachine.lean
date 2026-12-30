import OnlineReachabilityPreservers.SteinerUnaryForestRoundingCopyFrameMachine
import OnlineReachabilityPreservers.SteinerUnaryRoundingPrefixRowsMachine

/-! Enumerate the exact trial, tier and copied-rank jobs for an early round. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- An ordered job supplies the trial, tier, and original copied-vertex rank. -/
structure SteinerForestRoundingJob where
  trial : ℕ
  tier : ℕ
  rank : ℕ
  deriving DecidableEq, Repr

/-- Every triple appears in lexicographic trial, tier and copied-rank order. -/
def steinerForestRoundingJobs (trials tiers count : ℕ) : List SteinerForestRoundingJob :=
  (List.range trials).flatMap fun trial =>
    (List.range tiers).flatMap fun tier => (List.range count).map fun rank => ⟨trial,tier,rank⟩

/-- Membership is equivalent to all three original ordinal bounds. -/
theorem mem_steinerForestRoundingJobs (trials tiers count : ℕ) (job : SteinerForestRoundingJob) :
    job ∈ steinerForestRoundingJobs trials tiers count ↔ job.trial < trials ∧ job.tier < tiers ∧ job.rank < count := by
  simp only [steinerForestRoundingJobs,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨trial,trialBound,tier,tierBound,rank,rankBound,rfl⟩
    exact ⟨trialBound,tierBound,rankBound⟩
  · rintro ⟨trialBound,tierBound,rankBound⟩
    exact ⟨job.trial,trialBound,job.tier,tierBound,job.rank,rankBound,by cases job; rfl⟩

/-- Each scheduled copied vertex has the exact original leg coordinates. -/
theorem steinerForestRoundingJob_coordinates {n h trials tiers : ℕ} (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestRoundingJobs trials tiers (steinerForestRoundingCopyCount n h)) :
    let rank : Fin (steinerForestRoundingCopyCount n h) := ⟨job.rank,((mem_steinerForestRoundingJobs _ _ _ _).mp member).2.2⟩
    let vertex := (steinerForestRoundingCopyIndex n h).symm rank
    steinerUnaryForestRoundingLegAnswer h ⟨n,job.trial,job.tier,job.rank⟩ =
      encodeSteinerForestSeedLegCoordinates ⟨job.trial,(heightForestRoot vertex).val,job.tier,heightForestSide vertex,
        (heightForestHistory vertex).val.map Fin.val⟩ := by
  intro rank vertex
  exact steinerForestRoundingCopy_coordinates job.trial job.tier rank

private abbrev RoundingJobsSymbol := SteinerUnaryRoundingRowSymbol
private def roundingJobsField : RoundingJobsSymbol := Sum.inr none
private def roundingJobsRowEnd : RoundingJobsSymbol := Sum.inl false
private def roundingJobsControl : RoundingJobsSymbol := Sum.inl true
private def roundingJobsTally : RoundingJobsSymbol := Sum.inr (some true)
private abbrev roundingJobsTallies (count : ℕ) : List RoundingJobsSymbol := List.replicate count roundingJobsTally

private def roundingJobsRankRows (count : ℕ) : List (List (Option Bool)) :=
  (List.range count).map fun rank => List.replicate rank (some true)

/-- Each job record contains its trial, then its tier, then its copied rank. -/
def encodeSteinerForestRoundingJob (job : SteinerForestRoundingJob) : List (Option Bool) :=
  steinerUnaryRoundingPrefixRow job.trial
    (steinerUnaryRoundingPrefixRow job.tier (List.replicate job.rank (some true)))

/-- Two ordered prefix products give exactly the three-index job rows. -/
theorem steinerUnaryRoundingPrefixRows_jobs (trials tiers count : ℕ) :
    steinerUnaryRoundingPrefixRows trials (steinerUnaryRoundingPrefixRows tiers (roundingJobsRankRows count)) =
      (steinerForestRoundingJobs trials tiers count).map encodeSteinerForestRoundingJob := by
  simp only [steinerUnaryRoundingPrefixRows,steinerForestRoundingJobs,roundingJobsRankRows,List.map_flatMap,
    List.map_map,List.map_flatMap,Function.comp_def,encodeSteinerForestRoundingJob]

/-- The worker visits exactly one triple per trial, tier and copied rank. -/
theorem steinerForestRoundingJobs_length (trials tiers count : ℕ) :
    (steinerForestRoundingJobs trials tiers count).length = trials*tiers*count := by
  have countRows := congrArg List.length (steinerUnaryRoundingPrefixRows_jobs trials tiers count)
  simpa only [steinerUnaryRoundingPrefixRows_length,roundingJobsRankRows,List.length_map,List.length_range,Nat.mul_assoc] using countRows.symm

/-- The original vertex count precedes the exact ordered job records. -/
def steinerUnaryForestRoundingJobsAnswer (vertices tiers trials count : ℕ) : List SteinerUnaryRoundingRowSymbol :=
  roundingJobsTallies vertices++roundingJobsControl::
    encodeSteinerUnaryRoundingRows ((steinerForestRoundingJobs trials tiers count).map encodeSteinerForestRoundingJob)

private def roundingJobsRankWire : RoundingJobsSymbol → RoundingJobsSymbol
  | .inr none => roundingJobsRowEnd
  | token => token

private theorem roundingJobsRankWire_ordinal (count : ℕ) :
    ((steinerUnaryRoundingOrdinals count).map Sum.inr).map roundingJobsRankWire =
      encodeSteinerUnaryRoundingRows (roundingJobsRankRows count) := by
  unfold steinerUnaryRoundingOrdinals encodeSteinerUnaryRoundingRows roundingJobsRankRows
  simp only [List.map_flatMap,List.flatMap_map,encodeSteinerUnaryRoundingOrdinal,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate]
  rfl

private abbrev RoundingJobsPrefix := steinerUnaryRoundingPrefixRowsMachine
private instance : Fintype RoundingJobsPrefix.Λ := RoundingJobsPrefix.ΛFin
private instance : Fintype RoundingJobsPrefix.σ := RoundingJobsPrefix.σFin

private inductive RoundingJobsTransfer where
  | saveVertices | saveTiers | saveTrials | restoreRanks | emitTiers | emitTrials | emitVertices
  deriving DecidableEq

private instance : Fintype RoundingJobsTransfer where
  elems := {.saveVertices,.saveTiers,.saveTrials,.restoreRanks,.emitTiers,.emitTrials,.emitVertices}
  complete transfer := by cases transfer <;> decide

private inductive RoundingJobsLabel where
  | transfer (part : RoundingJobsTransfer) | retagRanks | tier (label : RoundingJobsPrefix.Λ) | trial (label : RoundingJobsPrefix.Λ)
  | trialSeparator | vertexSeparator
  deriving Fintype

private abbrev RoundingJobsRegister := Option RoundingJobsSymbol × RoundingJobsPrefix.σ
private abbrev RoundingJobsProgram := StackMachineTag.Program (Fin 10) RoundingJobsSymbol RoundingJobsLabel RoundingJobsRegister

private def roundingJobsRegister (seen : Option RoundingJobsSymbol) : RoundingJobsRegister := (seen,RoundingJobsPrefix.initialState)
private def roundingJobsInitial := roundingJobsRegister none
private def roundingJobsTierEntry : RoundingJobsLabel := .tier RoundingJobsPrefix.main
private def roundingJobsTrialEntry : RoundingJobsLabel := .trial RoundingJobsPrefix.main
private def roundingJobsTierSlots : Fin 6 ↪ Fin 10 := Fin.castLEEmb (by decide)
private def roundingJobsTrialSlots : Fin 6 ↪ Fin 10 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 10) 4).toEmbedding

private def roundingJobsTag (label : RoundingJobsPrefix.Λ → RoundingJobsLabel) :
    StackMachineTag RoundingJobsSymbol RoundingJobsSymbol RoundingJobsPrefix.Λ RoundingJobsLabel RoundingJobsPrefix.σ RoundingJobsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundingJobsMove (source destination : Fin 10) (apart : source ≠ destination) (delimiter : Option RoundingJobsSymbol)
    (insert : List RoundingJobsSymbol) (part : RoundingJobsTransfer) (after : Option RoundingJobsLabel) :
    StackPrefixMove (Fin 10) RoundingJobsSymbol RoundingJobsLabel RoundingJobsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := after
  initial := roundingJobsInitial
  record := roundingJobsRegister
  read := Prod.fst
  read_record _ := rfl

private def roundingJobsTransfer : RoundingJobsTransfer → StackPrefixMove (Fin 10) RoundingJobsSymbol RoundingJobsLabel RoundingJobsRegister
  | .saveVertices => roundingJobsMove 0 6 (by decide) (some roundingJobsField) [] .saveVertices (some (.transfer .saveTiers))
  | .saveTiers => roundingJobsMove 0 7 (by decide) (some roundingJobsField) [] .saveTiers (some (.transfer .saveTrials))
  | .saveTrials => roundingJobsMove 0 8 (by decide) (some roundingJobsField) [] .saveTrials (some .retagRanks)
  | .restoreRanks => roundingJobsMove 9 0 (by decide) none [roundingJobsControl] .restoreRanks (some (.transfer .emitTiers))
  | .emitTiers => roundingJobsMove 7 0 (by decide) none [] .emitTiers (some roundingJobsTierEntry)
  | .emitTrials => roundingJobsMove 8 4 (by decide) none [] .emitTrials (some roundingJobsTrialEntry)
  | .emitVertices => roundingJobsMove 6 0 (by decide) none [] .emitVertices none

private def roundingJobsNext (label : RoundingJobsLabel) : RoundingJobsProgram := load (fun _ => roundingJobsInitial) (goto fun _ => label)

private def roundingJobsProgram : RoundingJobsLabel → RoundingJobsProgram
  | .transfer part => (roundingJobsTransfer part).code
  | .retagRanks => pop 0 (fun _ => roundingJobsRegister) <| branch (fun r => r.1.isSome)
      (push 9 (fun r => roundingJobsRankWire (r.1.getD roundingJobsField)) (roundingJobsNext .retagRanks))
      (roundingJobsNext (.transfer .restoreRanks))
  | .tier label => StackIndexEmbedding.statement roundingJobsTierSlots
      ((roundingJobsTag .tier).returningStatement .trialSeparator (RoundingJobsPrefix.m label))
  | .trial label => StackIndexEmbedding.statement roundingJobsTrialSlots
      ((roundingJobsTag .trial).returningStatement .vertexSeparator (RoundingJobsPrefix.m label))
  | .trialSeparator => push 4 (fun _ => roundingJobsControl) (roundingJobsNext (.transfer .emitTrials))
  | .vertexSeparator => push 0 (fun _ => roundingJobsControl) (roundingJobsNext (.transfer .emitVertices))

/-- Run the native ordinal product for tiers and then for trials while preserving the vertex count. -/
abbrev steinerUnaryForestRoundingJobsMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 0
  Γ _ := RoundingJobsSymbol
  Λ := RoundingJobsLabel
  σ := RoundingJobsRegister
  m := roundingJobsProgram
  initialState := roundingJobsInitial
  main := .transfer .saveVertices

private abbrev RoundingJobsHost := steinerUnaryForestRoundingJobsMachine

private def roundingJobsTapes (fields : List (Fin 10 × List RoundingJobsSymbol)) : Fin 10 → List RoundingJobsSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def roundingJobsCfg (label : Option RoundingJobsLabel) (fields : List (Fin 10 × List RoundingJobsSymbol)) : RoundingJobsHost.Cfg :=
  ⟨label,roundingJobsInitial,roundingJobsTapes fields⟩

private abbrev RoundingJobsRun (a b : RoundingJobsHost.Cfg) (time : ℕ) := EvalsToInTime RoundingJobsHost.step a (some b) time

private def roundingJobsThen {a b c : RoundingJobsHost.Cfg} {x y : ℕ}
    (first : RoundingJobsRun a b x) (second : RoundingJobsRun b c y) : RoundingJobsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def roundingJobsTick (label : RoundingJobsLabel) (stop : Option RoundingJobsLabel)
    (a b : List (Fin 10 × List RoundingJobsSymbol))
    (step : TM2.stepAux (roundingJobsProgram label) roundingJobsInitial (roundingJobsTapes a) = roundingJobsCfg stop b) :
    RoundingJobsRun (roundingJobsCfg (some label) a) (roundingJobsCfg stop b) 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private theorem roundingJobsReverse (count : ℕ) : (roundingJobsTallies count).reverse = roundingJobsTallies count := by
  simp only [roundingJobsTallies,List.reverse_replicate]

private def roundingJobsReadCount (phase : RoundingJobsTransfer) (count : ℕ) (tail : List RoundingJobsSymbol)
    (source result : List (Fin 10 × List RoundingJobsSymbol)) (delimiter : (roundingJobsTransfer phase).delimiter = some roundingJobsField)
    (input : roundingJobsTapes source (roundingJobsTransfer phase).source = roundingJobsTallies count++roundingJobsField::tail)
    (output : (roundingJobsTransfer phase).afterTapes (roundingJobsTallies count) (roundingJobsField::tail) (roundingJobsTapes source) = roundingJobsTapes result) :
    RoundingJobsRun (roundingJobsCfg (some (.transfer phase)) source) (roundingJobsCfg (roundingJobsTransfer phase).after result) (count+1) := by
  let part := roundingJobsTransfer phase
  have active : part.again = .transfer phase := by cases phase <;> rfl
  have initial : part.initial = roundingJobsInitial := by cases phase <;> rfl
  have code : roundingJobsProgram part.again = part.code := by rw [active]; rfl
  have allowed : part.accept (some roundingJobsTally) = true := by
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter,roundingJobsTally,roundingJobsField]
  have stop : part.accept (roundingJobsField::tail).head? = false := by
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter]
  have run := part.runUnary (host := roundingJobsProgram) code roundingJobsTally count (roundingJobsField::tail)
    (roundingJobsTapes source) input allowed stop
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at run
  exact run

private def roundingJobsMoveWord (phase : RoundingJobsTransfer) (word : List RoundingJobsSymbol)
    (source result : List (Fin 10 × List RoundingJobsSymbol)) (unbounded : (roundingJobsTransfer phase).delimiter = none)
    (input : roundingJobsTapes source (roundingJobsTransfer phase).source = word)
    (output : (roundingJobsTransfer phase).afterTapes word [] (roundingJobsTapes source) = roundingJobsTapes result) :
    RoundingJobsRun (roundingJobsCfg (some (.transfer phase)) source) (roundingJobsCfg (roundingJobsTransfer phase).after result) (word.length+1) := by
  let part := roundingJobsTransfer phase
  have active : part.again = .transfer phase := by cases phase <;> rfl
  have initial : part.initial = roundingJobsInitial := by cases phase <;> rfl
  have code : roundingJobsProgram part.again = part.code := by rw [active]; rfl
  have run := part.runAll (host := roundingJobsProgram) code word (roundingJobsTapes source) input unbounded
  rw [active,initial,show part.afterTapes _ _ _ = _ from output] at run
  exact run

private def roundingJobsSaveCounts (vertices tiers trials count : ℕ) :
    let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
    let ranks := (steinerUnaryRoundingOrdinals count).map (Sum.inr : Option Bool → RoundingJobsSymbol)
    RoundingJobsRun (roundingJobsCfg (some (.transfer .saveVertices)) [(0,raw)])
      (roundingJobsCfg (some .retagRanks) [(0,ranks),(6,roundingJobsTallies vertices),(7,roundingJobsTallies tiers),(8,roundingJobsTallies trials)])
      (vertices+tiers+trials+3) := by
  let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
  let ranks := (steinerUnaryRoundingOrdinals count).map (Sum.inr : Option Bool → RoundingJobsSymbol)
  let n := roundingJobsTallies vertices
  let w := roundingJobsTallies tiers
  let t := roundingJobsTallies trials
  let trialField := t++roundingJobsField::ranks
  let tierField := w++roundingJobsField::trialField
  let withVertices : List (Fin 10 × List RoundingJobsSymbol) := [(0,tierField),(6,n)]
  let withTiers : List (Fin 10 × List RoundingJobsSymbol) := [(0,trialField),(6,n),(7,w)]
  let withTrials : List (Fin 10 × List RoundingJobsSymbol) := [(0,ranks),(6,n),(7,w),(8,t)]
  have rawShape : raw = n++roundingJobsField::tierField := by
    change (n++roundingJobsField::(w++roundingJobsField::(t++[roundingJobsField])))++ranks = _
    simp only [tierField,trialField,List.append_assoc,List.cons_append,List.nil_append]
  have readVertices := roundingJobsReadCount .saveVertices vertices tierField [(0,raw)] withVertices rfl rawShape (by
    change Function.update (Function.update (roundingJobsTapes [(0,raw)]) 6 ([]++n.reverse++[])) 0 tierField = _
    simp only [List.nil_append,List.append_nil,show n.reverse = n from roundingJobsReverse vertices]
    funext slot
    fin_cases slot <;> rfl)
  have readTiers := roundingJobsReadCount .saveTiers tiers trialField withVertices withTiers rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes withVertices) 7 ([]++w.reverse++[])) 0 trialField = _
    simp only [List.nil_append,List.append_nil,show w.reverse = w from roundingJobsReverse tiers]
    funext slot
    fin_cases slot <;> rfl)
  have readTrials := roundingJobsReadCount .saveTrials trials ranks withTiers withTrials rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes withTiers) 8 ([]++t.reverse++[])) 0 ranks = _
    simp only [List.nil_append,List.append_nil,show t.reverse = t from roundingJobsReverse trials]
    funext slot
    fin_cases slot <;> rfl)
  have run := roundingJobsThen (roundingJobsThen readVertices readTiers) readTrials
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def roundingJobsRetag (ranks saved n w t : List RoundingJobsSymbol) :
    RoundingJobsRun (roundingJobsCfg (some .retagRanks) [(0,ranks),(6,n),(7,w),(8,t),(9,saved)])
      (roundingJobsCfg (some (.transfer .restoreRanks)) [(6,n),(7,w),(8,t),(9,(ranks.map roundingJobsRankWire).reverse++saved)]) (ranks.length+1) := by
  induction ranks generalizing saved with
  | nil =>
    refine roundingJobsTick .retagRanks _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (RoundingJobsLabel.transfer .restoreRanks)) roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  | cons token rest ih =>
    have tick : RoundingJobsRun (roundingJobsCfg (some .retagRanks) [(0,token::rest),(6,n),(7,w),(8,t),(9,saved)])
        (roundingJobsCfg (some .retagRanks) [(0,rest),(6,n),(7,w),(8,t),(9,roundingJobsRankWire token::saved)]) 1 := by
      refine roundingJobsTick .retagRanks _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingJobsLabel.retagRanks) roundingJobsInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := roundingJobsThen tick (ih (roundingJobsRankWire token::saved))
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem roundingJobsFrameSize (vertices tiers trials count : ℕ) :
    (encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count).length =
      vertices+tiers+trials+(steinerUnaryRoundingOrdinals count).length+3 := by
  change ((roundingJobsTallies vertices++roundingJobsField::(roundingJobsTallies tiers++roundingJobsField::
    (roundingJobsTallies trials++[roundingJobsField])))++(steinerUnaryRoundingOrdinals count).map Sum.inr).length = _
  simp only [roundingJobsTallies,List.length_append,List.length_cons,List.length_replicate,List.length_map,List.length_nil]
  omega

private def roundingJobsPrepare (vertices tiers trials count : ℕ) :
    let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
    let tierInput := encodeSteinerUnaryRoundingPrefixRows ⟨tiers,roundingJobsRankRows count⟩
    RoundingJobsRun (roundingJobsCfg (some (.transfer .saveVertices)) [(0,raw)])
      (roundingJobsCfg (some roundingJobsTierEntry) [(0,tierInput),(6,roundingJobsTallies vertices),(8,roundingJobsTallies trials)])
      (2*raw.length+3) := by
  let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
  let ranks := (steinerUnaryRoundingOrdinals count).map (Sum.inr : Option Bool → RoundingJobsSymbol)
  let rows := encodeSteinerUnaryRoundingRows (roundingJobsRankRows count)
  let n := roundingJobsTallies vertices
  let w := roundingJobsTallies tiers
  let t := roundingJobsTallies trials
  let tierInput := encodeSteinerUnaryRoundingPrefixRows ⟨tiers,roundingJobsRankRows count⟩
  let retagged : List (Fin 10 × List RoundingJobsSymbol) := [(6,n),(7,w),(8,t),(9,rows.reverse)]
  let restored : List (Fin 10 × List RoundingJobsSymbol) := [(0,roundingJobsControl::rows),(6,n),(7,w),(8,t)]
  have parsed := roundingJobsSaveCounts vertices tiers trials count
  have retag := roundingJobsRetag ranks [] n w t
  have noPrior : roundingJobsCfg (some .retagRanks) [(0,ranks),(6,n),(7,w),(8,t),(9,[])] =
      roundingJobsCfg (some .retagRanks) [(0,ranks),(6,n),(7,w),(8,t)] := by
    apply congrArg (TM2.Cfg.mk (some RoundingJobsLabel.retagRanks) roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [noPrior,List.append_nil,roundingJobsRankWire_ordinal] at retag
  have restore := roundingJobsMoveWord .restoreRanks rows.reverse retagged restored rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes retagged) 0 ([roundingJobsControl]++rows.reverse.reverse++[])) 9 [] = _
    simp only [List.append_nil,List.reverse_reverse,List.singleton_append]
    funext slot
    fin_cases slot <;> rfl)
  have feed := roundingJobsMoveWord .emitTiers w restored [(0,tierInput),(6,n),(8,t)] rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes restored) 0 ([]++w.reverse++roundingJobsControl::rows)) 7 [] = _
    simp only [List.nil_append,show w.reverse = w from roundingJobsReverse tiers]
    funext slot
    fin_cases slot <;> rfl)
  have run := roundingJobsThen (roundingJobsThen (roundingJobsThen parsed retag) restore) feed
  have size : raw.length = vertices+tiers+trials+ranks.length+3 := by
    simpa only [ranks,List.length_map] using roundingJobsFrameSize vertices tiers trials count
  have sameSize : rows.reverse.length = ranks.length := by
    rw [List.length_reverse]
    change (encodeSteinerUnaryRoundingRows (roundingJobsRankRows count)).length = ranks.length
    rw [← roundingJobsRankWire_ordinal,List.length_map]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change vertices+tiers+trials+3+(ranks.length+1)+(rows.reverse.length+1)+(w.length+1) ≤ 2*raw.length+3
  have width : w.length = tiers := List.length_replicate
  omega

private noncomputable def roundingJobsRunTiers (tiers count : ℕ) (n t : List RoundingJobsSymbol) :
    let request : SteinerUnaryRoundingRows := ⟨tiers,roundingJobsRankRows count⟩
    let raw := encodeSteinerUnaryRoundingPrefixRows request
    let out := steinerUnaryRoundingPrefixRowsAnswer request
    RoundingJobsRun (roundingJobsCfg (some roundingJobsTierEntry) [(0,raw),(6,n),(8,t)])
      (roundingJobsCfg (some .trialSeparator) [(4,out),(6,n),(8,t)]) (steinerUnaryRoundingPrefixRowsTime raw.length) := by
  let request : SteinerUnaryRoundingRows := ⟨tiers,roundingJobsRankRows count⟩
  let raw := encodeSteinerUnaryRoundingPrefixRows request
  let out := steinerUnaryRoundingPrefixRowsAnswer request
  let tag := roundingJobsTag .tier
  let extra := roundingJobsTapes [(6,n),(8,t)]
  have vacant (slot : Fin 6) : extra (roundingJobsTierSlots slot) = [] := by fin_cases slot <;> rfl
  have input := StackIndexEmbedding.mountedReturn_singleton roundingJobsTierSlots tag .trialSeparator extra vacant rfl
    (initList RoundingJobsPrefix raw) 0 raw roundingJobsTierEntry roundingJobsInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton roundingJobsTierSlots tag .trialSeparator extra vacant rfl
    (haltList RoundingJobsPrefix out) 4 out .trialSeparator roundingJobsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundingJobsTierSlots tag .trialSeparator extra
    (base := RoundingJobsPrefix.m) (host := roundingJobsProgram) (fun _ => rfl) (steinerUnaryRoundingPrefixRowsMachine_run request)
  rw [input,output] at run
  exact run

private def roundingJobsFeedTrials (trials : ℕ) (rows : List (List (Option Bool))) (n : List RoundingJobsSymbol) :
    let t := roundingJobsTallies trials
    let out := encodeSteinerUnaryRoundingRows rows
    let next := encodeSteinerUnaryRoundingPrefixRows ⟨trials,rows⟩
    RoundingJobsRun (roundingJobsCfg (some .trialSeparator) [(4,out),(6,n),(8,t)])
      (roundingJobsCfg (some roundingJobsTrialEntry) [(4,next),(6,n)]) (trials+2) := by
  let t := roundingJobsTallies trials
  let out := encodeSteinerUnaryRoundingRows rows
  let next := encodeSteinerUnaryRoundingPrefixRows ⟨trials,rows⟩
  let after : List (Fin 10 × List RoundingJobsSymbol) := [(4,roundingJobsControl::out),(6,n),(8,t)]
  have sep : RoundingJobsRun (roundingJobsCfg (some .trialSeparator) [(4,out),(6,n),(8,t)])
      (roundingJobsCfg (some (.transfer .emitTrials)) after) 1 := by
    refine roundingJobsTick .trialSeparator _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (RoundingJobsLabel.transfer .emitTrials)) roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  have copied := roundingJobsMoveWord .emitTrials t after [(4,next),(6,n)] rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes after) 4 ([]++t.reverse++roundingJobsControl::out)) 8 [] = _
    simp only [List.nil_append,show t.reverse = t from roundingJobsReverse trials]
    funext slot
    fin_cases slot <;> rfl)
  have run := roundingJobsThen sep copied
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by change 1+(t.length+1) ≤ trials+2; simp only [t,roundingJobsTallies,List.length_replicate]; omega)⟩

private noncomputable def roundingJobsRunTrials (trials : ℕ) (rows : List (List (Option Bool))) (n : List RoundingJobsSymbol) :
    let request : SteinerUnaryRoundingRows := ⟨trials,rows⟩
    let raw := encodeSteinerUnaryRoundingPrefixRows request
    let out := steinerUnaryRoundingPrefixRowsAnswer request
    RoundingJobsRun (roundingJobsCfg (some roundingJobsTrialEntry) [(4,raw),(6,n)])
      (roundingJobsCfg (some .vertexSeparator) [(0,out),(6,n)]) (steinerUnaryRoundingPrefixRowsTime raw.length) := by
  let request : SteinerUnaryRoundingRows := ⟨trials,rows⟩
  let raw := encodeSteinerUnaryRoundingPrefixRows request
  let out := steinerUnaryRoundingPrefixRowsAnswer request
  let tag := roundingJobsTag .trial
  let extra := roundingJobsTapes [(6,n)]
  have vacant (slot : Fin 6) : extra (roundingJobsTrialSlots slot) = [] := by fin_cases slot <;> rfl
  have input := StackIndexEmbedding.mountedReturn_singleton roundingJobsTrialSlots tag .vertexSeparator extra vacant rfl
    (initList RoundingJobsPrefix raw) 0 raw roundingJobsTrialEntry roundingJobsInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton roundingJobsTrialSlots tag .vertexSeparator extra vacant rfl
    (haltList RoundingJobsPrefix out) 4 out .vertexSeparator roundingJobsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundingJobsTrialSlots tag .vertexSeparator extra
    (base := RoundingJobsPrefix.m) (host := roundingJobsProgram) (fun _ => rfl) (steinerUnaryRoundingPrefixRowsMachine_run request)
  rw [input,output] at run
  exact run

private def roundingJobsFinish (vertices : ℕ) (out : List RoundingJobsSymbol) :
    let n := roundingJobsTallies vertices
    RoundingJobsRun (roundingJobsCfg (some .vertexSeparator) [(0,out),(6,n)])
      (roundingJobsCfg none [(0,n++roundingJobsControl::out)]) (vertices+2) := by
  let n := roundingJobsTallies vertices
  let after : List (Fin 10 × List RoundingJobsSymbol) := [(0,roundingJobsControl::out),(6,n)]
  have sep : RoundingJobsRun (roundingJobsCfg (some .vertexSeparator) [(0,out),(6,n)])
      (roundingJobsCfg (some (.transfer .emitVertices)) after) 1 := by
    refine roundingJobsTick .vertexSeparator _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (RoundingJobsLabel.transfer .emitVertices)) roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  have copied := roundingJobsMoveWord .emitVertices n after [(0,n++roundingJobsControl::out)] rfl rfl (by
    change Function.update (Function.update (roundingJobsTapes after) 0 ([]++n.reverse++roundingJobsControl::out)) 6 [] = _
    simp only [List.nil_append,show n.reverse = n from roundingJobsReverse vertices]
    funext slot
    fin_cases slot <;> rfl)
  have run := roundingJobsThen sep copied
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by change 1+(n.length+1) ≤ vertices+2; simp only [n,roundingJobsTallies,List.length_replicate]; omega)⟩

private theorem roundingJobsPrefixInputSize (input : SteinerUnaryRoundingRows) :
    (encodeSteinerUnaryRoundingPrefixRows input).length = input.count+(encodeSteinerUnaryRoundingRows input.rows).length+1 := by
  change (roundingJobsTallies input.count++roundingJobsControl::encodeSteinerUnaryRoundingRows input.rows).length = _
  simp only [roundingJobsTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem roundingJobsPrefixTime_mono : Monotone steinerUnaryRoundingPrefixRowsTime := by
  intro a b smaller
  dsimp only [steinerUnaryRoundingPrefixRowsTime]
  gcongr

private def roundingJobsSecondInputBound (X : ℕ) : ℕ := X+1+(X+2)^3

private theorem roundingJobsFirstInput_le (vertices tiers trials count : ℕ) :
    (encodeSteinerUnaryRoundingPrefixRows ⟨tiers,roundingJobsRankRows count⟩).length ≤
      (encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count).length := by
  have rows := congrArg List.length (roundingJobsRankWire_ordinal count)
  simp only [List.length_map] at rows
  rw [roundingJobsPrefixInputSize,roundingJobsFrameSize,← rows]
  change tiers+(steinerUnaryRoundingOrdinals count).length+1 ≤ vertices+tiers+trials+(steinerUnaryRoundingOrdinals count).length+3
  omega

private theorem roundingJobsSecondInput_le (vertices tiers trials count : ℕ) :
    let initial := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
    let rows := steinerUnaryRoundingPrefixRows tiers (roundingJobsRankRows count)
    (encodeSteinerUnaryRoundingPrefixRows ⟨trials,rows⟩).length ≤ roundingJobsSecondInputBound initial.length := by
  let initial := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
  let rows := steinerUnaryRoundingPrefixRows tiers (roundingJobsRankRows count)
  let tier := encodeSteinerUnaryRoundingPrefixRows ⟨tiers,roundingJobsRankRows count⟩
  have len : initial.length = vertices+tiers+trials+(steinerUnaryRoundingOrdinals count).length+3 := roundingJobsFrameSize _ _ _ _
  have firstFits : tier.length ≤ initial.length := roundingJobsFirstInput_le _ _ _ _
  have out : (encodeSteinerUnaryRoundingRows rows).length ≤ (tier.length+2)^3 :=
    steinerUnaryRoundingPrefixRowsAnswer_length_le ⟨tiers,roundingJobsRankRows count⟩
  change (encodeSteinerUnaryRoundingPrefixRows ⟨trials,rows⟩).length ≤ roundingJobsSecondInputBound initial.length
  rw [roundingJobsPrefixInputSize]
  change trials+(encodeSteinerUnaryRoundingRows rows).length+1 ≤ initial.length+1+(initial.length+2)^3
  have larger := Nat.pow_le_pow_left (Nat.add_le_add_right firstFits 2) 3
  omega

/-- The control moves and both native prefix products have a polynomial clock. -/
def steinerUnaryForestRoundingJobsTime (X : ℕ) : ℕ :=
  steinerUnaryRoundingPrefixRowsTime X+steinerUnaryRoundingPrefixRowsTime (roundingJobsSecondInputBound X)+3*X+7

/-- The native stream contains the exact ordered jobs obtained by running both prefix products. -/
noncomputable def steinerUnaryForestRoundingJobsMachine_run (vertices tiers trials count : ℕ) :
    let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
    TM2OutputsInTime steinerUnaryForestRoundingJobsMachine raw (some (steinerUnaryForestRoundingJobsAnswer vertices tiers trials count))
      (steinerUnaryForestRoundingJobsTime raw.length) := by
  let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
  let first := encodeSteinerUnaryRoundingPrefixRows ⟨tiers,roundingJobsRankRows count⟩
  let tierRows := steinerUnaryRoundingPrefixRows tiers (roundingJobsRankRows count)
  let second := encodeSteinerUnaryRoundingPrefixRows ⟨trials,tierRows⟩
  let n := roundingJobsTallies vertices
  let t := roundingJobsTallies trials
  let out := steinerUnaryForestRoundingJobsAnswer vertices tiers trials count
  have prepare := roundingJobsPrepare vertices tiers trials count
  have runTiers := roundingJobsRunTiers tiers count n t
  have feedTrials := roundingJobsFeedTrials trials tierRows n
  have runTrials := roundingJobsRunTrials trials tierRows n
  have finish := roundingJobsFinish vertices (steinerUnaryRoundingPrefixRowsAnswer ⟨trials,tierRows⟩)
  have exactOutput : n++roundingJobsControl::steinerUnaryRoundingPrefixRowsAnswer ⟨trials,tierRows⟩ = out := by
    change n++roundingJobsControl::encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows trials tierRows) = _
    rw [show steinerUnaryRoundingPrefixRows trials tierRows = _ from steinerUnaryRoundingPrefixRows_jobs trials tiers count]
    rfl
  change RoundingJobsRun (roundingJobsCfg (some .vertexSeparator) [(0,steinerUnaryRoundingPrefixRowsAnswer ⟨trials,tierRows⟩),(6,n)])
    (roundingJobsCfg none [(0,n++roundingJobsControl::steinerUnaryRoundingPrefixRowsAnswer ⟨trials,tierRows⟩)]) _ at finish
  rw [exactOutput] at finish
  have run := roundingJobsThen (roundingJobsThen (roundingJobsThen (roundingJobsThen prepare runTiers) feedTrials) runTrials) finish
  have input : roundingJobsCfg (some (.transfer .saveVertices)) [(0,raw)] = initList RoundingJobsHost raw := by
    apply congrArg (TM2.Cfg.mk (some (RoundingJobsLabel.transfer .saveVertices)) roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  have output : roundingJobsCfg none [(0,out)] = haltList RoundingJobsHost out := by
    apply congrArg (TM2.Cfg.mk none roundingJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  change RoundingJobsRun (roundingJobsCfg (some (.transfer .saveVertices)) [(0,raw)]) (roundingJobsCfg none [(0,out)]) _ at run
  rw [input,output] at run
  have rawSize : raw.length = vertices+tiers+trials+(steinerUnaryRoundingOrdinals count).length+3 := roundingJobsFrameSize _ _ _ _
  have firstClock : steinerUnaryRoundingPrefixRowsTime first.length ≤ steinerUnaryRoundingPrefixRowsTime raw.length :=
    roundingJobsPrefixTime_mono (roundingJobsFirstInput_le _ _ _ _)
  have secondClock : steinerUnaryRoundingPrefixRowsTime second.length ≤ steinerUnaryRoundingPrefixRowsTime (roundingJobsSecondInputBound raw.length) :=
    roundingJobsPrefixTime_mono (roundingJobsSecondInput_le _ _ _ _)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*raw.length+3+steinerUnaryRoundingPrefixRowsTime first.length+(trials+2)+steinerUnaryRoundingPrefixRowsTime second.length+
    (vertices+2) ≤ steinerUnaryForestRoundingJobsTime raw.length
  dsimp only [steinerUnaryForestRoundingJobsTime]
  omega

/-- Apply the job enumerator to the copied-rank frame of the original graph. -/
noncomputable def steinerUnaryForestRoundingJobsMachine_run_graphFrame (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
    TM2OutputsInTime steinerUnaryForestRoundingJobsMachine raw
      (some (steinerUnaryForestRoundingJobsAnswer n ((forestScale graph.toFinset h).log2+1)
        (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h))) (steinerUnaryForestRoundingJobsTime raw.length) :=
  steinerUnaryForestRoundingJobsMachine_run n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h)

private noncomputable def roundingJobsSecondPolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  X+Polynomial.C 1+(X+Polynomial.C 2)^3

/-- The scheduling polynomial is measured in the length of the original copied-rank frame. -/
noncomputable def steinerUnaryForestRoundingJobsMachine_polytime :
    TM2ComputableInPolyTime (fun input : ℕ × ℕ × ℕ × ℕ => encodeSteinerUnaryForestRoundingCopyFrame input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input : ℕ × ℕ × ℕ × ℕ => steinerUnaryForestRoundingJobsAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestRoundingJobsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let P := steinerUnaryRoundingPrefixRowsMachine_polytime.time
    P+P.comp roundingJobsSecondPolynomial+Polynomial.C 3*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,steinerUnaryRoundingPrefixRowsMachine_polytime,roundingJobsSecondPolynomial,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
      steinerUnaryForestRoundingJobsTime,steinerUnaryRoundingPrefixRowsTime,roundingJobsSecondInputBound] using
      steinerUnaryForestRoundingJobsMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

/-- The job stream has polynomial length in the copied-rank frame. -/
theorem steinerUnaryForestRoundingJobsAnswer_length_le (vertices tiers trials count : ℕ) :
    let X := (encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count).length
    (steinerUnaryForestRoundingJobsAnswer vertices tiers trials count).length ≤ X+1+(roundingJobsSecondInputBound X+2)^3 := by
  let raw := encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials count
  let X := raw.length
  let tierRows := steinerUnaryRoundingPrefixRows tiers (roundingJobsRankRows count)
  let second := encodeSteinerUnaryRoundingPrefixRows ⟨trials,tierRows⟩
  have size : X = vertices+tiers+trials+(steinerUnaryRoundingOrdinals count).length+3 := roundingJobsFrameSize _ _ _ _
  have secondFits : second.length ≤ roundingJobsSecondInputBound X := roundingJobsSecondInput_le _ _ _ _
  have out : (encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows trials tierRows)).length ≤ (second.length+2)^3 :=
    steinerUnaryRoundingPrefixRowsAnswer_length_le ⟨trials,tierRows⟩
  have larger := Nat.pow_le_pow_left (Nat.add_le_add_right secondFits 2) 3
  rw [steinerUnaryForestRoundingJobsAnswer,← steinerUnaryRoundingPrefixRows_jobs]
  simp only [roundingJobsTallies,List.length_append,List.length_cons,List.length_replicate]
  change vertices+(encodeSteinerUnaryRoundingRows (steinerUnaryRoundingPrefixRows trials tierRows)).length+1 ≤
    X+1+(roundingJobsSecondInputBound X+2)^3
  omega

end OnlineReachabilityPreservers
