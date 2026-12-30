import OnlineReachabilityPreservers.SteinerUnaryForestOriginalChronologicalStepMachine

/-! Run the next early step directly from the chronological stream of remaining arrivals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ReplayStepSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ReplayStepWord := List ReplayStepSymbol
private abbrev ReplayStepArrival := steinerUnaryForestOriginalArrivalFrameMachine
private abbrev ReplayStepWorker (h : ℕ) := steinerUnaryForestOriginalChronologicalStepMachine h
private abbrev ReplayStepWorkerLabel := (ReplayStepWorker 0).Λ
private abbrev ReplayStepWorkerRegister := (ReplayStepWorker 0).σ
private def replayStepBoundary : ReplayStepSymbol := Sum.inl ()
private def replayStepStream {n : ℕ} (arrivals : List (Fin n × Fin n)) : ReplayStepWord :=
  arrivals.flatMap steinerForestOriginalRoundArrivalWord

/-- The revealed context and purchases precede the raw stream of future original arrivals. -/
def encodeSteinerForestOriginalReplayStep {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestRoundAdvance graph.toFinset prior
    (steinerForestOriginalScheduledRoundContext h graph past tape++replayStepBoundary::replayStepStream future)

/-- Keep the actual current demand and untouched pending stream before the live step reply. -/
noncomputable def steinerForestOriginalReplayStepAnswer {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestOriginalRoundArrivalWord demand++replayStepBoundary::(replayStepStream future++replayStepBoundary::
    steinerForestOriginalChronologicalStepAnswer h graph past tape demand
      (steinerForestOriginalChronologicalStepReply h graph past tape prior demand))

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ReplayStepSymbol := ReplayStepArrival.Γk₀Fin
private instance : Fintype ReplayStepArrival.Λ := ReplayStepArrival.ΛFin
private instance : Fintype ReplayStepArrival.σ := ReplayStepArrival.σFin
private instance : Fintype ReplayStepWorkerLabel := (ReplayStepWorker 0).ΛFin
private instance : Fintype ReplayStepWorkerRegister := (ReplayStepWorker 0).σFin

private inductive ReplayStepTransfer where
  | saveOriginal | savePrior | saveContext | saveDemand | saveFuture
  | feedContext | feedGraphs | emitFuture | emitDemand
  deriving DecidableEq
private instance : Fintype ReplayStepTransfer where
  elems := {.saveOriginal,.savePrior,.saveContext,.saveDemand,.saveFuture,.feedContext,.feedGraphs,.emitFuture,.emitDemand}
  complete stage := by cases stage <;> decide

private inductive ReplayStepLabel where
  | transfer (part : ReplayStepTransfer)
  | arrival (state : ReplayStepArrival.Λ) | step (state : ReplayStepWorkerLabel)
  | copyDemand | restoreDemand | separate
  deriving Fintype

private abbrev ReplayStepRegister := Option ReplayStepSymbol × ReplayStepArrival.σ × ReplayStepWorkerRegister
private abbrev ReplayStepProgram := StackMachineTag.Program (Fin 109) ReplayStepSymbol ReplayStepLabel ReplayStepRegister

private def replayStepRegister (symbol : Option ReplayStepSymbol) : ReplayStepRegister :=
  (symbol,ReplayStepArrival.initialState,(ReplayStepWorker 0).initialState)
private def replayStepInitial := replayStepRegister none
private def replayStepArrivalEntry : ReplayStepLabel := .arrival ReplayStepArrival.main
private def replayStepWorkerEntry : ReplayStepLabel := .step (ReplayStepWorker 0).main
private def replayStepArrivalSlots : Fin 2 ↪ Fin 109 := Fin.castLEEmb (by decide)
private def replayStepWorkerSlots : Fin 105 ↪ Fin 109 := Fin.castLEEmb (by decide)

private def replayStepArrivalTag : StackMachineTag ReplayStepSymbol ReplayStepSymbol
    ReplayStepArrival.Λ ReplayStepLabel ReplayStepArrival.σ ReplayStepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .arrival
  writeRegister r := (none,r,(ReplayStepWorker 0).initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def replayStepWorkerTag : StackMachineTag ReplayStepSymbol ReplayStepSymbol
    ReplayStepWorkerLabel ReplayStepLabel ReplayStepWorkerRegister ReplayStepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .step
  writeRegister r := (none,ReplayStepArrival.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def replayStepMove (source destination : Fin 109) (apart : source ≠ destination)
    (delimiter : Option ReplayStepSymbol) (insert : ReplayStepWord) (part : ReplayStepTransfer)
    (after : Option ReplayStepLabel) : StackPrefixMove (Fin 109) ReplayStepSymbol ReplayStepLabel ReplayStepRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := after
  initial := replayStepInitial
  record := replayStepRegister
  read := Prod.fst
  read_record _ := rfl

private def replayStepPart : ReplayStepTransfer → StackPrefixMove (Fin 109) ReplayStepSymbol ReplayStepLabel ReplayStepRegister
  | .saveOriginal => replayStepMove 0 106 (by decide) (some replayStepBoundary) [replayStepBoundary]
      .saveOriginal (some (.transfer .savePrior))
  | .savePrior => replayStepMove 0 106 (by decide) (some replayStepBoundary) [replayStepBoundary]
      .savePrior (some (.transfer .saveContext))
  | .saveContext => replayStepMove 0 107 (by decide) (some replayStepBoundary) [] .saveContext (some replayStepArrivalEntry)
  | .saveDemand => replayStepMove 0 108 (by decide) (some replayStepBoundary) [] .saveDemand (some (.transfer .saveFuture))
  | .saveFuture => replayStepMove 0 105 (by decide) none [] .saveFuture (some (.transfer .feedContext))
  | .feedContext => replayStepMove 107 0 (by decide) none [replayStepBoundary] .feedContext (some .copyDemand)
  | .feedGraphs => replayStepMove 106 0 (by decide) none [] .feedGraphs (some replayStepWorkerEntry)
  | .emitFuture => replayStepMove 105 0 (by decide) none [replayStepBoundary] .emitFuture (some (.transfer .emitDemand))
  | .emitDemand => replayStepMove 108 0 (by decide) none [] .emitDemand none

private def replayStepCopy : StackWordCopy (Fin 109) ReplayStepSymbol ReplayStepLabel ReplayStepRegister where
  source := 108
  scratch := 107
  destination := 0
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyDemand
  restore := .restoreDemand
  after := some (.transfer .feedGraphs)
  initial := replayStepInitial
  record := replayStepRegister
  read := Prod.fst
  read_record _ := rfl

private def replayStepProgram (h : ℕ) : ReplayStepLabel → ReplayStepProgram
  | .transfer part => (replayStepPart part).code
  | .arrival state => StackIndexEmbedding.statement replayStepArrivalSlots
      (replayStepArrivalTag.returningStatement (.transfer .saveDemand) (ReplayStepArrival.m state))
  | .step state => StackIndexEmbedding.statement replayStepWorkerSlots
      (replayStepWorkerTag.returningStatement .separate ((ReplayStepWorker h).m state))
  | .copyDemand => replayStepCopy.scanCode
  | .restoreDemand => replayStepCopy.restorePart.code
  | .separate => push 0 (fun _ => replayStepBoundary) (goto fun _ => .transfer .emitFuture)

/-- The native step reads the next demand from the actual pending stream. -/
abbrev steinerUnaryForestOriginalReplayStepMachine (h : ℕ) : FinTM2 where
  K := Fin 109
  k₀ := 0
  k₁ := 0
  Γ _ := ReplayStepSymbol
  Λ := ReplayStepLabel
  σ := ReplayStepRegister
  m := replayStepProgram h
  main := .transfer .saveOriginal
  initialState := replayStepInitial

private abbrev ReplayStepHost := steinerUnaryForestOriginalReplayStepMachine

/-- One chronological step and linear transport of the current demand and remaining stream. -/
noncomputable def steinerUnaryForestOriginalReplayStepClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalChronologicalStepClock h+Polynomial.C 6*Polynomial.X+Polynomial.C 6

private def replayStepTapes (live future graphs context demand : ReplayStepWord) : Fin 109 → ReplayStepWord :=
  Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => []) 108 demand)
    107 context) 106 graphs) 105 future) 0 live
private def replayStepCfg (h : ℕ) (label : Option ReplayStepLabel) (live future graphs context demand : ReplayStepWord) :
    (ReplayStepHost h).Cfg := ⟨label,replayStepInitial,replayStepTapes live future graphs context demand⟩
private abbrev ReplayStepRun {h : ℕ} (a b : (ReplayStepHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (ReplayStepHost h).step a (some b) time
private def replayStepThen {h : ℕ} {a b c : (ReplayStepHost h).Cfg} {x y : ℕ}
    (first : ReplayStepRun (h := h) a b x) (second : ReplayStepRun (h := h) b c y) : ReplayStepRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem replayStepSetLive (a b c d e word : ReplayStepWord) :
    Function.update (replayStepTapes a b c d e) 0 word = replayStepTapes word b c d e := Function.update_idem ..
private theorem replayStepSetFuture (a b c d e word : ReplayStepWord) :
    Function.update (replayStepTapes a b c d e) 105 word = replayStepTapes a word c d e := by
  unfold replayStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 109) ≠ 105),Function.update_idem]
private theorem replayStepSetGraphs (a b c d e word : ReplayStepWord) :
    Function.update (replayStepTapes a b c d e) 106 word = replayStepTapes a b word d e := by
  unfold replayStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 109) ≠ 106),Function.update_comm (by decide : (105 : Fin 109) ≠ 106),
    Function.update_idem]
private theorem replayStepSetContext (a b c d e word : ReplayStepWord) :
    Function.update (replayStepTapes a b c d e) 107 word = replayStepTapes a b c word e := by
  unfold replayStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 109) ≠ 107),Function.update_comm (by decide : (105 : Fin 109) ≠ 107),
    Function.update_comm (by decide : (106 : Fin 109) ≠ 107),Function.update_idem]
private theorem replayStepSetDemand (a b c d e word : ReplayStepWord) :
    Function.update (replayStepTapes a b c d e) 108 word = replayStepTapes a b c d word := by
  unfold replayStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 109) ≠ 108),Function.update_comm (by decide : (105 : Fin 109) ≠ 108),
    Function.update_comm (by decide : (106 : Fin 109) ≠ 108),Function.update_comm (by decide : (107 : Fin 109) ≠ 108),
    Function.update_idem]

private theorem replayStepLive (a b c d e : ReplayStepWord) : replayStepTapes a b c d e 0 = a := Function.update_self ..
private theorem replayStepSingleton (h : ℕ) (label : Option ReplayStepLabel) (word : ReplayStepWord) :
    replayStepCfg h label word [] [] [] [] = ⟨label,replayStepInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label replayStepInitial)
  simp only [replayStepTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 109 => []) 0 word slot

private theorem replayStepVacant (a b c d : ReplayStepWord) (port : Fin 109) (small : port.val < 105) :
    replayStepTapes [] a b c d port = [] := by
  have no105 : port ≠ 105 := fun eq => by have val := congrArg Fin.val eq; omega
  have no106 : port ≠ 106 := fun eq => by have val := congrArg Fin.val eq; omega
  have no107 : port ≠ 107 := fun eq => by have val := congrArg Fin.val eq; omega
  have no108 : port ≠ 108 := fun eq => by have val := congrArg Fin.val eq; omega
  by_cases atLive : port = 0
  · simp [atLive,replayStepLive]
  · simp [replayStepTapes,atLive,no105,no106,no107,no108]

private def replayStepGraphFields {n : ℕ} (G prior : Arcs (Fin n)) : ReplayStepWord :=
  steinerForestCanonicalRoundGraphWord G++replayStepBoundary::(steinerForestCanonicalRoundGraphWord prior++[replayStepBoundary])

private theorem replayStepGraphFrame {n : ℕ} (G prior : Arcs (Fin n)) (rest : ReplayStepWord) :
    encodeSteinerForestRoundAdvance G prior rest = replayStepGraphFields G prior++rest := by
  simp only [encodeSteinerForestRoundAdvance,replayStepGraphFields,List.append_assoc,List.cons_append]
  rfl

private theorem replayStepGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    replayStepBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

private theorem replayStepAccept (part : StackPrefixMove (Fin 109) ReplayStepSymbol ReplayStepLabel ReplayStepRegister)
    (delimiter : part.delimiter = some replayStepBoundary) (word : ReplayStepWord) (safe : replayStepBoundary ∉ word) :
    ∀ token ∈ word, part.accept (some token) = true := by
  intro token member
  simp only [StackPrefixMove.accept,delimiter]
  exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ member))

private def replayStepArchiveGraphs {n : ℕ} (h : ℕ) (G prior : Arcs (Fin n)) (rest : ReplayStepWord) :
    let packed := replayStepGraphFields G prior
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveOriginal)) (encodeSteinerForestRoundAdvance G prior rest) [] [] [] [])
      (replayStepCfg h (some (.transfer .saveContext)) rest [] packed.reverse [] []) packed.length := by
  intro packed
  let original := steinerForestCanonicalRoundGraphWord G
  let old := steinerForestCanonicalRoundGraphWord prior
  let tail := old++replayStepBoundary::rest
  let archived := replayStepBoundary::original.reverse
  let first := replayStepTapes (original++replayStepBoundary::tail) [] [] [] []
  let a := replayStepPart .saveOriginal
  let b := replayStepPart .savePrior
  have save := a.run (host := replayStepProgram h) rfl original (replayStepBoundary::tail) first rfl
    (replayStepAccept a rfl original (replayStepGraphSafe G)) rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveOriginal))
    (encodeSteinerForestRoundAdvance G prior rest) [] [] [] [])
    ⟨some (.transfer .savePrior),replayStepInitial,
      Function.update (Function.update first 106 ([replayStepBoundary]++original.reverse++[])) 0 tail⟩ (original.length+1) at save
  simp only [first,List.append_nil,List.singleton_append,replayStepSetGraphs,replayStepSetLive] at save
  let second := replayStepTapes tail [] archived [] []
  have saveOld := b.run (host := replayStepProgram h) rfl old (replayStepBoundary::rest) second rfl
    (replayStepAccept b rfl old (replayStepGraphSafe prior)) rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .savePrior)) tail [] archived [] [])
    ⟨some (.transfer .saveContext),replayStepInitial,
      Function.update (Function.update second 106 ([replayStepBoundary]++old.reverse++archived)) 0 rest⟩ (old.length+1) at saveOld
  have reverse : packed.reverse = [replayStepBoundary]++old.reverse++archived := by
    simp only [packed,replayStepGraphFields,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
      List.cons_append,original,old,archived]
  rw [← reverse] at saveOld
  simp only [second,replayStepSetGraphs,replayStepSetLive] at saveOld
  have length : original.length+1+(old.length+1) = packed.length := by
    simp only [packed,replayStepGraphFields,List.length_append,List.length_cons,List.length_nil,original,old]
    omega
  simpa only [replayStepCfg,length] using replayStepThen save saveOld

private def replayStepArchiveContext (h : ℕ) (context rest graphs : ReplayStepWord) (safe : replayStepBoundary ∉ context) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveContext)) (context++replayStepBoundary::rest) [] graphs [] [])
      (replayStepCfg h (some replayStepArrivalEntry) rest [] graphs context.reverse []) (context.length+1) := by
  let tapes := replayStepTapes (context++replayStepBoundary::rest) [] graphs [] []
  let part := replayStepPart .saveContext
  have save := part.run (host := replayStepProgram h) rfl context (replayStepBoundary::rest) tapes rfl
    (replayStepAccept part rfl context safe) rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveContext))
    (context++replayStepBoundary::rest) [] graphs [] [])
    ⟨some replayStepArrivalEntry,replayStepInitial,Function.update (Function.update tapes 107 (context.reverse++[])) 0 rest⟩
    (context.length+1) at save
  simpa only [tapes,replayStepCfg,List.append_nil,replayStepSetContext,replayStepSetLive] using save

private noncomputable def replayStepArrivalRun (h : ℕ) {n : ℕ} (demand : Fin n × Fin n)
    (future graphs context : ReplayStepWord) :
    let word := steinerForestOriginalRoundArrivalWord demand
    ReplayStepRun (h := h) (replayStepCfg h (some replayStepArrivalEntry) (word++future) [] graphs context [])
      (replayStepCfg h (some (.transfer .saveDemand)) (word++replayStepBoundary::future) [] graphs context []) (2*word.length+2) := by
  intro word
  let extra := replayStepTapes [] [] graphs context []
  have vacant (port : Fin 2) : extra (replayStepArrivalSlots port) = [] := by
    apply replayStepVacant
    change port.val < 105
    omega
  let after : ReplayStepLabel := .transfer .saveDemand
  have native : TM2OutputsInTime ReplayStepArrival (word++future) (some (word++replayStepBoundary::future))
      (2*word.length+2) := steinerUnaryForestOriginalArrivalFrameMachine_run demand future
  have enter := StackIndexEmbedding.mountedReturn_singleton replayStepArrivalSlots replayStepArrivalTag after extra vacant rfl
    (initList ReplayStepArrival (word++future)) 0 (word++future) replayStepArrivalEntry replayStepInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton replayStepArrivalSlots replayStepArrivalTag after extra vacant rfl
    (haltList ReplayStepArrival (word++replayStepBoundary::future)) 0 (word++replayStepBoundary::future) after replayStepInitial
    rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run replayStepArrivalSlots replayStepArrivalTag after extra
    (base := ReplayStepArrival.m) (host := replayStepProgram h) (fun _ => rfl) native
  rw [enter,leave,show replayStepArrivalSlots 0 = 0 from rfl,replayStepSetLive,replayStepSetLive] at run
  exact run

private def replayStepSaveDemand (h : ℕ) (word future graphs context : ReplayStepWord) (safe : replayStepBoundary ∉ word) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveDemand)) (word++replayStepBoundary::future) [] graphs context [])
      (replayStepCfg h (some (.transfer .saveFuture)) future [] graphs context word.reverse) (word.length+1) := by
  let tapes := replayStepTapes (word++replayStepBoundary::future) [] graphs context []
  let part := replayStepPart .saveDemand
  have save := part.run (host := replayStepProgram h) rfl word (replayStepBoundary::future) tapes rfl
    (replayStepAccept part rfl word safe) rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveDemand))
    (word++replayStepBoundary::future) [] graphs context [])
    ⟨some (.transfer .saveFuture),replayStepInitial,Function.update (Function.update tapes 108 (word.reverse++[])) 0 future⟩
    (word.length+1) at save
  simpa only [tapes,replayStepCfg,List.append_nil,replayStepSetDemand,replayStepSetLive] using save

private def replayStepSaveFuture (h : ℕ) (future graphs context demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveFuture)) future [] graphs context demand)
      (replayStepCfg h (some (.transfer .feedContext)) [] future.reverse graphs context demand) (future.length+1) := by
  let tapes := replayStepTapes future [] graphs context demand
  let part := replayStepPart .saveFuture
  have save := part.runAll (host := replayStepProgram h) rfl future tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .saveFuture)) future [] graphs context demand)
    ⟨some (.transfer .feedContext),replayStepInitial,Function.update (Function.update tapes 105 (future.reverse++[])) 0 []⟩
    (future.length+1) at save
  simpa only [tapes,replayStepCfg,List.append_nil,replayStepSetFuture,replayStepSetLive] using save

private def replayStepFeedContext (h : ℕ) (context future graphs demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .feedContext)) [] future graphs context.reverse demand)
      (replayStepCfg h (some .copyDemand) (replayStepBoundary::context) future graphs [] demand) (context.length+1) := by
  let tapes := replayStepTapes [] future graphs context.reverse demand
  let part := replayStepPart .feedContext
  have run := part.runAll (host := replayStepProgram h) rfl context.reverse tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .feedContext)) [] future graphs context.reverse demand)
    ⟨some .copyDemand,replayStepInitial,Function.update (Function.update tapes 0 ([replayStepBoundary]++context.reverse.reverse++[])) 107 []⟩
    (context.reverse.length+1) at run
  simpa only [tapes,replayStepCfg,List.append_nil,List.reverse_reverse,List.length_reverse,List.singleton_append,
    replayStepSetLive,replayStepSetContext] using run

private def replayStepCopyDemand (h : ℕ) (demand live future graphs : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some .copyDemand) live future graphs [] demand.reverse)
      (replayStepCfg h (some (.transfer .feedGraphs)) (demand++live) future graphs [] demand.reverse) (2*demand.length+2) := by
  let tapes := replayStepTapes live future graphs [] demand.reverse
  have run := replayStepCopy.run (host := replayStepProgram h) rfl rfl demand.reverse tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some .copyDemand) live future graphs [] demand.reverse)
    ⟨some (.transfer .feedGraphs),replayStepInitial,Function.update tapes 0 (demand.reverse.reverse++live)⟩
    (2*demand.reverse.length+2) at run
  simpa only [tapes,replayStepCfg,List.reverse_reverse,List.length_reverse,replayStepSetLive] using run

private def replayStepFeedGraphs (h : ℕ) (graphs live future demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .feedGraphs)) live future graphs.reverse [] demand)
      (replayStepCfg h (some replayStepWorkerEntry) (graphs++live) future [] [] demand) (graphs.length+1) := by
  let tapes := replayStepTapes live future graphs.reverse [] demand
  let part := replayStepPart .feedGraphs
  have run := part.runAll (host := replayStepProgram h) rfl graphs.reverse tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .feedGraphs)) live future graphs.reverse [] demand)
    ⟨some replayStepWorkerEntry,replayStepInitial,Function.update (Function.update tapes 0 (graphs.reverse.reverse++live)) 106 []⟩
    (graphs.reverse.length+1) at run
  simpa only [tapes,replayStepCfg,List.reverse_reverse,List.length_reverse,replayStepSetLive,replayStepSetGraphs] using run

private noncomputable def replayStepWorkerRun (h : ℕ) {input output : ReplayStepWord} {time : ℕ}
    (native : TM2OutputsInTime (ReplayStepWorker h) input (some output) time) (future demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some replayStepWorkerEntry) input future [] [] demand)
      (replayStepCfg h (some .separate) output future [] [] demand) time := by
  let extra := replayStepTapes [] future [] [] demand
  have vacant (port : Fin 105) : extra (replayStepWorkerSlots port) = [] := by
    apply replayStepVacant
    exact port.isLt
  have enter := StackIndexEmbedding.mountedReturn_singleton replayStepWorkerSlots replayStepWorkerTag .separate extra vacant rfl
    (initList (ReplayStepWorker h) input) 0 input replayStepWorkerEntry replayStepInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton replayStepWorkerSlots replayStepWorkerTag .separate extra vacant rfl
    (haltList (ReplayStepWorker h) output) 0 output .separate replayStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run replayStepWorkerSlots replayStepWorkerTag .separate extra
    (base := (ReplayStepWorker h).m) (host := replayStepProgram h) (fun _ => rfl) native
  rw [enter,leave,show replayStepWorkerSlots 0 = 0 from rfl,replayStepSetLive,replayStepSetLive] at run
  exact run

private def replayStepSeparate (h : ℕ) (reply future demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some .separate) reply future [] [] demand)
      (replayStepCfg h (some (.transfer .emitFuture)) (replayStepBoundary::reply) future [] [] demand) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (replayStepProgram h .separate) replayStepInitial
    (replayStepTapes reply future [] [] demand)) = _
  rw [replayStepProgram,TM2.stepAux,replayStepLive,replayStepSetLive]
  rfl

private def replayStepEmitFuture (h : ℕ) (reply future demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .emitFuture)) (replayStepBoundary::reply) future.reverse [] [] demand)
      (replayStepCfg h (some (.transfer .emitDemand)) (replayStepBoundary::(future++replayStepBoundary::reply)) [] [] [] demand)
      (future.length+1) := by
  let tapes := replayStepTapes (replayStepBoundary::reply) future.reverse [] [] demand
  let part := replayStepPart .emitFuture
  have run := part.runAll (host := replayStepProgram h) rfl future.reverse tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .emitFuture)) (replayStepBoundary::reply) future.reverse [] [] demand)
    ⟨some (.transfer .emitDemand),replayStepInitial,
      Function.update (Function.update tapes 0 ([replayStepBoundary]++future.reverse.reverse++replayStepBoundary::reply)) 105 []⟩
    (future.reverse.length+1) at run
  simpa only [tapes,replayStepCfg,List.reverse_reverse,List.length_reverse,List.singleton_append,List.append_assoc,List.cons_append,List.nil_append,
    replayStepSetLive,replayStepSetFuture] using run

private def replayStepEmitDemand (h : ℕ) (live demand : ReplayStepWord) :
    ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .emitDemand)) live [] [] [] demand.reverse)
      (replayStepCfg h none (demand++live) [] [] [] []) (demand.length+1) := by
  let tapes := replayStepTapes live [] [] [] demand.reverse
  let part := replayStepPart .emitDemand
  have run := part.runAll (host := replayStepProgram h) rfl demand.reverse tapes rfl rfl
  change ReplayStepRun (h := h) (replayStepCfg h (some (.transfer .emitDemand)) live [] [] [] demand.reverse)
    ⟨none,replayStepInitial,Function.update (Function.update tapes 0 (demand.reverse.reverse++live)) 108 []⟩
    (demand.reverse.length+1) at run
  simpa only [tapes,replayStepCfg,List.reverse_reverse,List.length_reverse,replayStepSetLive,replayStepSetDemand] using run

private theorem replayStepMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1600000 in
/-- The native iteration reads one actual arrival and preserves the pending stream on every finite tape. -/
noncomputable def steinerUnaryForestOriginalReplayStepMachine_run {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) :
    let input := encodeSteinerForestOriginalReplayStep h graph past tape prior (demand::future)
    let output := steinerForestOriginalReplayStepAnswer h graph past tape prior demand future
    TM2OutputsInTime (ReplayStepHost h) input (some output)
      ((steinerUnaryForestOriginalReplayStepClock h).eval input.length) := by
  intro input output
  let graphs := replayStepGraphFields graph.toFinset prior
  let context := steinerForestOriginalScheduledRoundContext h graph past tape
  let word := steinerForestOriginalRoundArrivalWord demand
  let remaining := replayStepStream future
  let live := encodeSteinerForestOriginalChronologicalStep h graph past tape prior demand
  let reply := steinerForestOriginalChronologicalStepAnswer h graph past tape demand
    (steinerForestOriginalChronologicalStepReply h graph past tape prior demand)
  have graphRun := replayStepArchiveGraphs h graph.toFinset prior (context++replayStepBoundary::(word++remaining))
  have contextRun := replayStepArchiveContext h context (word++remaining) graphs.reverse
    (steinerForestOriginalChronologicalContext_safe h graph past tape)
  have arrivalRun := replayStepArrivalRun h demand remaining graphs.reverse context.reverse
  have saveDemand := replayStepSaveDemand h word remaining graphs.reverse context.reverse (steinerForestOriginalRoundArrivalWord_safe demand)
  have saveFuture := replayStepSaveFuture h remaining graphs.reverse context.reverse word.reverse
  have feedContext := replayStepFeedContext h context remaining.reverse graphs.reverse word.reverse
  have copyDemand := replayStepCopyDemand h word (replayStepBoundary::context) remaining.reverse graphs.reverse
  have feedGraphs := replayStepFeedGraphs h graphs (word++replayStepBoundary::context) remaining.reverse word.reverse
  have liveFrame : live = graphs++(word++replayStepBoundary::context) := by
    simp only [live,encodeSteinerForestOriginalChronologicalStep,encodeSteinerForestOriginalRoundAppend,replayStepGraphFrame]
    rfl
  rw [← liveFrame] at feedGraphs
  have native : TM2OutputsInTime (ReplayStepWorker h) live (some reply)
      ((steinerUnaryForestOriginalChronologicalStepClock h).eval live.length) :=
    steinerUnaryForestOriginalChronologicalStepMachine_run h graph past tape prior demand
  have worker := replayStepWorkerRun h native remaining.reverse word.reverse
  have separate := replayStepSeparate h reply remaining.reverse word.reverse
  have emitFuture := replayStepEmitFuture h reply remaining word.reverse
  have emitDemand := replayStepEmitDemand h (replayStepBoundary::(remaining++replayStepBoundary::reply)) word
  have ready := replayStepThen (replayStepThen (replayStepThen (replayStepThen graphRun contextRun) arrivalRun) saveDemand) saveFuture
  have framed := replayStepThen (replayStepThen (replayStepThen ready feedContext) copyDemand) feedGraphs
  have done := replayStepThen (replayStepThen (replayStepThen (replayStepThen framed worker) separate) emitFuture) emitDemand
  rw [replayStepSingleton,replayStepSingleton] at done
  have inputLength : input.length = graphs.length+context.length+word.length+remaining.length+1 := by
    simp only [input,encodeSteinerForestOriginalReplayStep,replayStepGraphFrame,List.length_append,List.length_cons,
      context,word,remaining,replayStepStream,List.flatMap_cons,graphs]
    omega
  have liveLength : live.length = graphs.length+context.length+word.length+1 := by
    rw [liveFrame]
    simp only [List.length_append,List.length_cons]
    omega
  have fit : live.length ≤ input.length := by omega
  have rounds : (steinerUnaryForestOriginalChronologicalStepClock h).eval live.length ≤
      (steinerUnaryForestOriginalChronologicalStepClock h).eval input.length :=
    replayStepMonotone (steinerUnaryForestOriginalChronologicalStepClock h) fit
  refine ⟨done.toEvalsTo,done.steps_le_m.trans ?_⟩
  change graphs.length+(context.length+1)+(2*word.length+2)+(word.length+1)+(remaining.length+1)+(context.length+1)+
      (2*word.length+2)+(graphs.length+1)+(steinerUnaryForestOriginalChronologicalStepClock h).eval live.length+1+
      (remaining.length+1)+(word.length+1) ≤ (steinerUnaryForestOriginalReplayStepClock h).eval input.length
  simp only [steinerUnaryForestOriginalReplayStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Pending raw requests contain no outer framing symbols, even across request boundaries. -/
theorem steinerForestOriginalReplayStream_safe {n : ℕ} (future : List (Fin n × Fin n)) :
    (Sum.inl () : SteinerForestScheduledLegEndpointSymbol) ∉ future.flatMap steinerForestOriginalRoundArrivalWord := by
  intro member
  obtain ⟨demand,_,inside⟩ := List.mem_flatMap.mp member
  exact steinerForestOriginalRoundArrivalWord_safe demand inside

end OnlineReachabilityPreservers
