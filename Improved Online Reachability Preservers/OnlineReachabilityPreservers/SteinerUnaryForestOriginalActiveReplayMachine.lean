import OnlineReachabilityPreservers.SteinerEarlyRoundStop
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalReplayFeedbackMachine

/-! Iterate the original early round until the first miss, exhaustion, or end of input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ActiveReplaySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ActiveReplayWord := List ActiveReplaySymbol
private abbrev ActiveReplayStep (h : ℕ) := steinerUnaryForestOriginalReplayStepMachine h
private abbrev ActiveReplayStepLabel := (ActiveReplayStep 0).Λ
private abbrev ActiveReplayStepRegister := (ActiveReplayStep 0).σ
private abbrev ActiveReplayFeedback := steinerUnaryForestOriginalReplayFeedbackMachine
private def activeReplayBoundary : ActiveReplaySymbol := Sum.inl ()
private def activeReplayMark (outcome : SteinerForestScheduledTierOutcome) : ActiveReplaySymbol := Sum.inr (Sum.inr (Sum.inl (some outcome)))
private def activeReplayShort (sampling : Bool) : SteinerForestScheduledTierOutcome := if sampling then .sampleShort else .decodeShort
private def activeReplayStop (missed : Bool) : SteinerForestScheduledTierOutcome := if missed then .decided true else .finished

/-- Keep one immutable graph word before the initial ready frame. -/
def encodeSteinerForestOriginalActiveReplay {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) : List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalReplayFeedback graph.toFinset (encodeSteinerForestOriginalReplayStep h graph past tape prior future)

private def activeReplayPurchases {n : ℕ} (graphs : List (Arcs (Fin n))) : ActiveReplayWord :=
  graphs.flatMap (fun graph => steinerForestCanonicalRoundGraphWord graph++[activeReplayBoundary])

/-- Return the stopping reason, each purchased graph in order, and the untreated original arrivals. -/
def steinerForestOriginalActiveReplayAnswer {n : ℕ} (reason : SteinerForestScheduledTierOutcome)
    (graphs : List (Arcs (Fin n))) (pending : List (Fin n × Fin n)) : List SteinerForestScheduledLegEndpointSymbol :=
  activeReplayMark reason::(activeReplayPurchases graphs++activeReplayBoundary::pending.flatMap steinerForestOriginalRoundArrivalWord)

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ActiveReplaySymbol := ActiveReplayFeedback.Γk₀Fin
private instance : Fintype ActiveReplayStepLabel := (ActiveReplayStep 0).ΛFin
private instance : Fintype ActiveReplayStepRegister := (ActiveReplayStep 0).σFin
private instance : Fintype ActiveReplayFeedback.Λ := ActiveReplayFeedback.ΛFin
private instance : Fintype ActiveReplayFeedback.σ := ActiveReplayFeedback.σFin

private inductive ActiveReplayMove where
  | saveOriginal | collect (permanent : Bool) | emit (kind : SteinerForestScheduledTierOutcome)
  deriving Fintype

private inductive ActiveReplayClear where
  | check (more : Bool) | emptyFrame | original (kind : SteinerForestScheduledTierOutcome)
  deriving Fintype

private inductive ActiveReplayLabel where
  | transfer (part : ActiveReplayMove) | discard (field : ActiveReplayClear)
  | copyReady | restoreReady | inspectReady | markGraph | copyGraph | restoreGraph | inspectReply
  | step (label : ActiveReplayStepLabel) | feedback (label : ActiveReplayFeedback.Λ)
  | finish (kind : SteinerForestScheduledTierOutcome)
  deriving Fintype

private abbrev ActiveReplayRegister := Option ActiveReplaySymbol × ActiveReplayStepRegister × ActiveReplayFeedback.σ
private abbrev ActiveReplayCode := StackMachineTag.Program (Fin 113) ActiveReplaySymbol ActiveReplayLabel ActiveReplayRegister
private abbrev ActiveReplayTapes := Fin 113 → ActiveReplayWord

private def activeReplayRegister (mark : Option ActiveReplaySymbol) : ActiveReplayRegister :=
  (mark,(ActiveReplayStep 0).initialState,ActiveReplayFeedback.initialState)
private def activeReplayInitial := activeReplayRegister none
private def activeReplayNext (label : ActiveReplayLabel) : ActiveReplayCode :=
  load (fun _ => activeReplayInitial) (goto fun _ => label)
private def activeReplayStepSlots : Fin 109 ↪ Fin 113 := Fin.castLEEmb (by decide)
private def activeReplayFeedbackSlots : Fin 7 ↪ Fin 113 := Fin.castLEEmb (by decide)
private def activeReplayStepEntry : ActiveReplayLabel := .step (ActiveReplayStep 0).main
private def activeReplayFeedbackEntry : ActiveReplayLabel := .feedback ActiveReplayFeedback.main

private def activeReplayStepTag : StackMachineTag ActiveReplaySymbol ActiveReplaySymbol ActiveReplayStepLabel ActiveReplayLabel
    ActiveReplayStepRegister ActiveReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .step
  writeRegister r := (none,r,ActiveReplayFeedback.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def activeReplayFeedbackTag : StackMachineTag ActiveReplaySymbol ActiveReplaySymbol ActiveReplayFeedback.Λ ActiveReplayLabel
    ActiveReplayFeedback.σ ActiveReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .feedback
  writeRegister r := (none,(ActiveReplayStep 0).initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def activeReplayMove (source destination : Fin 113) (different : source ≠ destination)
    (delimiter : Option ActiveReplaySymbol) (insert : ActiveReplayWord) (part : ActiveReplayMove) (after : Option ActiveReplayLabel) :
    StackPrefixMove (Fin 113) ActiveReplaySymbol ActiveReplayLabel ActiveReplayRegister where
  source := source
  destination := destination
  apart := different
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := after
  initial := activeReplayInitial
  record := activeReplayRegister
  read := Prod.fst
  read_record _ := rfl

private def activeReplayPart : ActiveReplayMove → StackPrefixMove (Fin 113) ActiveReplaySymbol ActiveReplayLabel ActiveReplayRegister
  | .saveOriginal => activeReplayMove 0 109 (by decide) (some activeReplayBoundary) [] .saveOriginal (some .copyReady)
  | .collect permanent => activeReplayMove 0 110 (by decide) (some activeReplayBoundary) [activeReplayBoundary]
      (.collect permanent) (some (if permanent then .discard (.original (.decided true)) else .copyReady))
  | .emit kind => activeReplayMove 110 0 (by decide) none [activeReplayMark kind] (.emit kind) none

private def activeReplayCopy (source destination : Fin 113) (apart : source ≠ destination)
    (sourceScratch : source ≠ 111) (destinationScratch : 111 ≠ destination)
    (scan restore after : ActiveReplayLabel) : StackWordCopy (Fin 113) ActiveReplaySymbol ActiveReplayLabel ActiveReplayRegister where
  source := source
  scratch := 111
  destination := destination
  source_scratch := sourceScratch
  source_destination := apart
  scratch_destination := destinationScratch
  scan := scan
  restore := restore
  after := some after
  initial := activeReplayInitial
  record := activeReplayRegister
  read := Prod.fst
  read_record _ := rfl

private def activeReplayCheckCopy := activeReplayCopy 0 112 (by decide) (by decide) (by decide) .copyReady .restoreReady .inspectReady
private def activeReplayGraphCopy := activeReplayCopy 109 0 (by decide) (by decide) (by decide) .copyGraph .restoreGraph activeReplayFeedbackEntry

private def activeReplayClearPort : ActiveReplayClear → Fin 113
  | .check _ => 112
  | .emptyFrame => 0
  | .original _ => 109
private def activeReplayAfterClear : ActiveReplayClear → ActiveReplayLabel
  | .check more => if more then activeReplayStepEntry else .discard .emptyFrame
  | .emptyFrame => .discard (.original .finished)
  | .original kind => .finish kind

private def activeReplayNonempty (state : ActiveReplayRegister) : Bool :=
  state.1.isSome && decide (state.1 ≠ some activeReplayBoundary)
private def activeReplayProgram (h : ℕ) : ActiveReplayLabel → ActiveReplayCode
  | .transfer part => (activeReplayPart part).code
  | .discard field => pop (activeReplayClearPort field) (fun _ mark => activeReplayRegister mark) <|
      branch (fun r => r.1.isSome) (activeReplayNext (.discard field)) (activeReplayNext (activeReplayAfterClear field))
  | .copyReady => activeReplayCheckCopy.scanCode
  | .restoreReady => activeReplayCheckCopy.restorePart.code
  | .inspectReady => peek 112 (fun _ mark => activeReplayRegister mark) <|
      branch activeReplayNonempty (activeReplayNext (.discard (.check true))) (activeReplayNext (.discard (.check false)))
  | .step label => StackIndexEmbedding.statement activeReplayStepSlots
      (activeReplayStepTag.returningStatement .markGraph ((ActiveReplayStep h).m label))
  | .markGraph => push 0 (fun _ => activeReplayBoundary) (activeReplayNext .copyGraph)
  | .copyGraph => activeReplayGraphCopy.scanCode
  | .restoreGraph => activeReplayGraphCopy.restorePart.code
  | .feedback label => StackIndexEmbedding.statement activeReplayFeedbackSlots
      (activeReplayFeedbackTag.returningStatement .inspectReply (ActiveReplayFeedback.m label))
  | .inspectReply => pop 0 (fun _ mark => activeReplayRegister mark) <|
      branch (fun r => decide (r.1 = some (activeReplayMark (.decided false)))) (activeReplayNext (.transfer (.collect false))) <|
        branch (fun r => decide (r.1 = some (activeReplayMark (.decided true)))) (activeReplayNext (.transfer (.collect true))) <|
          branch (fun r => decide (r.1 = some (activeReplayMark .sampleShort)))
            (activeReplayNext (.discard (.original .sampleShort))) (activeReplayNext (.discard (.original .decodeShort)))
  | .finish kind => push 0 (fun _ => activeReplayBoundary) (activeReplayNext (.transfer (.emit kind)))

/-- Run native early rounds in arrival order with an exact permanent stopping reason. -/
abbrev steinerUnaryForestOriginalActiveReplayMachine (h : ℕ) : FinTM2 where
  K := Fin 113
  k₀ := 0
  k₁ := 0
  Γ _ := ActiveReplaySymbol
  Λ := ActiveReplayLabel
  σ := ActiveReplayRegister
  m := activeReplayProgram h
  main := .transfer .saveOriginal
  initialState := activeReplayInitial

private abbrev ActiveReplayHost := steinerUnaryForestOriginalActiveReplayMachine
private def activeReplayTapes (live original archive checked : ActiveReplayWord) : ActiveReplayTapes :=
  Function.update (Function.update (Function.update (Function.update (fun _ => []) 112 checked) 110 archive) 109 original) 0 live
private def activeReplayCfg (h : ℕ) (label : Option ActiveReplayLabel) (tapes : ActiveReplayTapes) : (ActiveReplayHost h).Cfg :=
  ⟨label,activeReplayInitial,tapes⟩
private abbrev ActiveReplayRun {h : ℕ} (a b : (ActiveReplayHost h).Cfg) (clock : ℕ) :=
  EvalsToInTime (ActiveReplayHost h).step a (some b) clock
private def activeReplayThen {h : ℕ} {a b c : (ActiveReplayHost h).Cfg} {x y : ℕ}
    (first : ActiveReplayRun (h := h) a b x) (second : ActiveReplayRun (h := h) b c y) : ActiveReplayRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def activeReplayTick {h : ℕ} {a b : (ActiveReplayHost h).Cfg} (step : (ActiveReplayHost h).step a = some b) :
    ActiveReplayRun (h := h) a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem activeReplaySetLive (live original archive checked word : ActiveReplayWord) :
    Function.update (activeReplayTapes live original archive checked) 0 word = activeReplayTapes word original archive checked :=
  Function.update_idem ..
private theorem activeReplaySetOriginal (live original archive checked word : ActiveReplayWord) :
    Function.update (activeReplayTapes live original archive checked) 109 word = activeReplayTapes live word archive checked := by
  unfold activeReplayTapes
  rw [Function.update_comm (by decide : (0 : Fin 113) ≠ 109),Function.update_idem]
private theorem activeReplaySetArchive (live original archive checked word : ActiveReplayWord) :
    Function.update (activeReplayTapes live original archive checked) 110 word = activeReplayTapes live original word checked := by
  unfold activeReplayTapes
  rw [Function.update_comm (by decide : (0 : Fin 113) ≠ 110),Function.update_comm (by decide : (109 : Fin 113) ≠ 110),
    Function.update_idem]
private theorem activeReplaySetCheck (live original archive checked word : ActiveReplayWord) :
    Function.update (activeReplayTapes live original archive checked) 112 word = activeReplayTapes live original archive word := by
  unfold activeReplayTapes
  rw [Function.update_comm (by decide : (0 : Fin 113) ≠ 112),Function.update_comm (by decide : (109 : Fin 113) ≠ 112),
    Function.update_comm (by decide : (110 : Fin 113) ≠ 112),Function.update_idem]
private theorem activeReplayReadLive (live original archive checked : ActiveReplayWord) :
    activeReplayTapes live original archive checked 0 = live := Function.update_self ..
private theorem activeReplayReadCheck (live original archive checked : ActiveReplayWord) :
    activeReplayTapes live original archive checked 112 = checked := by
  simp [activeReplayTapes,show (112 : Fin 113) ≠ 0 by decide,show (112 : Fin 113) ≠ 109 by decide,
    show (112 : Fin 113) ≠ 110 by decide]

private theorem activeReplayVacant (original archive : ActiveReplayWord) (port : Fin 113) (small : port.val < 109) :
    activeReplayTapes [] original archive [] port = [] := by
  have no109 : port ≠ 109 := fun same => by have value := congrArg Fin.val same; omega
  have no110 : port ≠ 110 := fun same => by have value := congrArg Fin.val same; omega
  by_cases atLive : port = 0
  · simp [atLive,activeReplayReadLive]
  · simp [activeReplayTapes,atLive,no109,no110]

private theorem activeReplaySingleton (h : ℕ) (label : Option ActiveReplayLabel) (live : ActiveReplayWord) :
    activeReplayCfg h label (activeReplayTapes live [] [] []) = ⟨label,activeReplayInitial,fun port => if port = 0 then live else []⟩ := by
  apply congrArg (TM2.Cfg.mk label activeReplayInitial)
  simp only [activeReplayTapes,Function.update_eq_self]
  exact funext fun port => Function.update_apply (fun _ : Fin 113 => []) 0 live port

private def activeReplayDiscardCore (h : ℕ) (field : ActiveReplayClear) (word : ActiveReplayWord) (tapes : ActiveReplayTapes) :
    let slot := activeReplayClearPort field
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard field)) (Function.update tapes slot word))
      (activeReplayCfg h (some (activeReplayAfterClear field)) (Function.update tapes slot [])) (word.length+1) := by
  intro slot
  induction word with
  | nil =>
    apply activeReplayTick
    change some (TM2.stepAux (activeReplayProgram h (.discard field)) activeReplayInitial (Function.update tapes slot [])) = _
    simp only [activeReplayProgram,TM2.stepAux,slot,Function.update_self,Function.update_idem,List.head?_nil,List.tail_nil,
      activeReplayRegister,Option.isSome_none,Bool.cond_false]
    rfl
  | cons mark word ih =>
    have one : ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard field)) (Function.update tapes slot (mark::word)))
        (activeReplayCfg h (some (.discard field)) (Function.update tapes slot word)) 1 := by
      apply activeReplayTick
      change some (TM2.stepAux (activeReplayProgram h (.discard field)) activeReplayInitial (Function.update tapes slot (mark::word))) = _
      simp only [activeReplayProgram,TM2.stepAux,slot,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
        activeReplayRegister,Option.isSome_some,Bool.cond_true]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using activeReplayThen one ih

private def activeReplayDiscard (h : ℕ) (field : ActiveReplayClear) (word : ActiveReplayWord) (tapes : ActiveReplayTapes)
    (source : tapes (activeReplayClearPort field) = word) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard field)) tapes)
      (activeReplayCfg h (some (activeReplayAfterClear field)) (Function.update tapes (activeReplayClearPort field) [])) (word.length+1) := by
  have run := activeReplayDiscardCore h field word tapes
  dsimp only at run
  rw [← source,Function.update_eq_self] at run
  simpa only [source] using run

private theorem activeReplayGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    activeReplayBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

private theorem activeReplayAccept (part : StackPrefixMove (Fin 113) ActiveReplaySymbol ActiveReplayLabel ActiveReplayRegister)
    (delimiter : part.delimiter = some activeReplayBoundary) (word : ActiveReplayWord) (safe : activeReplayBoundary ∉ word) :
    ∀ token ∈ word, part.accept (some token) = true := by
  intro token member
  simp only [StackPrefixMove.accept,delimiter]
  exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ member))

private def activeReplayArchiveOriginal (h : ℕ) (G ready : ActiveReplayWord) (safe : activeReplayBoundary ∉ G) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.transfer .saveOriginal)) (activeReplayTapes (G++activeReplayBoundary::ready) [] [] []))
      (activeReplayCfg h (some .copyReady) (activeReplayTapes ready G.reverse [] [])) (G.length+1) := by
  let tapes := activeReplayTapes (G++activeReplayBoundary::ready) [] [] []
  let part := activeReplayPart .saveOriginal
  have run := part.run (host := activeReplayProgram h) rfl G (activeReplayBoundary::ready) tapes rfl
    (activeReplayAccept part rfl G safe) rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.transfer .saveOriginal)) tapes)
    (activeReplayCfg h (some .copyReady) (Function.update (Function.update tapes 109 (G.reverse++[])) 0 ready)) (G.length+1) at run
  simpa only [tapes,List.append_nil,activeReplaySetOriginal,activeReplaySetLive] using run

private def activeReplayCheckReady (h : ℕ) (live original archive : ActiveReplayWord) (more : Bool)
    (checked : activeReplayNonempty (activeReplayRegister live.reverse.head?) = more) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes live original archive []))
      (activeReplayCfg h (some (activeReplayAfterClear (.check more))) (activeReplayTapes live original archive [])) (3*live.length+4) := by
  let tapes := activeReplayTapes live original archive []
  have copy := activeReplayCheckCopy.run (host := activeReplayProgram h) rfl rfl live tapes rfl rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) tapes)
    (activeReplayCfg h (some .inspectReady) (Function.update tapes 112 (live.reverse++[]))) (2*live.length+2) at copy
  simp only [tapes,List.append_nil,activeReplaySetCheck] at copy
  let next := activeReplayTapes live original archive live.reverse
  have test : ActiveReplayRun (h := h) (activeReplayCfg h (some .inspectReady) next)
      (activeReplayCfg h (some (.discard (.check more))) next) 1 := by
    apply activeReplayTick
    change some (TM2.stepAux (activeReplayProgram h .inspectReady) activeReplayInitial next) = _
    simp only [next,activeReplayProgram,TM2.stepAux,activeReplayReadCheck,checked]
    cases more <;> rfl
  have clear := activeReplayDiscard h (.check more) live.reverse next rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard (.check more))) next)
    (activeReplayCfg h (some (activeReplayAfterClear (.check more))) (Function.update next 112 [])) (live.reverse.length+1) at clear
  simp only [next,List.length_reverse,activeReplaySetCheck] at clear
  have run := activeReplayThen (activeReplayThen copy test) clear
  have time : 2*live.length+2+1+(live.length+1) = 3*live.length+4 := by omega
  rwa [time] at run

private theorem activeReplayReadyTest {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior future
    activeReplayNonempty (activeReplayRegister ready.reverse.head?) = decide (future ≠ []) := by
  intro ready
  let context := steinerForestOriginalScheduledRoundContext h graph past tape
  let stem := encodeSteinerForestRoundAdvance graph.toFinset prior context
  let pending := future.flatMap steinerForestOriginalRoundArrivalWord
  have frame : ready = stem++activeReplayBoundary::pending := by
    simp only [ready,stem,context,pending,encodeSteinerForestOriginalReplayStep,encodeSteinerForestRoundAdvance,List.append_assoc,
      List.cons_append]
    rfl
  rw [frame,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  cases future with
  | nil =>
    simp only [pending,List.flatMap_nil,List.reverse_nil,List.nil_append,List.head?_cons,ne_eq,not_true_eq_false,decide_false]
    rfl
  | cons arrival rest =>
    have more : pending ≠ [] := by
      intro empty
      have length := congrArg List.length empty
      simp only [pending,List.flatMap_cons,List.length_append,List.length_nil,steinerForestOriginalRoundArrivalWord_length] at length
      omega
    have safe : activeReplayBoundary ∉ pending.reverse := by
      rw [List.mem_reverse]
      exact steinerForestOriginalReplayStream_safe (arrival::rest)
    cases split : pending.reverse with
    | nil => exact (more (List.reverse_eq_nil_iff.mp split)).elim
    | cons next tail =>
      have notBoundary : next ≠ activeReplayBoundary := fun eq => safe (by rw [split,← eq]; exact List.mem_cons_self)
      have key : decide (some next ≠ some activeReplayBoundary) = true :=
        decide_eq_true (fun eq => notBoundary (Option.some.inj eq))
      simp only [List.cons_append,List.head?_cons,activeReplayNonempty,activeReplayRegister,Option.isSome_some,Bool.true_and]
      change decide (some next ≠ some activeReplayBoundary) = true
      exact key

private noncomputable def activeReplayStepRun (h : ℕ) {input output : ActiveReplayWord} {time : ℕ}
    (native : TM2OutputsInTime (ActiveReplayStep h) input (some output) time) (original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some activeReplayStepEntry) (activeReplayTapes input original archive []))
      (activeReplayCfg h (some .markGraph) (activeReplayTapes output original archive [])) time := by
  let extra := activeReplayTapes [] original archive []
  have vacant (port : Fin 109) : extra (activeReplayStepSlots port) = [] := by
    apply activeReplayVacant
    exact port.isLt
  have enter := StackIndexEmbedding.mountedReturn_singleton activeReplayStepSlots activeReplayStepTag .markGraph extra vacant rfl
    (initList (ActiveReplayStep h) input) 0 input activeReplayStepEntry activeReplayInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton activeReplayStepSlots activeReplayStepTag .markGraph extra vacant rfl
    (haltList (ActiveReplayStep h) output) 0 output .markGraph activeReplayInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run activeReplayStepSlots activeReplayStepTag .markGraph extra
    (base := (ActiveReplayStep h).m) (host := activeReplayProgram h) (fun _ => rfl) native
  rw [enter,leave,show activeReplayStepSlots 0 = 0 from rfl,activeReplaySetLive,activeReplaySetLive] at run
  exact run

private def activeReplayFrameFeedback (h : ℕ) (G reply archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some .markGraph) (activeReplayTapes reply G.reverse archive []))
      (activeReplayCfg h (some activeReplayFeedbackEntry) (activeReplayTapes (G++activeReplayBoundary::reply) G.reverse archive []))
      (1+(2*G.length+2)) := by
  have mark : ActiveReplayRun (h := h) (activeReplayCfg h (some .markGraph) (activeReplayTapes reply G.reverse archive []))
      (activeReplayCfg h (some .copyGraph) (activeReplayTapes (activeReplayBoundary::reply) G.reverse archive [])) 1 := by
    apply activeReplayTick
    change some (TM2.stepAux (activeReplayProgram h .markGraph) activeReplayInitial (activeReplayTapes reply G.reverse archive [])) = _
    rw [activeReplayProgram,TM2.stepAux,activeReplayReadLive,activeReplaySetLive]
    rfl
  let tapes := activeReplayTapes (activeReplayBoundary::reply) G.reverse archive []
  have copy := activeReplayGraphCopy.run (host := activeReplayProgram h) rfl rfl G.reverse tapes rfl rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some .copyGraph) tapes)
    (activeReplayCfg h (some activeReplayFeedbackEntry) (Function.update tapes 0 (G.reverse.reverse++activeReplayBoundary::reply)))
    (2*G.reverse.length+2) at copy
  simp only [tapes,List.reverse_reverse,List.length_reverse,activeReplaySetLive] at copy
  exact activeReplayThen mark copy

private noncomputable def activeReplayFeedbackRun (h : ℕ) {input output : ActiveReplayWord} {time : ℕ}
    (native : TM2OutputsInTime ActiveReplayFeedback input (some output) time) (original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some activeReplayFeedbackEntry) (activeReplayTapes input original archive []))
      (activeReplayCfg h (some .inspectReply) (activeReplayTapes output original archive [])) time := by
  let extra := activeReplayTapes [] original archive []
  have vacant (port : Fin 7) : extra (activeReplayFeedbackSlots port) = [] := by
    apply activeReplayVacant
    change port.val < 109
    omega
  have enter := StackIndexEmbedding.mountedReturn_singleton activeReplayFeedbackSlots activeReplayFeedbackTag .inspectReply extra vacant rfl
    (initList ActiveReplayFeedback input) 0 input activeReplayFeedbackEntry activeReplayInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton activeReplayFeedbackSlots activeReplayFeedbackTag .inspectReply extra vacant rfl
    (haltList ActiveReplayFeedback output) 0 output .inspectReply activeReplayInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run activeReplayFeedbackSlots activeReplayFeedbackTag .inspectReply extra
    (base := ActiveReplayFeedback.m) (host := activeReplayProgram h) (fun _ => rfl) native
  rw [enter,leave,show activeReplayFeedbackSlots 0 = 0 from rfl,activeReplaySetLive,activeReplaySetLive] at run
  exact run

private noncomputable def activeReplayWork (h : ℕ) (G reply : ActiveReplayWord) {input output : ActiveReplayWord}
    {workClock feedbackClock : ℕ} (work : TM2OutputsInTime (ActiveReplayStep h) input (some reply) workClock)
    (feedback : TM2OutputsInTime ActiveReplayFeedback (G++activeReplayBoundary::reply) (some output) feedbackClock)
    (archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some activeReplayStepEntry) (activeReplayTapes input G.reverse archive []))
      (activeReplayCfg h (some .inspectReply) (activeReplayTapes output G.reverse archive []))
      (workClock+(1+(2*G.length+2))+feedbackClock) :=
  activeReplayThen (activeReplayThen (activeReplayStepRun h work G.reverse archive) (activeReplayFrameFeedback h G reply archive))
    (activeReplayFeedbackRun h feedback G.reverse archive)

private def activeReplayInspectDecided (h : ℕ) (permanent : Bool) (reply original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some .inspectReply)
      (activeReplayTapes (activeReplayMark (.decided permanent)::reply) original archive []))
      (activeReplayCfg h (some (.transfer (.collect permanent))) (activeReplayTapes reply original archive [])) 1 := by
  cases permanent <;> apply activeReplayTick <;>
    change some (TM2.stepAux (activeReplayProgram h .inspectReply) activeReplayInitial (activeReplayTapes (_::reply) original archive [])) = _ <;>
    simp only [activeReplayProgram,TM2.stepAux,activeReplayReadLive,List.head?_cons,List.tail_cons,activeReplaySetLive] <;> rfl

private def activeReplayInspectShort (h : ℕ) (sampling : Bool) (reply original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some .inspectReply)
      (activeReplayTapes (activeReplayMark (activeReplayShort sampling)::reply) original archive []))
      (activeReplayCfg h (some (.discard (.original (activeReplayShort sampling)))) (activeReplayTapes reply original archive [])) 1 := by
  cases sampling <;> apply activeReplayTick <;>
    change some (TM2.stepAux (activeReplayProgram h .inspectReply) activeReplayInitial (activeReplayTapes (_::reply) original archive [])) = _ <;>
    simp only [activeReplayProgram,TM2.stepAux,activeReplayReadLive,List.head?_cons,List.tail_cons,activeReplaySetLive] <;> rfl

private def activeReplayCollect (h : ℕ) (permanent : Bool) (graph reply original archive : ActiveReplayWord)
    (safe : activeReplayBoundary ∉ graph) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.transfer (.collect permanent)))
      (activeReplayTapes (graph++activeReplayBoundary::reply) original archive []))
      (activeReplayCfg h (some (if permanent then .discard (.original (.decided true)) else .copyReady))
        (activeReplayTapes reply original (activeReplayBoundary::(graph.reverse++archive)) [])) (graph.length+1) := by
  let tapes := activeReplayTapes (graph++activeReplayBoundary::reply) original archive []
  let part := activeReplayPart (.collect permanent)
  have run := part.run (host := activeReplayProgram h) rfl graph (activeReplayBoundary::reply) tapes rfl
    (activeReplayAccept part rfl graph safe) rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.transfer (.collect permanent))) tapes)
    (activeReplayCfg h (some (if permanent then .discard (.original (.decided true)) else .copyReady))
      (Function.update (Function.update tapes 110 ([activeReplayBoundary]++graph.reverse++archive)) 0 reply)) (graph.length+1) at run
  simpa only [tapes,List.singleton_append,List.cons_append,List.nil_append,activeReplaySetArchive,activeReplaySetLive] using run

private def activeReplayEmpty (h : ℕ) (live original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard .emptyFrame)) (activeReplayTapes live original archive []))
      (activeReplayCfg h (some (.discard (.original .finished))) (activeReplayTapes [] original archive [])) (live.length+1) := by
  let tapes := activeReplayTapes live original archive []
  have run := activeReplayDiscard h .emptyFrame live tapes rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard .emptyFrame)) tapes)
    (activeReplayCfg h (some (.discard (.original .finished))) (Function.update tapes 0 [])) (live.length+1) at run
  simpa only [tapes,activeReplaySetLive] using run

private def activeReplayFinish (h : ℕ) (kind : SteinerForestScheduledTierOutcome) (pending original archive : ActiveReplayWord) :
    ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard (.original kind))) (activeReplayTapes pending original.reverse archive []))
      (activeReplayCfg h none (activeReplayTapes (activeReplayMark kind::(archive.reverse++activeReplayBoundary::pending)) [] [] []))
      (original.length+1+1+(archive.length+1)) := by
  let tapes := activeReplayTapes pending original.reverse archive []
  have cleared := activeReplayDiscard h (.original kind) original.reverse tapes rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.discard (.original kind))) tapes)
    (activeReplayCfg h (some (.finish kind)) (Function.update tapes 109 [])) (original.reverse.length+1) at cleared
  simp only [tapes,List.length_reverse,activeReplaySetOriginal] at cleared
  have mark : ActiveReplayRun (h := h) (activeReplayCfg h (some (.finish kind)) (activeReplayTapes pending [] archive []))
      (activeReplayCfg h (some (.transfer (.emit kind))) (activeReplayTapes (activeReplayBoundary::pending) [] archive [])) 1 := by
    apply activeReplayTick
    change some (TM2.stepAux (activeReplayProgram h (.finish kind)) activeReplayInitial (activeReplayTapes pending [] archive [])) = _
    rw [activeReplayProgram,TM2.stepAux,activeReplayReadLive,activeReplaySetLive]
    rfl
  let after := activeReplayTapes (activeReplayBoundary::pending) [] archive []
  let part := activeReplayPart (.emit kind)
  have emit := part.runAll (host := activeReplayProgram h) rfl archive after rfl rfl
  change ActiveReplayRun (h := h) (activeReplayCfg h (some (.transfer (.emit kind))) after)
    (activeReplayCfg h none (Function.update (Function.update after 0 ([activeReplayMark kind]++archive.reverse++activeReplayBoundary::pending)) 110 []))
    (archive.length+1) at emit
  simp only [after,List.cons_append,List.nil_append,activeReplaySetLive,activeReplaySetArchive] at emit
  exact activeReplayThen (activeReplayThen cleared mark) emit

private theorem activeReplayGraphVertices {n : ℕ} (G : Arcs (Fin n)) : n ≤ (steinerForestCanonicalRoundGraphWord G).length := by
  simp only [steinerForestCanonicalRoundGraphWord,List.length_cons,List.length_map,encodeSteinerUnaryGraphHopCodes,
    encodeSteinerUnaryGraphQueryFrame,List.length_append,encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
  omega

private def activeReplayStableSize {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (future : List (Fin n × Fin n)) : ℕ :=
  (steinerForestCanonicalRoundGraphWord graph.toFinset).length+
    (steinerForestOriginalScheduledRoundContext h graph past tape).length+
    (future.flatMap steinerForestOriginalRoundArrivalWord).length+3

private theorem activeReplayStableSize_next {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) :
    activeReplayStableSize h graph (past++[demand]) tape future = activeReplayStableSize h graph past tape (demand::future) := by
  simp only [activeReplayStableSize,steinerForestOriginalRoundContext_append_length,List.flatMap_cons,List.length_append]
  omega

private theorem activeReplayFrameLength {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    (encodeSteinerForestOriginalReplayStep h graph past tape prior future).length =
      activeReplayStableSize h graph past tape future+(steinerForestCanonicalRoundGraphWord prior).length := by
  change (encodeSteinerForestRoundAdvance graph.toFinset prior
    (steinerForestOriginalScheduledRoundContext h graph past tape++activeReplayBoundary::
      future.flatMap steinerForestOriginalRoundArrivalWord)).length = _
  simp only [encodeSteinerForestRoundAdvance,activeReplayStableSize,List.length_append,List.length_cons]
  omega

private theorem activeReplayRequestCount {n : ℕ} (future : List (Fin n × Fin n)) :
    future.length ≤ (future.flatMap steinerForestOriginalRoundArrivalWord).length := by
  induction future with
  | nil => rfl
  | cons demand future ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append,steinerForestOriginalRoundArrivalWord_length]
    omega

private noncomputable def activeReplayGraphBound : Polynomial ℕ := Polynomial.X+Polynomial.C 2+Polynomial.C 2*Polynomial.X^3
private noncomputable def activeReplayFrameBound : Polynomial ℕ := Polynomial.X+activeReplayGraphBound
private noncomputable def activeReplayWorkBound (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestOriginalReplayStepClock h).comp activeReplayFrameBound
private noncomputable def activeReplayFeedbackBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C 1+activeReplayFrameBound+
    Polynomial.C (steinerFinTM2PushBound (ActiveReplayStep h))*activeReplayWorkBound h
private noncomputable def activeReplayRoundBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 4*activeReplayFrameBound+Polynomial.C 5+activeReplayWorkBound h+
    Polynomial.C 2*Polynomial.X+Polynomial.C 3+Polynomial.C 4*activeReplayFeedbackBound h+
    activeReplayGraphBound+Polynomial.C 2

/-- A per-arrival polynomial plus the cost of writing the chronological graph trace. -/
noncomputable def steinerUnaryForestOriginalActiveReplayClock (h : ℕ) : Polynomial ℕ :=
  (Polynomial.X+Polynomial.C 1)*activeReplayRoundBound h+
    Polynomial.X*(activeReplayGraphBound+Polynomial.C 1)+Polynomial.C 2*Polynomial.X+Polynomial.C 4

private theorem activeReplayGraphFits {n X : ℕ} (G : Arcs (Fin n)) (fits : n ≤ X) :
    (steinerForestCanonicalRoundGraphWord G).length ≤ activeReplayGraphBound.eval X := by
  have size := steinerForestCanonicalRoundGraphWord_length_le G
  have power := Nat.pow_le_pow_left fits 3
  simp only [activeReplayGraphBound,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow]
  omega

private theorem activeReplayFrameFits {n X : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) (budget : activeReplayStableSize h graph past tape future ≤ X) :
    (encodeSteinerForestOriginalReplayStep h graph past tape prior future).length ≤ activeReplayFrameBound.eval X := by
  have original := activeReplayGraphVertices graph.toFinset
  have originalFits : (steinerForestCanonicalRoundGraphWord graph.toFinset).length ≤ X := by
    simp only [activeReplayStableSize] at budget
    omega
  have priorFits := activeReplayGraphFits prior (original.trans originalFits)
  rw [activeReplayFrameLength]
  simp only [activeReplayFrameBound,Polynomial.eval_add,Polynomial.eval_X]
  omega

private theorem activeReplayMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private theorem activeReplayRoundBudget (h X : ℕ) (G live reply : ActiveReplayWord) (purchaseSize : ℕ)
    (originalFits : G.length ≤ X) (frameFits : live.length ≤ activeReplayFrameBound.eval X)
    (purchasesFit : purchaseSize ≤ activeReplayGraphBound.eval X)
    (worker : TM2OutputsInTime (ActiveReplayStep h) live (some reply)
      ((steinerUnaryForestOriginalReplayStepClock h).eval live.length)) :
    (3*live.length+4)+((steinerUnaryForestOriginalReplayStepClock h).eval live.length+(1+(2*G.length+2))+
      steinerUnaryForestOriginalReplayFeedbackClock.eval (G++activeReplayBoundary::reply).length)+1+(purchaseSize+1) ≤
        (activeReplayRoundBound h).eval X := by
  have workFits : (steinerUnaryForestOriginalReplayStepClock h).eval live.length ≤ (activeReplayWorkBound h).eval X := by
    simp only [activeReplayWorkBound,Polynomial.eval_comp]
    exact activeReplayMonotone _ frameFits
  have data := steinerFinTM2OutputLength_le (ActiveReplayStep h) worker
  have replyFits : reply.length ≤ activeReplayFrameBound.eval X+
      steinerFinTM2PushBound (ActiveReplayStep h)*(activeReplayWorkBound h).eval X :=
    data.trans (Nat.add_le_add frameFits (Nat.mul_le_mul_left _ workFits))
  have feedbackFits : (G++activeReplayBoundary::reply).length ≤ (activeReplayFeedbackBound h).eval X := by
    simp only [List.length_append,List.length_cons,activeReplayFeedbackBound,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X]
    omega
  have clock : steinerUnaryForestOriginalReplayFeedbackClock.eval (G++activeReplayBoundary::reply).length ≤
      4*(activeReplayFeedbackBound h).eval X := by
    simp only [steinerUnaryForestOriginalReplayFeedbackClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  simp only [activeReplayRoundBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem activeReplayEmptyBudget (h X : ℕ) (ready : ActiveReplayWord) (fits : ready.length ≤ activeReplayFrameBound.eval X) :
    (3*ready.length+4)+(ready.length+1) ≤ (activeReplayRoundBound h).eval X := by
  simp only [activeReplayRoundBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem activeReplayPurchasesBound {n X : ℕ} (graphs : List (Arcs (Fin n))) (fits : n ≤ X) :
    (activeReplayPurchases graphs).length ≤ (activeReplayGraphBound.eval X+1)*graphs.length := by
  induction graphs with
  | nil => simp [activeReplayPurchases]
  | cons graph rest ih =>
    have current := activeReplayGraphFits graph fits
    simp only [activeReplayPurchases,List.flatMap_cons,List.length_append,List.length_nil,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

private def activeReplayWithin {h : ℕ} {a b : (ActiveReplayHost h).Cfg} {x y : ℕ} (run : ActiveReplayRun (h := h) a b x)
    (fit : x ≤ y) : ActiveReplayRun (h := h) a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fit⟩

private theorem activeReplayArchiveCons {n : ℕ} (graph : Arcs (Fin n)) (graphs : List (Arcs (Fin n))) (archive : ActiveReplayWord) :
    (activeReplayPurchases (graph::graphs)).reverse++archive =
      (activeReplayPurchases graphs).reverse++activeReplayBoundary::((steinerForestCanonicalRoundGraphWord graph).reverse++archive) := by
  simp only [activeReplayPurchases,List.flatMap_cons,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.nil_append,List.cons_append]

set_option maxHeartbeats 1600000 in
private noncomputable def activeReplayDecodedOne {n : ℕ} (h X : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) (archive : ActiveReplayWord)
    (budget : activeReplayStableSize h graph past tape (demand::future) ≤ X)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : steinerForestOriginalReplaySeed h graph tape = some decoded) :
    let original := steinerForestCanonicalRoundGraphWord graph.toFinset
    let live := encodeSteinerForestOriginalReplayStep h graph past tape prior (demand::future)
    let state := earlyPersistentRoundStep graph.toFinset h (past++[demand]) decoded.1.1 (false,prior)
    let next := if state.1 then future.flatMap steinerForestOriginalRoundArrivalWord
      else encodeSteinerForestOriginalReplayStep h graph (past++[demand]) tape state.2 future
    let label := if state.1 then .discard (.original (.decided true)) else .copyReady
    let bought := activeReplayBoundary::((steinerForestCanonicalRoundGraphWord state.2).reverse++archive)
    ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes live original.reverse archive []))
      (activeReplayCfg h (some label) (activeReplayTapes next original.reverse bought [])) ((activeReplayRoundBound h).eval X) := by
  intro original live state next label bought
  let reply := steinerForestOriginalReplayStepAnswer h graph past tape prior demand future
  let pending := future.flatMap steinerForestOriginalRoundArrivalWord
  let context := steinerForestOriginalScheduledRoundContext h graph (past++[demand]) tape
  let current := steinerForestCanonicalRoundGraphWord state.2
  let framed := original++activeReplayBoundary::reply
  let returned := if state.1 then steinerForestOriginalReplayFeedbackMiss state.2 pending
    else steinerForestOriginalReplayFeedbackActive graph.toFinset state.2 context pending
  have worker : TM2OutputsInTime (ActiveReplayStep h) live (some reply) ((steinerUnaryForestOriginalReplayStepClock h).eval live.length) :=
    steinerUnaryForestOriginalReplayStepMachine_run h graph past tape prior demand future
  have feedback : TM2OutputsInTime ActiveReplayFeedback framed (some returned)
      (steinerUnaryForestOriginalReplayFeedbackClock.eval framed.length) :=
    steinerUnaryForestOriginalReplayFeedbackMachine_run_decoded h graph past tape prior demand future enough read
  have check : activeReplayNonempty (activeReplayRegister live.reverse.head?) = true :=
    activeReplayReadyTest h graph past tape prior (demand::future)
  have ready := activeReplayCheckReady h live original.reverse archive true check
  have work := activeReplayWork h original reply worker feedback archive
  have originalFits : original.length ≤ X := by
    simp only [activeReplayStableSize] at budget
    change (steinerForestCanonicalRoundGraphWord graph.toFinset).length ≤ X
    omega
  have frameFits := activeReplayFrameFits h graph past tape prior (demand::future) budget
  have graphFits : current.length ≤ activeReplayGraphBound.eval X :=
    activeReplayGraphFits state.2 ((activeReplayGraphVertices graph.toFinset).trans originalFits)
  have clock := activeReplayRoundBudget h X original live reply current.length originalFits frameFits graphFits worker
  by_cases permanent : state.1 = true
  · have output : returned = activeReplayMark (.decided true)::(current++activeReplayBoundary::pending) := by
      simp only [returned,ite_eq_left permanent]
      rfl
    rw [output] at work
    have inspect := activeReplayInspectDecided h true (current++activeReplayBoundary::pending) original.reverse archive
    have collect := activeReplayCollect h true current pending original.reverse archive (activeReplayGraphSafe state.2)
    have run := activeReplayThen (activeReplayThen (activeReplayThen ready work) inspect) collect
    simpa only [label,next,bought,current,pending,ite_eq_left permanent,ite_true] using activeReplayWithin run clock
  · let packet := encodeSteinerForestOriginalReplayStep h graph (past++[demand]) tape state.2 future
    have output : returned = activeReplayMark (.decided false)::(current++activeReplayBoundary::packet) := by
      simp only [returned,ite_eq_right permanent]
      rfl
    rw [output] at work
    have inspect := activeReplayInspectDecided h false (current++activeReplayBoundary::packet) original.reverse archive
    have collect := activeReplayCollect h false current packet original.reverse archive (activeReplayGraphSafe state.2)
    have run := activeReplayThen (activeReplayThen (activeReplayThen ready work) inspect) collect
    simpa only [label,next,bought,current,packet,ite_eq_right permanent,Bool.false_eq_true,ite_false] using activeReplayWithin run clock

private noncomputable def activeReplayStopEmpty {n : ℕ} (h X : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (archive : ActiveReplayWord) (budget : activeReplayStableSize h graph past tape [] ≤ X) :
    let original := steinerForestCanonicalRoundGraphWord graph.toFinset
    let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior []
    ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes ready original.reverse archive []))
      (activeReplayCfg h (some (.discard (.original .finished))) (activeReplayTapes [] original.reverse archive []))
      ((activeReplayRoundBound h).eval X) := by
  intro original ready
  have check : activeReplayNonempty (activeReplayRegister ready.reverse.head?) = false := activeReplayReadyTest h graph past tape prior []
  have run := activeReplayThen (activeReplayCheckReady h ready original.reverse archive false check)
    (activeReplayEmpty h ready original.reverse archive)
  exact activeReplayWithin run (activeReplayEmptyBudget h X ready (activeReplayFrameFits h graph past tape prior [] budget))

set_option maxHeartbeats 1600000 in
private noncomputable def activeReplayDecodedLoop {n : ℕ} (h X : ℕ) (graph : List (Fin n × Fin n)) (tape : List Bool)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded} (read : steinerForestOriginalReplaySeed h graph tape = some decoded)
    (past : List (Fin n × Fin n)) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) (archive : ActiveReplayWord)
    (budget : activeReplayStableSize h graph past tape future ≤ X) :
    let original := steinerForestCanonicalRoundGraphWord graph.toFinset
    let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior future
    let out := earlyPersistentRoundReplayUntilMiss graph.toFinset h decoded.1.1 past prior future
    ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes ready original.reverse archive []))
      (activeReplayCfg h (some (.discard (.original (activeReplayStop out.missed))))
        (activeReplayTapes (out.pending.flatMap steinerForestOriginalRoundArrivalWord) original.reverse
          ((activeReplayPurchases out.purchases).reverse++archive) []))
      ((future.length+1)*(activeReplayRoundBound h).eval X) := by
  induction future generalizing past prior archive with
  | nil =>
    simpa only [earlyPersistentRoundReplayUntilMiss,activeReplayStop,ite_false,Bool.false_eq_true,activeReplayPurchases,
      List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,Nat.one_mul] using
      activeReplayStopEmpty h X graph past tape prior archive budget
  | cons demand future ih =>
    let state := earlyPersistentRoundStep graph.toFinset h (past++[demand]) decoded.1.1 (false,prior)
    let bought := activeReplayBoundary::((steinerForestCanonicalRoundGraphWord state.2).reverse++archive)
    let later := earlyPersistentRoundReplayUntilMiss graph.toFinset h decoded.1.1 (past++[demand]) state.2 future
    have round := activeReplayDecodedOne h X graph past tape prior demand future archive budget enough read
    by_cases permanent : state.1 = true
    · dsimp only [state] at permanent
      dsimp only [earlyPersistentRoundReplayUntilMiss]
      simp only [ite_eq_left permanent,activeReplayStop,ite_true]
      rw [activeReplayArchiveCons]
      simp only [activeReplayPurchases,List.flatMap_nil,List.reverse_nil,List.nil_append]
      have scale : (activeReplayRoundBound h).eval X ≤ ((demand::future).length+1)*(activeReplayRoundBound h).eval X := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((activeReplayRoundBound h).eval X)
          (show 1 ≤ (demand::future).length+1 by omega)
      apply activeReplayWithin _ scale
      simpa only [permanent,ite_true,state,bought] using round
    · have restBudget : activeReplayStableSize h graph (past++[demand]) tape future ≤ X := by
        rwa [activeReplayStableSize_next]
      have laterRun := ih (past++[demand]) state.2 bought restBudget
      dsimp only [state] at permanent
      simp only [ite_eq_right permanent] at round
      have whole := activeReplayThen round laterRun
      dsimp only [earlyPersistentRoundReplayUntilMiss]
      simp only [ite_eq_right permanent,activeReplayArchiveCons]
      have time : (activeReplayRoundBound h).eval X+(future.length+1)*(activeReplayRoundBound h).eval X =
          (((demand::future).length+1)*(activeReplayRoundBound h).eval X) := by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      simpa only [state,bought,later,time] using whole

private theorem activeReplayInitialBudget {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    activeReplayStableSize h graph past tape future ≤ (encodeSteinerForestOriginalActiveReplay h graph past tape prior future).length := by
  simp only [encodeSteinerForestOriginalActiveReplay,encodeSteinerForestOriginalReplayFeedback,List.length_append,List.length_cons,
    activeReplayFrameLength]
  omega

set_option maxHeartbeats 1300000 in
private noncomputable def activeReplayCompose {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) (reason : SteinerForestScheduledTierOutcome)
    (purchases : List (Arcs (Fin n))) (pending : List (Fin n × Fin n)) (count : purchases.length ≤ future.length)
    (loop :
      let X := (encodeSteinerForestOriginalActiveReplay h graph past tape prior future).length
      let original := steinerForestCanonicalRoundGraphWord graph.toFinset
      let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior future
      ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes ready original.reverse [] []))
        (activeReplayCfg h (some (.discard (.original reason)))
          (activeReplayTapes (pending.flatMap steinerForestOriginalRoundArrivalWord) original.reverse (activeReplayPurchases purchases).reverse []))
        ((future.length+1)*(activeReplayRoundBound h).eval X)) :
    let input := encodeSteinerForestOriginalActiveReplay h graph past tape prior future
    let output := steinerForestOriginalActiveReplayAnswer reason purchases pending
    TM2OutputsInTime (ActiveReplayHost h) input (some output) ((steinerUnaryForestOriginalActiveReplayClock h).eval input.length) := by
  intro input output
  let X := input.length
  let original := steinerForestCanonicalRoundGraphWord graph.toFinset
  let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior future
  let archive := activeReplayPurchases purchases
  have budget := activeReplayInitialBudget h graph past tape prior future
  have futureFits : (future.flatMap steinerForestOriginalRoundArrivalWord).length ≤ X := by
    simp only [activeReplayStableSize] at budget
    change _ ≤ (encodeSteinerForestOriginalActiveReplay h graph past tape prior future).length
    omega
  have originalFits : original.length ≤ X := by
    simp only [X,input,encodeSteinerForestOriginalActiveReplay,encodeSteinerForestOriginalReplayFeedback,
      original,List.length_append,List.length_cons]
    omega
  have numFits := (activeReplayRequestCount future).trans futureFits
  have archiveFits : archive.length ≤ X*(activeReplayGraphBound.eval X+1) := by
    have fit := activeReplayPurchasesBound purchases ((activeReplayGraphVertices graph.toFinset).trans originalFits)
    calc
      archive.length ≤ (activeReplayGraphBound.eval X+1)*purchases.length := fit
      _ ≤ (activeReplayGraphBound.eval X+1)*X := Nat.mul_le_mul_left _ (count.trans numFits)
      _ = _ := Nat.mul_comm ..
  have stepsFit : (future.length+1)*(activeReplayRoundBound h).eval X ≤ (X+1)*(activeReplayRoundBound h).eval X :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right numFits 1)
  have start := activeReplayArchiveOriginal h original ready (activeReplayGraphSafe graph.toFinset)
  have finish := activeReplayFinish h reason (pending.flatMap steinerForestOriginalRoundArrivalWord) original archive.reverse
  rw [List.reverse_reverse,List.length_reverse] at finish
  have run := activeReplayThen (activeReplayThen start loop) finish
  rw [activeReplaySingleton,activeReplaySingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+1+((future.length+1)*(activeReplayRoundBound h).eval X)+
      (original.length+1+1+(archive.length+1)) ≤ (steinerUnaryForestOriginalActiveReplayClock h).eval X
  simp only [steinerUnaryForestOriginalActiveReplayClock,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  omega

/-- On a complete decode, the native loop stops at the first miss and returns its exact purchases and pending suffix. -/
noncomputable def steinerUnaryForestOriginalActiveReplayMachine_run_decoded {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n))
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded} (read : steinerForestOriginalReplaySeed h graph tape = some decoded) :
    let input := encodeSteinerForestOriginalActiveReplay h graph past tape prior future
    let out := earlyPersistentRoundReplayUntilMiss graph.toFinset h decoded.1.1 past prior future
    let output := steinerForestOriginalActiveReplayAnswer (activeReplayStop out.missed) out.purchases out.pending
    TM2OutputsInTime (ActiveReplayHost h) input (some output) ((steinerUnaryForestOriginalActiveReplayClock h).eval input.length) := by
  intro input out output
  have count' := (earlyPersistentRoundReplayUntilMiss_pending graph.toFinset h decoded.1.1 past prior future).2
  change out.purchases.length+out.pending.length = future.length at count'
  have count : out.purchases.length ≤ future.length := by omega
  have loop := activeReplayDecodedLoop h input.length graph tape enough read past prior future []
    (activeReplayInitialBudget h graph past tape prior future)
  simp only [List.append_nil] at loop
  exact activeReplayCompose h graph past tape prior future (activeReplayStop out.missed) out.purchases out.pending count loop

set_option maxHeartbeats 1200000 in
private noncomputable def activeReplayExhaustedLoop {n : ℕ} (h X : ℕ) (graph past : List (Fin n × Fin n)) (tape : List Bool)
    (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) (sampling : Bool)
    (budget : activeReplayStableSize h graph past tape (demand::future) ≤ X)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    let original := steinerForestCanonicalRoundGraphWord graph.toFinset
    let ready := encodeSteinerForestOriginalReplayStep h graph past tape prior (demand::future)
    ActiveReplayRun (h := h) (activeReplayCfg h (some .copyReady) (activeReplayTapes ready original.reverse [] []))
      (activeReplayCfg h (some (.discard (.original (activeReplayShort sampling))))
        (activeReplayTapes ((demand::future).flatMap steinerForestOriginalRoundArrivalWord) original.reverse [] []))
      (((demand::future).length+1)*(activeReplayRoundBound h).eval X) := by
  intro original ready
  let reply := steinerForestOriginalReplayStepAnswer h graph past tape prior demand future
  let pending := future.flatMap steinerForestOriginalRoundArrivalWord
  let demandWord := steinerForestOriginalRoundArrivalWord demand
  let framed := original++activeReplayBoundary::reply
  let response := steinerForestOriginalReplayFeedbackShort sampling demandWord pending
  have worker : TM2OutputsInTime (ActiveReplayStep h) ready (some reply) ((steinerUnaryForestOriginalReplayStepClock h).eval ready.length) :=
    steinerUnaryForestOriginalReplayStepMachine_run h graph past tape prior demand future
  have feedback : TM2OutputsInTime ActiveReplayFeedback framed (some response) (steinerUnaryForestOriginalReplayFeedbackClock.eval framed.length) :=
    steinerUnaryForestOriginalReplayFeedbackMachine_run_exhausted h graph past tape prior demand future sampling short
  have check : activeReplayNonempty (activeReplayRegister ready.reverse.head?) = true :=
    activeReplayReadyTest h graph past tape prior (demand::future)
  have start := activeReplayCheckReady h ready original.reverse [] true check
  have work := activeReplayWork h original reply worker feedback []
  have frame : response = activeReplayMark (activeReplayShort sampling)::(demandWord++pending) := rfl
  rw [frame] at work
  have classify := activeReplayInspectShort h sampling (demandWord++pending) original.reverse []
  have run := activeReplayThen (activeReplayThen start work) classify
  have originalFits : original.length ≤ X := by
    simp only [activeReplayStableSize] at budget
    change (steinerForestCanonicalRoundGraphWord graph.toFinset).length ≤ X
    omega
  have fits := activeReplayFrameFits h graph past tape prior (demand::future) budget
  have time := activeReplayRoundBudget h X original ready reply 0 originalFits fits (Nat.zero_le _) worker
  have scale : (activeReplayRoundBound h).eval X ≤ ((demand::future).length+1)*(activeReplayRoundBound h).eval X := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((activeReplayRoundBound h).eval X)
      (show 1 ≤ (demand::future).length+1 by omega)
  refine activeReplayWithin run (Nat.le_trans ?_ scale)
  change 3*ready.length+4+((steinerUnaryForestOriginalReplayStepClock h).eval ready.length+(1+(2*original.length+2))+
    steinerUnaryForestOriginalReplayFeedbackClock.eval framed.length)+1 ≤ (activeReplayRoundBound h).eval X
  exact (Nat.le_add_right _ 1).trans time

/-- On either kind of seed exhaustion, the native loop leaves every pending request untreated. -/
noncomputable def steinerUnaryForestOriginalActiveReplayMachine_run_exhausted {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) (sampling : Bool)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    let input := encodeSteinerForestOriginalActiveReplay h graph past tape prior (demand::future)
    let output := steinerForestOriginalActiveReplayAnswer (activeReplayShort sampling) [] (demand::future)
    TM2OutputsInTime (ActiveReplayHost h) input (some output) ((steinerUnaryForestOriginalActiveReplayClock h).eval input.length) := by
  intro input output
  exact activeReplayCompose h graph past tape prior (demand::future) (activeReplayShort sampling) [] (demand::future) (Nat.zero_le _)
    (activeReplayExhaustedLoop h input.length graph past tape prior demand future sampling
      (activeReplayInitialBudget h graph past tape prior (demand::future)) short)

/-- The empty pending stream halts before sampling anything from the tape. -/
noncomputable def steinerUnaryForestOriginalActiveReplayMachine_run_empty {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) :
    let input := encodeSteinerForestOriginalActiveReplay h graph past tape prior []
    let output := steinerForestOriginalActiveReplayAnswer (n := n) .finished [] []
    TM2OutputsInTime (ActiveReplayHost h) input (some output) ((steinerUnaryForestOriginalActiveReplayClock h).eval input.length) := by
  intro input output
  apply activeReplayCompose h graph past tape prior [] .finished [] [] (Nat.zero_le _)
  simpa only [input,activeReplayPurchases,List.flatMap_nil,List.reverse_nil,List.length_nil,Nat.zero_add,Nat.one_mul] using
    activeReplayStopEmpty h input.length graph past tape prior []
    (activeReplayInitialBudget h graph past tape prior [])

/-- The entire active replay returns exact purchases and untouched requests for any finite tape. -/
noncomputable def steinerForestOriginalActiveReplayFiniteAnswer {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) : List (Fin n × Fin n) → List SteinerForestScheduledLegEndpointSymbol
  | [] => steinerForestOriginalActiveReplayAnswer (n := n) .finished [] []
  | demand::future =>
    if tape.length < steinerBitBudget graph.toFinset h then steinerForestOriginalActiveReplayAnswer .sampleShort [] (demand::future)
    else match steinerForestOriginalReplaySeed h graph tape with
      | none => steinerForestOriginalActiveReplayAnswer .decodeShort [] (demand::future)
      | some decoded =>
        let out := earlyPersistentRoundReplayUntilMiss graph.toFinset h decoded.1.1 past prior (demand::future)
        steinerForestOriginalActiveReplayAnswer (activeReplayStop out.missed) out.purchases out.pending

/-- The native loop handles every finite tape and every pending chronological stream. -/
noncomputable def steinerUnaryForestOriginalActiveReplayMachine_run {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    let input := encodeSteinerForestOriginalActiveReplay h graph past tape prior future
    let output := steinerForestOriginalActiveReplayFiniteAnswer h graph past tape prior future
    TM2OutputsInTime (ActiveReplayHost h) input (some output) ((steinerUnaryForestOriginalActiveReplayClock h).eval input.length) := by
  cases future with
  | nil => exact steinerUnaryForestOriginalActiveReplayMachine_run_empty h graph past tape prior
  | cons demand future =>
    dsimp only [steinerForestOriginalActiveReplayFiniteAnswer]
    by_cases tooShort : tape.length < steinerBitBudget graph.toFinset h
    · rw [ite_eq_left tooShort]
      exact steinerUnaryForestOriginalActiveReplayMachine_run_exhausted h graph past tape prior demand future true tooShort
    · rw [ite_eq_right tooShort]
      have enough := Nat.le_of_not_gt tooShort
      cases read : steinerForestOriginalReplaySeed h graph tape with
      | none => exact steinerUnaryForestOriginalActiveReplayMachine_run_exhausted h graph past tape prior demand future false ⟨enough,read⟩
      | some decoded => exact steinerUnaryForestOriginalActiveReplayMachine_run_decoded h graph past tape prior (demand::future) enough read

end OnlineReachabilityPreservers
