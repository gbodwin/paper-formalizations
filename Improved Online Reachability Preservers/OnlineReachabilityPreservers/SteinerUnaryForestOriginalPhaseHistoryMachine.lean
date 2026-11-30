import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRequestPhaseMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Keep the newest-first history and emit the one accepted arrival for the selected phase. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalPhaseHistorySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalPhaseHistoryWord := List OriginalPhaseHistorySymbol
private abbrev OriginalPhaseHistoryFrame := steinerUnaryForestOriginalArrivalFrameMachine

private def originalPhaseHistoryBoundary : OriginalPhaseHistorySymbol := Sum.inl ()
private def originalPhaseHistoryFuel (remaining : ℕ) (suffix : OriginalPhaseHistoryWord) : OriginalPhaseHistoryWord :=
  (encodeSteinerOriginalDemandPhase false remaining suffix).tail
private def originalPhaseHistoryRows {n : ℕ} (requests : List (Fin n × Fin n)) : OriginalPhaseHistoryWord :=
  requests.flatMap steinerForestOriginalRoundArrivalWord

/-- A first occurrence is emitted once for the early or late routine. -/
def steinerForestOriginalPhaseAccepted {n : ℕ} (phase : SteinerOriginalDemandPhase) (demand : Fin n × Fin n) :
    List (Fin n × Fin n) :=
  if phase = .ignored then [] else [demand]

/-- The native membership test reads the history in newest-first row order. -/
def steinerForestOriginalPhaseHistorySeen {n : ℕ} (phase : SteinerOriginalDemandPhase)
    (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  steinerForestOriginalPhaseAccepted phase demand++seen

/-- The history update gives the exact reverse first-occurrence trace. -/
theorem steinerForestOriginalPhaseHistorySeen_trace {n : ℕ} (demand : Fin n × Fin n) (past : List (Fin n × Fin n))
    (remaining : ℕ) :
    let old := distinctNonselfTrace past
    let phase := (steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand old.reverse) remaining).1
    steinerForestOriginalPhaseHistorySeen phase demand old.reverse = (distinctNonselfTrace (past++[demand])).reverse := by
  intro old phase
  have freshness : steinerForestOriginalDemandFresh demand old.reverse = steinerForestOriginalDemandFresh demand old := by
    simp [steinerForestOriginalDemandFresh]
  have next := steinerForestOriginalDemandFresh_append demand past
  change distinctNonselfTrace (past++[demand]) =
    if steinerForestOriginalDemandFresh demand old then old++[demand] else old at next
  simp only [phase,freshness,next]
  cases steinerForestOriginalDemandFresh demand old <;> cases remaining <;>
    simp [steinerOriginalDemandPhaseStep,steinerForestOriginalPhaseHistorySeen,steinerForestOriginalPhaseAccepted,List.reverse_append]

/-- Receive the exact phase reply from the native request classifier. -/
def encodeSteinerForestOriginalPhaseHistory {n : ℕ} (phase : SteinerOriginalDemandPhase) (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerOriginalDemandPhaseFlag phase::encodeSteinerForestOriginalRequestPhase demand seen remaining suffix

/-- Give the accepted request, followed by the updated history and unmodified quota and suffix. -/
def steinerForestOriginalPhaseHistoryAnswer {n : ℕ} (phase : SteinerOriginalDemandPhase) (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerOriginalDemandPhaseFlag phase::(originalPhaseHistoryRows (steinerForestOriginalPhaseAccepted phase demand)++
    originalPhaseHistoryBoundary::(originalPhaseHistoryRows (steinerForestOriginalPhaseHistorySeen phase demand seen)++
      originalPhaseHistoryBoundary::originalPhaseHistoryFuel remaining suffix))

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalPhaseHistorySymbol := OriginalPhaseHistoryFrame.Γk₀Fin
private instance : Fintype OriginalPhaseHistoryFrame.Λ := OriginalPhaseHistoryFrame.ΛFin
private instance : Fintype OriginalPhaseHistoryFrame.σ := OriginalPhaseHistoryFrame.σFin
private instance : Fintype SteinerOriginalDemandPhase where
  elems := {.ignored,.early,.late}
  complete phase := by cases phase <;> decide

private inductive OriginalPhaseHistoryMove where
  | save (phase : SteinerOriginalDemandPhase) | emit (phase : SteinerOriginalDemandPhase)
  deriving Fintype
private inductive OriginalPhaseHistoryLabel where
  | read
  | arrival (phase : SteinerOriginalDemandPhase) (state : OriginalPhaseHistoryFrame.Λ)
  | skip | move (part : OriginalPhaseHistoryMove)
  | copy (phase : SteinerOriginalDemandPhase) | restore (phase : SteinerOriginalDemandPhase)
  | mark (phase : SteinerOriginalDemandPhase)
  deriving Fintype

private abbrev OriginalPhaseHistoryRegister := Option OriginalPhaseHistorySymbol × OriginalPhaseHistoryFrame.σ
private abbrev OriginalPhaseHistoryCode :=
  StackMachineTag.Program (Fin 4) OriginalPhaseHistorySymbol OriginalPhaseHistoryLabel OriginalPhaseHistoryRegister

private def originalPhaseHistoryRegister (value : Option OriginalPhaseHistorySymbol) : OriginalPhaseHistoryRegister :=
  (value,OriginalPhaseHistoryFrame.initialState)
private def originalPhaseHistoryInitial := originalPhaseHistoryRegister none
private def originalPhaseHistoryFrameSlots : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def originalPhaseHistoryFrameEntry (phase : SteinerOriginalDemandPhase) : OriginalPhaseHistoryLabel :=
  .arrival phase OriginalPhaseHistoryFrame.main
private def originalPhaseHistoryFrameExit (phase : SteinerOriginalDemandPhase) : OriginalPhaseHistoryLabel :=
  if phase = .ignored then .skip else .move (.save phase)

private def originalPhaseHistoryFrameTag (phase : SteinerOriginalDemandPhase) :
    StackMachineTag OriginalPhaseHistorySymbol OriginalPhaseHistorySymbol OriginalPhaseHistoryFrame.Λ OriginalPhaseHistoryLabel
      OriginalPhaseHistoryFrame.σ OriginalPhaseHistoryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .arrival phase
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalPhaseHistoryMove (source destination : Fin 4) (apart : source ≠ destination)
    (delimiter : Option OriginalPhaseHistorySymbol) (insert : OriginalPhaseHistoryWord) (part : OriginalPhaseHistoryMove)
    (after : Option OriginalPhaseHistoryLabel) :
    StackPrefixMove (Fin 4) OriginalPhaseHistorySymbol OriginalPhaseHistoryLabel OriginalPhaseHistoryRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := originalPhaseHistoryInitial
  record := originalPhaseHistoryRegister
  read := Prod.fst
  read_record _ := rfl

private def originalPhaseHistoryMovePart : OriginalPhaseHistoryMove →
    StackPrefixMove (Fin 4) OriginalPhaseHistorySymbol OriginalPhaseHistoryLabel OriginalPhaseHistoryRegister
  | .save phase => originalPhaseHistoryMove 0 2 (by decide) (some originalPhaseHistoryBoundary) []
      (.save phase) (some (.copy phase))
  | .emit phase => originalPhaseHistoryMove 2 0 (by decide) none [steinerOriginalDemandPhaseFlag phase] (.emit phase) none

private def originalPhaseHistoryCopy (phase : SteinerOriginalDemandPhase) :
    StackWordCopy (Fin 4) OriginalPhaseHistorySymbol OriginalPhaseHistoryLabel OriginalPhaseHistoryRegister where
  source := 2
  scratch := 3
  destination := 0
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy phase
  restore := .restore phase
  after := some (.mark phase)
  initial := originalPhaseHistoryInitial
  record := originalPhaseHistoryRegister
  read := Prod.fst
  read_record _ := rfl

private def originalPhaseHistoryNext (state : OriginalPhaseHistoryLabel) : OriginalPhaseHistoryCode :=
  load (fun _ => originalPhaseHistoryInitial) (goto fun _ => state)

private def originalPhaseHistoryProgram : OriginalPhaseHistoryLabel → OriginalPhaseHistoryCode
  | .read => pop 0 (fun _ => originalPhaseHistoryRegister) <|
      branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .early)))
        (originalPhaseHistoryNext (originalPhaseHistoryFrameEntry .early)) <|
        branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .late)))
          (originalPhaseHistoryNext (originalPhaseHistoryFrameEntry .late))
          (originalPhaseHistoryNext (originalPhaseHistoryFrameEntry .ignored))
  | .arrival phase state => StackIndexEmbedding.statement originalPhaseHistoryFrameSlots
      ((originalPhaseHistoryFrameTag phase).returningStatement (originalPhaseHistoryFrameExit phase) (OriginalPhaseHistoryFrame.m state))
  | .skip => pop 0 (fun _ => originalPhaseHistoryRegister) <|
      branch (fun r => decide (r.1 = some originalPhaseHistoryBoundary))
        (push 0 (fun _ => originalPhaseHistoryBoundary) <|
          push 0 (fun _ => steinerOriginalDemandPhaseFlag .ignored) (load (fun _ => originalPhaseHistoryInitial) halt))
        (originalPhaseHistoryNext .skip)
  | .move part => (originalPhaseHistoryMovePart part).code
  | .copy phase => (originalPhaseHistoryCopy phase).scanCode
  | .restore phase => (originalPhaseHistoryCopy phase).restorePart.code
  | .mark phase => push 0 (fun _ => originalPhaseHistoryBoundary) (originalPhaseHistoryNext (.move (.emit phase)))

/-- Emit the accepted request and save its row in the exact updated compact history. -/
abbrev steinerUnaryForestOriginalPhaseHistoryMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalPhaseHistorySymbol
  Λ := OriginalPhaseHistoryLabel
  main := .read
  σ := OriginalPhaseHistoryRegister
  initialState := originalPhaseHistoryInitial
  m := originalPhaseHistoryProgram

private abbrev OriginalPhaseHistoryHost := steinerUnaryForestOriginalPhaseHistoryMachine

private def originalPhaseHistoryTapes (live saved : OriginalPhaseHistoryWord) : Fin 4 → OriginalPhaseHistoryWord :=
  fun slot => if slot = 0 then live else if slot = 2 then saved else []

private def originalPhaseHistoryCfg (state : Option OriginalPhaseHistoryLabel) (live saved : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryHost.Cfg :=
  ⟨state,originalPhaseHistoryInitial,originalPhaseHistoryTapes live saved⟩

private abbrev OriginalPhaseHistoryRun (first last : OriginalPhaseHistoryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalPhaseHistoryHost.step first (some last) ticks

private def originalPhaseHistoryTick {first last : OriginalPhaseHistoryHost.Cfg}
    (step : OriginalPhaseHistoryHost.step first = some last) : OriginalPhaseHistoryRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def originalPhaseHistoryThen {first middle last : OriginalPhaseHistoryHost.Cfg} {x y : ℕ}
    (before : OriginalPhaseHistoryRun first middle x) (after : OriginalPhaseHistoryRun middle last y) :
    OriginalPhaseHistoryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalPhaseHistorySetLive (live saved word : OriginalPhaseHistoryWord) :
    Function.update (originalPhaseHistoryTapes live saved) 0 word = originalPhaseHistoryTapes word saved := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalPhaseHistorySetSaved (live saved word : OriginalPhaseHistoryWord) :
    Function.update (originalPhaseHistoryTapes live saved) 2 word = originalPhaseHistoryTapes live word := by
  funext slot
  fin_cases slot <;> rfl

private def originalPhaseHistoryRead (phase : SteinerOriginalDemandPhase) (word : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some .read) (steinerOriginalDemandPhaseFlag phase::word) [])
      (originalPhaseHistoryCfg (some (originalPhaseHistoryFrameEntry phase)) word []) 1 := by
  cases phase <;> apply originalPhaseHistoryTick <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ originalPhaseHistoryInitial)
    funext slot
    fin_cases slot <;> rfl

private noncomputable def originalPhaseHistoryFrameRun {n : ℕ} (phase : SteinerOriginalDemandPhase) (demand : Fin n × Fin n)
    (following : OriginalPhaseHistoryWord) :
    let word := steinerForestOriginalRoundArrivalWord demand
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some (originalPhaseHistoryFrameEntry phase)) (word++following) [])
      (originalPhaseHistoryCfg (some (originalPhaseHistoryFrameExit phase)) (word++originalPhaseHistoryBoundary::following) [])
      (2*word.length+2) := by
  intro word
  let input := word++following
  let output := word++originalPhaseHistoryBoundary::following
  let extra := originalPhaseHistoryTapes [] []
  have vacant : ∀ k, extra (originalPhaseHistoryFrameSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalPhaseHistoryFrameSlots (originalPhaseHistoryFrameTag phase)
    (originalPhaseHistoryFrameExit phase) extra vacant rfl
    (initList OriginalPhaseHistoryFrame input) 0 input (originalPhaseHistoryFrameEntry phase) originalPhaseHistoryInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalPhaseHistoryFrameSlots (originalPhaseHistoryFrameTag phase)
    (originalPhaseHistoryFrameExit phase) extra vacant rfl
    (haltList OriginalPhaseHistoryFrame output) 0 output (originalPhaseHistoryFrameExit phase) originalPhaseHistoryInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalPhaseHistoryFrameSlots (originalPhaseHistoryFrameTag phase)
    (originalPhaseHistoryFrameExit phase) extra (base := OriginalPhaseHistoryFrame.m) (host := originalPhaseHistoryProgram)
    (fun _ => rfl) (steinerUnaryForestOriginalArrivalFrameMachine_run demand following)
  change OriginalPhaseHistoryRun
    (StackIndexEmbedding.mountedReturn originalPhaseHistoryFrameSlots (originalPhaseHistoryFrameTag phase)
      (originalPhaseHistoryFrameExit phase) extra (initList OriginalPhaseHistoryFrame input))
    (StackIndexEmbedding.mountedReturn originalPhaseHistoryFrameSlots (originalPhaseHistoryFrameTag phase)
      (originalPhaseHistoryFrameExit phase) extra (haltList OriginalPhaseHistoryFrame output)) (2*word.length+2) at run
  rw [start,stop] at run
  simpa only [show originalPhaseHistoryFrameSlots 0 = 0 by rfl,extra,input,output,originalPhaseHistorySetLive,originalPhaseHistoryCfg] using run

private def originalPhaseHistorySkip (word following : OriginalPhaseHistoryWord) (safe : originalPhaseHistoryBoundary ∉ word) :
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some .skip) (word++originalPhaseHistoryBoundary::following) [])
      (originalPhaseHistoryCfg none (steinerOriginalDemandPhaseFlag .ignored::originalPhaseHistoryBoundary::following) [])
      (word.length+1) := by
  induction word with
  | nil =>
    apply originalPhaseHistoryTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none originalPhaseHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  | cons symbol rest ih =>
    let followingWords := rest++originalPhaseHistoryBoundary::following
    have skip : symbol ≠ originalPhaseHistoryBoundary := by
      intro same
      exact safe (List.mem_cons.mpr (Or.inl same.symm))
    have restSafe : originalPhaseHistoryBoundary ∉ rest := fun found => safe (List.mem_cons.mpr (Or.inr found))
    have one : OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some .skip) (symbol::followingWords) [])
        (originalPhaseHistoryCfg (some .skip) followingWords []) 1 := by
      apply originalPhaseHistoryTick
      change some (TM2.stepAux (originalPhaseHistoryProgram .skip) originalPhaseHistoryInitial
        (originalPhaseHistoryTapes (symbol::followingWords) [])) = _
      have live : originalPhaseHistoryTapes (symbol::followingWords) [] 0 = symbol::followingWords := rfl
      simp only [originalPhaseHistoryProgram,TM2.stepAux,live,List.head?_cons,List.tail_cons,originalPhaseHistoryRegister,
        Option.some.injEq,skip,decide_false,Bool.cond_false,originalPhaseHistoryNext,originalPhaseHistorySetLive]
      rfl
    have run := originalPhaseHistoryThen one (ih restSafe)
    simpa only [followingWords,List.cons_append,List.length_cons,
      show 1+(rest.length+1) = rest.length+1+1 by omega] using run

private def originalPhaseHistorySave (phase : SteinerOriginalDemandPhase) (word following : OriginalPhaseHistoryWord)
    (safe : originalPhaseHistoryBoundary ∉ word) :
    OriginalPhaseHistoryRun
      (originalPhaseHistoryCfg (some (.move (.save phase))) (word++originalPhaseHistoryBoundary::following) [])
      (originalPhaseHistoryCfg (some (.copy phase)) following word.reverse) (word.length+1) := by
  let tapes := originalPhaseHistoryTapes (word++originalPhaseHistoryBoundary::following) []
  have accepted (symbol : OriginalPhaseHistorySymbol) (present : symbol ∈ word) :
      (originalPhaseHistoryMovePart (.save phase)).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalPhaseHistoryMovePart,originalPhaseHistoryMove,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have run := (originalPhaseHistoryMovePart (.save phase)).run (host := originalPhaseHistoryProgram)
    rfl word (originalPhaseHistoryBoundary::following) tapes rfl accepted rfl
  change OriginalPhaseHistoryRun
    (originalPhaseHistoryCfg (some (.move (.save phase))) (word++originalPhaseHistoryBoundary::following) [])
    ⟨some (.copy phase),originalPhaseHistoryInitial,
       Function.update (Function.update tapes 2 ([]++word.reverse++[])) 0 following⟩ (word.length+1) at run
  simpa only [originalPhaseHistoryCfg,tapes,List.nil_append,List.append_nil,originalPhaseHistorySetSaved,
    originalPhaseHistorySetLive] using run

private def originalPhaseHistoryCopyRun (phase : SteinerOriginalDemandPhase) (word following : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some (.copy phase)) following word.reverse)
      (originalPhaseHistoryCfg (some (.mark phase)) (word++following) word.reverse) (2*word.length+2) := by
  let tapes := originalPhaseHistoryTapes following word.reverse
  have run := (originalPhaseHistoryCopy phase).run (host := originalPhaseHistoryProgram) rfl rfl word.reverse tapes rfl rfl
  change OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some (.copy phase)) following word.reverse)
    ⟨some (.mark phase),originalPhaseHistoryInitial,Function.update tapes 0 (word.reverse.reverse++following)⟩
    (2*word.reverse.length+2) at run
  simpa only [originalPhaseHistoryCfg,tapes,List.reverse_reverse,List.length_reverse,originalPhaseHistorySetLive] using run

private def originalPhaseHistoryMark (phase : SteinerOriginalDemandPhase) (live saved : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some (.mark phase)) live saved)
      (originalPhaseHistoryCfg (some (.move (.emit phase))) (originalPhaseHistoryBoundary::live) saved) 1 := by
  apply originalPhaseHistoryTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (OriginalPhaseHistoryLabel.move (.emit phase))) originalPhaseHistoryInitial)
  funext slot
  fin_cases slot <;> rfl

private def originalPhaseHistoryEmit (phase : SteinerOriginalDemandPhase) (word following : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryRun
      (originalPhaseHistoryCfg (some (.move (.emit phase))) (originalPhaseHistoryBoundary::following) word.reverse)
      (originalPhaseHistoryCfg none (steinerOriginalDemandPhaseFlag phase::(word++originalPhaseHistoryBoundary::following)) [])
      (word.length+1) := by
  let tapes := originalPhaseHistoryTapes (originalPhaseHistoryBoundary::following) word.reverse
  have run := (originalPhaseHistoryMovePart (.emit phase)).runAll (host := originalPhaseHistoryProgram) rfl word.reverse tapes rfl rfl
  change OriginalPhaseHistoryRun
    (originalPhaseHistoryCfg (some (.move (.emit phase))) (originalPhaseHistoryBoundary::following) word.reverse)
    ⟨none,originalPhaseHistoryInitial,Function.update (Function.update tapes 0
      ([steinerOriginalDemandPhaseFlag phase]++word.reverse.reverse++originalPhaseHistoryBoundary::following)) 2 []⟩
    (word.reverse.length+1) at run
  simpa only [originalPhaseHistoryCfg,tapes,List.reverse_reverse,List.length_reverse,List.singleton_append,List.cons_append,
    List.nil_append,originalPhaseHistorySetLive,originalPhaseHistorySetSaved] using run

private def originalPhaseHistoryResult (phase : SteinerOriginalDemandPhase) (word following : OriginalPhaseHistoryWord) :
    OriginalPhaseHistoryWord :=
  if phase = .ignored
  then steinerOriginalDemandPhaseFlag phase::originalPhaseHistoryBoundary::following
  else steinerOriginalDemandPhaseFlag phase::(word++originalPhaseHistoryBoundary::(word++following))

private def originalPhaseHistoryRoute (phase : SteinerOriginalDemandPhase) (word following : OriginalPhaseHistoryWord)
    (safe : originalPhaseHistoryBoundary ∉ word) :
    OriginalPhaseHistoryRun (originalPhaseHistoryCfg (some (originalPhaseHistoryFrameExit phase)) (word++originalPhaseHistoryBoundary::following) [])
      (originalPhaseHistoryCfg none (originalPhaseHistoryResult phase word following) []) (4*word.length+5) := by
  by_cases ignored : phase = .ignored
  · subst phase
    have run := originalPhaseHistorySkip word following safe
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩
  · have saved := originalPhaseHistorySave phase word following safe
    have copied := originalPhaseHistoryCopyRun phase word following
    have marked := originalPhaseHistoryMark phase (word++following) word.reverse
    have emitted := originalPhaseHistoryEmit phase word (word++following)
    have joined := originalPhaseHistoryThen (originalPhaseHistoryThen (originalPhaseHistoryThen saved copied) marked) emitted
    simpa only [originalPhaseHistoryFrameExit,originalPhaseHistoryResult,ite_eq_right ignored,
      show word.length+1+(2*word.length+2)+1+(word.length+1) = 4*word.length+5 by omega] using joined

/-- Updating the history and emitting the accepted request scan only that request. -/
noncomputable def steinerUnaryForestOriginalPhaseHistoryClock : Polynomial ℕ := Polynomial.C 6*Polynomial.X+Polynomial.C 8

/-- Run the exact frame and history update for each classifier outcome. -/
noncomputable def steinerUnaryForestOriginalPhaseHistoryMachine_run {n : ℕ} (phase : SteinerOriginalDemandPhase)
    (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerForestOriginalPhaseHistory phase demand seen remaining suffix
    let output := steinerForestOriginalPhaseHistoryAnswer phase demand seen remaining suffix
    TM2OutputsInTime steinerUnaryForestOriginalPhaseHistoryMachine input (some output)
      (steinerUnaryForestOriginalPhaseHistoryClock.eval (steinerForestOriginalRoundArrivalWord demand).length) := by
  intro input output
  let word := steinerForestOriginalRoundArrivalWord demand
  let following := originalPhaseHistoryRows seen++originalPhaseHistoryBoundary::originalPhaseHistoryFuel remaining suffix
  have inputEq : input = steinerOriginalDemandPhaseFlag phase::(word++following) := by
    change steinerOriginalDemandPhaseFlag phase::((word++originalPhaseHistoryRows seen)++
      originalPhaseHistoryBoundary::originalPhaseHistoryFuel remaining suffix) = _
    simp only [List.append_assoc,following]
  have outputEq : originalPhaseHistoryResult phase word following = output := by
    cases phase <;> simp [output,originalPhaseHistoryResult,steinerForestOriginalPhaseHistoryAnswer,
      steinerForestOriginalPhaseAccepted,steinerForestOriginalPhaseHistorySeen,originalPhaseHistoryRows,
      List.append_assoc,word,following]
  have read := originalPhaseHistoryRead phase (word++following)
  have framed := originalPhaseHistoryFrameRun phase demand following
  have route := originalPhaseHistoryRoute phase word following (steinerForestOriginalRoundArrivalWord_safe demand)
  have run := originalPhaseHistoryThen (originalPhaseHistoryThen read framed) route
  rw [← inputEq,outputEq] at run
  have start : originalPhaseHistoryCfg (some .read) input [] = initList OriginalPhaseHistoryHost input := by
    apply congrArg (TM2.Cfg.mk (some OriginalPhaseHistoryLabel.read) originalPhaseHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalPhaseHistoryCfg none output [] = haltList OriginalPhaseHistoryHost output := by
    apply congrArg (TM2.Cfg.mk none originalPhaseHistoryInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalPhaseHistoryClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,word]
  omega

end OnlineReachabilityPreservers
