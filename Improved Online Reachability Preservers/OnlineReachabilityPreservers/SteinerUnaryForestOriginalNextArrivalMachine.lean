import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRequestPhaseMachine

/-! Isolate the next raw arrival and assemble the exact native classification input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalNextArrivalSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalNextArrivalWord := List OriginalNextArrivalSymbol
private abbrev OriginalNextArrivalFrame := steinerUnaryForestOriginalArrivalFrameMachine

private def originalNextArrivalBoundary : OriginalNextArrivalSymbol := Sum.inl ()
private def originalNextArrivalTally : OriginalNextArrivalSymbol :=
  ((encodeSteinerOriginalDemandPhase false 1 []).tail.head?).getD originalNextArrivalBoundary
private def originalNextArrivalRows {n : ℕ} (requests : List (Fin n × Fin n)) : OriginalNextArrivalWord :=
  requests.flatMap steinerForestOriginalRoundArrivalWord

/-- Place the compact history and remaining early quota before the original unread arrival stream. -/
def encodeSteinerForestOriginalNextArrival {n : ℕ} (seen : List (Fin n × Fin n)) (remaining : ℕ)
    (unread : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  originalNextArrivalRows seen++originalNextArrivalBoundary::(encodeSteinerOriginalDemandPhase false remaining unread).tail

private theorem originalNextArrivalRowsSafe {n : ℕ} (requests : List (Fin n × Fin n)) :
    originalNextArrivalBoundary ∉ originalNextArrivalRows requests := by
  intro present
  obtain ⟨request,_,inside⟩ := List.mem_flatMap.mp present
  exact steinerForestOriginalRoundArrivalWord_safe request inside

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalNextArrivalSymbol := OriginalNextArrivalFrame.Γk₀Fin
private instance : Fintype OriginalNextArrivalFrame.Λ := OriginalNextArrivalFrame.ΛFin
private instance : Fintype OriginalNextArrivalFrame.σ := OriginalNextArrivalFrame.σFin

private inductive OriginalNextArrivalMove where
  | saveHistory | saveQuota | saveDemand | restorePrefix | restoreDemand
  deriving DecidableEq

private instance : Fintype OriginalNextArrivalMove where
  elems := {.saveHistory,.saveQuota,.saveDemand,.restorePrefix,.restoreDemand}
  complete part := by cases part <;> decide

private inductive OriginalNextArrivalLabel where
  | move (part : OriginalNextArrivalMove)
  | frame (state : OriginalNextArrivalFrame.Λ)
  | mark
  deriving Fintype

private abbrev OriginalNextArrivalRegister := Option OriginalNextArrivalSymbol × OriginalNextArrivalFrame.σ
private abbrev OriginalNextArrivalCode :=
  StackMachineTag.Program (Fin 4) OriginalNextArrivalSymbol OriginalNextArrivalLabel OriginalNextArrivalRegister

private def originalNextArrivalRegister (value : Option OriginalNextArrivalSymbol) : OriginalNextArrivalRegister :=
  (value,OriginalNextArrivalFrame.initialState)
private def originalNextArrivalInitial := originalNextArrivalRegister none
private def originalNextArrivalFrameSlots : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def originalNextArrivalFrameEntry : OriginalNextArrivalLabel := .frame OriginalNextArrivalFrame.main
private def originalNextArrivalFrameExit : OriginalNextArrivalLabel := .move .saveDemand

private def originalNextArrivalFrameTag :
    StackMachineTag OriginalNextArrivalSymbol OriginalNextArrivalSymbol OriginalNextArrivalFrame.Λ OriginalNextArrivalLabel
      OriginalNextArrivalFrame.σ OriginalNextArrivalRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalNextArrivalMove (source destination : Fin 4) (apart : source ≠ destination)
    (delimiter : Option OriginalNextArrivalSymbol) (insert : OriginalNextArrivalWord) (part : OriginalNextArrivalMove)
    (after : Option OriginalNextArrivalLabel) :
    StackPrefixMove (Fin 4) OriginalNextArrivalSymbol OriginalNextArrivalLabel OriginalNextArrivalRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := originalNextArrivalInitial
  record := originalNextArrivalRegister
  read := Prod.fst
  read_record _ := rfl

private def originalNextArrivalMovePart : OriginalNextArrivalMove →
    StackPrefixMove (Fin 4) OriginalNextArrivalSymbol OriginalNextArrivalLabel OriginalNextArrivalRegister
  | .saveHistory => originalNextArrivalMove 0 2 (by decide) (some originalNextArrivalBoundary)
      [originalNextArrivalBoundary] .saveHistory (some (.move .saveQuota))
  | .saveQuota => originalNextArrivalMove 0 2 (by decide) (some originalNextArrivalBoundary) []
      .saveQuota (some originalNextArrivalFrameEntry)
  | .saveDemand => originalNextArrivalMove 0 3 (by decide) (some originalNextArrivalBoundary) []
      .saveDemand (some .mark)
  | .restorePrefix => originalNextArrivalMove 2 0 (by decide) none [] .restorePrefix (some (.move .restoreDemand))
  | .restoreDemand => originalNextArrivalMove 3 0 (by decide) none [] .restoreDemand none

private def originalNextArrivalProgram : OriginalNextArrivalLabel → OriginalNextArrivalCode
  | .move part => (originalNextArrivalMovePart part).code
  | .frame state => StackIndexEmbedding.statement originalNextArrivalFrameSlots
      (originalNextArrivalFrameTag.returningStatement originalNextArrivalFrameExit (OriginalNextArrivalFrame.m state))
  | .mark => push 0 (fun _ => originalNextArrivalBoundary) (goto fun _ => .move .restorePrefix)

/-- Move the next raw arrival ahead of the compact history and quota, leaving the unread tail in place. -/
abbrev steinerUnaryForestOriginalNextArrivalMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalNextArrivalSymbol
  Λ := OriginalNextArrivalLabel
  main := .move .saveHistory
  σ := OriginalNextArrivalRegister
  initialState := originalNextArrivalInitial
  m := originalNextArrivalProgram

private abbrev OriginalNextArrivalHost := steinerUnaryForestOriginalNextArrivalMachine

private def originalNextArrivalTapes (live saved demand : OriginalNextArrivalWord) : Fin 4 → OriginalNextArrivalWord :=
  fun slot => if slot = 0 then live else if slot = 2 then saved else if slot = 3 then demand else []

private def originalNextArrivalCfg (state : Option OriginalNextArrivalLabel) (live saved demand : OriginalNextArrivalWord) :
    OriginalNextArrivalHost.Cfg :=
  ⟨state,originalNextArrivalInitial,originalNextArrivalTapes live saved demand⟩

private abbrev OriginalNextArrivalRun (first last : OriginalNextArrivalHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalNextArrivalHost.step first (some last) ticks

private def originalNextArrivalThen {first middle last : OriginalNextArrivalHost.Cfg} {x y : ℕ}
    (before : OriginalNextArrivalRun first middle x) (after : OriginalNextArrivalRun middle last y) :
    OriginalNextArrivalRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalNextArrivalSetLive (live saved demand word : OriginalNextArrivalWord) :
    Function.update (originalNextArrivalTapes live saved demand) 0 word = originalNextArrivalTapes word saved demand := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalNextArrivalSetPrefix (live saved demand word : OriginalNextArrivalWord) :
    Function.update (originalNextArrivalTapes live saved demand) 2 word = originalNextArrivalTapes live word demand := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalNextArrivalSetDemand (live saved demand word : OriginalNextArrivalWord) :
    Function.update (originalNextArrivalTapes live saved demand) 3 word = originalNextArrivalTapes live saved word := by
  funext slot
  fin_cases slot <;> rfl

private def originalNextArrivalSaveHistory (word following : OriginalNextArrivalWord)
    (safe : originalNextArrivalBoundary ∉ word) :
    OriginalNextArrivalRun
      (originalNextArrivalCfg (some (.move .saveHistory)) (word++originalNextArrivalBoundary::following) [] [])
      (originalNextArrivalCfg (some (.move .saveQuota)) following (originalNextArrivalBoundary::word.reverse) [])
      (word.length+1) := by
  let tapes := originalNextArrivalTapes (word++originalNextArrivalBoundary::following) [] []
  have accepted (symbol : OriginalNextArrivalSymbol) (present : symbol ∈ word) :
      (originalNextArrivalMovePart .saveHistory).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalNextArrivalMovePart,originalNextArrivalMove,ne_eq,Option.some.injEq,
      decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have run := (originalNextArrivalMovePart .saveHistory).run (host := originalNextArrivalProgram)
    rfl word (originalNextArrivalBoundary::following) tapes rfl accepted rfl
  change OriginalNextArrivalRun
    (originalNextArrivalCfg (some (.move .saveHistory)) (word++originalNextArrivalBoundary::following) [] [])
    ⟨some (.move .saveQuota),originalNextArrivalInitial,
      Function.update (Function.update tapes 2 ([originalNextArrivalBoundary]++word.reverse++[])) 0 following⟩
    (word.length+1) at run
  simpa only [originalNextArrivalCfg,tapes,List.append_nil,List.singleton_append,originalNextArrivalSetPrefix,
    originalNextArrivalSetLive] using run

private def originalNextArrivalSaveQuota (remaining : ℕ) (following saved : OriginalNextArrivalWord) :
    let quota := List.replicate remaining originalNextArrivalTally
    OriginalNextArrivalRun
      (originalNextArrivalCfg (some (.move .saveQuota)) (quota++originalNextArrivalBoundary::following) saved [])
      (originalNextArrivalCfg (some originalNextArrivalFrameEntry) following (quota.reverse++saved) []) (remaining+1) := by
  intro quota
  let tapes := originalNextArrivalTapes (quota++originalNextArrivalBoundary::following) saved []
  have run := (originalNextArrivalMovePart .saveQuota).runUnary (host := originalNextArrivalProgram)
    rfl originalNextArrivalTally remaining (originalNextArrivalBoundary::following) tapes rfl rfl rfl
  change OriginalNextArrivalRun
    (originalNextArrivalCfg (some (.move .saveQuota)) (quota++originalNextArrivalBoundary::following) saved [])
    ⟨some originalNextArrivalFrameEntry,originalNextArrivalInitial,
      Function.update (Function.update tapes 2 ([]++quota.reverse++saved)) 0 following⟩ (remaining+1) at run
  simpa only [originalNextArrivalCfg,tapes,List.nil_append,originalNextArrivalSetPrefix,originalNextArrivalSetLive] using run

private noncomputable def originalNextArrivalFrameRun {n : ℕ} (demand : Fin n × Fin n)
    (following saved : OriginalNextArrivalWord) :
    let word := steinerForestOriginalRoundArrivalWord demand
    OriginalNextArrivalRun (originalNextArrivalCfg (some originalNextArrivalFrameEntry) (word++following) saved [])
      (originalNextArrivalCfg (some originalNextArrivalFrameExit) (word++originalNextArrivalBoundary::following) saved [])
      (2*word.length+2) := by
  intro word
  let input := word++following
  let output := word++originalNextArrivalBoundary::following
  let extra := originalNextArrivalTapes [] saved []
  have vacant : ∀ k, extra (originalNextArrivalFrameSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalNextArrivalFrameSlots originalNextArrivalFrameTag
    originalNextArrivalFrameExit extra vacant rfl (initList OriginalNextArrivalFrame input) 0 input
    originalNextArrivalFrameEntry originalNextArrivalInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalNextArrivalFrameSlots originalNextArrivalFrameTag
    originalNextArrivalFrameExit extra vacant rfl (haltList OriginalNextArrivalFrame output) 0 output
    originalNextArrivalFrameExit originalNextArrivalInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalNextArrivalFrameSlots originalNextArrivalFrameTag
    originalNextArrivalFrameExit extra (base := OriginalNextArrivalFrame.m) (host := originalNextArrivalProgram)
    (fun _ => rfl) (steinerUnaryForestOriginalArrivalFrameMachine_run demand following)
  change OriginalNextArrivalRun
    (StackIndexEmbedding.mountedReturn originalNextArrivalFrameSlots originalNextArrivalFrameTag originalNextArrivalFrameExit extra
      (initList OriginalNextArrivalFrame input))
    (StackIndexEmbedding.mountedReturn originalNextArrivalFrameSlots originalNextArrivalFrameTag originalNextArrivalFrameExit extra
      (haltList OriginalNextArrivalFrame output)) (2*word.length+2) at run
  rw [start,stop] at run
  simpa only [show originalNextArrivalFrameSlots 0 = 0 by rfl,extra,input,output,originalNextArrivalSetLive,
    originalNextArrivalCfg] using run

private def originalNextArrivalSaveDemand (word following saved : OriginalNextArrivalWord)
    (safe : originalNextArrivalBoundary ∉ word) :
    OriginalNextArrivalRun
      (originalNextArrivalCfg (some originalNextArrivalFrameExit) (word++originalNextArrivalBoundary::following) saved [])
      (originalNextArrivalCfg (some .mark) following saved word.reverse) (word.length+1) := by
  let tapes := originalNextArrivalTapes (word++originalNextArrivalBoundary::following) saved []
  have accepted (symbol : OriginalNextArrivalSymbol) (present : symbol ∈ word) :
      (originalNextArrivalMovePart .saveDemand).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalNextArrivalMovePart,originalNextArrivalMove,ne_eq,Option.some.injEq,
      decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have run := (originalNextArrivalMovePart .saveDemand).run (host := originalNextArrivalProgram)
    rfl word (originalNextArrivalBoundary::following) tapes rfl accepted rfl
  change OriginalNextArrivalRun
    (originalNextArrivalCfg (some originalNextArrivalFrameExit) (word++originalNextArrivalBoundary::following) saved [])
    ⟨some .mark,originalNextArrivalInitial,Function.update (Function.update tapes 3 ([]++word.reverse++[])) 0 following⟩
    (word.length+1) at run
  simpa only [originalNextArrivalCfg,tapes,List.nil_append,List.append_nil,originalNextArrivalSetDemand,
    originalNextArrivalSetLive] using run

private def originalNextArrivalMark (live saved demand : OriginalNextArrivalWord) :
    OriginalNextArrivalRun (originalNextArrivalCfg (some .mark) live saved demand)
      (originalNextArrivalCfg (some (.move .restorePrefix)) (originalNextArrivalBoundary::live) saved demand) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change OriginalNextArrivalHost.step (originalNextArrivalCfg (some .mark) live saved demand) = some _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (OriginalNextArrivalLabel.move .restorePrefix)) originalNextArrivalInitial)
  funext slot
  fin_cases slot <;> rfl

private def originalNextArrivalRestorePrefix (word following demand : OriginalNextArrivalWord) :
    OriginalNextArrivalRun (originalNextArrivalCfg (some (.move .restorePrefix)) following word.reverse demand)
      (originalNextArrivalCfg (some (.move .restoreDemand)) (word++following) [] demand) (word.length+1) := by
  let tapes := originalNextArrivalTapes following word.reverse demand
  have run := (originalNextArrivalMovePart .restorePrefix).runAll (host := originalNextArrivalProgram)
    rfl word.reverse tapes rfl rfl
  change OriginalNextArrivalRun (originalNextArrivalCfg (some (.move .restorePrefix)) following word.reverse demand)
    ⟨some (.move .restoreDemand),originalNextArrivalInitial,
      Function.update (Function.update tapes 0 ([]++word.reverse.reverse++following)) 2 []⟩ (word.reverse.length+1) at run
  simpa only [originalNextArrivalCfg,tapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    originalNextArrivalSetLive,originalNextArrivalSetPrefix] using run

private def originalNextArrivalRestoreDemand (word following : OriginalNextArrivalWord) :
    OriginalNextArrivalRun (originalNextArrivalCfg (some (.move .restoreDemand)) following [] word.reverse)
      (originalNextArrivalCfg none (word++following) [] []) (word.length+1) := by
  let tapes := originalNextArrivalTapes following [] word.reverse
  have run := (originalNextArrivalMovePart .restoreDemand).runAll (host := originalNextArrivalProgram)
    rfl word.reverse tapes rfl rfl
  change OriginalNextArrivalRun (originalNextArrivalCfg (some (.move .restoreDemand)) following [] word.reverse)
    ⟨none,originalNextArrivalInitial,
      Function.update (Function.update tapes 0 ([]++word.reverse.reverse++following)) 3 []⟩ (word.reverse.length+1) at run
  simpa only [originalNextArrivalCfg,tapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    originalNextArrivalSetLive,originalNextArrivalSetDemand] using run

/-- The rearrangement reads only the history, remaining quota, and current arrival. -/
noncomputable def steinerUnaryForestOriginalNextArrivalMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let word := steinerForestOriginalRoundArrivalWord demand
    let input := encodeSteinerForestOriginalNextArrival seen remaining (word++suffix)
    let output := encodeSteinerForestOriginalRequestPhase demand seen remaining suffix
    TM2OutputsInTime steinerUnaryForestOriginalNextArrivalMachine input (some output)
      (2*(originalNextArrivalRows seen).length+2*remaining+4*word.length+9) := by
  intro word input output
  let history := originalNextArrivalRows seen
  let quota := List.replicate remaining originalNextArrivalTally
  let framedHistory := history++originalNextArrivalBoundary::quota
  have reversePrefix : framedHistory.reverse = quota.reverse++originalNextArrivalBoundary::history.reverse := by
    simp only [framedHistory,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  have saveHistory := originalNextArrivalSaveHistory history (quota++originalNextArrivalBoundary::(word++suffix))
    (originalNextArrivalRowsSafe seen)
  have saveQuota : OriginalNextArrivalRun
      (originalNextArrivalCfg (some (.move .saveQuota)) (quota++originalNextArrivalBoundary::(word++suffix))
        (originalNextArrivalBoundary::history.reverse) [])
      (originalNextArrivalCfg (some originalNextArrivalFrameEntry) (word++suffix) framedHistory.reverse []) (remaining+1) := by
    simpa only [reversePrefix] using
      originalNextArrivalSaveQuota remaining (word++suffix) (originalNextArrivalBoundary::history.reverse)
  have frame := originalNextArrivalFrameRun demand suffix framedHistory.reverse
  have saveDemand := originalNextArrivalSaveDemand word suffix framedHistory.reverse
    (steinerForestOriginalRoundArrivalWord_safe demand)
  have mark := originalNextArrivalMark suffix framedHistory.reverse word.reverse
  have restorePrefix := originalNextArrivalRestorePrefix framedHistory (originalNextArrivalBoundary::suffix) word.reverse
  have restoreDemand := originalNextArrivalRestoreDemand word (framedHistory++originalNextArrivalBoundary::suffix)
  have run := originalNextArrivalThen (originalNextArrivalThen (originalNextArrivalThen (originalNextArrivalThen
    (originalNextArrivalThen (originalNextArrivalThen saveHistory saveQuota) frame) saveDemand) mark) restorePrefix) restoreDemand
  have start : originalNextArrivalCfg (some (.move .saveHistory))
      (history++originalNextArrivalBoundary::(quota++originalNextArrivalBoundary::(word++suffix))) [] [] =
      initList OriginalNextArrivalHost input := by
    apply congrArg (TM2.Cfg.mk (some (OriginalNextArrivalLabel.move .saveHistory)) originalNextArrivalInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalNextArrivalCfg none (word++(framedHistory++originalNextArrivalBoundary::suffix)) [] [] =
      haltList OriginalNextArrivalHost output := by
    have shape : word++(framedHistory++originalNextArrivalBoundary::suffix) = output := by
      change word++((history++originalNextArrivalBoundary::quota)++originalNextArrivalBoundary::suffix) =
        (word++history)++originalNextArrivalBoundary::(quota++originalNextArrivalBoundary::suffix)
      simp only [List.append_assoc,List.cons_append]
    rw [shape]
    apply congrArg (TM2.Cfg.mk none originalNextArrivalInitial)
    funext slot
    fin_cases slot <;> rfl
  change OriginalNextArrivalRun _ _
    (history.length+1+(remaining+1)+(2*word.length+2)+(word.length+1)+1+(framedHistory.length+1)+(word.length+1)) at run
  rw [start,stop] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [framedHistory,history,List.length_append,List.length_cons,quota,List.length_replicate]
  omega

end OnlineReachabilityPreservers
