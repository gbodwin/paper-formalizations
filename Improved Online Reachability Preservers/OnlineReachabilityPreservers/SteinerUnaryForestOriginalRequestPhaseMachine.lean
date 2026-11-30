import OnlineReachabilityPreservers.SteinerUnaryForestOriginalDemandPhaseMachine

/-! Classify an original request and update the remaining early count in one native run. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalRequestPhaseSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalRequestPhaseWord := List OriginalRequestPhaseSymbol
private abbrev OriginalRequestFresh := steinerUnaryForestOriginalDemandFreshMachine
private abbrev OriginalRequestPhase := steinerUnaryForestOriginalDemandPhaseMachine

private def originalRequestPhaseBoundary : OriginalRequestPhaseSymbol := Sum.inl ()
private def originalRequestPhaseFuel (remaining : ℕ) (suffix : OriginalRequestPhaseWord) : OriginalRequestPhaseWord :=
  (encodeSteinerOriginalDemandPhase false remaining suffix).tail
private def originalRequestPhaseFront {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    OriginalRequestPhaseWord := steinerForestOriginalRoundArrivalWord demand++seen.flatMap steinerForestOriginalRoundArrivalWord

/-- Supply the current request, revealed history, remaining early count, and untouched data. -/
def encodeSteinerForestOriginalRequestPhase {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n))
    (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalDemandFresh demand seen (originalRequestPhaseFuel remaining suffix)

/-- Give the phase, preserving the request and history before the updated count. -/
def steinerForestOriginalRequestPhaseAnswer {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n))
    (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  let reply := steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand seen) remaining
  steinerOriginalDemandPhaseFlag reply.1::encodeSteinerForestOriginalRequestPhase demand seen reply.2 suffix

private theorem originalRequestPhaseFrontSafe {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    originalRequestPhaseBoundary ∉ originalRequestPhaseFront demand seen := by
  intro present
  rcases List.mem_append.mp present with here | there
  · exact steinerForestOriginalRoundArrivalWord_safe demand here
  · obtain ⟨d,_,on⟩ := List.mem_flatMap.mp there
    exact steinerForestOriginalRoundArrivalWord_safe d on

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalRequestPhaseSymbol := OriginalRequestFresh.Γk₀Fin
private instance : Fintype OriginalRequestFresh.Λ := OriginalRequestFresh.ΛFin
private instance : Fintype OriginalRequestFresh.σ := OriginalRequestFresh.σFin
private instance : Fintype OriginalRequestPhase.Λ := OriginalRequestPhase.ΛFin
private instance : Fintype OriginalRequestPhase.σ := OriginalRequestPhase.σFin
private instance : Fintype SteinerOriginalDemandPhase where
  elems := {.ignored,.early,.late}
  complete phase := by cases phase <;> decide

private inductive OriginalRequestPhaseMove where
  | save (fresh : Bool) | emit (phase : SteinerOriginalDemandPhase)
  deriving Fintype
private inductive OriginalRequestPhaseLabel where
  | fresh (label : OriginalRequestFresh.Λ) | phase (label : OriginalRequestPhase.Λ)
  | readFresh | move (part : OriginalRequestPhaseMove) | enterPhase (fresh : Bool) | readPhase
  deriving Fintype

private abbrev OriginalRequestPhaseRegister := Option OriginalRequestPhaseSymbol × OriginalRequestFresh.σ × OriginalRequestPhase.σ
private abbrev OriginalRequestPhaseCode :=
  StackMachineTag.Program (Fin 8) OriginalRequestPhaseSymbol OriginalRequestPhaseLabel OriginalRequestPhaseRegister
private def originalRequestPhaseRegister (mark : Option OriginalRequestPhaseSymbol) : OriginalRequestPhaseRegister :=
  (mark,OriginalRequestFresh.initialState,OriginalRequestPhase.initialState)
private def originalRequestPhaseInitial := originalRequestPhaseRegister none
private def originalRequestFreshEntry : OriginalRequestPhaseLabel := .fresh OriginalRequestFresh.main
private def originalRequestPhaseEntry : OriginalRequestPhaseLabel := .phase OriginalRequestPhase.main
private def originalRequestFreshSlots : Fin 7 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def originalRequestPhaseSlots : Fin 1 ↪ Fin 8 := Fin.castLEEmb (by decide)

private def originalRequestFreshTag : StackMachineTag OriginalRequestPhaseSymbol OriginalRequestPhaseSymbol OriginalRequestFresh.Λ
    OriginalRequestPhaseLabel OriginalRequestFresh.σ OriginalRequestPhaseRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .fresh
  writeRegister r := (none,r,OriginalRequestPhase.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRequestPhaseTag : StackMachineTag OriginalRequestPhaseSymbol OriginalRequestPhaseSymbol OriginalRequestPhase.Λ
    OriginalRequestPhaseLabel OriginalRequestPhase.σ OriginalRequestPhaseRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .phase
  writeRegister r := (none,OriginalRequestFresh.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRequestPhaseMove (source destination : Fin 8) (apart : source ≠ destination)
    (delimiter : Option OriginalRequestPhaseSymbol) (insert : OriginalRequestPhaseWord) (part : OriginalRequestPhaseMove)
    (after : Option OriginalRequestPhaseLabel) :
    StackPrefixMove (Fin 8) OriginalRequestPhaseSymbol OriginalRequestPhaseLabel OriginalRequestPhaseRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := originalRequestPhaseInitial
  record := originalRequestPhaseRegister
  read := Prod.fst
  read_record _ := rfl

private def originalRequestPhaseMovePart : OriginalRequestPhaseMove →
    StackPrefixMove (Fin 8) OriginalRequestPhaseSymbol OriginalRequestPhaseLabel OriginalRequestPhaseRegister
  | .save fresh => originalRequestPhaseMove 0 7 (by decide) (some originalRequestPhaseBoundary) []
      (.save fresh) (some (.enterPhase fresh))
  | .emit phase => originalRequestPhaseMove 7 0 (by decide) none [steinerOriginalDemandPhaseFlag phase] (.emit phase) none

private def originalRequestPhaseNext (label : OriginalRequestPhaseLabel) : OriginalRequestPhaseCode :=
  load (fun _ => originalRequestPhaseInitial) (goto fun _ => label)
private def originalRequestPhasePack (phase : SteinerOriginalDemandPhase) : OriginalRequestPhaseCode :=
  push 0 (fun _ => originalRequestPhaseBoundary) (originalRequestPhaseNext (.move (.emit phase)))

private def originalRequestPhaseProgram : OriginalRequestPhaseLabel → OriginalRequestPhaseCode
  | .fresh label => StackIndexEmbedding.statement originalRequestFreshSlots
      (originalRequestFreshTag.returningStatement .readFresh (OriginalRequestFresh.m label))
  | .phase label => StackIndexEmbedding.statement originalRequestPhaseSlots
      (originalRequestPhaseTag.returningStatement .readPhase (OriginalRequestPhase.m label))
  | .move part => (originalRequestPhaseMovePart part).code
  | .readFresh => pop 0 (fun _ => originalRequestPhaseRegister) <|
      branch (fun r => decide (r.1 = some (steinerForestOriginalDemandNonselfFlag true)))
        (originalRequestPhaseNext (.move (.save true))) (originalRequestPhaseNext (.move (.save false)))
  | .enterPhase fresh => push 0 (fun _ => steinerForestOriginalDemandNonselfFlag fresh)
      (originalRequestPhaseNext originalRequestPhaseEntry)
  | .readPhase => pop 0 (fun _ => originalRequestPhaseRegister) <|
      branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .early))) (originalRequestPhasePack .early) <|
        branch (fun r => decide (r.1 = some (steinerOriginalDemandPhaseFlag .late))) (originalRequestPhasePack .late)
          (originalRequestPhasePack .ignored)

/-- Use the actual native first-occurrence test and the one-step native early count. -/
abbrev steinerUnaryForestOriginalRequestPhaseMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalRequestPhaseSymbol
  Λ := OriginalRequestPhaseLabel
  main := originalRequestFreshEntry
  σ := OriginalRequestPhaseRegister
  initialState := originalRequestPhaseInitial
  m := originalRequestPhaseProgram

private abbrev OriginalRequestPhaseHost := steinerUnaryForestOriginalRequestPhaseMachine

private def originalRequestPhaseTapes (live saved : OriginalRequestPhaseWord) : Fin 8 → OriginalRequestPhaseWord :=
  fun slot => if slot = 0 then live else if slot = 7 then saved else []

private def originalRequestPhaseCfg (label : Option OriginalRequestPhaseLabel) (live saved : OriginalRequestPhaseWord) :
    OriginalRequestPhaseHost.Cfg :=
  ⟨label,originalRequestPhaseInitial,originalRequestPhaseTapes live saved⟩

private abbrev OriginalRequestPhaseRun (first last : OriginalRequestPhaseHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalRequestPhaseHost.step first (some last) ticks

private def originalRequestPhaseTick {first last : OriginalRequestPhaseHost.Cfg}
    (step : OriginalRequestPhaseHost.step first = some last) : OriginalRequestPhaseRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def originalRequestPhaseThen {first middle last : OriginalRequestPhaseHost.Cfg} {x y : ℕ}
    (before : OriginalRequestPhaseRun first middle x) (after : OriginalRequestPhaseRun middle last y) :
    OriginalRequestPhaseRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalRequestPhaseSetLive (live saved word : OriginalRequestPhaseWord) :
    Function.update (originalRequestPhaseTapes live saved) 0 word = originalRequestPhaseTapes word saved := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalRequestPhaseSetSaved (live saved word : OriginalRequestPhaseWord) :
    Function.update (originalRequestPhaseTapes live saved) 7 word = originalRequestPhaseTapes live word := by
  funext slot
  fin_cases slot <;> rfl

private noncomputable def originalRequestPhaseFreshRun {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (tail : OriginalRequestPhaseWord) :
    let input := encodeSteinerForestOriginalDemandFresh demand seen tail
    let output := steinerForestOriginalDemandFreshAnswer demand seen tail
    let prefixSize := (encodeSteinerForestOriginalDemandFresh demand seen []).length
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some originalRequestFreshEntry) input [])
      (originalRequestPhaseCfg (some .readFresh) output []) (steinerUnaryForestOriginalDemandFreshClock.eval prefixSize) := by
  intro input output prefixSize
  let extra := originalRequestPhaseTapes [] []
  have vacant : ∀ k, extra (originalRequestFreshSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalRequestFreshSlots originalRequestFreshTag .readFresh extra vacant rfl
    (initList OriginalRequestFresh input) 0 input originalRequestFreshEntry originalRequestPhaseInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalRequestFreshSlots originalRequestFreshTag .readFresh extra vacant rfl
    (haltList OriginalRequestFresh output) 0 output .readFresh originalRequestPhaseInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRequestFreshSlots originalRequestFreshTag .readFresh extra
    (base := OriginalRequestFresh.m) (host := originalRequestPhaseProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalDemandFreshMachine_run demand seen tail)
  change OriginalRequestPhaseRun
    (StackIndexEmbedding.mountedReturn originalRequestFreshSlots originalRequestFreshTag .readFresh extra (initList OriginalRequestFresh input))
    (StackIndexEmbedding.mountedReturn originalRequestFreshSlots originalRequestFreshTag .readFresh extra (haltList OriginalRequestFresh output))
    (steinerUnaryForestOriginalDemandFreshClock.eval prefixSize) at run
  rw [start,stop] at run
  simpa only [show originalRequestFreshSlots 0 = 0 by rfl,extra,originalRequestPhaseSetLive,originalRequestPhaseCfg] using run

private def originalRequestPhaseReadFresh (fresh : Bool) (live : OriginalRequestPhaseWord) :
    OriginalRequestPhaseRun
      (originalRequestPhaseCfg (some .readFresh) (steinerForestOriginalDemandNonselfFlag fresh::live) [])
      (originalRequestPhaseCfg (some (.move (.save fresh))) live []) 1 := by
  cases fresh <;> apply originalRequestPhaseTick <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ originalRequestPhaseInitial)
    funext slot
    fin_cases slot <;> rfl

private def originalRequestPhaseSave {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n))
    (fresh : Bool) (tail : OriginalRequestPhaseWord) :
    let front := originalRequestPhaseFront demand seen
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some (.move (.save fresh))) (front++originalRequestPhaseBoundary::tail) [])
      (originalRequestPhaseCfg (some (.enterPhase fresh)) tail front.reverse) (front.length+1) := by
  intro front
  let tapes := originalRequestPhaseTapes (front++originalRequestPhaseBoundary::tail) []
  have permitted (symbol : OriginalRequestPhaseSymbol) (present : symbol ∈ front) :
      (originalRequestPhaseMovePart (.save fresh)).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalRequestPhaseMovePart,originalRequestPhaseMove,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun eq => originalRequestPhaseFrontSafe demand seen (eq ▸ present)
  have run := (originalRequestPhaseMovePart (.save fresh)).run (host := originalRequestPhaseProgram)
    rfl front (originalRequestPhaseBoundary::tail) tapes rfl permitted rfl
  change OriginalRequestPhaseRun (originalRequestPhaseCfg (some (.move (.save fresh))) (front++originalRequestPhaseBoundary::tail) [])
    ⟨some (.enterPhase fresh),originalRequestPhaseInitial,
      Function.update (Function.update tapes 7 ([]++front.reverse++[])) 0 tail⟩ (front.length+1) at run
  simpa only [originalRequestPhaseCfg,tapes,List.nil_append,List.append_nil,originalRequestPhaseSetSaved,originalRequestPhaseSetLive] using run

private def originalRequestPhaseEnter (fresh : Bool) (remaining : ℕ) (suffix saved : OriginalRequestPhaseWord) :
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some (.enterPhase fresh)) (originalRequestPhaseFuel remaining suffix) saved)
      (originalRequestPhaseCfg (some originalRequestPhaseEntry) (encodeSteinerOriginalDemandPhase fresh remaining suffix) saved) 1 := by
  apply originalRequestPhaseTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some originalRequestPhaseEntry) originalRequestPhaseInitial)
  funext slot
  fin_cases slot <;> rfl

private noncomputable def originalRequestPhaseRunPhase (fresh : Bool) (remaining : ℕ) (suffix saved : OriginalRequestPhaseWord) :
    let input := encodeSteinerOriginalDemandPhase fresh remaining suffix
    let output := steinerOriginalDemandPhaseAnswer fresh remaining suffix
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some originalRequestPhaseEntry) input saved)
      (originalRequestPhaseCfg (some .readPhase) output saved) 1 := by
  intro input output
  let extra := originalRequestPhaseTapes [] saved
  have vacant : ∀ k, extra (originalRequestPhaseSlots k) = [] := by
    intro k
    fin_cases k
    rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalRequestPhaseSlots originalRequestPhaseTag .readPhase extra vacant rfl
    (initList OriginalRequestPhase input) 0 input originalRequestPhaseEntry originalRequestPhaseInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalRequestPhaseSlots originalRequestPhaseTag .readPhase extra vacant rfl
    (haltList OriginalRequestPhase output) 0 output .readPhase originalRequestPhaseInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRequestPhaseSlots originalRequestPhaseTag .readPhase extra
    (base := OriginalRequestPhase.m) (host := originalRequestPhaseProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalDemandPhaseMachine_run fresh remaining suffix)
  change OriginalRequestPhaseRun
    (StackIndexEmbedding.mountedReturn originalRequestPhaseSlots originalRequestPhaseTag .readPhase extra (initList OriginalRequestPhase input))
    (StackIndexEmbedding.mountedReturn originalRequestPhaseSlots originalRequestPhaseTag .readPhase extra (haltList OriginalRequestPhase output)) 1 at run
  rw [start,stop] at run
  simpa only [show originalRequestPhaseSlots 0 = 0 by rfl,extra,originalRequestPhaseSetLive,originalRequestPhaseCfg] using run

private def originalRequestPhaseReadPhase (phase : SteinerOriginalDemandPhase) (tail saved : OriginalRequestPhaseWord) :
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some .readPhase) (steinerOriginalDemandPhaseFlag phase::tail) saved)
      (originalRequestPhaseCfg (some (.move (.emit phase))) (originalRequestPhaseBoundary::tail) saved) 1 := by
  cases phase <;> apply originalRequestPhaseTick <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ originalRequestPhaseInitial)
    funext slot
    fin_cases slot <;> rfl

private def originalRequestPhaseEmit (phase : SteinerOriginalDemandPhase) (front tail : OriginalRequestPhaseWord) :
    OriginalRequestPhaseRun (originalRequestPhaseCfg (some (.move (.emit phase))) (originalRequestPhaseBoundary::tail) front.reverse)
      (originalRequestPhaseCfg none (steinerOriginalDemandPhaseFlag phase::(front++originalRequestPhaseBoundary::tail)) []) (front.length+1) := by
  let tapes := originalRequestPhaseTapes (originalRequestPhaseBoundary::tail) front.reverse
  have run := (originalRequestPhaseMovePart (.emit phase)).runAll (host := originalRequestPhaseProgram) rfl front.reverse tapes rfl rfl
  change OriginalRequestPhaseRun (originalRequestPhaseCfg (some (.move (.emit phase))) (originalRequestPhaseBoundary::tail) front.reverse)
    ⟨none,originalRequestPhaseInitial,Function.update (Function.update tapes 0
      ([steinerOriginalDemandPhaseFlag phase]++front.reverse.reverse++originalRequestPhaseBoundary::tail)) 7 []⟩
    (front.reverse.length+1) at run
  simpa only [originalRequestPhaseCfg,tapes,List.reverse_reverse,List.length_reverse,List.singleton_append,List.cons_append,List.nil_append,
    originalRequestPhaseSetLive,originalRequestPhaseSetSaved] using run

/-- Classification scans the framed demand and history, independently of quota and suffix length. -/
noncomputable def steinerUnaryForestOriginalRequestPhaseClock : Polynomial ℕ :=
  steinerUnaryForestOriginalDemandFreshClock+Polynomial.C 2*Polynomial.X+Polynomial.C 4

/-- Classify a request and consume its early slot precisely when it is fresh and an early slot remains. -/
noncomputable def steinerUnaryForestOriginalRequestPhaseMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerForestOriginalRequestPhase demand seen remaining suffix
    let output := steinerForestOriginalRequestPhaseAnswer demand seen remaining suffix
    let prefixSize := (encodeSteinerForestOriginalDemandFresh demand seen []).length
    TM2OutputsInTime steinerUnaryForestOriginalRequestPhaseMachine input (some output)
      (steinerUnaryForestOriginalRequestPhaseClock.eval prefixSize) := by
  intro input output prefixSize
  let front := originalRequestPhaseFront demand seen
  let fuel := originalRequestPhaseFuel remaining suffix
  let fresh := steinerForestOriginalDemandFresh demand seen
  let result := steinerOriginalDemandPhaseStep fresh remaining
  let updated := originalRequestPhaseFuel result.2 suffix
  have runFresh := originalRequestPhaseFreshRun demand seen fuel
  have readFresh := originalRequestPhaseReadFresh fresh input
  have save := originalRequestPhaseSave demand seen fresh fuel
  have enter := originalRequestPhaseEnter fresh remaining suffix front.reverse
  have runPhase := originalRequestPhaseRunPhase fresh remaining suffix front.reverse
  have readPhase := originalRequestPhaseReadPhase result.1 updated front.reverse
  have emit := originalRequestPhaseEmit result.1 front updated
  have run := originalRequestPhaseThen (originalRequestPhaseThen (originalRequestPhaseThen (originalRequestPhaseThen
    (originalRequestPhaseThen (originalRequestPhaseThen runFresh readFresh) save) enter) runPhase) readPhase) emit
  change OriginalRequestPhaseRun (originalRequestPhaseCfg (some originalRequestFreshEntry) input [])
    (originalRequestPhaseCfg none output [])
    (steinerUnaryForestOriginalDemandFreshClock.eval prefixSize+1+(front.length+1)+1+1+1+(front.length+1)) at run
  have start : originalRequestPhaseCfg (some originalRequestFreshEntry) input [] = initList OriginalRequestPhaseHost input := by
    apply congrArg (TM2.Cfg.mk (some originalRequestFreshEntry) originalRequestPhaseInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalRequestPhaseCfg none output [] = haltList OriginalRequestPhaseHost output := by
    apply congrArg (TM2.Cfg.mk none originalRequestPhaseInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at run
  have prefixLength : prefixSize = front.length+1 := by
    change (front++originalRequestPhaseBoundary::[]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalRequestPhaseClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
