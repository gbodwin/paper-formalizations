import OnlineReachabilityPreservers.SteinerUnaryEarlyCutoffMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalDemandPhaseMachine

/-! Compute the early quota from the original vertex header and keep all original data. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalEarlyQuotaSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalEarlyQuotaWord := List OriginalEarlyQuotaSymbol
private abbrev OriginalEarlyQuotaCutoff := steinerUnaryEarlyCutoffMachine

private def originalEarlyQuotaWire (value : Bool) : OriginalEarlyQuotaSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (some value)))))
private def originalEarlyQuotaRead : OriginalEarlyQuotaSymbol → Option Bool
  | .inr (.inl (.inr (.inr (.inr (some value))))) => some value
  | _ => none
private def originalEarlyQuotaTally : OriginalEarlyQuotaSymbol := originalEarlyQuotaWire true
private def originalEarlyQuotaEnd : OriginalEarlyQuotaSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr none))))
private def originalEarlyQuotaBoundary : OriginalEarlyQuotaSymbol := Sum.inl ()

private def originalEarlyQuotaTallies (n : ℕ) : OriginalEarlyQuotaWord :=
  List.replicate n originalEarlyQuotaTally

/-- A unary original vertex header precedes all remaining graph, seed, and request data. -/
def encodeSteinerForestOriginalEarlyQuotaSetup (n : ℕ) (following : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  originalEarlyQuotaTallies n++originalEarlyQuotaEnd::following

/-- Place the exact early quota before the preserved input word. -/
def steinerForestOriginalEarlyQuotaSetupAnswer (n : ℕ) (input : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerOriginalDemandPhase false (steinerEarlyCutoff n) input).tail

private theorem originalEarlyQuotaAnswerShape (n : ℕ) (input : OriginalEarlyQuotaWord) :
    steinerForestOriginalEarlyQuotaSetupAnswer n input =
      originalEarlyQuotaTallies (steinerEarlyCutoff n)++originalEarlyQuotaBoundary::input := rfl

private theorem originalEarlyQuotaGraphHeader {n : ℕ} (graph requests : List (Fin n × Fin n)) (tape : List Bool) :
    ∃ following, encodeSteinerForestOriginalReplayContextSetup graph tape requests =
      encodeSteinerForestOriginalEarlyQuotaSetup n following := by
  simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
    encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append,
    encodeSteinerForestOriginalEarlyQuotaSetup]
  exact ⟨_,rfl⟩

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalEarlyQuotaSymbol := steinerUnaryForestOriginalDemandPhaseMachine.Γk₀Fin
private instance : Fintype OriginalEarlyQuotaCutoff.Λ := OriginalEarlyQuotaCutoff.ΛFin
private instance : Fintype OriginalEarlyQuotaCutoff.σ := OriginalEarlyQuotaCutoff.σFin

private inductive OriginalEarlyQuotaLabel where
  | scan | restore | cutoff (state : OriginalEarlyQuotaCutoff.Λ) | mark | emit
  deriving Fintype

private abbrev OriginalEarlyQuotaRegister := Option OriginalEarlyQuotaSymbol × OriginalEarlyQuotaCutoff.σ
private abbrev OriginalEarlyQuotaCode :=
  StackMachineTag.Program (Fin 15) OriginalEarlyQuotaSymbol OriginalEarlyQuotaLabel OriginalEarlyQuotaRegister
private def originalEarlyQuotaRegister (seen : Option OriginalEarlyQuotaSymbol) : OriginalEarlyQuotaRegister :=
  (seen,OriginalEarlyQuotaCutoff.initialState)
private def originalEarlyQuotaInitial := originalEarlyQuotaRegister none
private def originalEarlyQuotaEntry : OriginalEarlyQuotaLabel := .cutoff OriginalEarlyQuotaCutoff.main
private def originalEarlyQuotaSlots : Fin 13 ↪ Fin 15 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 15) 14).toEmbedding

private def originalEarlyQuotaTag :
    StackMachineTag Bool OriginalEarlyQuotaSymbol OriginalEarlyQuotaCutoff.Λ OriginalEarlyQuotaLabel
      OriginalEarlyQuotaCutoff.σ OriginalEarlyQuotaRegister where
  writeSymbol := originalEarlyQuotaWire
  readSymbol := originalEarlyQuotaRead
  writeLabel := .cutoff
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalEarlyQuotaTransfer (source : Fin 15) (apart : source ≠ 0)
    (state : OriginalEarlyQuotaLabel) (after : Option OriginalEarlyQuotaLabel) :
    StackPrefixMove (Fin 15) OriginalEarlyQuotaSymbol OriginalEarlyQuotaLabel OriginalEarlyQuotaRegister where
  source := source
  destination := 0
  apart := apart
  delimiter := none
  insert := []
  again := state
  after := after
  initial := originalEarlyQuotaInitial
  record := originalEarlyQuotaRegister
  read := Prod.fst
  read_record _ := rfl

private def originalEarlyQuotaRestore := originalEarlyQuotaTransfer 13 (by decide) .restore (some originalEarlyQuotaEntry)
private def originalEarlyQuotaEmit := originalEarlyQuotaTransfer 14 (by decide) .emit none

private def originalEarlyQuotaNext (label : OriginalEarlyQuotaLabel) : OriginalEarlyQuotaCode :=
  load (fun _ => originalEarlyQuotaInitial) (goto fun _ => label)

private def originalEarlyQuotaProgram : OriginalEarlyQuotaLabel → OriginalEarlyQuotaCode
  | .scan => pop 0 (fun _ => originalEarlyQuotaRegister) <|
      branch (fun r => decide (r.1 = some originalEarlyQuotaTally))
        (push 13 (fun _ => originalEarlyQuotaTally) <|
          push 14 (fun _ => originalEarlyQuotaTally) (originalEarlyQuotaNext .scan))
        (push 0 (fun r => r.1.getD originalEarlyQuotaEnd) (originalEarlyQuotaNext .restore))
  | .restore => originalEarlyQuotaRestore.code
  | .cutoff state => StackIndexEmbedding.statement originalEarlyQuotaSlots
      (originalEarlyQuotaTag.returningStatement .mark (OriginalEarlyQuotaCutoff.m state))
  | .mark => push 0 (fun _ => originalEarlyQuotaBoundary) (originalEarlyQuotaNext .emit)
  | .emit => originalEarlyQuotaEmit.code

/-- Read the original vertex count, run the cutoff worker, and prefix the result to the original input. -/
abbrev steinerUnaryForestOriginalEarlyQuotaSetupMachine : FinTM2 where
  K := Fin 15
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalEarlyQuotaSymbol
  Λ := OriginalEarlyQuotaLabel
  main := .scan
  σ := OriginalEarlyQuotaRegister
  initialState := originalEarlyQuotaInitial
  m := originalEarlyQuotaProgram

private abbrev OriginalEarlyQuotaHost := steinerUnaryForestOriginalEarlyQuotaSetupMachine

private def originalEarlyQuotaTapes (live saved worker : OriginalEarlyQuotaWord) : Fin 15 → OriginalEarlyQuotaWord :=
  fun slot => if slot = 0 then live else if slot = 13 then saved else if slot = 14 then worker else []

private def originalEarlyQuotaCfg (state : Option OriginalEarlyQuotaLabel) (live saved worker : OriginalEarlyQuotaWord) :
    OriginalEarlyQuotaHost.Cfg :=
  ⟨state,originalEarlyQuotaInitial,originalEarlyQuotaTapes live saved worker⟩

private abbrev OriginalEarlyQuotaRun (first last : OriginalEarlyQuotaHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalEarlyQuotaHost.step first (some last) ticks

private def originalEarlyQuotaTick {first last : OriginalEarlyQuotaHost.Cfg}
    (step : OriginalEarlyQuotaHost.step first = some last) : OriginalEarlyQuotaRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def originalEarlyQuotaThen {first middle last : OriginalEarlyQuotaHost.Cfg} {x y : ℕ}
    (before : OriginalEarlyQuotaRun first middle x) (after : OriginalEarlyQuotaRun middle last y) :
    OriginalEarlyQuotaRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalEarlyQuotaSetLive (live saved worker word : OriginalEarlyQuotaWord) :
    Function.update (originalEarlyQuotaTapes live saved worker) 0 word = originalEarlyQuotaTapes word saved worker := by
  funext slot
  fin_cases slot <;> rfl
private theorem originalEarlyQuotaSetSaved (live saved worker word : OriginalEarlyQuotaWord) :
    Function.update (originalEarlyQuotaTapes live saved worker) 13 word = originalEarlyQuotaTapes live word worker := by
  funext slot
  fin_cases slot <;> rfl
private theorem originalEarlyQuotaSetWorker (live saved worker word : OriginalEarlyQuotaWord) :
    Function.update (originalEarlyQuotaTapes live saved worker) 14 word = originalEarlyQuotaTapes live saved word := by
  funext slot
  fin_cases slot <;> rfl

private def originalEarlyQuotaScan (n copied : ℕ) (tail : OriginalEarlyQuotaWord) :
    OriginalEarlyQuotaRun
      (originalEarlyQuotaCfg (some .scan) (encodeSteinerForestOriginalEarlyQuotaSetup n tail)
        (originalEarlyQuotaTallies copied) (originalEarlyQuotaTallies copied))
      (originalEarlyQuotaCfg (some .restore) (originalEarlyQuotaEnd::tail)
        (originalEarlyQuotaTallies (copied+n)) (originalEarlyQuotaTallies (copied+n))) (n+1) := by
  induction n generalizing copied with
  | zero =>
    apply originalEarlyQuotaTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some OriginalEarlyQuotaLabel.restore) originalEarlyQuotaInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ n ih =>
    let live := encodeSteinerForestOriginalEarlyQuotaSetup n tail
    have one : OriginalEarlyQuotaRun
        (originalEarlyQuotaCfg (some .scan) (originalEarlyQuotaTally::live)
          (originalEarlyQuotaTallies copied) (originalEarlyQuotaTallies copied))
        (originalEarlyQuotaCfg (some .scan) live (originalEarlyQuotaTallies (copied+1)) (originalEarlyQuotaTallies (copied+1))) 1 := by
      apply originalEarlyQuotaTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some OriginalEarlyQuotaLabel.scan) originalEarlyQuotaInitial)
      funext slot
      fin_cases slot <;> rfl
    have all := originalEarlyQuotaThen one (ih (copied+1))
    simpa only [live,encodeSteinerForestOriginalEarlyQuotaSetup,originalEarlyQuotaTallies,List.replicate_succ,List.cons_append,
      show copied+1+n = copied+(n+1) by omega,show 1+(n+1) = n+1+1 by omega] using all

private def originalEarlyQuotaRestoreRun (n : ℕ) (tail : OriginalEarlyQuotaWord) :
    let input := encodeSteinerForestOriginalEarlyQuotaSetup n tail
    let tallies := originalEarlyQuotaTallies n
    OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .restore) (originalEarlyQuotaEnd::tail) tallies tallies)
      (originalEarlyQuotaCfg (some originalEarlyQuotaEntry) input [] tallies) (n+1) := by
  intro input tallies
  let tapes := originalEarlyQuotaTapes (originalEarlyQuotaEnd::tail) tallies tallies
  have run := originalEarlyQuotaRestore.runAll (host := originalEarlyQuotaProgram) rfl tallies tapes rfl rfl
  change OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .restore) (originalEarlyQuotaEnd::tail) tallies tallies)
    ⟨some originalEarlyQuotaEntry,originalEarlyQuotaInitial,Function.update (Function.update tapes 0
      ([]++tallies.reverse++originalEarlyQuotaEnd::tail)) 13 []⟩ (tallies.length+1) at run
  have backward : tallies.reverse = tallies := List.reverse_replicate
  have count : tallies.length = n := List.length_replicate
  simpa only [originalEarlyQuotaCfg,tapes,List.nil_append,backward,count,originalEarlyQuotaSetLive,
    originalEarlyQuotaSetSaved,input,encodeSteinerForestOriginalEarlyQuotaSetup,tallies] using run

private noncomputable def originalEarlyQuotaWorkerRun (n : ℕ) (live : OriginalEarlyQuotaWord) :
    OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some originalEarlyQuotaEntry) live [] (originalEarlyQuotaTallies n))
      (originalEarlyQuotaCfg (some .mark) live [] (originalEarlyQuotaTallies (steinerEarlyCutoff n)))
      (steinerUnaryEarlyCutoffClock.eval n) := by
  let input := encodeSteinerUnaryEarlyCutoff n
  let output := steinerUnaryEarlyCutoffAnswer n
  let extra := originalEarlyQuotaTapes live [] []
  have vacant : ∀ k, extra (originalEarlyQuotaSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton originalEarlyQuotaSlots originalEarlyQuotaTag .mark extra vacant
    (initList OriginalEarlyQuotaCutoff input) 0 input originalEarlyQuotaEntry originalEarlyQuotaInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton originalEarlyQuotaSlots originalEarlyQuotaTag .mark extra vacant
    (haltList OriginalEarlyQuotaCutoff output) 0 output .mark originalEarlyQuotaInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalEarlyQuotaSlots originalEarlyQuotaTag .mark extra
    (base := OriginalEarlyQuotaCutoff.m) (host := originalEarlyQuotaProgram) (fun _ => rfl) (steinerUnaryEarlyCutoffMachine_run n)
  change OriginalEarlyQuotaRun
    (StackIndexEmbedding.mountedReturn originalEarlyQuotaSlots originalEarlyQuotaTag .mark extra (initList OriginalEarlyQuotaCutoff input))
    (StackIndexEmbedding.mountedReturn originalEarlyQuotaSlots originalEarlyQuotaTag .mark extra (haltList OriginalEarlyQuotaCutoff output))
    (steinerUnaryEarlyCutoffClock.eval input.length) at run
  rw [start,stop] at run
  simpa only [show originalEarlyQuotaSlots 0 = 14 by rfl,extra,originalEarlyQuotaTag,originalEarlyQuotaSetWorker,
    originalEarlyQuotaCfg,originalEarlyQuotaTallies,input,output,encodeSteinerUnaryEarlyCutoff,steinerUnaryEarlyCutoffAnswer,
    List.map_replicate,List.length_replicate,originalEarlyQuotaTally] using run

private def originalEarlyQuotaEmitRun (n : ℕ) (live : OriginalEarlyQuotaWord) :
    let tallies := originalEarlyQuotaTallies (steinerEarlyCutoff n)
    OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .mark) live [] tallies)
      (originalEarlyQuotaCfg none (steinerForestOriginalEarlyQuotaSetupAnswer n live) [] []) (steinerEarlyCutoff n+2) := by
  intro tallies
  have mark : OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .mark) live [] tallies)
      (originalEarlyQuotaCfg (some .emit) (originalEarlyQuotaBoundary::live) [] tallies) 1 := by
    apply originalEarlyQuotaTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some OriginalEarlyQuotaLabel.emit) originalEarlyQuotaInitial)
    funext slot
    fin_cases slot <;> rfl
  let tapes := originalEarlyQuotaTapes (originalEarlyQuotaBoundary::live) [] tallies
  have emit := originalEarlyQuotaEmit.runAll (host := originalEarlyQuotaProgram) rfl tallies tapes rfl rfl
  change OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .emit) (originalEarlyQuotaBoundary::live) [] tallies)
    ⟨none,originalEarlyQuotaInitial,Function.update (Function.update tapes 0
        ([]++tallies.reverse++originalEarlyQuotaBoundary::live)) 14 []⟩ (tallies.length+1) at emit
  have backward : tallies.reverse = tallies := List.reverse_replicate
  have count : tallies.length = steinerEarlyCutoff n := List.length_replicate
  simp only [tapes,List.nil_append,backward,count,originalEarlyQuotaSetLive,originalEarlyQuotaSetWorker] at emit
  have run := originalEarlyQuotaThen mark emit
  simpa only [originalEarlyQuotaCfg,originalEarlyQuotaAnswerShape,tallies,
    show 1+(steinerEarlyCutoff n+1) = steinerEarlyCutoff n+2 by omega] using run

/-- The cutoff calculation and header setup take polynomial time in the original vertex count. -/
noncomputable def steinerUnaryForestOriginalEarlyQuotaSetupClock : Polynomial ℕ :=
  steinerUnaryEarlyCutoffClock+Polynomial.X^2+Polynomial.C 2*Polynomial.X+Polynomial.C 5

private theorem originalEarlyQuotaBound (n : ℕ) : steinerEarlyCutoff n ≤ n^2+1 := by
  change Nat.findGreatest (fun k => k^5 ≤ n^6) (n^2)+1 ≤ n^2+1
  exact Nat.add_le_add_right (Nat.findGreatest_le (P := fun k => k^5 ≤ n^6) (n^2)) 1

/-- Calculate the quota from the vertex header without changing any following data. -/
noncomputable def steinerUnaryForestOriginalEarlyQuotaSetupMachine_run (n : ℕ)
    (following : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerForestOriginalEarlyQuotaSetup n following
    TM2OutputsInTime steinerUnaryForestOriginalEarlyQuotaSetupMachine input (some (steinerForestOriginalEarlyQuotaSetupAnswer n input))
      (steinerUnaryForestOriginalEarlyQuotaSetupClock.eval n) := by
  intro input
  let output := steinerForestOriginalEarlyQuotaSetupAnswer n input
  have scan := originalEarlyQuotaScan n 0 following
  simp only [Nat.zero_add,originalEarlyQuotaTallies,List.replicate_zero] at scan
  have restore := originalEarlyQuotaRestoreRun n following
  have compute := originalEarlyQuotaWorkerRun n input
  have emit := originalEarlyQuotaEmitRun n input
  have run := originalEarlyQuotaThen (originalEarlyQuotaThen (originalEarlyQuotaThen scan restore) compute) emit
  change OriginalEarlyQuotaRun (originalEarlyQuotaCfg (some .scan) input [] []) (originalEarlyQuotaCfg none output [] [])
    (n+1+(n+1)+steinerUnaryEarlyCutoffClock.eval n+(steinerEarlyCutoff n+2)) at run
  have start : originalEarlyQuotaCfg (some .scan) input [] [] = initList OriginalEarlyQuotaHost input := by
    apply congrArg (TM2.Cfg.mk (some OriginalEarlyQuotaLabel.scan) originalEarlyQuotaInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalEarlyQuotaCfg none output [] [] = haltList OriginalEarlyQuotaHost output := by
    apply congrArg (TM2.Cfg.mk none originalEarlyQuotaInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at run
  have bound := originalEarlyQuotaBound n
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalEarlyQuotaSetupClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow]
  omega

/-- Initialize the exact early quota directly on the original graph, tape, and request word. -/
noncomputable def steinerUnaryForestOriginalEarlyQuotaSetupMachine_run_original {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape requests
    TM2OutputsInTime steinerUnaryForestOriginalEarlyQuotaSetupMachine input (some (steinerForestOriginalEarlyQuotaSetupAnswer n input))
      (steinerUnaryForestOriginalEarlyQuotaSetupClock.eval n) := by
  intro input
  let header := originalEarlyQuotaGraphHeader graph requests tape
  let following := Classical.choose header
  have shape : input = encodeSteinerForestOriginalEarlyQuotaSetup n following := Classical.choose_spec header
  rw [shape]
  exact steinerUnaryForestOriginalEarlyQuotaSetupMachine_run n following

end OnlineReachabilityPreservers
