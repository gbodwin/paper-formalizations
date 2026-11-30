import OnlineReachabilityPreservers.SteinerEarlyPersistentRound
import OnlineReachabilityPreservers.SteinerUnaryForestCanonicalRoundServiceMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRoundGraphUnionMachine

/-! Advance an active early-round state using its exact service reply. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundAdvanceSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RoundAdvanceUnion := steinerUnaryForestRoundGraphUnionMachine
private def roundAdvanceBoundary : RoundAdvanceSymbol := Sum.inl ()
private def roundAdvanceMark (fallback : Bool) : RoundAdvanceSymbol :=
  Sum.inr (Sum.inr (Sum.inl (some (.decided fallback))))

/-- The original graph and previous purchases precede the exact current service reply. -/
def encodeSteinerForestRoundAdvance {n : ℕ} (original prior : Arcs (Fin n)) (reply : List RoundAdvanceSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestCanonicalRoundGraphWord original++roundAdvanceBoundary::
    (steinerForestCanonicalRoundGraphWord prior++roundAdvanceBoundary::reply)

/-- Encode the persistent fallback flag together with the graph purchased so far. -/
def steinerForestEarlyPersistentStateWord {n : ℕ} (state : Bool × Arcs (Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  roundAdvanceMark state.1::steinerForestCanonicalRoundGraphWord state.2

def steinerForestRoundAdvanceState {n : ℕ} (original prior current : Arcs (Fin n)) (served : Bool) :
    Bool × Arcs (Fin n) :=
  if served then (false,prior ∪ current) else (true,original)

/-- The native service decision implements the active branch of the chronological early recurrence. -/
theorem steinerForestRoundAdvanceState_source {n : ℕ} (G prior : Arcs (Fin n)) (h : ℕ)
    (trace : List (Fin n × Fin n)) (samples : EarlyRoundSample G h) (source target : Fin n)
    (last : trace.getLast? = some (source,target)) :
    let current := expandHeightForest G (earlyMetricAt G h trace samples)
    steinerForestRoundAdvanceState G prior current (decide (source ∈ reaches current target)) =
      earlyPersistentRoundStep G h trace samples (false,prior) := by
  intro current
  unfold steinerForestRoundAdvanceState earlyPersistentRoundStep
  have miss : earlyRoundMiss G h trace samples ↔ source ∉ reaches current target := by
    rw [earlyRoundMiss,last]
  by_cases served : source ∈ reaches current target
  · simp [decide_eq_true served,ite_eq_right (fun m => (miss.mp m) served),current]
  · simp [decide_eq_false served,ite_eq_left (miss.mpr served)]

/-- All completed state words have a uniform bound determined by the original vertex count. -/
theorem steinerForestEarlyPersistentStateWord_length_le {n : ℕ} (state : Bool × Arcs (Fin n)) :
    (steinerForestEarlyPersistentStateWord state).length ≤ n+3+2*n^3 := by
  have graph := steinerForestCanonicalRoundGraphWord_length_le state.2
  simp only [steinerForestEarlyPersistentStateWord,List.length_cons]
  omega

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RoundAdvanceSymbol := RoundAdvanceUnion.Γk₀Fin
private instance : Fintype RoundAdvanceUnion.Λ := RoundAdvanceUnion.ΛFin
private instance : Fintype RoundAdvanceUnion.σ := RoundAdvanceUnion.σFin

private inductive ForestRoundAdvanceMove where
  | saveOriginal | savePrior | feedUnion | restoreOriginal
  deriving DecidableEq
private instance : Fintype ForestRoundAdvanceMove where
  elems := {.saveOriginal,.savePrior,.feedUnion,.restoreOriginal}
  complete move := by cases move <;> decide

private inductive ForestRoundAdvanceLabel where
  | move (part : ForestRoundAdvanceMove)
  | inspect | clearForMiss | clearPriorForMiss | clearPriorForShort | clearOriginalForShort | finishMiss | finishUnion
  | union (label : RoundAdvanceUnion.Λ)
  deriving Fintype

private abbrev RoundAdvanceRegister := Option RoundAdvanceSymbol × RoundAdvanceUnion.σ
private abbrev RoundAdvanceCode := StackMachineTag.Program (Fin 15) RoundAdvanceSymbol ForestRoundAdvanceLabel RoundAdvanceRegister
private def roundAdvanceRegister (seen : Option RoundAdvanceSymbol) : RoundAdvanceRegister :=
  (seen,RoundAdvanceUnion.initialState)
private def roundAdvanceInitial := roundAdvanceRegister none
private def roundAdvanceUnionEntry : ForestRoundAdvanceLabel := .union RoundAdvanceUnion.main
private def roundAdvanceUnionSlots : Fin 13 ↪ Fin 15 := Fin.castLEEmb (by decide)

private def roundAdvanceTag : StackMachineTag RoundAdvanceSymbol RoundAdvanceSymbol RoundAdvanceUnion.Λ
    ForestRoundAdvanceLabel RoundAdvanceUnion.σ RoundAdvanceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .union
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundAdvanceMove (source destination : Fin 15) (apart : source ≠ destination)
    (stop : Option RoundAdvanceSymbol) (part : ForestRoundAdvanceMove) (after : ForestRoundAdvanceLabel) :
    StackPrefixMove (Fin 15) RoundAdvanceSymbol ForestRoundAdvanceLabel RoundAdvanceRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := .move part
  after := some after
  initial := roundAdvanceInitial
  record := roundAdvanceRegister
  read := Prod.fst
  read_record _ := rfl

private def roundAdvancePart : ForestRoundAdvanceMove →
    StackPrefixMove (Fin 15) RoundAdvanceSymbol ForestRoundAdvanceLabel RoundAdvanceRegister
  | .saveOriginal => roundAdvanceMove 0 14 (by decide) (some roundAdvanceBoundary) .saveOriginal (.move .savePrior)
  | .savePrior => roundAdvanceMove 0 13 (by decide) (some roundAdvanceBoundary) .savePrior .inspect
  | .feedUnion => roundAdvanceMove 13 0 (by decide) none .feedUnion roundAdvanceUnionEntry
  | .restoreOriginal => roundAdvanceMove 14 0 (by decide) none .restoreOriginal .finishMiss

private def roundAdvanceNext (label : ForestRoundAdvanceLabel) : RoundAdvanceCode :=
  load (fun _ => roundAdvanceInitial) (goto fun _ => label)
private def roundAdvanceHalt : RoundAdvanceCode := load (fun _ => roundAdvanceInitial) halt
private def roundAdvanceWriteFlag (fallback : Bool) : RoundAdvanceCode :=
  push 0 (fun _ => roundAdvanceMark fallback) roundAdvanceHalt
private def roundAdvanceDrain (slot : Fin 15) (again : ForestRoundAdvanceLabel) (done : RoundAdvanceCode) : RoundAdvanceCode :=
  pop slot (fun _ => roundAdvanceRegister) <|
    branch (fun r => r.1.isSome) (roundAdvanceNext again) done

private def roundAdvanceProgram : ForestRoundAdvanceLabel → RoundAdvanceCode
  | .move part => (roundAdvancePart part).code
  | .inspect => peek 0 (fun _ => roundAdvanceRegister) <|
      branch (fun r => decide (r.1 = some (steinerForestCanonicalRoundServiceFlag true)))
        (pop 0 (fun _ => roundAdvanceRegister) <|
          push 0 (fun _ => roundAdvanceBoundary) (roundAdvanceNext (.move .feedUnion)))
        (branch (fun r => decide (r.1 = some (steinerForestCanonicalRoundServiceFlag false)))
          (roundAdvanceNext .clearForMiss) (roundAdvanceNext .clearPriorForShort))
  | .clearForMiss => roundAdvanceDrain 0 .clearForMiss (roundAdvanceNext .clearPriorForMiss)
  | .clearPriorForMiss => roundAdvanceDrain 13 .clearPriorForMiss (roundAdvanceNext (.move .restoreOriginal))
  | .clearPriorForShort => roundAdvanceDrain 13 .clearPriorForShort (roundAdvanceNext .clearOriginalForShort)
  | .clearOriginalForShort => roundAdvanceDrain 14 .clearOriginalForShort roundAdvanceHalt
  | .union label => StackIndexEmbedding.statement roundAdvanceUnionSlots
      (roundAdvanceTag.returningStatement .finishUnion (RoundAdvanceUnion.m label))
  | .finishMiss => roundAdvanceWriteFlag true
  | .finishUnion => roundAdvanceDrain 14 .finishUnion (roundAdvanceWriteFlag false)

/-- Apply the graph union on service, install the original graph on a miss, and pass a shortage through. -/
abbrev steinerUnaryForestRoundAdvanceMachine : FinTM2 where
  K := Fin 15
  k₀ := 0
  k₁ := 0
  Γ _ := RoundAdvanceSymbol
  Λ := ForestRoundAdvanceLabel
  σ := RoundAdvanceRegister
  m := roundAdvanceProgram
  main := .move .saveOriginal
  initialState := roundAdvanceInitial

/-- All branch transfers are linear around one native graph union. -/
noncomputable def steinerUnaryForestRoundAdvanceClock : Polynomial ℕ :=
  steinerUnaryForestRoundGraphUnionClock+Polynomial.C 2*Polynomial.X+Polynomial.C 3

private abbrev RoundAdvanceHost := steinerUnaryForestRoundAdvanceMachine
private def roundAdvanceTapes (live prior original : List RoundAdvanceSymbol) : Fin 15 → List RoundAdvanceSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 14 original) 13 prior) 0 live
private def roundAdvanceCfg (label : Option ForestRoundAdvanceLabel) (live prior original : List RoundAdvanceSymbol) :
    RoundAdvanceHost.Cfg :=
  ⟨label,roundAdvanceInitial,roundAdvanceTapes live prior original⟩
private abbrev RoundAdvanceRun (a b : RoundAdvanceHost.Cfg) (time : ℕ) :=
  EvalsToInTime RoundAdvanceHost.step a (some b) time
private def roundAdvanceThen {a b c : RoundAdvanceHost.Cfg} {x y : ℕ}
    (first : RoundAdvanceRun a b x) (second : RoundAdvanceRun b c y) : RoundAdvanceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def roundAdvanceTick {a b : RoundAdvanceHost.Cfg} (one : RoundAdvanceHost.step a = some b) :
    RoundAdvanceRun a b 1 := ⟨⟨1,one⟩,le_rfl⟩

private theorem roundAdvanceLive (live prior original : List RoundAdvanceSymbol) :
    roundAdvanceTapes live prior original 0 = live := Function.update_self ..

private theorem roundAdvanceSetLive (live prior original next : List RoundAdvanceSymbol) :
    Function.update (roundAdvanceTapes live prior original) 0 next = roundAdvanceTapes next prior original :=
  Function.update_idem ..

private theorem roundAdvanceSetPrior (live prior original next : List RoundAdvanceSymbol) :
    Function.update (roundAdvanceTapes live prior original) 13 next = roundAdvanceTapes live next original := by
  unfold roundAdvanceTapes
  rw [Function.update_comm (by decide : (0 : Fin 15) ≠ 13),Function.update_idem]

private theorem roundAdvanceSetOriginal (live prior original next : List RoundAdvanceSymbol) :
    Function.update (roundAdvanceTapes live prior original) 14 next = roundAdvanceTapes live prior next := by
  unfold roundAdvanceTapes
  rw [Function.update_comm (by decide : (0 : Fin 15) ≠ 14),Function.update_comm (by decide : (13 : Fin 15) ≠ 14),
    Function.update_idem]

private theorem roundAdvanceSingleton (label : Option ForestRoundAdvanceLabel) (word : List RoundAdvanceSymbol) :
    roundAdvanceCfg label word [] [] = ⟨label,roundAdvanceInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label roundAdvanceInitial)
  simp only [roundAdvanceTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 15 => []) 0 word slot

private theorem roundAdvanceGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    ∀ token ∈ steinerForestCanonicalRoundGraphWord G, token ≠ roundAdvanceBoundary := by
  intro token appears bad
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at appears
  rcases appears with same | ⟨atom,_,same⟩
  · rw [same] at bad
    cases bad
  · rw [← same] at bad
    cases bad

private def roundAdvancePrepare {n : ℕ} (G prior : Arcs (Fin n)) (reply : List RoundAdvanceSymbol) :
    let base := steinerForestCanonicalRoundGraphWord G
    let saved := steinerForestCanonicalRoundGraphWord prior
    RoundAdvanceRun (roundAdvanceCfg (some (.move .saveOriginal)) (encodeSteinerForestRoundAdvance G prior reply) [] [])
      (roundAdvanceCfg (some .inspect) reply saved.reverse base.reverse) (base.length+saved.length+2) := by
  intro base saved
  let rest := saved++roundAdvanceBoundary::reply
  let a := roundAdvancePart .saveOriginal
  let before := roundAdvanceTapes (encodeSteinerForestRoundAdvance G prior reply) [] []
  have aSafe (token : RoundAdvanceSymbol) (member : token ∈ base) : a.accept (some token) = true :=
    decide_eq_true (fun eq => roundAdvanceGraphSafe G token member (Option.some.inj eq))
  have first := a.run (host := roundAdvanceProgram) rfl base (roundAdvanceBoundary::rest) before rfl aSafe rfl
  have arrived : a.afterTapes base (roundAdvanceBoundary::rest) before = roundAdvanceTapes rest [] base.reverse := by
    change Function.update (Function.update before 14 ([]++base.reverse++[])) 0 rest = _
    simp only [before,List.nil_append,List.append_nil,roundAdvanceSetOriginal,roundAdvanceSetLive]
  rw [arrived] at first
  let b := roundAdvancePart .savePrior
  let start := roundAdvanceTapes rest [] base.reverse
  have bSafe (token : RoundAdvanceSymbol) (member : token ∈ saved) : b.accept (some token) = true :=
    decide_eq_true (fun eq => roundAdvanceGraphSafe prior token member (Option.some.inj eq))
  have second := b.run (host := roundAdvanceProgram) rfl saved (roundAdvanceBoundary::reply) start rfl bSafe rfl
  have savedBoth : b.afterTapes saved (roundAdvanceBoundary::reply) start = roundAdvanceTapes reply saved.reverse base.reverse := by
    change Function.update (Function.update start 13 ([]++saved.reverse++[])) 0 reply = _
    simp only [start,List.nil_append,List.append_nil,roundAdvanceSetPrior,roundAdvanceSetLive]
  rw [savedBoth] at second
  have part₁ : RoundAdvanceRun (roundAdvanceCfg (some (.move .saveOriginal)) (encodeSteinerForestRoundAdvance G prior reply) [] [])
      (roundAdvanceCfg (some (.move .savePrior)) rest [] base.reverse) (base.length+1) := first
  have part₂ : RoundAdvanceRun (roundAdvanceCfg (some (.move .savePrior)) rest [] base.reverse)
      (roundAdvanceCfg (some .inspect) reply saved.reverse base.reverse) (saved.length+1) := second
  simpa only [show base.length+1+(saved.length+1) = base.length+saved.length+2 by omega] using roundAdvanceThen part₁ part₂

private def roundAdvanceErase (slot : Fin 15) (phase : ForestRoundAdvanceLabel) (done : RoundAdvanceCode)
    (code : roundAdvanceProgram phase = roundAdvanceDrain slot phase done)
    (tapes : Fin 15 → List RoundAdvanceSymbol) (vacant : tapes slot = []) (last : RoundAdvanceHost.Cfg)
    (after : RoundAdvanceHost.step ⟨some phase,roundAdvanceInitial,tapes⟩ = some last)
    (word : List RoundAdvanceSymbol) :
    RoundAdvanceRun ⟨some phase,roundAdvanceInitial,Function.update tapes slot word⟩ last (word.length+1) := by
  induction word with
  | nil =>
    rw [← vacant,Function.update_eq_self]
    simpa only [vacant,List.length_nil,Nat.zero_add] using roundAdvanceTick after
  | cons token word ih =>
    have one : RoundAdvanceRun ⟨some phase,roundAdvanceInitial,Function.update tapes slot (token::word)⟩
        ⟨some phase,roundAdvanceInitial,Function.update tapes slot word⟩ 1 := by
      apply roundAdvanceTick
      change some (TM2.stepAux (roundAdvanceProgram phase) roundAdvanceInitial (Function.update tapes slot (token::word))) = _
      simp only [code,roundAdvanceDrain,TM2.stepAux,Function.update_self,List.head?_cons,List.tail_cons,
        roundAdvanceRegister,Option.isSome_some,Bool.cond_true,Function.update_idem]
      rfl
    simpa only [List.length_cons,Nat.add_comm] using roundAdvanceThen one ih

private def roundAdvanceInspectTrue (current prior original : List RoundAdvanceSymbol) :
    RoundAdvanceRun (roundAdvanceCfg (some .inspect) (steinerForestCanonicalRoundServiceFlag true::current) prior original)
      (roundAdvanceCfg (some (.move .feedUnion)) (roundAdvanceBoundary::current) prior original) 1 := by
  apply roundAdvanceTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (.move .feedUnion) : Option ForestRoundAdvanceLabel) roundAdvanceInitial)
  rw [roundAdvanceSetLive,roundAdvanceLive,roundAdvanceSetLive]
  rfl

private def roundAdvanceFeedRun (prior current original : List RoundAdvanceSymbol) :
    RoundAdvanceRun (roundAdvanceCfg (some (.move .feedUnion)) (roundAdvanceBoundary::current) prior.reverse original)
      (roundAdvanceCfg (some roundAdvanceUnionEntry) (prior++roundAdvanceBoundary::current) [] original) (prior.length+1) := by
  let part := roundAdvancePart .feedUnion
  let tapes := roundAdvanceTapes (roundAdvanceBoundary::current) prior.reverse original
  have run := part.runAll (host := roundAdvanceProgram) rfl prior.reverse tapes rfl rfl
  have packed : part.afterTapes prior.reverse [] tapes = roundAdvanceTapes (prior++roundAdvanceBoundary::current) [] original := by
    change Function.update (Function.update tapes 0 ([]++prior.reverse.reverse++roundAdvanceBoundary::current)) 13 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,roundAdvanceSetLive,roundAdvanceSetPrior]
  rwa [packed,List.length_reverse] at run

private noncomputable def roundAdvanceUnionRun {n : ℕ} (prior current : Arcs (Fin n)) (held : List RoundAdvanceSymbol) :
    let input := encodeSteinerForestRoundGraphUnion prior current
    let output := steinerForestCanonicalRoundGraphWord (prior ∪ current)
    RoundAdvanceRun (roundAdvanceCfg (some roundAdvanceUnionEntry) input [] held)
      (roundAdvanceCfg (some .finishUnion) output [] held) (steinerUnaryForestRoundGraphUnionClock.eval input.length) := by
  intro input output
  let extra := Function.update (fun _ : Fin 15 => []) 14 held
  have vacant (slot : Fin 13) : extra (roundAdvanceUnionSlots slot) = [] := by
    apply Function.update_of_ne
    intro eq
    have val : slot.val = 14 := congrArg Fin.val eq
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton roundAdvanceUnionSlots roundAdvanceTag .finishUnion extra vacant rfl
    (initList RoundAdvanceUnion input) 0 input roundAdvanceUnionEntry roundAdvanceInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton roundAdvanceUnionSlots roundAdvanceTag .finishUnion extra vacant rfl
    (haltList RoundAdvanceUnion output) 0 output .finishUnion roundAdvanceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run roundAdvanceUnionSlots roundAdvanceTag .finishUnion extra
    (base := RoundAdvanceUnion.m) (host := roundAdvanceProgram) (fun _ => rfl) (steinerUnaryForestRoundGraphUnionMachine_run prior current)
  rw [begin,finish,show roundAdvanceUnionSlots 0 = 0 from rfl] at run
  have noPrior : Function.update (Function.update (fun _ : Fin 15 => ([] : List RoundAdvanceSymbol)) 14 held) 13 [] =
      Function.update (fun _ => []) 14 held := Function.update_eq_self 13 _
  change EvalsToInTime (TM2.step roundAdvanceProgram) _ (some _) _
  simpa only [extra,roundAdvanceCfg,roundAdvanceTapes,noPrior,input,output] using run

private def roundAdvanceFinishUnion (round original : List RoundAdvanceSymbol) :
    RoundAdvanceRun (roundAdvanceCfg (some .finishUnion) round [] original)
      (roundAdvanceCfg none (roundAdvanceMark false::round) [] []) (original.length+1) := by
  let tapes := roundAdvanceTapes round [] []
  have tick : RoundAdvanceHost.step ⟨some .finishUnion,roundAdvanceInitial,tapes⟩ =
      some (roundAdvanceCfg none (roundAdvanceMark false::round) [] []) := by
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option ForestRoundAdvanceLabel) roundAdvanceInitial)
    change Function.update (Function.update tapes 14 []) 0 (roundAdvanceMark false::round) = _
    simp only [tapes,roundAdvanceSetOriginal,roundAdvanceSetLive]
  have clear := roundAdvanceErase 14 .finishUnion (roundAdvanceWriteFlag false) rfl tapes rfl _ tick original
  rwa [show Function.update tapes 14 original = roundAdvanceTapes round [] original from roundAdvanceSetOriginal ..] at clear

private def roundAdvanceInspectFalse (reply prior original : List RoundAdvanceSymbol)
    (missed : reply.head? = some (steinerForestCanonicalRoundServiceFlag false)) :
    RoundAdvanceRun (roundAdvanceCfg (some .inspect) reply prior original)
      (roundAdvanceCfg (some .clearForMiss) reply prior original) 1 := by
  refine roundAdvanceTick ?_
  change some (TM2.stepAux (roundAdvanceProgram .inspect) roundAdvanceInitial (roundAdvanceTapes reply prior original)) = _
  simp only [roundAdvanceProgram,TM2.stepAux,roundAdvanceLive,roundAdvanceRegister,missed]
  rfl

private def roundAdvanceMissTransfer (reply prior original : List RoundAdvanceSymbol) :
    RoundAdvanceRun (roundAdvanceCfg (some .clearForMiss) reply prior.reverse original.reverse)
      (roundAdvanceCfg none (roundAdvanceMark true::original) [] []) (reply.length+prior.length+original.length+4) := by
  let a := roundAdvanceTapes [] prior.reverse original.reverse
  have tick₁ : RoundAdvanceHost.step ⟨some .clearForMiss,roundAdvanceInitial,a⟩ =
      some (roundAdvanceCfg (some .clearPriorForMiss) [] prior.reverse original.reverse) := by
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ForestRoundAdvanceLabel.clearPriorForMiss) roundAdvanceInitial)
    exact roundAdvanceSetLive [] prior.reverse original.reverse []
  have clear := roundAdvanceErase 0 .clearForMiss (roundAdvanceNext .clearPriorForMiss) rfl a rfl _ tick₁ reply
  rw [show Function.update a 0 reply = roundAdvanceTapes reply prior.reverse original.reverse from roundAdvanceSetLive ..] at clear
  let b := roundAdvanceTapes [] [] original.reverse
  have tick₂ : RoundAdvanceHost.step ⟨some .clearPriorForMiss,roundAdvanceInitial,b⟩ =
      some (roundAdvanceCfg (some (.move .restoreOriginal)) [] [] original.reverse) := by
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .restoreOriginal) : Option ForestRoundAdvanceLabel) roundAdvanceInitial)
    exact roundAdvanceSetPrior [] [] original.reverse []
  have release := roundAdvanceErase 13 .clearPriorForMiss (roundAdvanceNext (.move .restoreOriginal)) rfl b rfl _ tick₂ prior.reverse
  rw [show Function.update b 13 prior.reverse = roundAdvanceTapes [] prior.reverse original.reverse from roundAdvanceSetPrior ..,
    List.length_reverse] at release
  let part := roundAdvancePart .restoreOriginal
  have move := part.runAll (host := roundAdvanceProgram) rfl original.reverse b rfl rfl
  have installed : part.afterTapes original.reverse [] b = roundAdvanceTapes original [] [] := by
    change Function.update (Function.update b 0 ([]++original.reverse.reverse++[])) 14 [] = _
    simp only [b,List.nil_append,List.append_nil,List.reverse_reverse,roundAdvanceSetLive,roundAdvanceSetOriginal]
  rw [installed,List.length_reverse] at move
  have restore : RoundAdvanceRun (roundAdvanceCfg (some (.move .restoreOriginal)) [] [] original.reverse)
      (roundAdvanceCfg (some .finishMiss) original [] []) (original.length+1) := move
  have mark : RoundAdvanceRun (roundAdvanceCfg (some .finishMiss) original [] [])
      (roundAdvanceCfg none (roundAdvanceMark true::original) [] []) 1 := by
    apply roundAdvanceTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option ForestRoundAdvanceLabel) roundAdvanceInitial)
    rw [roundAdvanceLive,roundAdvanceSetLive]
  change RoundAdvanceRun (roundAdvanceCfg (some .clearForMiss) reply prior.reverse original.reverse) _ _ at clear
  have all := roundAdvanceThen (roundAdvanceThen (roundAdvanceThen clear release) restore) mark
  simpa only [show reply.length+1+(prior.length+1)+(original.length+1)+1 = reply.length+prior.length+original.length+4 by omega]
    using all

private def roundAdvanceInspectShort (reply prior original : List RoundAdvanceSymbol)
    (notYes : reply.head? ≠ some (steinerForestCanonicalRoundServiceFlag true))
    (notNo : reply.head? ≠ some (steinerForestCanonicalRoundServiceFlag false)) :
    RoundAdvanceRun (roundAdvanceCfg (some .inspect) reply prior original)
      (roundAdvanceCfg (some .clearPriorForShort) reply prior original) 1 := by
  apply roundAdvanceTick
  change some (TM2.stepAux (roundAdvanceProgram .inspect) roundAdvanceInitial (roundAdvanceTapes reply prior original)) = _
  have one := decide_eq_false notYes
  have two := decide_eq_false notNo
  simp only [roundAdvanceProgram,TM2.stepAux,roundAdvanceLive,roundAdvanceRegister,one,two,Bool.cond_false]
  rfl

private def roundAdvanceShortTransfer (reply prior original : List RoundAdvanceSymbol) :
    RoundAdvanceRun (roundAdvanceCfg (some .clearPriorForShort) reply prior.reverse original.reverse)
      (roundAdvanceCfg none reply [] []) (prior.length+original.length+2) := by
  let a := roundAdvanceTapes reply [] original.reverse
  have tick₁ : RoundAdvanceHost.step ⟨some .clearPriorForShort,roundAdvanceInitial,a⟩ =
      some (roundAdvanceCfg (some .clearOriginalForShort) reply [] original.reverse) := by
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ForestRoundAdvanceLabel.clearOriginalForShort) roundAdvanceInitial)
    exact roundAdvanceSetPrior reply [] original.reverse []
  have first := roundAdvanceErase 13 .clearPriorForShort (roundAdvanceNext .clearOriginalForShort) rfl a rfl _ tick₁ prior.reverse
  rw [show Function.update a 13 prior.reverse = roundAdvanceTapes reply prior.reverse original.reverse from roundAdvanceSetPrior ..,
    List.length_reverse] at first
  let b := roundAdvanceTapes reply [] []
  have tick₂ : RoundAdvanceHost.step ⟨some .clearOriginalForShort,roundAdvanceInitial,b⟩ =
      some (roundAdvanceCfg none reply [] []) := by
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option ForestRoundAdvanceLabel) roundAdvanceInitial)
    exact roundAdvanceSetOriginal reply [] [] []
  have second := roundAdvanceErase 14 .clearOriginalForShort roundAdvanceHalt rfl b rfl _ tick₂ original.reverse
  rw [show Function.update b 14 original.reverse = roundAdvanceTapes reply [] original.reverse from roundAdvanceSetOriginal ..,
    List.length_reverse] at second
  change RoundAdvanceRun (roundAdvanceCfg (some .clearPriorForShort) reply prior.reverse original.reverse) _ _ at first
  simpa only [show prior.length+1+(original.length+1) = prior.length+original.length+2 by omega]
    using roundAdvanceThen first second

private theorem roundAdvanceMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def roundAdvanceServed {n : ℕ} (G prior current : Arcs (Fin n)) :
    let reply := steinerForestCanonicalRoundServiceFlag true::steinerForestCanonicalRoundGraphWord current
    let input := encodeSteinerForestRoundAdvance G prior reply
    TM2OutputsInTime RoundAdvanceHost input (some (steinerForestEarlyPersistentStateWord (false,prior ∪ current)))
      (steinerUnaryForestRoundAdvanceClock.eval input.length) := by
  intro reply input
  let original := steinerForestCanonicalRoundGraphWord G
  let old := steinerForestCanonicalRoundGraphWord prior
  let fresh := steinerForestCanonicalRoundGraphWord current
  let combined := encodeSteinerForestRoundGraphUnion prior current
  let out := steinerForestCanonicalRoundGraphWord (prior ∪ current)
  have prepare := roundAdvancePrepare G prior reply
  have served := roundAdvanceInspectTrue fresh old.reverse original.reverse
  have pack := roundAdvanceFeedRun old fresh original.reverse
  have merged := roundAdvanceUnionRun prior current original.reverse
  have finish := roundAdvanceFinishUnion out original.reverse
  have run := roundAdvanceThen (roundAdvanceThen (roundAdvanceThen (roundAdvanceThen prepare served) pack) merged) finish
  rw [roundAdvanceSingleton,roundAdvanceSingleton] at run
  have measured : input.length = original.length+old.length+fresh.length+3 := by
    change (original++roundAdvanceBoundary::(old++roundAdvanceBoundary::steinerForestCanonicalRoundServiceFlag true::fresh)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have packedLength : combined.length = old.length+fresh.length+1 := by
    change (old++roundAdvanceBoundary::fresh).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have bound := roundAdvanceMono steinerUnaryForestRoundGraphUnionClock (show combined.length ≤ input.length by omega)
  change steinerUnaryForestRoundGraphUnionClock.eval combined.length ≤ steinerUnaryForestRoundGraphUnionClock.eval input.length at bound
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+old.length+2+1+(old.length+1)+steinerUnaryForestRoundGraphUnionClock.eval combined.length+
    (original.reverse.length+1) ≤ steinerUnaryForestRoundAdvanceClock.eval input.length
  simp only [steinerUnaryForestRoundAdvanceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    List.length_reverse]
  omega

private noncomputable def roundAdvanceMissed {n : ℕ} (G prior current : Arcs (Fin n)) :
    let reply := steinerForestCanonicalRoundServiceFlag false::steinerForestCanonicalRoundGraphWord current
    let input := encodeSteinerForestRoundAdvance G prior reply
    TM2OutputsInTime RoundAdvanceHost input (some (steinerForestEarlyPersistentStateWord (true,G)))
      (steinerUnaryForestRoundAdvanceClock.eval input.length) := by
  intro reply input
  let original := steinerForestCanonicalRoundGraphWord G
  let old := steinerForestCanonicalRoundGraphWord prior
  have prepare := roundAdvancePrepare G prior reply
  have missed := roundAdvanceInspectFalse reply old.reverse original.reverse rfl
  have install := roundAdvanceMissTransfer reply old original
  have run := roundAdvanceThen (roundAdvanceThen prepare missed) install
  rw [roundAdvanceSingleton,roundAdvanceSingleton] at run
  have measured : input.length = original.length+old.length+reply.length+2 := by
    change (original++roundAdvanceBoundary::(old++roundAdvanceBoundary::reply)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+old.length+2+1+(reply.length+old.length+original.length+4) ≤
    steinerUnaryForestRoundAdvanceClock.eval input.length
  simp only [steinerUnaryForestRoundAdvanceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- Apply the actual flag from a complete service check. -/
noncomputable def steinerUnaryForestRoundAdvanceMachine_run {n : ℕ} (G prior current : Arcs (Fin n)) (served : Bool) :
    let reply := steinerForestCanonicalRoundServiceFlag served::steinerForestCanonicalRoundGraphWord current
    let input := encodeSteinerForestRoundAdvance G prior reply
    TM2OutputsInTime RoundAdvanceHost input
      (some (steinerForestEarlyPersistentStateWord (steinerForestRoundAdvanceState G prior current served)))
      (steinerUnaryForestRoundAdvanceClock.eval input.length) := by
  cases served
  · exact roundAdvanceMissed G prior current
  · exact roundAdvanceServed G prior current

/-- The exact shortage reply passes through without a new graph state. -/
noncomputable def steinerUnaryForestRoundAdvanceMachine_run_short {n : ℕ} (G prior : Arcs (Fin n)) (reply : List RoundAdvanceSymbol)
    (notYes : reply.head? ≠ some (steinerForestCanonicalRoundServiceFlag true))
    (notNo : reply.head? ≠ some (steinerForestCanonicalRoundServiceFlag false)) :
    let input := encodeSteinerForestRoundAdvance G prior reply
    TM2OutputsInTime RoundAdvanceHost input (some reply) (steinerUnaryForestRoundAdvanceClock.eval input.length) := by
  intro input
  let original := steinerForestCanonicalRoundGraphWord G
  let old := steinerForestCanonicalRoundGraphWord prior
  have prepare := roundAdvancePrepare G prior reply
  have detect := roundAdvanceInspectShort reply old.reverse original.reverse notYes notNo
  have clear := roundAdvanceShortTransfer reply old original
  have run := roundAdvanceThen (roundAdvanceThen prepare detect) clear
  rw [roundAdvanceSingleton,roundAdvanceSingleton] at run
  have measured : input.length = original.length+old.length+reply.length+2 := by
    change (original++roundAdvanceBoundary::(old++roundAdvanceBoundary::reply)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+old.length+2+1+(old.length+original.length+2) ≤ steinerUnaryForestRoundAdvanceClock.eval input.length
  simp only [steinerUnaryForestRoundAdvanceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- A completed service reply advances an active state by the exact paper recurrence. -/
noncomputable def steinerUnaryForestRoundAdvanceMachine_run_prefix {n : ℕ} (G prior : Arcs (Fin n)) (h : ℕ)
    (trace : List (Fin n × Fin n)) (samples : EarlyRoundSample G h) (source target : Fin n)
    (last : trace.getLast? = some (source,target)) :
    let current := expandHeightForest G (earlyMetricAt G h trace samples)
    let reply := steinerForestCanonicalRoundServiceAnswer current source target
    let input := encodeSteinerForestRoundAdvance G prior reply
    TM2OutputsInTime RoundAdvanceHost input
      (some (steinerForestEarlyPersistentStateWord (earlyPersistentRoundStep G h trace samples (false,prior))))
      (steinerUnaryForestRoundAdvanceClock.eval input.length) := by
  intro current reply input
  have run := steinerUnaryForestRoundAdvanceMachine_run G prior current (decide (source ∈ reaches current target))
  dsimp only at run
  rw [steinerForestRoundAdvanceState_source G prior h trace samples source target last] at run
  exact run

end OnlineReachabilityPreservers
