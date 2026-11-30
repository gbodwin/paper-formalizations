import OnlineReachabilityPreservers.SteinerUnaryForestOriginalLastDemandMachine

/-! Add one arrival to the original fixed graph and fair tape context. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalRoundAppendSymbol := SteinerForestScheduledLegEndpointSymbol
private def originalRoundAppendBoundary : OriginalRoundAppendSymbol := Sum.inl ()
private abbrev originalRoundAppendEnd := steinerForestOriginalRoundChronologyEnd

/-- The next original demand precedes the unchanged context for the revealed prefix. -/
def encodeSteinerForestOriginalRoundAppend {n : ℕ} (demand : Fin n × Fin n)
    (context : List OriginalRoundAppendSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestOriginalRoundArrivalWord demand++originalRoundAppendBoundary::context

private instance originalRoundAppendJobEq : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance originalRoundAppendPacketEq : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance originalRoundAppendChoiceEq : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance originalRoundAppendSeedEq : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalRoundAppendSymbol := steinerUnaryForestOriginalLastDemandMachine.Γk₀Fin

private inductive ForestOriginalRoundAppendMove where
  | saveArrival | saveChronology | emitArrival | emitChronology
  deriving DecidableEq
private instance : Fintype ForestOriginalRoundAppendMove where
  elems := {.saveArrival,.saveChronology,.emitArrival,.emitChronology}
  complete part := by cases part <;> decide

private inductive ForestOriginalRoundAppendLabel where
  | move (part : ForestOriginalRoundAppendMove)
  | restoreMarker
  deriving Fintype

private abbrev OriginalRoundAppendRegister := Option OriginalRoundAppendSymbol
private abbrev OriginalRoundAppendCode :=
  StackMachineTag.Program (Fin 3) OriginalRoundAppendSymbol ForestOriginalRoundAppendLabel OriginalRoundAppendRegister

private def originalRoundAppendMove (source destination : Fin 3) (apart : source ≠ destination)
    (stop : Option OriginalRoundAppendSymbol) (part : ForestOriginalRoundAppendMove)
    (after : Option ForestOriginalRoundAppendLabel) :
    StackPrefixMove (Fin 3) OriginalRoundAppendSymbol ForestOriginalRoundAppendLabel OriginalRoundAppendRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := .move part
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalRoundAppendPart : ForestOriginalRoundAppendMove →
    StackPrefixMove (Fin 3) OriginalRoundAppendSymbol ForestOriginalRoundAppendLabel OriginalRoundAppendRegister
  | .saveArrival => originalRoundAppendMove 0 1 (by decide) (some originalRoundAppendBoundary) .saveArrival (some (.move .saveChronology))
  | .saveChronology => originalRoundAppendMove 0 2 (by decide) (some originalRoundAppendEnd) .saveChronology (some .restoreMarker)
  | .emitArrival => originalRoundAppendMove 1 0 (by decide) none .emitArrival (some (.move .emitChronology))
  | .emitChronology => originalRoundAppendMove 2 0 (by decide) none .emitChronology none

private def originalRoundAppendProgram : ForestOriginalRoundAppendLabel → OriginalRoundAppendCode
  | .move part => (originalRoundAppendPart part).code
  | .restoreMarker => push 0 (fun _ => originalRoundAppendEnd)
      (load (fun _ => none) (goto fun _ => .move .emitArrival))

/-- Insert the new raw arrival immediately before the fixed continuation of the round context. -/
abbrev steinerUnaryForestOriginalRoundAppendMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalRoundAppendSymbol
  Λ := ForestOriginalRoundAppendLabel
  σ := OriginalRoundAppendRegister
  m := originalRoundAppendProgram
  main := .move .saveArrival
  initialState := none

private abbrev OriginalRoundAppendHost := steinerUnaryForestOriginalRoundAppendMachine

/-- The context insertion uses two linear scans of each moved word. -/
noncomputable def steinerUnaryForestOriginalRoundAppendClock : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C 1

private def originalRoundAppendTapes (live arrival chronology : List OriginalRoundAppendSymbol) :
    Fin 3 → List OriginalRoundAppendSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 2 chronology) 1 arrival) 0 live

private def originalRoundAppendCfg (label : Option ForestOriginalRoundAppendLabel)
    (live arrival chronology : List OriginalRoundAppendSymbol) : OriginalRoundAppendHost.Cfg :=
  ⟨label,none,originalRoundAppendTapes live arrival chronology⟩

private abbrev OriginalRoundAppendRun (a b : OriginalRoundAppendHost.Cfg) (time : ℕ) :=
  EvalsToInTime OriginalRoundAppendHost.step a (some b) time

private def originalRoundAppendThen {a b c : OriginalRoundAppendHost.Cfg} {x y : ℕ}
    (first : OriginalRoundAppendRun a b x) (second : OriginalRoundAppendRun b c y) : OriginalRoundAppendRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem originalRoundAppendSetLive (live arrival chronology next : List OriginalRoundAppendSymbol) :
    Function.update (originalRoundAppendTapes live arrival chronology) 0 next = originalRoundAppendTapes next arrival chronology :=
  Function.update_idem ..

private theorem originalRoundAppendSetArrival (live arrival chronology next : List OriginalRoundAppendSymbol) :
    Function.update (originalRoundAppendTapes live arrival chronology) 1 next = originalRoundAppendTapes live next chronology := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalRoundAppendSetChronology (live arrival chronology next : List OriginalRoundAppendSymbol) :
    Function.update (originalRoundAppendTapes live arrival chronology) 2 next = originalRoundAppendTapes live arrival next := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalRoundAppendSingleton (label : Option ForestOriginalRoundAppendLabel) (word : List OriginalRoundAppendSymbol) :
    originalRoundAppendCfg label word [] [] = ⟨label,none,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label none)
  simp only [originalRoundAppendTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 3 => []) 0 word slot

private def originalRoundAppendSaveArrival (word original : List OriginalRoundAppendSymbol)
    (valid : originalRoundAppendBoundary ∉ word) :
    OriginalRoundAppendRun (originalRoundAppendCfg (some (.move .saveArrival)) (word++originalRoundAppendBoundary::original) [] [])
      (originalRoundAppendCfg (some (.move .saveChronology)) original word.reverse []) (word.length+1) := by
  let part := originalRoundAppendPart .saveArrival
  let tapes := originalRoundAppendTapes (word++originalRoundAppendBoundary::original) [] []
  have allowed (token : OriginalRoundAppendSymbol) (member : token ∈ word) : part.accept (some token) = true :=
    decide_eq_true (fun eq => valid ((Option.some.inj eq) ▸ member))
  have run := part.run (host := originalRoundAppendProgram) rfl word (originalRoundAppendBoundary::original) tapes rfl allowed rfl
  have after : part.afterTapes word (originalRoundAppendBoundary::original) tapes =
      originalRoundAppendTapes original word.reverse [] := by
    change Function.update (Function.update tapes 1 ([]++word.reverse++[])) 0 original = _
    simp only [tapes,List.nil_append,List.append_nil,originalRoundAppendSetArrival,originalRoundAppendSetLive]
  rwa [after] at run

private def originalRoundAppendSaveChronology (word rest arrival : List OriginalRoundAppendSymbol)
    (valid : originalRoundAppendEnd ∉ word) :
    OriginalRoundAppendRun (originalRoundAppendCfg (some (.move .saveChronology)) (word++originalRoundAppendEnd::rest) arrival [])
      (originalRoundAppendCfg (some .restoreMarker) rest arrival word.reverse) (word.length+1) := by
  let part := originalRoundAppendPart .saveChronology
  let tapes := originalRoundAppendTapes (word++originalRoundAppendEnd::rest) arrival []
  have allowed (token : OriginalRoundAppendSymbol) (member : token ∈ word) : part.accept (some token) = true :=
    decide_eq_true (fun eq => valid ((Option.some.inj eq) ▸ member))
  have run := part.run (host := originalRoundAppendProgram) rfl word (originalRoundAppendEnd::rest) tapes rfl allowed rfl
  have after : part.afterTapes word (originalRoundAppendEnd::rest) tapes =
      originalRoundAppendTapes rest arrival word.reverse := by
    change Function.update (Function.update tapes 2 ([]++word.reverse++[])) 0 rest = _
    simp only [tapes,List.nil_append,List.append_nil,originalRoundAppendSetChronology,originalRoundAppendSetLive]
  rwa [after] at run

private def originalRoundAppendRestore (rest word arrival : List OriginalRoundAppendSymbol) :
    OriginalRoundAppendRun (originalRoundAppendCfg (some .restoreMarker) rest arrival.reverse word.reverse)
      (originalRoundAppendCfg none (word++arrival++originalRoundAppendEnd::rest) [] []) (arrival.length+word.length+3) := by
  let tail := originalRoundAppendEnd::rest
  have step : OriginalRoundAppendRun (originalRoundAppendCfg (some .restoreMarker) rest arrival.reverse word.reverse)
      (originalRoundAppendCfg (some (.move .emitArrival)) tail arrival.reverse word.reverse) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .emitArrival) : Option ForestOriginalRoundAppendLabel) none)
    exact originalRoundAppendSetLive rest arrival.reverse word.reverse tail
  let a := originalRoundAppendPart .emitArrival
  let first := originalRoundAppendTapes tail arrival.reverse word.reverse
  have emit := a.runAll (host := originalRoundAppendProgram) rfl arrival.reverse first rfl rfl
  have inserted : a.afterTapes arrival.reverse [] first = originalRoundAppendTapes (arrival++tail) [] word.reverse := by
    change Function.update (Function.update first 0 ([]++arrival.reverse.reverse++tail)) 1 [] = _
    simp only [first,List.nil_append,List.reverse_reverse,originalRoundAppendSetLive,originalRoundAppendSetArrival]
  rw [inserted,List.length_reverse] at emit
  let b := originalRoundAppendPart .emitChronology
  let second := originalRoundAppendTapes (arrival++tail) [] word.reverse
  have restore := b.runAll (host := originalRoundAppendProgram) rfl word.reverse second rfl rfl
  have context : b.afterTapes word.reverse [] second = originalRoundAppendTapes (word++arrival++tail) [] [] := by
    change Function.update (Function.update second 0 ([]++word.reverse.reverse++(arrival++tail))) 2 [] = _
    simp only [second,List.nil_append,List.reverse_reverse,List.append_assoc,originalRoundAppendSetLive,originalRoundAppendSetChronology]
  rw [context,List.length_reverse] at restore
  have new : OriginalRoundAppendRun (originalRoundAppendCfg (some (.move .emitArrival)) tail arrival.reverse word.reverse)
      (originalRoundAppendCfg (some (.move .emitChronology)) (arrival++tail) [] word.reverse) (arrival.length+1) := emit
  have old : OriginalRoundAppendRun (originalRoundAppendCfg (some (.move .emitChronology)) (arrival++tail) [] word.reverse)
      (originalRoundAppendCfg none (word++arrival++tail) [] []) (word.length+1) := restore
  simpa only [show 1+(arrival.length+1)+(word.length+1) = arrival.length+word.length+3 by omega]
    using originalRoundAppendThen (originalRoundAppendThen step new) old

/-- Appending a raw demand constructs exactly the context for the next prefix in linear time. -/
noncomputable def steinerUnaryForestOriginalRoundAppendMachine_run {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n) :
    let input := encodeSteinerForestOriginalRoundAppend demand (steinerForestOriginalScheduledRoundContext h graph arrivals tape)
    let output := steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape
    TM2OutputsInTime OriginalRoundAppendHost input (some output) (steinerUnaryForestOriginalRoundAppendClock.eval input.length) := by
  intro input output
  let old := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let added := steinerForestOriginalRoundArrivalWord demand
  let earlier := steinerForestOriginalRoundChronology h graph arrivals
  let cut := steinerForestOriginalRoundContext_chronologyCut h graph tape
  let rest := Classical.choose cut
  have context : old = earlier++originalRoundAppendEnd::rest := Classical.choose_spec cut arrivals
  have next : output = earlier++added++originalRoundAppendEnd::rest := by
    rw [show output = _ from Classical.choose_spec cut (arrivals++[demand]),
      steinerForestOriginalRoundChronology_append]
  have first := originalRoundAppendSaveArrival added old (steinerForestOriginalRoundArrivalWord_safe demand)
  have second := originalRoundAppendSaveChronology earlier rest added.reverse
    (steinerForestOriginalRoundChronology_safe h graph arrivals)
  have third := originalRoundAppendRestore rest earlier added
  rw [← context] at second
  rw [← next] at third
  have run := originalRoundAppendThen (originalRoundAppendThen first second) third
  rw [originalRoundAppendSingleton,originalRoundAppendSingleton] at run
  have measured : input.length = added.length+earlier.length+rest.length+2 := by
    change (added++originalRoundAppendBoundary::old).length = _
    rw [context]
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change added.length+1+(earlier.length+1)+(added.length+earlier.length+3) ≤
    steinerUnaryForestOriginalRoundAppendClock.eval input.length
  simp only [steinerUnaryForestOriginalRoundAppendClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The original context grows by precisely the length of the new serialized request. -/
theorem steinerForestOriginalRoundContext_append_length {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n) :
    (steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape).length =
      (steinerForestOriginalScheduledRoundContext h graph arrivals tape).length+
        (steinerForestOriginalRoundArrivalWord demand).length := by
  obtain ⟨rest,cut⟩ := steinerForestOriginalRoundContext_chronologyCut h graph tape
  rw [cut (arrivals++[demand]),cut arrivals,steinerForestOriginalRoundChronology_append]
  simp only [List.length_append,List.length_cons]
  omega

end OnlineReachabilityPreservers
