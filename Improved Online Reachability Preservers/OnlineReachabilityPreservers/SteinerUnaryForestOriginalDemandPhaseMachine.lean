import OnlineReachabilityPreservers.SteinerUnaryForestOriginalDemandFreshMachine

/-! Consume one early slot only at a first non-self arrival. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A skip, an arrival using an early slot, or an arrival after the early cutoff. -/
inductive SteinerOriginalDemandPhase where
  | ignored | early | late
  deriving DecidableEq

/-- The remaining early budget is a count of distinct non-self requests. -/
def steinerOriginalDemandPhaseStep (fresh : Bool) (remaining : ℕ) : SteinerOriginalDemandPhase × ℕ :=
  if fresh then
    match remaining with
    | 0 => (.late,0)
    | left+1 => (.early,left)
  else (.ignored,remaining)

/-- The one-step phase decision and budget agree with exact chronological take and drop. -/
theorem steinerOriginalDemandPhaseStep_trace {n : ℕ} (cutoff : ℕ) (past : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    let previous := distinctNonselfTrace past
    let current := distinctNonselfTrace (past++[demand])
    let reply := steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand previous) (cutoff-previous.length)
    reply.2 = cutoff-current.length ∧
      current.take cutoff = previous.take cutoff++(if reply.1 = .early then [demand] else []) ∧
      current.drop cutoff = previous.drop cutoff++(if reply.1 = .late then [demand] else []) := by
  intro previous current reply
  have trace := steinerForestOriginalDemandFresh_append demand past
  change current = if steinerForestOriginalDemandFresh demand previous then previous++[demand] else previous at trace
  cases fresh : steinerForestOriginalDemandFresh demand previous with
  | false =>
    simp [reply,steinerOriginalDemandPhaseStep,fresh,trace]
  | true =>
    have appended : current = previous++[demand] := by simpa only [fresh,ite_true] using trace
    by_cases fits : previous.length < cutoff
    · have remaining : cutoff-previous.length = (cutoff-(previous.length+1))+1 := by omega
      have step : reply = (.early,cutoff-(previous.length+1)) := by
        simp [reply,steinerOriginalDemandPhaseStep,fresh,remaining]
      have enough : (previous++[demand]).length ≤ cutoff := by
        simp only [List.length_append,List.length_singleton]
        omega
      have oldTake := List.take_of_length_le (l := previous) fits.le
      have newTake := List.take_of_length_le enough
      have oldDrop := List.drop_eq_nil_of_le (as := previous) fits.le
      have newDrop := List.drop_eq_nil_of_le enough
      simp [step,appended,oldTake,newTake,oldDrop,newDrop]
    · have spent : cutoff ≤ previous.length := Nat.le_of_not_gt fits
      have remaining : cutoff-previous.length = 0 := Nat.sub_eq_zero_of_le spent
      have step : reply = (.late,0) := by simp [reply,steinerOriginalDemandPhaseStep,fresh,remaining]
      have spentNow : cutoff-(previous.length+1) = 0 := by omega
      simp [step,appended,spentNow,List.take_append_of_le_length spent,List.drop_append_of_le_length spent]

private abbrev OriginalDemandPhaseSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalDemandPhaseWord := List OriginalDemandPhaseSymbol

/-- The reply distinguishes an ignored request, an early request, and a late request. -/
def steinerOriginalDemandPhaseFlag : SteinerOriginalDemandPhase → OriginalDemandPhaseSymbol
  | .ignored => steinerForestOriginalDemandNonselfFlag false
  | .early => steinerForestOriginalDemandNonselfFlag true
  | .late => Sum.inr (Sum.inr (Sum.inl (some .finished)))

private def originalDemandPhaseTally : OriginalDemandPhaseSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (some true)))))
private def originalDemandPhaseBoundary : OriginalDemandPhaseSymbol := Sum.inl ()

private def originalDemandPhaseBudget (remaining : ℕ) (suffix : OriginalDemandPhaseWord) : OriginalDemandPhaseWord :=
  List.replicate remaining originalDemandPhaseTally++originalDemandPhaseBoundary::suffix

/-- The native novelty flag precedes the remaining early budget. -/
def encodeSteinerOriginalDemandPhase (fresh : Bool) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestOriginalDemandNonselfFlag fresh::originalDemandPhaseBudget remaining suffix

/-- Return the phase and updated count before the untouched suffix. -/
def steinerOriginalDemandPhaseAnswer (fresh : Bool) (remaining : ℕ) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  let reply := steinerOriginalDemandPhaseStep fresh remaining
  steinerOriginalDemandPhaseFlag reply.1::originalDemandPhaseBudget reply.2 suffix

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalDemandPhaseSymbol := steinerUnaryForestOriginalDemandFreshMachine.Γk₀Fin

private abbrev OriginalDemandPhaseCode :=
  StackMachineTag.Program (Fin 1) OriginalDemandPhaseSymbol Unit (Option OriginalDemandPhaseSymbol)
private def originalDemandPhaseReturn (phase : SteinerOriginalDemandPhase) : OriginalDemandPhaseCode :=
  push 0 (fun _ => steinerOriginalDemandPhaseFlag phase) (load (fun _ => none) halt)

private def originalDemandPhaseCode : OriginalDemandPhaseCode :=
  pop 0 (fun _ => id) <|
    branch (fun seen => decide (seen = some (steinerForestOriginalDemandNonselfFlag true)))
      (pop 0 (fun _ => id) <|
        branch (fun seen => decide (seen = some originalDemandPhaseTally))
          (originalDemandPhaseReturn .early)
          (push 0 (fun _ => originalDemandPhaseBoundary) (originalDemandPhaseReturn .late)))
      (originalDemandPhaseReturn .ignored)

/-- Read the novelty flag and consume one tally exactly when an early slot applies. -/
abbrev steinerUnaryForestOriginalDemandPhaseMachine : FinTM2 where
  K := Fin 1
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalDemandPhaseSymbol
  Λ := Unit
  main := ()
  σ := Option OriginalDemandPhaseSymbol
  initialState := none
  m _ := originalDemandPhaseCode

/-- One native transition suffices, for any count and arbitrary remaining input. -/
def steinerUnaryForestOriginalDemandPhaseMachine_run (fresh : Bool) (remaining : ℕ)
    (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    TM2OutputsInTime steinerUnaryForestOriginalDemandPhaseMachine (encodeSteinerOriginalDemandPhase fresh remaining suffix)
      (some (steinerOriginalDemandPhaseAnswer fresh remaining suffix)) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  cases fresh <;> cases remaining <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk none (none : Option OriginalDemandPhaseSymbol))
    funext slot
    fin_cases slot
    rfl

end OnlineReachabilityPreservers
