import OnlineReachabilityPreservers.SteinerUnaryForestOriginalNextArrivalMachine

/-! Detect the end of the original arrival stream under a compact history and quota. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalUnreadSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalUnreadWord := List OriginalUnreadSymbol
private def originalUnreadBoundary : OriginalUnreadSymbol := Sum.inl ()
private def originalUnreadTally : OriginalUnreadSymbol :=
  ((encodeSteinerOriginalDemandPhase false 1 []).tail.head?).getD originalUnreadBoundary

/-- Mark whether there is at least one unread symbol in the original stream. -/
def steinerForestOriginalUnreadFlag (present : Bool) : OriginalUnreadSymbol :=
  steinerForestOriginalDemandNonselfFlag present

/-- Prefix the arrival frontier with its availability flag and preserve its full word. -/
def steinerForestOriginalUnreadAnswer {n : ℕ} (seen : List (Fin n × Fin n)) (remaining : ℕ)
    (unread : OriginalUnreadWord) : OriginalUnreadWord :=
  steinerForestOriginalUnreadFlag (!unread.isEmpty)::encodeSteinerForestOriginalNextArrival seen remaining unread

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalUnreadSymbol := steinerUnaryForestOriginalNextArrivalMachine.Γk₀Fin

private inductive OriginalUnreadLabel where
  | save (historyRead : Bool)
  | inspect
  | restore (present : Bool)
  deriving Fintype

private abbrev OriginalUnreadRegister := Option OriginalUnreadSymbol
private abbrev OriginalUnreadCode := StackMachineTag.Program (Fin 2) OriginalUnreadSymbol OriginalUnreadLabel OriginalUnreadRegister
private def originalUnreadSaveAfter (historyRead : Bool) : OriginalUnreadLabel :=
  if historyRead then .inspect else .save true

private def originalUnreadSavePart (historyRead : Bool) :
    StackPrefixMove (Fin 2) OriginalUnreadSymbol OriginalUnreadLabel OriginalUnreadRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some originalUnreadBoundary
  insert := [originalUnreadBoundary]
  again := .save historyRead
  after := some (originalUnreadSaveAfter historyRead)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalUnreadRestorePart (present : Bool) :
    StackPrefixMove (Fin 2) OriginalUnreadSymbol OriginalUnreadLabel OriginalUnreadRegister where
  source := 1
  destination := 0
  apart := by decide
  delimiter := none
  insert := [steinerForestOriginalUnreadFlag present]
  again := .restore present
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalUnreadProgram : OriginalUnreadLabel → OriginalUnreadCode
  | .save historyRead => (originalUnreadSavePart historyRead).code
  | .inspect => peek 0 (fun _ => id) <|
      branch Option.isSome (load (fun _ => none) (goto fun _ => .restore true))
        (load (fun _ => none) (goto fun _ => .restore false))
  | .restore present => (originalUnreadRestorePart present).code

/-- Observe whether the frontier has an unread tail, with its history and quota restored intact. -/
abbrev steinerUnaryForestOriginalUnreadGateMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalUnreadSymbol
  Λ := OriginalUnreadLabel
  main := .save false
  σ := OriginalUnreadRegister
  initialState := none
  m := originalUnreadProgram

private abbrev OriginalUnreadHost := steinerUnaryForestOriginalUnreadGateMachine
private def originalUnreadTapes (live saved : OriginalUnreadWord) : Fin 2 → OriginalUnreadWord :=
  fun slot => if slot = 0 then live else saved
private def originalUnreadCfg (label : Option OriginalUnreadLabel) (live saved : OriginalUnreadWord) : OriginalUnreadHost.Cfg :=
  ⟨label,none,originalUnreadTapes live saved⟩

private abbrev OriginalUnreadRun (first last : OriginalUnreadHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalUnreadHost.step first (some last) ticks

private def originalUnreadThen {first middle last : OriginalUnreadHost.Cfg} {x y : ℕ}
    (before : OriginalUnreadRun first middle x) (after : OriginalUnreadRun middle last y) :
    OriginalUnreadRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalUnreadSetLive (live saved word : OriginalUnreadWord) :
    Function.update (originalUnreadTapes live saved) 0 word = originalUnreadTapes word saved := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalUnreadSetSaved (live saved word : OriginalUnreadWord) :
    Function.update (originalUnreadTapes live saved) 1 word = originalUnreadTapes live word := by
  funext slot
  fin_cases slot <;> rfl

private def originalUnreadSave (historyRead : Bool) (word unread saved : OriginalUnreadWord)
    (safe : originalUnreadBoundary ∉ word) :
    OriginalUnreadRun (originalUnreadCfg (some (.save historyRead)) (word++originalUnreadBoundary::unread) saved)
      (originalUnreadCfg (some (originalUnreadSaveAfter historyRead)) unread (originalUnreadBoundary::(word.reverse++saved)))
      (word.length+1) := by
  let tapes := originalUnreadTapes (word++originalUnreadBoundary::unread) saved
  have accepted (symbol : OriginalUnreadSymbol) (present : symbol ∈ word) :
      (originalUnreadSavePart historyRead).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalUnreadSavePart,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have run := (originalUnreadSavePart historyRead).run (host := originalUnreadProgram)
    rfl word (originalUnreadBoundary::unread) tapes rfl accepted rfl
  change OriginalUnreadRun (originalUnreadCfg (some (.save historyRead)) (word++originalUnreadBoundary::unread) saved)
    ⟨some (originalUnreadSaveAfter historyRead),none,
      Function.update (Function.update tapes 1 ([originalUnreadBoundary]++word.reverse++saved)) 0 unread⟩
    (word.length+1) at run
  simpa only [originalUnreadCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,originalUnreadSetSaved,
    originalUnreadSetLive] using run

private def originalUnreadInspect (unread saved : OriginalUnreadWord) :
    OriginalUnreadRun (originalUnreadCfg (some .inspect) unread saved)
      (originalUnreadCfg (some (.restore (!unread.isEmpty))) unread saved) 1 := by
  cases unread <;> exact ⟨⟨1,rfl⟩,le_rfl⟩

private def originalUnreadRestore (word unread : OriginalUnreadWord) :
    OriginalUnreadRun (originalUnreadCfg (some (.restore (!unread.isEmpty))) unread word.reverse)
      (originalUnreadCfg none (steinerForestOriginalUnreadFlag (!unread.isEmpty)::(word++unread)) []) (word.length+1) := by
  let tapes := originalUnreadTapes unread word.reverse
  have run := (originalUnreadRestorePart (!unread.isEmpty)).runAll (host := originalUnreadProgram)
    rfl word.reverse tapes rfl rfl
  change OriginalUnreadRun (originalUnreadCfg (some (.restore (!unread.isEmpty))) unread word.reverse)
    ⟨none,none,Function.update (Function.update tapes 0
      ([steinerForestOriginalUnreadFlag (!unread.isEmpty)]++word.reverse.reverse++unread)) 1 []⟩ (word.reverse.length+1) at run
  simpa only [originalUnreadCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,List.reverse_reverse,List.length_reverse,
    originalUnreadSetLive,originalUnreadSetSaved] using run

/-- Inspect the unread tail without moving any of it. The clock depends only on the history and quota. -/
noncomputable def steinerUnaryForestOriginalUnreadGateMachine_run {n : ℕ} (seen : List (Fin n × Fin n))
    (remaining : ℕ) (unread : OriginalUnreadWord) :
    let input := encodeSteinerForestOriginalNextArrival seen remaining unread
    let output := steinerForestOriginalUnreadAnswer seen remaining unread
    TM2OutputsInTime steinerUnaryForestOriginalUnreadGateMachine input (some output)
      (2*(seen.flatMap steinerForestOriginalRoundArrivalWord).length+2*remaining+6) := by
  intro input output
  let history := seen.flatMap steinerForestOriginalRoundArrivalWord
  let quota := List.replicate remaining originalUnreadTally
  let framed := history++originalUnreadBoundary::(quota++[originalUnreadBoundary])
  have reverseFramed : framed.reverse = originalUnreadBoundary::(quota.reverse++originalUnreadBoundary::history.reverse) := by
    simp only [framed,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.cons_append]
  have safeHistory : originalUnreadBoundary ∉ history := by
    intro present
    obtain ⟨demand,_,inside⟩ := List.mem_flatMap.mp present
    exact steinerForestOriginalRoundArrivalWord_safe demand inside
  have safeQuota : originalUnreadBoundary ∉ quota := by
    intro present
    have same := List.eq_of_mem_replicate present
    exact (show originalUnreadBoundary ≠ originalUnreadTally from by decide) same
  have saveHistory := originalUnreadSave false history (quota++originalUnreadBoundary::unread) [] safeHistory
  have saveQuota := originalUnreadSave true quota unread (originalUnreadBoundary::(history.reverse++[])) safeQuota
  have inspect := originalUnreadInspect unread framed.reverse
  have restore := originalUnreadRestore framed unread
  rw [reverseFramed] at inspect restore
  simp only [List.append_nil] at saveQuota saveHistory
  have joined := originalUnreadThen (originalUnreadThen (originalUnreadThen saveHistory saveQuota) inspect) restore
  have begin : originalUnreadCfg (some (.save false)) (history++originalUnreadBoundary::(quota++originalUnreadBoundary::unread)) [] =
      initList OriginalUnreadHost input := by
    apply congrArg (TM2.Cfg.mk (some (OriginalUnreadLabel.save false)) none)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalUnreadCfg none (steinerForestOriginalUnreadFlag (!unread.isEmpty)::(framed++unread)) [] =
      haltList OriginalUnreadHost output := by
    have shape : steinerForestOriginalUnreadFlag (!unread.isEmpty)::(framed++unread) = output := by
      change steinerForestOriginalUnreadFlag (!unread.isEmpty)::(framed++unread) =
        steinerForestOriginalUnreadFlag (!unread.isEmpty)::(history++originalUnreadBoundary::(quota++originalUnreadBoundary::unread))
      simp only [framed,List.append_assoc,List.cons_append,List.nil_append]
    rw [shape]
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  rw [begin,stop] at joined
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [framed,history,quota,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

/-- A frontier contains the stored history, the unary quota, two delimiters, and the unread word. -/
theorem encodeSteinerForestOriginalNextArrival_length {n : ℕ} (seen : List (Fin n × Fin n))
    (remaining : ℕ) (unread : OriginalUnreadWord) :
    (encodeSteinerForestOriginalNextArrival seen remaining unread).length =
      (seen.flatMap steinerForestOriginalRoundArrivalWord).length+remaining+unread.length+2 := by
  change ((seen.flatMap steinerForestOriginalRoundArrivalWord)++originalUnreadBoundary::
    (List.replicate remaining originalUnreadTally++originalUnreadBoundary::unread)).length = _
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

/-- A raw encoded arrival list is empty exactly when the original list is empty. -/
theorem steinerForestOriginalRoundArrivals_isEmpty {n : ℕ} (arrivals : List (Fin n × Fin n)) :
    (arrivals.flatMap steinerForestOriginalRoundArrivalWord).isEmpty = arrivals.isEmpty := by
  cases arrivals with
  | nil => rfl
  | cons demand later =>
    change (steinerForestOriginalRoundArrivalWord demand++later.flatMap steinerForestOriginalRoundArrivalWord).isEmpty = false
    apply List.isEmpty_eq_false_iff.mpr
    intro empty
    have size := steinerForestOriginalRoundArrivalWord_length demand
    have laterSize := congrArg List.length empty
    simp only [List.length_append,List.length_nil] at laterSize
    omega

end OnlineReachabilityPreservers
