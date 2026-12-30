import OnlineReachabilityPreservers.SteinerUnaryForestOriginalNextArrivalMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalPhaseHistoryMachine

/-! Classify the next original arrival and advance the compact chronological frontier. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ClassifiedArrivalSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ClassifiedArrivalWord := List ClassifiedArrivalSymbol
private abbrev ClassifiedArrivalAdapter := steinerUnaryForestOriginalNextArrivalMachine
private abbrev ClassifiedArrivalClassifier := steinerUnaryForestOriginalRequestPhaseMachine
private abbrev ClassifiedArrivalHistory := steinerUnaryForestOriginalPhaseHistoryMachine

/-- The selected phase and emitted request precede the next exact input frontier. -/
def steinerForestOriginalClassifiedArrivalAnswer {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : ClassifiedArrivalWord) : ClassifiedArrivalWord :=
  let reply := steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand seen) remaining
  steinerOriginalDemandPhaseFlag reply.1::((steinerForestOriginalPhaseAccepted reply.1 demand).flatMap
    steinerForestOriginalRoundArrivalWord++(Sum.inl ())::
    encodeSteinerForestOriginalNextArrival (steinerForestOriginalPhaseHistorySeen reply.1 demand seen) reply.2 suffix)

/-- The frontier updates to the exact next prefix. The emitted rows agree with chronological take and drop. -/
theorem steinerForestOriginalClassifiedArrivalAnswer_trace {n : ℕ} (cutoff : ℕ) (demand : Fin n × Fin n)
    (past : List (Fin n × Fin n)) (suffix : ClassifiedArrivalWord) :
    let previous := distinctNonselfTrace past
    let current := distinctNonselfTrace (past++[demand])
    let reply := steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand previous.reverse)
      (cutoff-previous.length)
    steinerForestOriginalClassifiedArrivalAnswer demand previous.reverse (cutoff-previous.length) suffix =
      steinerOriginalDemandPhaseFlag reply.1::((steinerForestOriginalPhaseAccepted reply.1 demand).flatMap
        steinerForestOriginalRoundArrivalWord++(Sum.inl ())::
        encodeSteinerForestOriginalNextArrival current.reverse (cutoff-current.length) suffix) ∧
    current.take cutoff = previous.take cutoff++(if reply.1 = .early then [demand] else []) ∧
    current.drop cutoff = previous.drop cutoff++(if reply.1 = .late then [demand] else []) := by
  intro previous current reply
  have freshness : steinerForestOriginalDemandFresh demand previous.reverse = steinerForestOriginalDemandFresh demand previous := by
    simp [steinerForestOriginalDemandFresh]
  obtain ⟨quota,early,late⟩ := steinerOriginalDemandPhaseStep_trace cutoff past demand
  have history := steinerForestOriginalPhaseHistorySeen_trace demand past (cutoff-previous.length)
  change steinerForestOriginalPhaseHistorySeen reply.1 demand previous.reverse = current.reverse at history
  have phase : reply = steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand previous)
      (cutoff-previous.length) := by
    change steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand previous.reverse) _ = _
    rw [freshness]
  have remaining : reply.2 = cutoff-current.length := by simpa only [phase] using quota
  refine ⟨?_,?_,?_⟩
  · change steinerOriginalDemandPhaseFlag reply.1::((steinerForestOriginalPhaseAccepted reply.1 demand).flatMap
      steinerForestOriginalRoundArrivalWord++(Sum.inl ())::
      encodeSteinerForestOriginalNextArrival (steinerForestOriginalPhaseHistorySeen reply.1 demand previous.reverse) reply.2 suffix) = _
    rw [history,remaining]
  · simpa only [phase] using early
  · simpa only [phase] using late

private instance : Fintype ClassifiedArrivalSymbol := ClassifiedArrivalAdapter.Γk₀Fin
private instance : Fintype ClassifiedArrivalAdapter.Λ := ClassifiedArrivalAdapter.ΛFin
private instance : Fintype ClassifiedArrivalAdapter.σ := ClassifiedArrivalAdapter.σFin
private instance : Fintype ClassifiedArrivalClassifier.Λ := ClassifiedArrivalClassifier.ΛFin
private instance : Fintype ClassifiedArrivalClassifier.σ := ClassifiedArrivalClassifier.σFin
private instance : Fintype ClassifiedArrivalHistory.Λ := ClassifiedArrivalHistory.ΛFin
private instance : Fintype ClassifiedArrivalHistory.σ := ClassifiedArrivalHistory.σFin

private inductive ClassifiedArrivalLabel where
  | adapt (label : ClassifiedArrivalAdapter.Λ)
  | classify (label : ClassifiedArrivalClassifier.Λ)
  | update (label : ClassifiedArrivalHistory.Λ)
  | finish
  deriving Fintype

private abbrev ClassifiedArrivalRegister := ClassifiedArrivalAdapter.σ × ClassifiedArrivalClassifier.σ × ClassifiedArrivalHistory.σ
private abbrev ClassifiedArrivalCode :=
  StackMachineTag.Program (Fin 8) ClassifiedArrivalSymbol ClassifiedArrivalLabel ClassifiedArrivalRegister

private def classifiedArrivalInitial : ClassifiedArrivalRegister :=
  (ClassifiedArrivalAdapter.initialState,ClassifiedArrivalClassifier.initialState,ClassifiedArrivalHistory.initialState)
private def classifiedArrivalAdapterEntry : ClassifiedArrivalLabel := .adapt ClassifiedArrivalAdapter.main
private def classifiedArrivalClassifierEntry : ClassifiedArrivalLabel := .classify ClassifiedArrivalClassifier.main
private def classifiedArrivalHistoryEntry : ClassifiedArrivalLabel := .update ClassifiedArrivalHistory.main
private def classifiedArrivalSmallSlots : Fin 4 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def classifiedArrivalClassifierSlots : Fin 8 ↪ Fin 8 := Function.Embedding.refl _

private def classifiedArrivalAdapterTag : StackMachineTag ClassifiedArrivalSymbol ClassifiedArrivalSymbol
    ClassifiedArrivalAdapter.Λ ClassifiedArrivalLabel ClassifiedArrivalAdapter.σ ClassifiedArrivalRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .adapt
  writeRegister register := (register,classifiedArrivalInitial.2)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def classifiedArrivalClassifierTag : StackMachineTag ClassifiedArrivalSymbol ClassifiedArrivalSymbol
    ClassifiedArrivalClassifier.Λ ClassifiedArrivalLabel ClassifiedArrivalClassifier.σ ClassifiedArrivalRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .classify
  writeRegister register := (classifiedArrivalInitial.1,register,classifiedArrivalInitial.2.2)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def classifiedArrivalHistoryTag : StackMachineTag ClassifiedArrivalSymbol ClassifiedArrivalSymbol
    ClassifiedArrivalHistory.Λ ClassifiedArrivalLabel ClassifiedArrivalHistory.σ ClassifiedArrivalRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .update
  writeRegister register := (classifiedArrivalInitial.1,classifiedArrivalInitial.2.1,register)
  readRegister register := register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def classifiedArrivalProgram : ClassifiedArrivalLabel → ClassifiedArrivalCode
  | .adapt label => StackIndexEmbedding.statement classifiedArrivalSmallSlots
      (classifiedArrivalAdapterTag.returningStatement classifiedArrivalClassifierEntry (ClassifiedArrivalAdapter.m label))
  | .classify label => StackIndexEmbedding.statement classifiedArrivalClassifierSlots
      (classifiedArrivalClassifierTag.returningStatement classifiedArrivalHistoryEntry (ClassifiedArrivalClassifier.m label))
  | .update label => StackIndexEmbedding.statement classifiedArrivalSmallSlots
      (classifiedArrivalHistoryTag.returningStatement .finish (ClassifiedArrivalHistory.m label))
  | .finish => TM2.Stmt.halt

/-- Read, classify and emit one original arrival with its updated frontier. -/
abbrev steinerUnaryForestOriginalClassifiedArrivalMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 0
  Γ _ := ClassifiedArrivalSymbol
  Λ := ClassifiedArrivalLabel
  main := classifiedArrivalAdapterEntry
  σ := ClassifiedArrivalRegister
  initialState := classifiedArrivalInitial
  m := classifiedArrivalProgram

private abbrev ClassifiedArrivalHost := steinerUnaryForestOriginalClassifiedArrivalMachine
private def classifiedArrivalBlank : Fin 8 → ClassifiedArrivalWord := fun _ => []

private def classifiedArrivalCfg (label : Option ClassifiedArrivalLabel) (word : ClassifiedArrivalWord) :
    ClassifiedArrivalHost.Cfg :=
  ⟨label,classifiedArrivalInitial,Function.update classifiedArrivalBlank 0 word⟩

private abbrev ClassifiedArrivalRun (first last : ClassifiedArrivalHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ClassifiedArrivalHost.step first (some last) ticks

private def classifiedArrivalThen {first middle last : ClassifiedArrivalHost.Cfg} {x y : ℕ}
    (before : ClassifiedArrivalRun first middle x) (after : ClassifiedArrivalRun middle last y) :
    ClassifiedArrivalRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def classifiedArrivalConfigAt {K L R : Type} [DecidableEq K] (port : K) (register : R)
    (label : Option L) (word : ClassifiedArrivalWord) : TM2.Cfg (fun _ : K => ClassifiedArrivalSymbol) L R :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def classifiedArrivalMounted {K L R : Type} [DecidableEq K]
    (slot : K ↪ Fin 8) (port : K) (atZero : slot port = 0)
    (base : L → StackMachineTag.Program K ClassifiedArrivalSymbol L R)
    (tag : StackMachineTag ClassifiedArrivalSymbol ClassifiedArrivalSymbol L ClassifiedArrivalLabel R ClassifiedArrivalRegister)
    (write : tag.writeSymbol = id) (baseEntry : L) (baseRegister : R)
    (register : tag.writeRegister baseRegister = classifiedArrivalInitial) (ret : ClassifiedArrivalLabel)
    (mounted : ∀ label, classifiedArrivalProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label)))
    {input output : ClassifiedArrivalWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (classifiedArrivalConfigAt port baseRegister (some baseEntry) input)
      (some (classifiedArrivalConfigAt port baseRegister none output)) ticks) :
    ClassifiedArrivalRun (classifiedArrivalCfg (some (tag.writeLabel baseEntry)) input)
      (classifiedArrivalCfg (some ret) output) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret classifiedArrivalBlank (fun _ => rfl) write
    (classifiedArrivalConfigAt port baseRegister (some baseEntry) input) port input (tag.writeLabel baseEntry)
    classifiedArrivalInitial rfl register (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret classifiedArrivalBlank (fun _ => rfl) write
    (classifiedArrivalConfigAt port baseRegister none output) port output ret classifiedArrivalInitial rfl register (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret classifiedArrivalBlank mounted run
  rw [start,stop,atZero] at lifted
  exact lifted

/-- A linear clock in the framed history, quota and current request. -/
noncomputable def steinerUnaryForestOriginalClassifiedArrivalClock : Polynomial ℕ := Polynomial.C 24*Polynomial.X

/-- The combined native step takes only the next request and preserves the original unread tail. -/
noncomputable def steinerUnaryForestOriginalClassifiedArrivalMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (remaining : ℕ) (suffix : ClassifiedArrivalWord) :
    let word := steinerForestOriginalRoundArrivalWord demand
    let input := encodeSteinerForestOriginalNextArrival seen remaining (word++suffix)
    let output := steinerForestOriginalClassifiedArrivalAnswer demand seen remaining suffix
    let inspected := (encodeSteinerForestOriginalNextArrival seen remaining word).length
    TM2OutputsInTime steinerUnaryForestOriginalClassifiedArrivalMachine input (some output)
      (steinerUnaryForestOriginalClassifiedArrivalClock.eval inspected) := by
  intro word input output inspected
  let history := seen.flatMap steinerForestOriginalRoundArrivalWord
  let reply := steinerOriginalDemandPhaseStep (steinerForestOriginalDemandFresh demand seen) remaining
  have adapt := classifiedArrivalMounted classifiedArrivalSmallSlots 0 rfl ClassifiedArrivalAdapter.m
    classifiedArrivalAdapterTag rfl ClassifiedArrivalAdapter.main ClassifiedArrivalAdapter.initialState rfl
    classifiedArrivalClassifierEntry (fun _ => rfl) (steinerUnaryForestOriginalNextArrivalMachine_run demand seen remaining suffix)
  have classify := classifiedArrivalMounted classifiedArrivalClassifierSlots 0 rfl ClassifiedArrivalClassifier.m
    classifiedArrivalClassifierTag rfl ClassifiedArrivalClassifier.main ClassifiedArrivalClassifier.initialState rfl
    classifiedArrivalHistoryEntry (fun _ => rfl) (steinerUnaryForestOriginalRequestPhaseMachine_run demand seen remaining suffix)
  have update := classifiedArrivalMounted classifiedArrivalSmallSlots 0 rfl ClassifiedArrivalHistory.m
    classifiedArrivalHistoryTag rfl ClassifiedArrivalHistory.main ClassifiedArrivalHistory.initialState rfl
    .finish (fun _ => rfl) (steinerUnaryForestOriginalPhaseHistoryMachine_run reply.1 demand seen reply.2 suffix)
  have stop : ClassifiedArrivalRun (classifiedArrivalCfg (some .finish) output) (classifiedArrivalCfg none output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have together := classifiedArrivalThen (classifiedArrivalThen (classifiedArrivalThen adapt classify) update) stop
  have singleton (label : Option ClassifiedArrivalLabel) (data : ClassifiedArrivalWord) :
      (classifiedArrivalCfg label data).stk = fun slot => if slot = 0 then data else [] := by
    funext slot
    exact Function.update_apply (fun _ : Fin 8 => []) 0 data slot
  have begin : classifiedArrivalCfg (some classifiedArrivalAdapterEntry) input = initList ClassifiedArrivalHost input :=
    congrArg (TM2.Cfg.mk (some classifiedArrivalAdapterEntry) classifiedArrivalInitial) (singleton (some classifiedArrivalAdapterEntry) input)
  have finish : classifiedArrivalCfg none output = haltList ClassifiedArrivalHost output :=
    congrArg (TM2.Cfg.mk none classifiedArrivalInitial) (singleton none output)
  let classifierSize := (encodeSteinerForestOriginalDemandFresh demand seen []).length
  change ClassifiedArrivalRun (classifiedArrivalCfg (some classifiedArrivalAdapterEntry) input) (classifiedArrivalCfg none output)
    (2*history.length+2*remaining+4*word.length+9+steinerUnaryForestOriginalRequestPhaseClock.eval classifierSize+
      steinerUnaryForestOriginalPhaseHistoryClock.eval word.length+1) at together
  rw [begin,finish] at together
  have size : classifierSize = word.length+history.length+1 := by
    change ((word++history)++[(Sum.inl () : ClassifiedArrivalSymbol)]).length = _
    simp only [List.length_append,List.length_singleton]
  have inspectedSize : inspected = history.length+remaining+word.length+2 := by
    change (history++(Sum.inl ())::(List.replicate remaining _++(Sum.inl ())::word)).length = _
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  refine ⟨together.toEvalsTo,together.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalClassifiedArrivalClock,steinerUnaryForestOriginalRequestPhaseClock,
    steinerUnaryForestOriginalDemandFreshClock,steinerUnaryForestOriginalPhaseHistoryClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,size,inspectedSize]
  omega

end OnlineReachabilityPreservers
