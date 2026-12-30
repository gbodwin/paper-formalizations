import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoundAppendMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoundServiceMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRoundAdvanceMachine

/-! Advance an active early prefix while keeping its exact encoded context for the next arrival. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ChronologicalStepSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ChronologicalStepAppend := steinerUnaryForestOriginalRoundAppendMachine
private abbrev ChronologicalStepRound (h : ℕ) := steinerUnaryForestOriginalRoundServiceMachine h
private abbrev ChronologicalStepAdvance := steinerUnaryForestRoundAdvanceMachine
private abbrev ChronologicalStepRoundLabel := (ChronologicalStepRound 0).Λ
private abbrev ChronologicalStepRoundRegister := (ChronologicalStepRound 0).σ
private def chronologicalStepBoundary : ChronologicalStepSymbol := Sum.inl ()

/-- The original canonical graph and previous purchases precede the next demand and exact old context. -/
def encodeSteinerForestOriginalChronologicalStep {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) :
    List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestRoundAdvance graph.toFinset prior
    (encodeSteinerForestOriginalRoundAppend demand (steinerForestOriginalScheduledRoundContext h graph arrivals tape))

/-- Keep the updated context immediately before the exact new state or shortage reply. -/
def steinerForestOriginalChronologicalStepAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (demand : Fin n × Fin n) (reply : List ChronologicalStepSymbol) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape++chronologicalStepBoundary::reply

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ChronologicalStepSymbol := ChronologicalStepAdvance.Γk₀Fin
private instance : Fintype ChronologicalStepAppend.Λ := ChronologicalStepAppend.ΛFin
private instance : Fintype ChronologicalStepAppend.σ := ChronologicalStepAppend.σFin
private instance : Fintype ChronologicalStepRoundLabel := (ChronologicalStepRound 0).ΛFin
private instance : Fintype ChronologicalStepRoundRegister := (ChronologicalStepRound 0).σFin
private instance : Fintype ChronologicalStepAdvance.Λ := ChronologicalStepAdvance.ΛFin
private instance : Fintype ChronologicalStepAdvance.σ := ChronologicalStepAdvance.σFin

private inductive ForestOriginalChronologicalMove where
  | archiveOriginal | archivePrior | feedGraphs | emitContext
  deriving DecidableEq
private instance : Fintype ForestOriginalChronologicalMove where
  elems := {.archiveOriginal,.archivePrior,.feedGraphs,.emitContext}
  complete part := by cases part <;> decide

private inductive ForestOriginalChronologicalLabel where
  | move (part : ForestOriginalChronologicalMove)
  | copyContext | restoreContext | separate
  | append (label : ChronologicalStepAppend.Λ)
  | round (label : ChronologicalStepRoundLabel)
  | advance (label : ChronologicalStepAdvance.Λ)
  deriving Fintype

private abbrev ChronologicalStepRegister :=
  Option ChronologicalStepSymbol × ChronologicalStepAppend.σ × ChronologicalStepRoundRegister × ChronologicalStepAdvance.σ
private abbrev ChronologicalStepCode :=
  StackMachineTag.Program (Fin 105) ChronologicalStepSymbol ForestOriginalChronologicalLabel ChronologicalStepRegister
private def chronologicalStepRegister (seen : Option ChronologicalStepSymbol) : ChronologicalStepRegister :=
  (seen,ChronologicalStepAppend.initialState,(ChronologicalStepRound 0).initialState,ChronologicalStepAdvance.initialState)
private def chronologicalStepInitial := chronologicalStepRegister none

private def chronologicalStepAppendEntry : ForestOriginalChronologicalLabel := .append ChronologicalStepAppend.main
private def chronologicalStepRoundEntry : ForestOriginalChronologicalLabel := .round (ChronologicalStepRound 0).main
private def chronologicalStepAdvanceEntry : ForestOriginalChronologicalLabel := .advance ChronologicalStepAdvance.main
private def chronologicalStepAppendSlots : Fin 3 ↪ Fin 105 := Fin.castLEEmb (by decide)
private def chronologicalStepRoundSlots : Fin 102 ↪ Fin 105 := Fin.castLEEmb (by decide)
private def chronologicalStepAdvanceSlots : Fin 15 ↪ Fin 105 := Fin.castLEEmb (by decide)

private def chronologicalStepAppendTag :
    StackMachineTag ChronologicalStepSymbol ChronologicalStepSymbol ChronologicalStepAppend.Λ ForestOriginalChronologicalLabel
      ChronologicalStepAppend.σ ChronologicalStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,(ChronologicalStepRound 0).initialState,ChronologicalStepAdvance.initialState)
  readRegister r := r.2.1
  writeLabel := .append
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chronologicalStepRoundTag :
    StackMachineTag ChronologicalStepSymbol ChronologicalStepSymbol ChronologicalStepRoundLabel ForestOriginalChronologicalLabel
      ChronologicalStepRoundRegister ChronologicalStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ChronologicalStepAppend.initialState,r,ChronologicalStepAdvance.initialState)
  readRegister r := r.2.2.1
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chronologicalStepAdvanceTag :
    StackMachineTag ChronologicalStepSymbol ChronologicalStepSymbol ChronologicalStepAdvance.Λ ForestOriginalChronologicalLabel
      ChronologicalStepAdvance.σ ChronologicalStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ChronologicalStepAppend.initialState,(ChronologicalStepRound 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .advance
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chronologicalStepMove (source destination : Fin 105) (apart : source ≠ destination)
    (delimiter : Option ChronologicalStepSymbol) (insert : List ChronologicalStepSymbol) (part : ForestOriginalChronologicalMove)
    (after : Option ForestOriginalChronologicalLabel) :
    StackPrefixMove (Fin 105) ChronologicalStepSymbol ForestOriginalChronologicalLabel ChronologicalStepRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := chronologicalStepInitial
  record := chronologicalStepRegister
  read := Prod.fst
  read_record _ := rfl

private def chronologicalStepPart : ForestOriginalChronologicalMove →
    StackPrefixMove (Fin 105) ChronologicalStepSymbol ForestOriginalChronologicalLabel ChronologicalStepRegister
  | .archiveOriginal => chronologicalStepMove 0 103 (by decide) (some chronologicalStepBoundary) [chronologicalStepBoundary]
      .archiveOriginal (some (.move .archivePrior))
  | .archivePrior => chronologicalStepMove 0 103 (by decide) (some chronologicalStepBoundary) [chronologicalStepBoundary]
      .archivePrior (some chronologicalStepAppendEntry)
  | .feedGraphs => chronologicalStepMove 103 0 (by decide) none [] .feedGraphs (some chronologicalStepAdvanceEntry)
  | .emitContext => chronologicalStepMove 102 0 (by decide) none [] .emitContext none

private def chronologicalStepCopy : StackWordCopy (Fin 105) ChronologicalStepSymbol ForestOriginalChronologicalLabel ChronologicalStepRegister where
  source := 0
  scratch := 104
  destination := 102
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyContext
  restore := .restoreContext
  after := some chronologicalStepRoundEntry
  initial := chronologicalStepInitial
  record := chronologicalStepRegister
  read := Prod.fst
  read_record _ := rfl

private def chronologicalStepProgram (h : ℕ) : ForestOriginalChronologicalLabel → ChronologicalStepCode
  | .move part => (chronologicalStepPart part).code
  | .append label => StackIndexEmbedding.statement chronologicalStepAppendSlots
      (chronologicalStepAppendTag.returningStatement .copyContext (ChronologicalStepAppend.m label))
  | .copyContext => chronologicalStepCopy.scanCode
  | .restoreContext => chronologicalStepCopy.restorePart.code
  | .round label => StackIndexEmbedding.statement chronologicalStepRoundSlots
      (chronologicalStepRoundTag.returningStatement (.move .feedGraphs) ((ChronologicalStepRound h).m label))
  | .advance label => StackIndexEmbedding.statement chronologicalStepAdvanceSlots
      (chronologicalStepAdvanceTag.returningStatement .separate (ChronologicalStepAdvance.m label))
  | .separate => push 0 (fun _ => chronologicalStepBoundary)
      (load (fun _ => chronologicalStepInitial) (goto fun _ => .move .emitContext))

/-- Append one original demand, round and check it, and advance the saved active purchases. -/
abbrev steinerUnaryForestOriginalChronologicalStepMachine (h : ℕ) : FinTM2 where
  K := Fin 105
  k₀ := 0
  k₁ := 0
  Γ _ := ChronologicalStepSymbol
  Λ := ForestOriginalChronologicalLabel
  σ := ChronologicalStepRegister
  m := chronologicalStepProgram h
  main := .move .archiveOriginal
  initialState := chronologicalStepInitial

private abbrev ChronologicalStepHost := steinerUnaryForestOriginalChronologicalStepMachine

private noncomputable def chronologicalStepAdvanceBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+steinerUnaryForestOriginalRoundServiceSize h

/-- Three native children and the linear transfers give a polynomial clock in the initial frame. -/
noncomputable def steinerUnaryForestOriginalChronologicalStepClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRoundAppendClock+steinerUnaryForestOriginalRoundServiceClock h+
    steinerUnaryForestRoundAdvanceClock.comp (chronologicalStepAdvanceBound h)+Polynomial.C 3*Polynomial.X

private def chronologicalStepGraphFields {n : ℕ} (G prior : Arcs (Fin n)) : List ChronologicalStepSymbol :=
  steinerForestCanonicalRoundGraphWord G++chronologicalStepBoundary::
    (steinerForestCanonicalRoundGraphWord prior++[chronologicalStepBoundary])

private theorem chronologicalStepAdvanceFrame {n : ℕ} (G prior : Arcs (Fin n)) (reply : List ChronologicalStepSymbol) :
    encodeSteinerForestRoundAdvance G prior reply = chronologicalStepGraphFields G prior++reply := by
  simp only [encodeSteinerForestRoundAdvance,chronologicalStepGraphFields,List.append_assoc,List.cons_append]
  rfl

private theorem chronologicalStepGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    chronologicalStepBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

/-- The original context has no outer separator before its complete encoded fields. -/
theorem steinerForestOriginalChronologicalContext_safe {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) : (Sum.inl () : SteinerForestScheduledLegEndpointSymbol) ∉
      steinerForestOriginalScheduledRoundContext h graph arrivals tape := by
  intro member
  simp only [steinerForestOriginalScheduledRoundContext,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at member
  have boundary : (Sum.inl () : ChronologicalStepSymbol) ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) := by
    intro eq
    cases eq
  rcases member with ⟨_,_,same⟩ | (same | ⟨_,_,same⟩ | same)
  · cases same
  · exact boundary same
  · cases same
  · exact boundary same

private def chronologicalStepTapes (live context graphs : List ChronologicalStepSymbol) : Fin 105 → List ChronologicalStepSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 103 graphs) 102 context) 0 live
private def chronologicalStepCfg (h : ℕ) (label : Option ForestOriginalChronologicalLabel)
    (live context graphs : List ChronologicalStepSymbol) : (ChronologicalStepHost h).Cfg :=
  ⟨label,chronologicalStepInitial,chronologicalStepTapes live context graphs⟩
private abbrev ChronologicalStepRun {h : ℕ} (a b : (ChronologicalStepHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (ChronologicalStepHost h).step a (some b) time
private def chronologicalStepThen {h : ℕ} {a b c : (ChronologicalStepHost h).Cfg} {x y : ℕ}
    (first : ChronologicalStepRun (h := h) a b x) (second : ChronologicalStepRun (h := h) b c y) :
    ChronologicalStepRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem chronologicalStepSetLive (live context graphs next : List ChronologicalStepSymbol) :
    Function.update (chronologicalStepTapes live context graphs) 0 next = chronologicalStepTapes next context graphs :=
  Function.update_idem ..

private theorem chronologicalStepSetContext (live context graphs next : List ChronologicalStepSymbol) :
    Function.update (chronologicalStepTapes live context graphs) 102 next = chronologicalStepTapes live next graphs := by
  unfold chronologicalStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 105) ≠ 102),Function.update_idem]

private theorem chronologicalStepSetGraphs (live context graphs next : List ChronologicalStepSymbol) :
    Function.update (chronologicalStepTapes live context graphs) 103 next = chronologicalStepTapes live context next := by
  unfold chronologicalStepTapes
  rw [Function.update_comm (by decide : (0 : Fin 105) ≠ 103),Function.update_comm (by decide : (102 : Fin 105) ≠ 103),
    Function.update_idem]

private theorem chronologicalStepSingleton (h : ℕ) (label : Option ForestOriginalChronologicalLabel)
    (word : List ChronologicalStepSymbol) :
    chronologicalStepCfg h label word [] [] = ⟨label,chronologicalStepInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label chronologicalStepInitial)
  simp only [chronologicalStepTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 105 => []) 0 word slot

private theorem chronologicalStepVacant (context graphs : List ChronologicalStepSymbol) (slot : Fin 105) (below : slot.val < 102) :
    chronologicalStepTapes [] context graphs slot = [] := by
  have noContext : slot ≠ 102 := by
    intro same
    have val : slot.val = 102 := congrArg Fin.val same
    omega
  have noGraphs : slot ≠ 103 := by
    intro same
    have val : slot.val = 103 := congrArg Fin.val same
    omega
  simp [chronologicalStepTapes,Function.update_apply,noContext,noGraphs]

private def chronologicalStepArchive (h : ℕ) {n : ℕ} (G prior : Arcs (Fin n)) (incoming : List ChronologicalStepSymbol) :
    let graphs := chronologicalStepGraphFields G prior
    ChronologicalStepRun (h := h)
      (chronologicalStepCfg h (some (.move .archiveOriginal)) (encodeSteinerForestRoundAdvance G prior incoming) [] [])
      (chronologicalStepCfg h (some chronologicalStepAppendEntry) incoming [] graphs.reverse) graphs.length := by
  intro graphs
  let orig := steinerForestCanonicalRoundGraphWord G
  let old := steinerForestCanonicalRoundGraphWord prior
  let tail := old++chronologicalStepBoundary::incoming
  let archived := chronologicalStepBoundary::orig.reverse
  let a := chronologicalStepPart .archiveOriginal
  let first := chronologicalStepTapes (encodeSteinerForestRoundAdvance G prior incoming) [] []
  have aSafe (token : ChronologicalStepSymbol) (member : token ∈ orig) : a.accept (some token) = true :=
    decide_eq_true (fun same => chronologicalStepGraphSafe G ((Option.some.inj same) ▸ member))
  have save := a.run (host := chronologicalStepProgram h) rfl orig (chronologicalStepBoundary::tail) first rfl aSafe rfl
  have kept : a.afterTapes orig (chronologicalStepBoundary::tail) first = chronologicalStepTapes tail [] archived := by
    change Function.update (Function.update first 103 ([chronologicalStepBoundary]++orig.reverse++[])) 0 tail = _
    simp only [first,archived,List.append_nil,List.singleton_append,chronologicalStepSetGraphs,chronologicalStepSetLive]
  rw [kept] at save
  let b := chronologicalStepPart .archivePrior
  let second := chronologicalStepTapes tail [] archived
  have bSafe (token : ChronologicalStepSymbol) (member : token ∈ old) : b.accept (some token) = true :=
    decide_eq_true (fun same => chronologicalStepGraphSafe prior ((Option.some.inj same) ▸ member))
  have saveOld := b.run (host := chronologicalStepProgram h) rfl old (chronologicalStepBoundary::incoming) second rfl bSafe rfl
  have completed : b.afterTapes old (chronologicalStepBoundary::incoming) second =
      chronologicalStepTapes incoming [] graphs.reverse := by
    have reverse : graphs.reverse = [chronologicalStepBoundary]++old.reverse++archived := by
      simp only [graphs,chronologicalStepGraphFields,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.append_assoc,List.singleton_append,orig,old,archived,List.nil_append]
    change Function.update (Function.update second 103 ([chronologicalStepBoundary]++old.reverse++archived)) 0 incoming = _
    rw [← reverse]
    simp only [second,chronologicalStepSetGraphs,chronologicalStepSetLive]
  rw [completed] at saveOld
  have one : ChronologicalStepRun (h := h)
      (chronologicalStepCfg h (some (.move .archiveOriginal)) (encodeSteinerForestRoundAdvance G prior incoming) [] [])
      (chronologicalStepCfg h (some (.move .archivePrior)) tail [] archived) (orig.length+1) := save
  have two : ChronologicalStepRun (h := h) (chronologicalStepCfg h (some (.move .archivePrior)) tail [] archived)
      (chronologicalStepCfg h (some chronologicalStepAppendEntry) incoming [] graphs.reverse) (old.length+1) := saveOld
  have time : orig.length+1+(old.length+1) = graphs.length := by
    simp only [graphs,chronologicalStepGraphFields,List.length_append,List.length_cons,List.length_nil,orig,old]
    omega
  simpa only [time] using chronologicalStepThen one two

private noncomputable def chronologicalStepAppendRun (h : ℕ) {input output : List ChronologicalStepSymbol}
    {time : ℕ} (native : TM2OutputsInTime ChronologicalStepAppend input (some output) time) (graphs : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some chronologicalStepAppendEntry) input [] graphs)
      (chronologicalStepCfg h (some .copyContext) output [] graphs) time := by
  let extra := chronologicalStepTapes [] [] graphs
  have vacant (slot : Fin 3) : extra (chronologicalStepAppendSlots slot) = [] := by
    apply chronologicalStepVacant [] graphs
    change slot.val < 102
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton chronologicalStepAppendSlots chronologicalStepAppendTag .copyContext
    extra vacant rfl (initList ChronologicalStepAppend input) 0 input chronologicalStepAppendEntry chronologicalStepInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton chronologicalStepAppendSlots chronologicalStepAppendTag .copyContext
    extra vacant rfl (haltList ChronologicalStepAppend output) 0 output .copyContext chronologicalStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run chronologicalStepAppendSlots chronologicalStepAppendTag .copyContext extra
    (base := ChronologicalStepAppend.m) (host := chronologicalStepProgram h) (fun _ => rfl) native
  rw [begin,finish,show chronologicalStepAppendSlots 0 = 0 from rfl,chronologicalStepSetLive,chronologicalStepSetLive] at run
  exact run

private def chronologicalStepCopyRun (h : ℕ) (context graphs : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some .copyContext) context [] graphs)
      (chronologicalStepCfg h (some chronologicalStepRoundEntry) context context.reverse graphs) (2*context.length+2) := by
  let tapes := chronologicalStepTapes context [] graphs
  have run := chronologicalStepCopy.run (host := chronologicalStepProgram h) rfl rfl context tapes rfl rfl
  change ChronologicalStepRun (h := h) (chronologicalStepCfg h (some .copyContext) context [] graphs)
    ⟨some chronologicalStepRoundEntry,chronologicalStepInitial,Function.update tapes 102 (context.reverse++[])⟩
    (2*context.length+2) at run
  rwa [List.append_nil,chronologicalStepSetContext] at run

private noncomputable def chronologicalStepRoundRun (h : ℕ) {input output : List ChronologicalStepSymbol}
    {time : ℕ} (native : TM2OutputsInTime (ChronologicalStepRound h) input (some output) time)
    (context graphs : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some chronologicalStepRoundEntry) input context graphs)
      (chronologicalStepCfg h (some (.move .feedGraphs)) output context graphs) time := by
  let extra := chronologicalStepTapes [] context graphs
  have vacant (slot : Fin 102) : extra (chronologicalStepRoundSlots slot) = [] :=
    chronologicalStepVacant context graphs _ slot.isLt
  have begin := StackIndexEmbedding.mountedReturn_singleton chronologicalStepRoundSlots chronologicalStepRoundTag (.move .feedGraphs)
    extra vacant rfl (initList (ChronologicalStepRound h) input) 0 input chronologicalStepRoundEntry chronologicalStepInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton chronologicalStepRoundSlots chronologicalStepRoundTag (.move .feedGraphs)
    extra vacant rfl (haltList (ChronologicalStepRound h) output) 0 output (.move .feedGraphs) chronologicalStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run chronologicalStepRoundSlots chronologicalStepRoundTag (.move .feedGraphs) extra
    (base := (ChronologicalStepRound h).m) (host := chronologicalStepProgram h) (fun _ => rfl) native
  rw [begin,finish,show chronologicalStepRoundSlots 0 = 0 from rfl,chronologicalStepSetLive,chronologicalStepSetLive] at run
  exact run

private def chronologicalStepFeed (h : ℕ) (reply context graphs : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some (.move .feedGraphs)) reply context graphs.reverse)
      (chronologicalStepCfg h (some chronologicalStepAdvanceEntry) (graphs++reply) context []) (graphs.length+1) := by
  let tapes := chronologicalStepTapes reply context graphs.reverse
  let part := chronologicalStepPart .feedGraphs
  have run := part.runAll (host := chronologicalStepProgram h) rfl graphs.reverse tapes rfl rfl
  have framed : part.afterTapes graphs.reverse [] tapes = chronologicalStepTapes (graphs++reply) context [] := by
    change Function.update (Function.update tapes 0 ([]++graphs.reverse.reverse++reply)) 103 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,chronologicalStepSetLive,chronologicalStepSetGraphs]
  rwa [framed,List.length_reverse] at run

private noncomputable def chronologicalStepAdvanceRun (h : ℕ) {input output : List ChronologicalStepSymbol}
    {time : ℕ} (native : TM2OutputsInTime ChronologicalStepAdvance input (some output) time) (context : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some chronologicalStepAdvanceEntry) input context [])
      (chronologicalStepCfg h (some .separate) output context []) time := by
  let extra := chronologicalStepTapes [] context []
  have vacant (slot : Fin 15) : extra (chronologicalStepAdvanceSlots slot) = [] := by
    apply chronologicalStepVacant context []
    change slot.val < 102
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton chronologicalStepAdvanceSlots chronologicalStepAdvanceTag .separate
    extra vacant rfl (initList ChronologicalStepAdvance input) 0 input chronologicalStepAdvanceEntry chronologicalStepInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton chronologicalStepAdvanceSlots chronologicalStepAdvanceTag .separate
    extra vacant rfl (haltList ChronologicalStepAdvance output) 0 output .separate chronologicalStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run chronologicalStepAdvanceSlots chronologicalStepAdvanceTag .separate extra
    (base := ChronologicalStepAdvance.m) (host := chronologicalStepProgram h) (fun _ => rfl) native
  rw [begin,finish,show chronologicalStepAdvanceSlots 0 = 0 from rfl,chronologicalStepSetLive,chronologicalStepSetLive] at run
  exact run

private def chronologicalStepEmit (h : ℕ) (context reply : List ChronologicalStepSymbol) :
    ChronologicalStepRun (h := h) (chronologicalStepCfg h (some .separate) reply context.reverse [])
      (chronologicalStepCfg h none (context++chronologicalStepBoundary::reply) [] []) (context.length+2) := by
  let tail := chronologicalStepBoundary::reply
  have tick : ChronologicalStepRun (h := h) (chronologicalStepCfg h (some .separate) reply context.reverse [])
      (chronologicalStepCfg h (some (.move .emitContext)) tail context.reverse []) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .emitContext) : Option ForestOriginalChronologicalLabel) chronologicalStepInitial)
    exact chronologicalStepSetLive reply context.reverse [] tail
  let tapes := chronologicalStepTapes tail context.reverse []
  let part := chronologicalStepPart .emitContext
  have move := part.runAll (host := chronologicalStepProgram h) rfl context.reverse tapes rfl rfl
  have copied : part.afterTapes context.reverse [] tapes = chronologicalStepTapes (context++tail) [] [] := by
    change Function.update (Function.update tapes 0 ([]++context.reverse.reverse++tail)) 102 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,chronologicalStepSetLive,chronologicalStepSetContext]
  rw [copied,List.length_reverse] at move
  have emit : ChronologicalStepRun (h := h) (chronologicalStepCfg h (some (.move .emitContext)) tail context.reverse [])
      (chronologicalStepCfg h none (context++tail) [] []) (context.length+1) := move
  simpa only [show 1+(context.length+1) = context.length+2 by omega] using chronologicalStepThen tick emit

private theorem chronologicalStepMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1600000 in
private noncomputable def chronologicalStepCompose (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n)
    (reply state : List ChronologicalStepSymbol)
    (round : let context := steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape
      TM2OutputsInTime (ChronologicalStepRound h) context (some reply)
        ((steinerUnaryForestOriginalRoundServiceClock h).eval context.length))
    (advance : let framed := encodeSteinerForestRoundAdvance graph.toFinset prior reply
      TM2OutputsInTime ChronologicalStepAdvance framed (some state) (steinerUnaryForestRoundAdvanceClock.eval framed.length)) :
    let input := encodeSteinerForestOriginalChronologicalStep h graph arrivals tape prior demand
    let output := steinerForestOriginalChronologicalStepAnswer h graph arrivals tape demand state
    TM2OutputsInTime (ChronologicalStepHost h) input (some output)
      ((steinerUnaryForestOriginalChronologicalStepClock h).eval input.length) := by
  intro input output
  let old := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let ctx := steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape
  let new := steinerForestOriginalRoundArrivalWord demand
  let appendInput := encodeSteinerForestOriginalRoundAppend demand old
  let graphs := chronologicalStepGraphFields graph.toFinset prior
  let full := encodeSteinerForestRoundAdvance graph.toFinset prior reply
  have frameEq : full = graphs++reply := chronologicalStepAdvanceFrame graph.toFinset prior reply
  have original := chronologicalStepArchive h graph.toFinset prior appendInput
  have append := chronologicalStepAppendRun h (steinerUnaryForestOriginalRoundAppendMachine_run h graph arrivals tape demand) graphs.reverse
  have keep := chronologicalStepCopyRun h ctx graphs.reverse
  have compute := chronologicalStepRoundRun h round ctx.reverse graphs.reverse
  have feed := chronologicalStepFeed h reply ctx.reverse graphs
  have update := chronologicalStepAdvanceRun h advance ctx.reverse
  change ChronologicalStepRun (h := h) (chronologicalStepCfg h (some chronologicalStepAdvanceEntry) full ctx.reverse [])
    (chronologicalStepCfg h (some .separate) state ctx.reverse []) (steinerUnaryForestRoundAdvanceClock.eval full.length) at update
  rw [frameEq] at update
  have finish := chronologicalStepEmit h ctx state
  have run := chronologicalStepThen (chronologicalStepThen (chronologicalStepThen (chronologicalStepThen
    (chronologicalStepThen (chronologicalStepThen original append) keep) compute) feed) update) finish
  rw [chronologicalStepSingleton,chronologicalStepSingleton] at run
  have ctxGrows : ctx.length = old.length+new.length := steinerForestOriginalRoundContext_append_length h graph arrivals tape demand
  have appendSize : appendInput.length = ctx.length+1 := by
    change (new++chronologicalStepBoundary::old).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have allBytes : input.length = graphs.length+ctx.length+1 := by
    change (encodeSteinerForestRoundAdvance graph.toFinset prior appendInput).length = _
    rw [chronologicalStepAdvanceFrame,List.length_append,appendSize]
    change graphs.length+(ctx.length+1) = graphs.length+ctx.length+1
    omega
  have bothMarkers : 2 ≤ graphs.length := by
    simp only [graphs,chronologicalStepGraphFields,List.length_append,List.length_cons,List.length_nil]
    omega
  have copyFits : ctx.length ≤ input.length := by omega
  have appendFits : appendInput.length ≤ input.length := by omega
  have a := chronologicalStepMonotone steinerUnaryForestOriginalRoundAppendClock appendFits
  have b := chronologicalStepMonotone (steinerUnaryForestOriginalRoundServiceClock h) copyFits
  change steinerUnaryForestOriginalRoundAppendClock.eval appendInput.length ≤
    steinerUnaryForestOriginalRoundAppendClock.eval input.length at a
  change (steinerUnaryForestOriginalRoundServiceClock h).eval ctx.length ≤
    (steinerUnaryForestOriginalRoundServiceClock h).eval input.length at b
  have replyFits : reply.length ≤ (steinerUnaryForestOriginalRoundServiceSize h).eval input.length :=
    (steinerForestOriginalRoundServiceOutput_length_le h round).trans
      (chronologicalStepMonotone (steinerUnaryForestOriginalRoundServiceSize h) copyFits)
  have fullFits : full.length ≤ (chronologicalStepAdvanceBound h).eval input.length := by
    simp only [frameEq,List.length_append,chronologicalStepAdvanceBound,Polynomial.eval_add,Polynomial.eval_X]
    omega
  have c := chronologicalStepMonotone steinerUnaryForestRoundAdvanceClock fullFits
  change steinerUnaryForestRoundAdvanceClock.eval full.length ≤
    steinerUnaryForestRoundAdvanceClock.eval ((chronologicalStepAdvanceBound h).eval input.length) at c
  have fullLength : full.length = (graphs++reply).length := congrArg List.length frameEq
  rw [← fullLength] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change graphs.length+steinerUnaryForestOriginalRoundAppendClock.eval appendInput.length+(2*ctx.length+2)+
    (steinerUnaryForestOriginalRoundServiceClock h).eval ctx.length+(graphs.length+1)+
    steinerUnaryForestRoundAdvanceClock.eval full.length+(ctx.length+2) ≤
      (steinerUnaryForestOriginalChronologicalStepClock h).eval input.length
  simp only [steinerUnaryForestOriginalChronologicalStepClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A complete decode advances the active state by the paper recurrence and carries the exact updated context. -/
noncomputable def steinerUnaryForestOriginalChronologicalStepMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    let input := encodeSteinerForestOriginalChronologicalStep h graph arrivals tape prior demand
    let next := earlyPersistentRoundStep graph.toFinset h (arrivals++[demand]) decoded.1.1 (false,prior)
    let output := steinerForestOriginalChronologicalStepAnswer h graph arrivals tape demand
      (steinerForestEarlyPersistentStateWord next)
    TM2OutputsInTime (ChronologicalStepHost h) input (some output)
      ((steinerUnaryForestOriginalChronologicalStepClock h).eval input.length) := by
  have last : (arrivals++[demand]).getLast? = some demand := by
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  exact chronologicalStepCompose h graph arrivals tape prior demand _ _
    (steinerUnaryForestOriginalRoundServiceMachine_run_decoded h graph (arrivals++[demand]) tape demand last enough read)
    (steinerUnaryForestRoundAdvanceMachine_run_prefix graph.toFinset prior h (arrivals++[demand]) decoded.1.1
      demand.1 demand.2 last)

private def chronologicalStepRoundOutcome (kind : SteinerForestScheduledTierOutcome) : ChronologicalStepSymbol :=
  Sum.inr (Sum.inr (Sum.inl (some kind)))

private theorem chronologicalStepShortHead (reply : List ChronologicalStepSymbol)
    (short : reply.head? = some (chronologicalStepRoundOutcome .sampleShort) ∨
      reply.head? = some (chronologicalStepRoundOutcome .decodeShort)) (target : ChronologicalStepSymbol)
    (sample : chronologicalStepRoundOutcome .sampleShort ≠ target)
    (decode : chronologicalStepRoundOutcome .decodeShort ≠ target) :
    reply.head? ≠ some target := by
  rcases short with stop | stop
  · rw [stop]; exact fun same => sample (Option.some.inj same)
  · rw [stop]; exact fun same => decode (Option.some.inj same)

/-- Either short reply survives the entire chronological step with the updated original context. -/
noncomputable def steinerUnaryForestOriginalChronologicalStepMachine_run_short {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n)
    (short : let reply := steinerForestOriginalCanonicalRoundAnswer h graph (arrivals++[demand]) tape
      reply.head? = some (chronologicalStepRoundOutcome .sampleShort) ∨
      reply.head? = some (chronologicalStepRoundOutcome .decodeShort)) :
    let input := encodeSteinerForestOriginalChronologicalStep h graph arrivals tape prior demand
    let reply := steinerForestOriginalCanonicalRoundAnswer h graph (arrivals++[demand]) tape
    let output := steinerForestOriginalChronologicalStepAnswer h graph arrivals tape demand reply
    TM2OutputsInTime (ChronologicalStepHost h) input (some output)
      ((steinerUnaryForestOriginalChronologicalStepClock h).eval input.length) := by
  intro input reply output
  have last : (arrivals++[demand]).getLast? = some demand := by
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  have noFinish := chronologicalStepShortHead reply short (chronologicalStepRoundOutcome .finished) (by decide) (by decide)
  have noYes := chronologicalStepShortHead reply short (steinerForestCanonicalRoundServiceFlag true) (by decide) (by decide)
  have noNo := chronologicalStepShortHead reply short (steinerForestCanonicalRoundServiceFlag false) (by decide) (by decide)
  exact chronologicalStepCompose h graph arrivals tape prior demand reply reply
    (steinerUnaryForestOriginalRoundServiceMachine_run_short h graph (arrivals++[demand]) tape demand last noFinish)
    (steinerUnaryForestRoundAdvanceMachine_run_short graph.toFinset prior reply noYes noNo)

/-- The completed returned frame has the exact context plus a uniformly bounded persistent state. -/
theorem steinerForestOriginalChronologicalStepAnswer_length_le {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n) (state : Bool × Arcs (Fin n)) :
    (steinerForestOriginalChronologicalStepAnswer h graph arrivals tape demand (steinerForestEarlyPersistentStateWord state)).length ≤
      (steinerForestOriginalScheduledRoundContext h graph (arrivals++[demand]) tape).length+n+4+2*n^3 := by
  have size := steinerForestEarlyPersistentStateWord_length_le state
  simp only [steinerForestOriginalChronologicalStepAnswer,List.length_append,List.length_cons]
  omega

private noncomputable def chronologicalStepDecode {n : ℕ} (h : ℕ)
    (graph : List (Fin n × Fin n)) (tape : List Bool) :=
  decodeCompleteSteinerSeed graph.toFinset h
    (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
    (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h))

/-- On every finite tape, the active step returns a new state or the exact live shortage reply. -/
noncomputable def steinerForestOriginalChronologicalStepReply {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) :
    List SteinerForestScheduledLegEndpointSymbol :=
  let next := arrivals++[demand]
  let short := steinerForestOriginalCanonicalRoundAnswer h graph next tape
  if tape.length < steinerBitBudget graph.toFinset h then short
  else match chronologicalStepDecode h graph tape with
    | none => short
    | some decoded => steinerForestEarlyPersistentStateWord (earlyPersistentRoundStep graph.toFinset h next decoded.1.1 (false,prior))

/-- Run the same native chronological step on any finite tape, including either kind of exhaustion. -/
noncomputable def steinerUnaryForestOriginalChronologicalStepMachine_run {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) :
    let input := encodeSteinerForestOriginalChronologicalStep h graph arrivals tape prior demand
    let reply := steinerForestOriginalChronologicalStepReply h graph arrivals tape prior demand
    let output := steinerForestOriginalChronologicalStepAnswer h graph arrivals tape demand reply
    TM2OutputsInTime (ChronologicalStepHost h) input (some output)
      ((steinerUnaryForestOriginalChronologicalStepClock h).eval input.length) := by
  dsimp only [steinerForestOriginalChronologicalStepReply]
  by_cases tooShort : tape.length < steinerBitBudget graph.toFinset h
  · rw [ite_eq_left tooShort]
    exact steinerUnaryForestOriginalChronologicalStepMachine_run_short h graph arrivals tape prior demand
      (Or.inl (steinerForestOriginalCanonicalRoundAnswer_sampleShort h graph (arrivals++[demand]) tape demand.1 tooShort))
  · rw [ite_eq_right tooShort]
    have enough := Nat.le_of_not_gt tooShort
    cases read : chronologicalStepDecode h graph tape with
    | none =>
      exact steinerUnaryForestOriginalChronologicalStepMachine_run_short h graph arrivals tape prior demand
        (Or.inr (steinerForestOriginalCanonicalRoundAnswer_decodeShort h graph (arrivals++[demand]) tape demand.1 enough read))
    | some decoded =>
      exact steinerUnaryForestOriginalChronologicalStepMachine_run_decoded h graph arrivals tape prior demand enough read

end OnlineReachabilityPreservers
