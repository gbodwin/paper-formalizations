import OnlineReachabilityPreservers.SteinerUnaryForestOriginalActiveReplayMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalFallbackReplayMachine

/-! Complete the early purchase trace with the original-graph fallback when needed. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev EarlyCompletionSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev EarlyCompletionWord := List EarlyCompletionSymbol
private abbrev EarlyCompletionFallback := steinerUnaryForestOriginalFallbackReplayMachine
private def earlyCompletionBoundary : EarlyCompletionSymbol := Sum.inl ()
private def earlyCompletionMark (outcome : SteinerForestScheduledTierOutcome) : EarlyCompletionSymbol :=
  Sum.inr (Sum.inr (Sum.inl (some outcome)))

/-- Prefix the stopped replay reply with the original and same-size empty graphs for fallback. -/
def encodeSteinerForestOriginalEarlyCompletion {n : ℕ} (G : Arcs (Fin n)) (reply : EarlyCompletionWord) :
    List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestCanonicalRoundGraphWord G++earlyCompletionBoundary::
    (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))++earlyCompletionBoundary::reply)

/-- Write each original graph word followed by its outer separator, in chronological order. -/
def steinerForestOriginalEarlyTraceWord {n : ℕ} (graphs : List (Arcs (Fin n))) :
    List SteinerForestScheduledLegEndpointSymbol :=
  graphs.flatMap (fun graph => steinerForestCanonicalRoundGraphWord graph++[earlyCompletionBoundary])

/-- The fallback machine emits the same graph encoding as the active replay. -/
theorem steinerForestOriginalFallbackReplayAnswer_traceWord {n : ℕ} (G : Arcs (Fin n)) (seen : Bool)
    (pending : List (Fin n × Fin n)) :
    steinerForestOriginalFallbackReplayAnswer G seen pending =
      steinerForestOriginalEarlyTraceWord (steinerForestOriginalFallbackPurchases G seen pending) := rfl

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype EarlyCompletionSymbol := EarlyCompletionFallback.Γk₀Fin
private instance : Fintype EarlyCompletionFallback.Λ := EarlyCompletionFallback.ΛFin
private instance : Fintype EarlyCompletionFallback.σ := EarlyCompletionFallback.σFin

private inductive EarlyCompletionMode where
  | finished | fallback (seen : Bool)
  deriving Fintype
private inductive EarlyCompletionMove where
  | saveOriginal | saveEmpty | collect (mode : EarlyCompletionMode)
  | restoreEmpty (seen : Bool) | restoreOriginal (seen : Bool) | emit
  deriving Fintype
private inductive EarlyCompletionLabel where
  | transfer (part : EarlyCompletionMove) | inspect | trace (mode : EarlyCompletionMode)
  | clearOriginal | clearEmpty | fallback (label : EarlyCompletionFallback.Λ)
  deriving Fintype

private abbrev EarlyCompletionRegister := Option EarlyCompletionSymbol × EarlyCompletionFallback.σ
private abbrev EarlyCompletionCode := StackMachineTag.Program (Fin 9) EarlyCompletionSymbol EarlyCompletionLabel EarlyCompletionRegister
private abbrev EarlyCompletionTapes := Fin 9 → EarlyCompletionWord

private def earlyCompletionRegister (mark : Option EarlyCompletionSymbol) : EarlyCompletionRegister := (mark,EarlyCompletionFallback.initialState)
private def earlyCompletionInitial := earlyCompletionRegister none
private def earlyCompletionNext (label : EarlyCompletionLabel) : EarlyCompletionCode := load (fun _ => earlyCompletionInitial) (goto fun _ => label)
private def earlyCompletionEntry : EarlyCompletionLabel := .fallback EarlyCompletionFallback.main
private def earlyCompletionSlots : Fin 6 ↪ Fin 9 := Fin.castLEEmb (by decide)
private def earlyCompletionTag : StackMachineTag EarlyCompletionSymbol EarlyCompletionSymbol EarlyCompletionFallback.Λ EarlyCompletionLabel
    EarlyCompletionFallback.σ EarlyCompletionRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .fallback
  writeRegister state := (none,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCompletionMove (source destination : Fin 9) (apart : source ≠ destination) (delimiter : Option EarlyCompletionSymbol)
    (insert : EarlyCompletionWord) (part : EarlyCompletionMove) (after : Option EarlyCompletionLabel) :
    StackPrefixMove (Fin 9) EarlyCompletionSymbol EarlyCompletionLabel EarlyCompletionRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := after
  initial := earlyCompletionInitial
  record := earlyCompletionRegister
  read := Prod.fst
  read_record _ := rfl

private def earlyCompletionPart : EarlyCompletionMove → StackPrefixMove (Fin 9) EarlyCompletionSymbol EarlyCompletionLabel EarlyCompletionRegister
  | .saveOriginal => earlyCompletionMove 0 6 (by decide) (some earlyCompletionBoundary) [] .saveOriginal (some (.transfer .saveEmpty))
  | .saveEmpty => earlyCompletionMove 0 7 (by decide) (some earlyCompletionBoundary) [] .saveEmpty (some .inspect)
  | .collect mode => earlyCompletionMove 0 8 (by decide) (some earlyCompletionBoundary) [earlyCompletionBoundary]
      (.collect mode) (some (.trace mode))
  | .restoreEmpty seen => earlyCompletionMove 7 0 (by decide) none [earlyCompletionBoundary] (.restoreEmpty seen)
      (some (.transfer (.restoreOriginal seen)))
  | .restoreOriginal seen => earlyCompletionMove 6 0 (by decide) none [earlyCompletionMark (.decided seen)] (.restoreOriginal seen) (some earlyCompletionEntry)
  | .emit => earlyCompletionMove 8 0 (by decide) none [] .emit none

private def earlyCompletionEnd : EarlyCompletionMode → EarlyCompletionCode
  | .finished => pop 0 (fun _ mark => earlyCompletionRegister mark) (earlyCompletionNext .clearOriginal)
  | .fallback seen => earlyCompletionNext (.transfer (.restoreEmpty seen))
private def earlyCompletionDiscard (slot : Fin 9) (again after : EarlyCompletionLabel) : EarlyCompletionCode :=
  pop slot (fun _ mark => earlyCompletionRegister mark) <|
    branch (fun r => r.1.isSome) (earlyCompletionNext again) (earlyCompletionNext after)

private def earlyCompletionProgram : EarlyCompletionLabel → EarlyCompletionCode
  | .transfer part => (earlyCompletionPart part).code
  | .inspect => pop 0 (fun _ mark => earlyCompletionRegister mark) <|
      branch (fun r => decide (r.1 = some (earlyCompletionMark .finished))) (earlyCompletionNext (.trace .finished)) <|
        branch (fun r => decide (r.1 = some (earlyCompletionMark (.decided true))))
          (earlyCompletionNext (.trace (.fallback true))) (earlyCompletionNext (.trace (.fallback false)))
  | .trace mode => peek 0 (fun _ mark => earlyCompletionRegister mark) <|
      branch (fun r => decide (r.1 = some earlyCompletionBoundary)) (earlyCompletionEnd mode) (earlyCompletionNext (.transfer (.collect mode)))
  | .clearOriginal => earlyCompletionDiscard 6 .clearOriginal .clearEmpty
  | .clearEmpty => earlyCompletionDiscard 7 .clearEmpty (.transfer .emit)
  | .fallback label => StackIndexEmbedding.statement earlyCompletionSlots
      (earlyCompletionTag.returningStatement (.transfer .emit) (EarlyCompletionFallback.m label))

/-- Preserve the active purchases and append the exact fallback purchases in the same order. -/
abbrev steinerUnaryForestOriginalEarlyCompletionMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := EarlyCompletionSymbol
  Λ := EarlyCompletionLabel
  σ := EarlyCompletionRegister
  m := earlyCompletionProgram
  main := .transfer .saveOriginal
  initialState := earlyCompletionInitial

private abbrev EarlyCompletionHost := steinerUnaryForestOriginalEarlyCompletionMachine
private def earlyCompletionTapes (live original emptyGraph archive : EarlyCompletionWord) : EarlyCompletionTapes :=
  Function.update (Function.update (Function.update (Function.update (fun _ => []) 8 archive) 7 emptyGraph) 6 original) 0 live
private def earlyCompletionCfg (label : Option EarlyCompletionLabel) (tapes : EarlyCompletionTapes) : EarlyCompletionHost.Cfg :=
  ⟨label,earlyCompletionInitial,tapes⟩
private abbrev EarlyCompletionRun (a b : EarlyCompletionHost.Cfg) (time : ℕ) := EvalsToInTime EarlyCompletionHost.step a (some b) time
private def earlyCompletionThen {a b c : EarlyCompletionHost.Cfg} {x y : ℕ}
    (first : EarlyCompletionRun a b x) (second : EarlyCompletionRun b c y) : EarlyCompletionRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def earlyCompletionTick {a b : EarlyCompletionHost.Cfg} (step : EarlyCompletionHost.step a = some b) :
    EarlyCompletionRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem earlyCompletionSetLive (live original emptyGraph archive next : EarlyCompletionWord) :
    Function.update (earlyCompletionTapes live original emptyGraph archive) 0 next = earlyCompletionTapes next original emptyGraph archive := by
  funext port
  fin_cases port <;> rfl

private theorem earlyCompletionSetOriginal (live original emptyGraph archive next : EarlyCompletionWord) :
    Function.update (earlyCompletionTapes live original emptyGraph archive) 6 next = earlyCompletionTapes live next emptyGraph archive := by
  funext port
  fin_cases port <;> rfl

private theorem earlyCompletionSetEmptyGraph (live original emptyGraph archive next : EarlyCompletionWord) :
    Function.update (earlyCompletionTapes live original emptyGraph archive) 7 next = earlyCompletionTapes live original next archive := by
  funext port
  fin_cases port <;> rfl

private theorem earlyCompletionSetArchive (live original emptyGraph archive next : EarlyCompletionWord) :
    Function.update (earlyCompletionTapes live original emptyGraph archive) 8 next = earlyCompletionTapes live original emptyGraph next := by
  funext port
  fin_cases port <;> rfl

private theorem earlyCompletionRead (live original emptyGraph archive : EarlyCompletionWord) :
    earlyCompletionTapes live original emptyGraph archive 0 = live := Function.update_self ..
private theorem earlyCompletionSingleton (label : Option EarlyCompletionLabel) (live : EarlyCompletionWord) :
    earlyCompletionCfg label (earlyCompletionTapes live [] [] []) = ⟨label,earlyCompletionInitial,fun port => if port = 0 then live else []⟩ := by
  apply congrArg (TM2.Cfg.mk label earlyCompletionInitial)
  simp only [earlyCompletionTapes,Function.update_eq_self]
  exact funext fun port => Function.update_apply (fun _ : Fin 9 => []) 0 live port

private theorem earlyCompletionGraphSafe {n : ℕ} (G : Arcs (Fin n)) : earlyCompletionBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

private theorem earlyCompletionAccept (part : StackPrefixMove (Fin 9) EarlyCompletionSymbol EarlyCompletionLabel EarlyCompletionRegister)
    (delimiter : part.delimiter = some earlyCompletionBoundary) (word : EarlyCompletionWord) (safe : earlyCompletionBoundary ∉ word) :
    ∀ token ∈ word, part.accept (some token) = true := by
  intro token member
  simp only [StackPrefixMove.accept,delimiter]
  exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ member))

private def earlyCompletionPrepare (original emptyGraph reply : EarlyCompletionWord)
    (safeOriginal : earlyCompletionBoundary ∉ original) (safeEmpty : earlyCompletionBoundary ∉ emptyGraph) :
    EarlyCompletionRun (earlyCompletionCfg (some (.transfer .saveOriginal))
      (earlyCompletionTapes (original++earlyCompletionBoundary::(emptyGraph++earlyCompletionBoundary::reply)) [] [] []))
      (earlyCompletionCfg (some .inspect) (earlyCompletionTapes reply original.reverse emptyGraph.reverse []))
      (original.length+1+(emptyGraph.length+1)) := by
  let rest := emptyGraph++earlyCompletionBoundary::reply
  let part := earlyCompletionPart .saveOriginal
  let t0 := earlyCompletionTapes (original++earlyCompletionBoundary::rest) [] [] []
  have orig := part.run (host := earlyCompletionProgram) rfl original (earlyCompletionBoundary::rest) t0 rfl
    (earlyCompletionAccept part rfl original safeOriginal) rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer .saveOriginal)) t0)
    (earlyCompletionCfg (some (.transfer .saveEmpty)) (Function.update (Function.update t0 6 (original.reverse++[])) 0 rest))
    (original.length+1) at orig
  simp only [t0,List.append_nil,earlyCompletionSetOriginal,earlyCompletionSetLive] at orig
  let t1 := earlyCompletionTapes rest original.reverse [] []
  let part := earlyCompletionPart .saveEmpty
  have empty := part.run (host := earlyCompletionProgram) rfl emptyGraph (earlyCompletionBoundary::reply) t1 rfl
    (earlyCompletionAccept part rfl emptyGraph safeEmpty) rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer .saveEmpty)) t1)
    (earlyCompletionCfg (some .inspect) (Function.update (Function.update t1 7 (emptyGraph.reverse++[])) 0 reply)) (emptyGraph.length+1) at empty
  simp only [t1,List.append_nil,earlyCompletionSetEmptyGraph,earlyCompletionSetLive] at empty
  exact earlyCompletionThen orig empty

private def earlyCompletionMode (reason : SteinerForestScheduledTierOutcome) : EarlyCompletionMode :=
  if reason = .finished then .finished else .fallback (decide (reason = .decided true))

private def earlyCompletionInspect (reason : SteinerForestScheduledTierOutcome) (reply original emptyGraph : EarlyCompletionWord) :
    EarlyCompletionRun (earlyCompletionCfg (some .inspect)
      (earlyCompletionTapes (earlyCompletionMark reason::reply) original emptyGraph []))
      (earlyCompletionCfg (some (.trace (earlyCompletionMode reason))) (earlyCompletionTapes reply original emptyGraph [])) 1 := by
  apply earlyCompletionTick
  change some (TM2.stepAux (earlyCompletionProgram .inspect) earlyCompletionInitial
    (earlyCompletionTapes (earlyCompletionMark reason::reply) original emptyGraph [])) = _
  simp only [earlyCompletionProgram,TM2.stepAux,earlyCompletionRead,List.head?_cons,List.tail_cons,earlyCompletionSetLive]
  cases reason with
  | decided flag => cases flag <;> rfl
  | finished | sampleShort | decodeShort => rfl

private def earlyCompletionTakeGraph {n : ℕ} (mode : EarlyCompletionMode) (G : Arcs (Fin n))
    (rest original emptyGraph archive : EarlyCompletionWord) :
    let graph := steinerForestCanonicalRoundGraphWord G
    EarlyCompletionRun (earlyCompletionCfg (some (.trace mode)) (earlyCompletionTapes (graph++earlyCompletionBoundary::rest) original emptyGraph archive))
      (earlyCompletionCfg (some (.trace mode)) (earlyCompletionTapes rest original emptyGraph (earlyCompletionBoundary::(graph.reverse++archive))))
      (1+(graph.length+1)) := by
  intro graph
  let tapes := earlyCompletionTapes (graph++earlyCompletionBoundary::rest) original emptyGraph archive
  have step : EarlyCompletionRun (earlyCompletionCfg (some (.trace mode)) tapes)
      (earlyCompletionCfg (some (.transfer (.collect mode))) tapes) 1 := by
    apply earlyCompletionTick
    change some (TM2.stepAux (earlyCompletionProgram (.trace mode)) earlyCompletionInitial tapes) = _
    simp only [tapes,earlyCompletionProgram,TM2.stepAux,earlyCompletionRead]
    rfl
  let part := earlyCompletionPart (.collect mode)
  have run := part.run (host := earlyCompletionProgram) rfl graph (earlyCompletionBoundary::rest) tapes rfl
    (earlyCompletionAccept part rfl graph (earlyCompletionGraphSafe G)) rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer (.collect mode))) tapes)
    (earlyCompletionCfg (some (.trace mode)) (Function.update (Function.update tapes 8 ([earlyCompletionBoundary]++graph.reverse++archive)) 0 rest))
    (graph.length+1) at run
  simp only [tapes,List.cons_append,List.nil_append,earlyCompletionSetArchive,earlyCompletionSetLive] at run
  exact earlyCompletionThen step run

private def earlyCompletionAfterTrace (mode : EarlyCompletionMode) : EarlyCompletionLabel :=
  match mode with
  | .finished => .clearOriginal
  | .fallback seen => .transfer (.restoreEmpty seen)
private def earlyCompletionPendingFrame (mode : EarlyCompletionMode) (pending : EarlyCompletionWord) : EarlyCompletionWord :=
  match mode with
  | .finished => pending
  | .fallback _ => earlyCompletionBoundary::pending

private def earlyCompletionTraceEnd (mode : EarlyCompletionMode) (pending original emptyGraph archive : EarlyCompletionWord) :
    EarlyCompletionRun (earlyCompletionCfg (some (.trace mode)) (earlyCompletionTapes (earlyCompletionBoundary::pending) original emptyGraph archive))
      (earlyCompletionCfg (some (earlyCompletionAfterTrace mode))
        (earlyCompletionTapes (earlyCompletionPendingFrame mode pending) original emptyGraph archive)) 1 := by
  apply earlyCompletionTick
  change some (TM2.stepAux (earlyCompletionProgram (.trace mode)) earlyCompletionInitial
    (earlyCompletionTapes (earlyCompletionBoundary::pending) original emptyGraph archive)) = _
  simp only [earlyCompletionProgram,TM2.stepAux,earlyCompletionRead,List.head?_cons,earlyCompletionRegister,decide_true,Bool.cond_true]
  cases mode with
  | finished =>
    simp only [earlyCompletionEnd,TM2.stepAux,earlyCompletionRead,List.head?_cons,List.tail_cons,earlyCompletionSetLive]
    rfl
  | fallback _ => rfl

private theorem earlyCompletionArchiveCons {n : ℕ} (G : Arcs (Fin n)) (trace : List (Arcs (Fin n))) (archive : EarlyCompletionWord) :
    (steinerForestOriginalEarlyTraceWord (G::trace)).reverse++archive =
      (steinerForestOriginalEarlyTraceWord trace).reverse++earlyCompletionBoundary::((steinerForestCanonicalRoundGraphWord G).reverse++archive) := by
  simp only [steinerForestOriginalEarlyTraceWord,List.flatMap_cons,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.nil_append,List.cons_append]

private def earlyCompletionTraceRun {n : ℕ} (mode : EarlyCompletionMode) (trace : List (Arcs (Fin n)))
    (pending original emptyGraph archive : EarlyCompletionWord) :
    let word := steinerForestOriginalEarlyTraceWord trace
    EarlyCompletionRun (earlyCompletionCfg (some (.trace mode)) (earlyCompletionTapes (word++earlyCompletionBoundary::pending) original emptyGraph archive))
      (earlyCompletionCfg (some (earlyCompletionAfterTrace mode))
        (earlyCompletionTapes (earlyCompletionPendingFrame mode pending) original emptyGraph (word.reverse++archive)))
      (word.length+trace.length+1) := by
  induction trace generalizing archive with
  | nil =>
    simpa only [steinerForestOriginalEarlyTraceWord,List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] using
      earlyCompletionTraceEnd mode pending original emptyGraph archive
  | cons graph trace ih =>
    let graphWord := steinerForestCanonicalRoundGraphWord graph
    let tailWord := steinerForestOriginalEarlyTraceWord trace
    let next := earlyCompletionBoundary::(graphWord.reverse++archive)
    have one := earlyCompletionTakeGraph mode graph (tailWord++earlyCompletionBoundary::pending) original emptyGraph archive
    have rest := ih next
    have run := earlyCompletionThen one rest
    dsimp only
    rw [earlyCompletionArchiveCons]
    have time : 1+(graphWord.length+1)+(tailWord.length+trace.length+1) =
        (steinerForestOriginalEarlyTraceWord (graph::trace)).length+(graph::trace).length+1 := by
      simp only [steinerForestOriginalEarlyTraceWord,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,graphWord,tailWord]
      omega
    rw [← time]
    simpa only [steinerForestOriginalEarlyTraceWord,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append,graphWord,tailWord,next] using run

private def earlyCompletionParse {n : ℕ} (G : Arcs (Fin n)) (reason : SteinerForestScheduledTierOutcome)
    (graphs : List (Arcs (Fin n))) (pending : List (Fin n × Fin n)) :
    let original := steinerForestCanonicalRoundGraphWord G
    let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
    let trace := steinerForestOriginalEarlyTraceWord graphs
    let remaining := pending.flatMap steinerForestOriginalRoundArrivalWord
    let mode := earlyCompletionMode reason
    EarlyCompletionRun (earlyCompletionCfg (some (.transfer .saveOriginal))
      (earlyCompletionTapes (encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer reason graphs pending)) [] [] []))
      (earlyCompletionCfg (some (earlyCompletionAfterTrace mode))
        (earlyCompletionTapes (earlyCompletionPendingFrame mode remaining) original.reverse emptyGraph.reverse trace.reverse))
      (original.length+1+(emptyGraph.length+1)+1+(trace.length+graphs.length+1)) := by
  intro original emptyGraph trace remaining mode
  let rest := trace++earlyCompletionBoundary::remaining
  have pre := earlyCompletionPrepare original emptyGraph (earlyCompletionMark reason::rest) (earlyCompletionGraphSafe G) (earlyCompletionGraphSafe ∅)
  have read := earlyCompletionInspect reason rest original.reverse emptyGraph.reverse
  have graphsRun := earlyCompletionTraceRun mode graphs remaining original.reverse emptyGraph.reverse []
  simp only [List.append_nil] at graphsRun
  exact earlyCompletionThen (earlyCompletionThen pre read) graphsRun

private def earlyCompletionDiscardCore (slot : Fin 9) (again after : EarlyCompletionLabel) (word : EarlyCompletionWord)
    (tapes : EarlyCompletionTapes) (on : earlyCompletionProgram again = earlyCompletionDiscard slot again after) :
    EarlyCompletionRun (earlyCompletionCfg (some again) (Function.update tapes slot word))
      (earlyCompletionCfg (some after) (Function.update tapes slot [])) (word.length+1) := by
  induction word with
  | nil =>
    apply earlyCompletionTick
    change some (TM2.stepAux (earlyCompletionProgram again) earlyCompletionInitial (Function.update tapes slot [])) = _
    simp only [on,earlyCompletionDiscard,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_nil,List.tail_nil,
      earlyCompletionRegister,Option.isSome_none,Bool.cond_false]
    rfl
  | cons mark word ih =>
    have step : EarlyCompletionRun (earlyCompletionCfg (some again) (Function.update tapes slot (mark::word)))
        (earlyCompletionCfg (some again) (Function.update tapes slot word)) 1 := by
      apply earlyCompletionTick
      change some (TM2.stepAux (earlyCompletionProgram again) earlyCompletionInitial (Function.update tapes slot (mark::word))) = _
      simp only [on,earlyCompletionDiscard,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
        earlyCompletionRegister,Option.isSome_some,Bool.cond_true]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using earlyCompletionThen step ih

private def earlyCompletionDiscardRun (slot : Fin 9) (again after : EarlyCompletionLabel) (word : EarlyCompletionWord)
    (tapes : EarlyCompletionTapes) (on : earlyCompletionProgram again = earlyCompletionDiscard slot again after)
    (source : tapes slot = word) :
    EarlyCompletionRun (earlyCompletionCfg (some again) tapes) (earlyCompletionCfg (some after) (Function.update tapes slot [])) (word.length+1) := by
  have run := earlyCompletionDiscardCore slot again after word tapes on
  rw [← source,Function.update_eq_self] at run
  simpa only [source] using run

private def earlyCompletionClear (original emptyGraph archive : EarlyCompletionWord) :
    EarlyCompletionRun (earlyCompletionCfg (some .clearOriginal) (earlyCompletionTapes [] original.reverse emptyGraph.reverse archive))
      (earlyCompletionCfg (some (.transfer .emit)) (earlyCompletionTapes [] [] [] archive)) (original.length+1+(emptyGraph.length+1)) := by
  let t0 := earlyCompletionTapes [] original.reverse emptyGraph.reverse archive
  have orig := earlyCompletionDiscardRun 6 .clearOriginal .clearEmpty original.reverse t0 rfl rfl
  simp only [t0,List.length_reverse,earlyCompletionSetOriginal] at orig
  let t1 := earlyCompletionTapes [] [] emptyGraph.reverse archive
  have empty := earlyCompletionDiscardRun 7 .clearEmpty (.transfer .emit) emptyGraph.reverse t1 rfl rfl
  simp only [t1,List.length_reverse,earlyCompletionSetEmptyGraph] at empty
  exact earlyCompletionThen orig empty

private def earlyCompletionFrameFallback {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (pending : List (Fin n × Fin n))
    (archive : EarlyCompletionWord) :
    let original := steinerForestCanonicalRoundGraphWord G
    let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
    let word := pending.flatMap steinerForestOriginalRoundArrivalWord
    EarlyCompletionRun (earlyCompletionCfg (some (.transfer (.restoreEmpty seen)))
      (earlyCompletionTapes (earlyCompletionBoundary::word) original.reverse emptyGraph.reverse archive))
      (earlyCompletionCfg (some earlyCompletionEntry) (earlyCompletionTapes (encodeSteinerForestOriginalFallbackReplay G seen pending) [] [] archive))
      (emptyGraph.length+1+(original.length+1)) := by
  intro original emptyGraph word
  let part := earlyCompletionPart (.restoreEmpty seen)
  let t0 := earlyCompletionTapes (earlyCompletionBoundary::word) original.reverse emptyGraph.reverse archive
  let frame := earlyCompletionBoundary::(emptyGraph++earlyCompletionBoundary::word)
  have insert := part.runAll (host := earlyCompletionProgram) rfl emptyGraph.reverse t0 rfl rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer (.restoreEmpty seen))) t0)
    (earlyCompletionCfg (some (.transfer (.restoreOriginal seen)))
      (Function.update (Function.update t0 0 ([earlyCompletionBoundary]++emptyGraph.reverse.reverse++earlyCompletionBoundary::word)) 7 []))
    (emptyGraph.reverse.length+1) at insert
  simp only [t0,List.reverse_reverse,List.length_reverse,List.cons_append,List.nil_append,earlyCompletionSetLive,earlyCompletionSetEmptyGraph] at insert
  let t1 := earlyCompletionTapes frame original.reverse [] archive
  let part := earlyCompletionPart (.restoreOriginal seen)
  have front := part.runAll (host := earlyCompletionProgram) rfl original.reverse t1 rfl rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer (.restoreOriginal seen))) t1)
    (earlyCompletionCfg (some earlyCompletionEntry)
      (Function.update (Function.update t1 0 ([earlyCompletionMark (.decided seen)]++original.reverse.reverse++frame)) 6 []))
    (original.reverse.length+1) at front
  simp only [t1,List.reverse_reverse,List.length_reverse,List.cons_append,List.nil_append,earlyCompletionSetLive,earlyCompletionSetOriginal] at front
  exact earlyCompletionThen insert front

private noncomputable def earlyCompletionFallbackRun {input output : EarlyCompletionWord} {time : ℕ}
    (native : TM2OutputsInTime EarlyCompletionFallback input (some output) time) (archive : EarlyCompletionWord) :
    EarlyCompletionRun (earlyCompletionCfg (some earlyCompletionEntry) (earlyCompletionTapes input [] [] archive))
      (earlyCompletionCfg (some (.transfer .emit)) (earlyCompletionTapes output [] [] archive)) time := by
  let extra := earlyCompletionTapes [] [] [] archive
  have vacant (port : Fin 6) : extra (earlyCompletionSlots port) = [] := by
    fin_cases port <;> rfl
  let after : EarlyCompletionLabel := .transfer .emit
  have enter := StackIndexEmbedding.mountedReturn_singleton earlyCompletionSlots earlyCompletionTag after extra vacant rfl
    (initList EarlyCompletionFallback input) 0 input earlyCompletionEntry earlyCompletionInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton earlyCompletionSlots earlyCompletionTag after extra vacant rfl
    (haltList EarlyCompletionFallback output) 0 output after earlyCompletionInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run earlyCompletionSlots earlyCompletionTag after extra
    (base := EarlyCompletionFallback.m) (host := earlyCompletionProgram) (fun _ => rfl) native
  rw [enter,leave,show earlyCompletionSlots 0 = 0 from rfl,earlyCompletionSetLive,earlyCompletionSetLive] at run
  exact run

private def earlyCompletionEmit (word rest : EarlyCompletionWord) :
    EarlyCompletionRun (earlyCompletionCfg (some (.transfer .emit)) (earlyCompletionTapes rest [] [] word.reverse))
      (earlyCompletionCfg none (earlyCompletionTapes (word++rest) [] [] [])) (word.length+1) := by
  let tapes := earlyCompletionTapes rest [] [] word.reverse
  let part := earlyCompletionPart .emit
  have emit := part.runAll (host := earlyCompletionProgram) rfl word.reverse tapes rfl rfl
  change EarlyCompletionRun (earlyCompletionCfg (some (.transfer .emit)) tapes)
    (earlyCompletionCfg none (Function.update (Function.update tapes 0 (word.reverse.reverse++rest)) 8 [])) (word.reverse.length+1) at emit
  simpa only [tapes,List.reverse_reverse,List.length_reverse,earlyCompletionSetLive,earlyCompletionSetArchive] using emit

private theorem earlyCompletionTraceCount {n : ℕ} (graphs : List (Arcs (Fin n))) :
    graphs.length ≤ (steinerForestOriginalEarlyTraceWord graphs).length := by
  induction graphs with
  | nil => rfl
  | cons graph rest ih =>
    simp only [steinerForestOriginalEarlyTraceWord,List.flatMap_cons,List.length_cons,List.length_append,List.length_nil] at ih ⊢
    omega

private theorem earlyCompletionInputLength {n : ℕ} (G : Arcs (Fin n)) (reason : SteinerForestScheduledTierOutcome)
    (graphs : List (Arcs (Fin n))) (pending : List (Fin n × Fin n)) :
    (encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer reason graphs pending)).length =
      (steinerForestCanonicalRoundGraphWord G).length+(steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))).length+
      (steinerForestOriginalEarlyTraceWord graphs).length+(pending.flatMap steinerForestOriginalRoundArrivalWord).length+4 := by
  change (steinerForestCanonicalRoundGraphWord G++earlyCompletionBoundary::
    (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))++earlyCompletionBoundary::
      earlyCompletionMark reason::(steinerForestOriginalEarlyTraceWord graphs++earlyCompletionBoundary::
        pending.flatMap steinerForestOriginalRoundArrivalWord))).length = _
  simp only [List.length_append,List.length_cons]
  omega

/-- The fallback clock plus linear transport of the received graph trace. -/
noncomputable def steinerUnaryForestOriginalEarlyCompletionClock : Polynomial ℕ :=
  steinerUnaryForestOriginalFallbackReplayClock+Polynomial.C 3*Polynomial.X

/-- An active trace that reached the end is returned unchanged. -/
noncomputable def steinerUnaryForestOriginalEarlyCompletionMachine_run_finished {n : ℕ} (G : Arcs (Fin n))
    (graphs : List (Arcs (Fin n))) :
    let input := encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer .finished graphs [])
    let trace := steinerForestOriginalEarlyTraceWord graphs
    TM2OutputsInTime EarlyCompletionHost input (some trace) (steinerUnaryForestOriginalEarlyCompletionClock.eval input.length) := by
  intro input trace
  let original := steinerForestCanonicalRoundGraphWord G
  let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  have parse := earlyCompletionParse G .finished graphs []
  have clear := earlyCompletionClear original emptyGraph trace.reverse
  have emit := earlyCompletionEmit trace []
  simp only [List.append_nil] at emit
  have run := earlyCompletionThen (earlyCompletionThen parse clear) emit
  rw [earlyCompletionSingleton,earlyCompletionSingleton] at run
  have length : input.length = original.length+emptyGraph.length+trace.length+4 := by
    simpa only [List.flatMap_nil,List.length_nil,Nat.add_zero] using earlyCompletionInputLength G .finished graphs []
  have count : graphs.length ≤ trace.length := earlyCompletionTraceCount graphs
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+1+(emptyGraph.length+1)+1+(trace.length+graphs.length+1)+
      (original.length+1+(emptyGraph.length+1))+(trace.length+1) ≤ steinerUnaryForestOriginalEarlyCompletionClock.eval input.length
  simp only [steinerUnaryForestOriginalEarlyCompletionClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem earlyCompletionMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1200000 in
/-- After a miss, each remaining arrival receives the original graph. Shortages use it from the first non-self arrival. -/
noncomputable def steinerUnaryForestOriginalEarlyCompletionMachine_run_fallback {n : ℕ} (G : Arcs (Fin n))
    (reason : SteinerForestScheduledTierOutcome) (graphs : List (Arcs (Fin n))) (pending : List (Fin n × Fin n))
    (needsFallback : reason ≠ .finished) :
    let input := encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer reason graphs pending)
    let seen := decide (reason = .decided true)
    let output := steinerForestOriginalEarlyTraceWord (graphs++steinerForestOriginalFallbackPurchases G seen pending)
    TM2OutputsInTime EarlyCompletionHost input (some output) (steinerUnaryForestOriginalEarlyCompletionClock.eval input.length) := by
  intro input seen output
  let original := steinerForestCanonicalRoundGraphWord G
  let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  let trace := steinerForestOriginalEarlyTraceWord graphs
  let remaining := pending.flatMap steinerForestOriginalRoundArrivalWord
  let fallbackInput := encodeSteinerForestOriginalFallbackReplay G seen pending
  let fallbackOutput := steinerForestOriginalFallbackReplayAnswer G seen pending
  have parse := earlyCompletionParse G reason graphs pending
  have mode : earlyCompletionMode reason = .fallback seen := by
    simp only [earlyCompletionMode,ite_eq_right needsFallback,seen]
  simp only [mode] at parse
  have frame := earlyCompletionFrameFallback G seen pending trace.reverse
  have native : TM2OutputsInTime EarlyCompletionFallback fallbackInput (some fallbackOutput)
      (steinerUnaryForestOriginalFallbackReplayClock.eval fallbackInput.length) :=
    steinerUnaryForestOriginalFallbackReplayMachine_run G seen pending
  have worker := earlyCompletionFallbackRun native trace.reverse
  have emit := earlyCompletionEmit trace fallbackOutput
  have run := earlyCompletionThen (earlyCompletionThen (earlyCompletionThen parse frame) worker) emit
  rw [earlyCompletionSingleton,earlyCompletionSingleton] at run
  have same : trace++fallbackOutput = output := by
    simp only [trace,fallbackOutput,output,steinerForestOriginalFallbackReplayAnswer_traceWord,steinerForestOriginalEarlyTraceWord,
      List.flatMap_append]
  rw [same] at run
  have length : input.length = original.length+emptyGraph.length+trace.length+remaining.length+4 :=
    earlyCompletionInputLength G reason graphs pending
  have shorter : fallbackInput.length = original.length+emptyGraph.length+remaining.length+3 := by
    change (earlyCompletionMark (.decided seen)::(original++earlyCompletionBoundary::(emptyGraph++earlyCompletionBoundary::remaining))).length = _
    simp only [List.length_cons,List.length_append]
    omega
  have fits : fallbackInput.length ≤ input.length := by omega
  have clock : steinerUnaryForestOriginalFallbackReplayClock.eval fallbackInput.length ≤
      steinerUnaryForestOriginalFallbackReplayClock.eval input.length := earlyCompletionMonotone _ fits
  have count : graphs.length ≤ trace.length := earlyCompletionTraceCount graphs
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change original.length+1+(emptyGraph.length+1)+1+(trace.length+graphs.length+1)+(emptyGraph.length+1+(original.length+1))+
      steinerUnaryForestOriginalFallbackReplayClock.eval fallbackInput.length+(trace.length+1) ≤
        steinerUnaryForestOriginalEarlyCompletionClock.eval input.length
  simp only [steinerUnaryForestOriginalEarlyCompletionClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
