import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyReplayMachine

/-! Prepare the early replay's graph fields from one raw original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ReplayGraphSetupSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ReplayGraphSetupWord := List ReplayGraphSetupSymbol
private abbrev ReplayGraphSetupNormalizer := steinerUnaryCanonicalGraphWordMachine

private def replayGraphSetupWire (atom : SteinerUnaryCappedRowsSymbol) : ReplayGraphSetupSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def replayGraphSetupRead : ReplayGraphSetupSymbol → Option SteinerUnaryCappedRowsSymbol
  | .inr (.inl (.inr (.inr atom))) => some atom
  | _ => none
private def replayGraphSetupTally : ReplayGraphSetupSymbol := replayGraphSetupWire (Sum.inr (some true))
private def replayGraphSetupCountEnd : ReplayGraphSetupSymbol := replayGraphSetupWire (Sum.inr none)
private def replayGraphSetupBoundary : ReplayGraphSetupSymbol := Sum.inl ()
private def replayGraphSetupStatus : ReplayGraphSetupSymbol := Sum.inr (Sum.inr (Sum.inl (some .finished)))
private def replayGraphSetupCount (n : ℕ) : ReplayGraphSetupWord := List.replicate n replayGraphSetupTally
private def replayGraphSetupRows {n : ℕ} (rows : List (Fin n × Fin n)) : ReplayGraphSetupWord :=
  (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map (replayGraphSetupWire ∘ Sum.inr)

private theorem replayGraphSetupRawShape {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryGraphHopCodes rows).map replayGraphSetupWire =
      replayGraphSetupCount n++replayGraphSetupCountEnd::replayGraphSetupRows rows := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.map_append,List.map_cons,List.map_replicate,List.map_map,
    replayGraphSetupCount,replayGraphSetupCountEnd,replayGraphSetupTally,replayGraphSetupRows]

private theorem replayGraphSetupEmptyShape (n : ℕ) :
    steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n)) =
      replayGraphSetupStatus::(replayGraphSetupCount n++[replayGraphSetupCountEnd]) := by
  have empty : steinerPresentArcQueries (∅ : Arcs (Fin n)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro arc present
    simpa using (steinerPresentArcQueries_mem (∅ : Arcs (Fin n)) arc).mp present
  change replayGraphSetupStatus :: (encodeSteinerUnaryGraphHopCodes
    (steinerPresentArcQueries (∅ : Arcs (Fin n)))).map replayGraphSetupWire = _
  rw [empty,replayGraphSetupRawShape]
  rfl

/-- A single raw original graph, followed by the supplied context and arrivals. -/
def encodeSteinerForestOriginalReplayGraphSetup {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map replayGraphSetupWire++replayGraphSetupBoundary::suffix

/-- The graph fields needed by the early replay and its fallback and active subroutines. -/
def steinerForestOriginalReplayGraphSetupAnswer {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  let original := steinerForestCanonicalRoundGraphWord graph.toFinset
  let empty := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  original++replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::(
    original++replayGraphSetupBoundary::(original++replayGraphSetupBoundary::(
      empty++replayGraphSetupBoundary::suffix))))

/-- The prepared suffix joins the exact original context to the untouched arrival stream. -/
theorem steinerForestOriginalReplayGraphSetupAnswer_earlyReplay {n : ℕ} (h : ℕ)
    (graph future : List (Fin n × Fin n)) (tape : List Bool) :
    steinerForestOriginalReplayGraphSetupAnswer graph
        (steinerForestOriginalScheduledRoundContext h graph [] tape++replayGraphSetupBoundary::
          future.flatMap steinerForestOriginalRoundArrivalWord) =
      encodeSteinerForestOriginalEarlyReplay h graph [] tape ∅ future := rfl

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ReplayGraphSetupSymbol := steinerUnaryForestOriginalEarlyCompletionMachine.Γk₀Fin
private instance : Fintype ReplayGraphSetupNormalizer.Λ := ReplayGraphSetupNormalizer.ΛFin
private instance : Fintype ReplayGraphSetupNormalizer.σ := ReplayGraphSetupNormalizer.σFin

private inductive ReplayGraphSetupMove where
  | takeCount | takeRows | feedRows | createEmpty | saveEmpty | saveOriginal | releaseEmpty | releaseOriginal
  deriving DecidableEq

private instance : Fintype ReplayGraphSetupMove where
  elems := {.takeCount,.takeRows,.feedRows,.createEmpty,.saveEmpty,.saveOriginal,.releaseEmpty,.releaseOriginal}
  complete part := by cases part <;> decide

private inductive ReplayGraphSetupCopy where
  | count | prior | advance | feedback
  deriving DecidableEq

private instance : Fintype ReplayGraphSetupCopy where
  elems := {.count,.prior,.advance,.feedback}
  complete part := by cases part <;> decide

private inductive ReplayGraphSetupEmission where
  | prior | advance | feedback | completeEmpty | completeOriginal
  deriving DecidableEq

private instance : Fintype ReplayGraphSetupEmission where
  elems := {.prior,.advance,.feedback,.completeEmpty,.completeOriginal}
  complete part := by cases part <;> decide

private inductive ReplayGraphSetupLabel where
  | move (part : ReplayGraphSetupMove) | copy (part : ReplayGraphSetupCopy) | restore (part : ReplayGraphSetupCopy)
  | normalize (label : ReplayGraphSetupNormalizer.Λ) | seal | emit (part : ReplayGraphSetupEmission)
  deriving Fintype

private abbrev ReplayGraphSetupRegister := Option ReplayGraphSetupSymbol × ReplayGraphSetupNormalizer.σ
private abbrev ReplayGraphSetupCode :=
  StackMachineTag.Program (Fin 15) ReplayGraphSetupSymbol ReplayGraphSetupLabel ReplayGraphSetupRegister

private def replayGraphSetupRegister (symbol : Option ReplayGraphSetupSymbol) : ReplayGraphSetupRegister :=
  (symbol,ReplayGraphSetupNormalizer.initialState)
private def replayGraphSetupInitial := replayGraphSetupRegister none
private def replayGraphSetupNormalizerEntry : ReplayGraphSetupLabel := .normalize ReplayGraphSetupNormalizer.main
private def replayGraphSetupSlots : Fin 12 ↪ Fin 15 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 15) 13).toEmbedding

private def replayGraphSetupTag :
    StackMachineTag SteinerUnaryCappedRowsSymbol ReplayGraphSetupSymbol ReplayGraphSetupNormalizer.Λ
      ReplayGraphSetupLabel ReplayGraphSetupNormalizer.σ ReplayGraphSetupRegister where
  writeSymbol := replayGraphSetupWire
  readSymbol := replayGraphSetupRead
  writeLabel := .normalize
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def replayGraphSetupMove (source destination : Fin 15) (apart : source ≠ destination)
    (delimiter : Option ReplayGraphSetupSymbol) (insert : ReplayGraphSetupWord) (part : ReplayGraphSetupMove)
    (after : Option ReplayGraphSetupLabel) :
    StackPrefixMove (Fin 15) ReplayGraphSetupSymbol ReplayGraphSetupLabel ReplayGraphSetupRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := replayGraphSetupInitial
  record := replayGraphSetupRegister
  read := Prod.fst
  read_record _ := rfl

private def replayGraphSetupMovePart : ReplayGraphSetupMove →
    StackPrefixMove (Fin 15) ReplayGraphSetupSymbol ReplayGraphSetupLabel ReplayGraphSetupRegister
  | .takeCount => replayGraphSetupMove 0 12 (by decide) (some replayGraphSetupCountEnd) [] .takeCount (some (.move .takeRows))
  | .takeRows => replayGraphSetupMove 0 14 (by decide) (some replayGraphSetupBoundary) [] .takeRows (some (.move .feedRows))
  | .feedRows => replayGraphSetupMove 14 5 (by decide) none [replayGraphSetupCountEnd] .feedRows (some (.copy .count))
  | .createEmpty => replayGraphSetupMove 12 14 (by decide) none [replayGraphSetupStatus] .createEmpty (some (.move .saveEmpty))
  | .saveEmpty => replayGraphSetupMove 14 12 (by decide) none [] .saveEmpty (some (.move .saveOriginal))
  | .saveOriginal => replayGraphSetupMove 13 14 (by decide) none [] .saveOriginal (some (.emit .prior))
  | .releaseEmpty => replayGraphSetupMove 12 0 (by decide) none [] .releaseEmpty (some (.emit .completeOriginal))
  | .releaseOriginal => replayGraphSetupMove 14 0 (by decide) none [] .releaseOriginal none

private def replayGraphSetupCopy (source scratch destination : Fin 15)
    (sourceScratch : source ≠ scratch) (sourceDestination : source ≠ destination) (scratchDestination : scratch ≠ destination)
    (part : ReplayGraphSetupCopy) (after : ReplayGraphSetupLabel) :
    StackWordCopy (Fin 15) ReplayGraphSetupSymbol ReplayGraphSetupLabel ReplayGraphSetupRegister where
  source := source
  scratch := scratch
  destination := destination
  source_scratch := sourceScratch
  source_destination := sourceDestination
  scratch_destination := scratchDestination
  scan := .copy part
  restore := .restore part
  after := some after
  initial := replayGraphSetupInitial
  record := replayGraphSetupRegister
  read := Prod.fst
  read_record _ := rfl

private def replayGraphSetupCopyPart : ReplayGraphSetupCopy →
    StackWordCopy (Fin 15) ReplayGraphSetupSymbol ReplayGraphSetupLabel ReplayGraphSetupRegister
  | .count => replayGraphSetupCopy 12 14 5 (by decide) (by decide) (by decide) .count replayGraphSetupNormalizerEntry
  | .prior => replayGraphSetupCopy 12 13 0 (by decide) (by decide) (by decide) .prior (.emit .advance)
  | .advance => replayGraphSetupCopy 14 13 0 (by decide) (by decide) (by decide) .advance (.emit .feedback)
  | .feedback => replayGraphSetupCopy 14 13 0 (by decide) (by decide) (by decide) .feedback (.emit .completeEmpty)

private def replayGraphSetupEmission : ReplayGraphSetupEmission → ReplayGraphSetupLabel
  | .prior => .copy .prior
  | .advance => .copy .advance
  | .feedback => .copy .feedback
  | .completeEmpty => .move .releaseEmpty
  | .completeOriginal => .move .releaseOriginal

private def replayGraphSetupProgram : ReplayGraphSetupLabel → ReplayGraphSetupCode
  | .move part => (replayGraphSetupMovePart part).code
  | .copy part => (replayGraphSetupCopyPart part).scanCode
  | .restore part => (replayGraphSetupCopyPart part).restorePart.code
  | .normalize label => StackIndexEmbedding.statement replayGraphSetupSlots
      (replayGraphSetupTag.returningStatement .seal (ReplayGraphSetupNormalizer.m label))
  | .seal => push 13 (fun _ => replayGraphSetupStatus) <|
      push 14 (fun _ => replayGraphSetupCountEnd) (goto fun _ => .move .createEmpty)
  | .emit part => push 0 (fun _ => replayGraphSetupBoundary) (goto fun _ => replayGraphSetupEmission part)

/-- Canonicalize one graph and emit the exact graph fields of the early input in order. -/
abbrev steinerUnaryForestOriginalReplayGraphSetupMachine : FinTM2 where
  K := Fin 15
  k₀ := 0
  k₁ := 0
  Γ _ := ReplayGraphSetupSymbol
  Λ := ReplayGraphSetupLabel
  main := .move .takeCount
  σ := ReplayGraphSetupRegister
  initialState := replayGraphSetupInitial
  m := replayGraphSetupProgram

private abbrev ReplayGraphSetupHost := steinerUnaryForestOriginalReplayGraphSetupMachine

private def replayGraphSetupTapes (live feed saved normal scratch : ReplayGraphSetupWord) :
    Fin 15 → List ReplayGraphSetupSymbol :=
  fun slot => if slot = 0 then live else if slot = 5 then feed else if slot = 12 then saved
    else if slot = 13 then normal else if slot = 14 then scratch else []

private def replayGraphSetupCfg (label : Option ReplayGraphSetupLabel)
    (live feed saved normal scratch : ReplayGraphSetupWord) : ReplayGraphSetupHost.Cfg :=
  ⟨label,replayGraphSetupInitial,replayGraphSetupTapes live feed saved normal scratch⟩

private abbrev ReplayGraphSetupRun (first last : ReplayGraphSetupHost.Cfg) (time : ℕ) :=
  EvalsToInTime ReplayGraphSetupHost.step first (some last) time

private def replayGraphSetupTick {first last : ReplayGraphSetupHost.Cfg}
    (step : ReplayGraphSetupHost.step first = some last) : ReplayGraphSetupRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def replayGraphSetupThen {first middle last : ReplayGraphSetupHost.Cfg} {x y : ℕ}
    (before : ReplayGraphSetupRun first middle x) (after : ReplayGraphSetupRun middle last y) :
    ReplayGraphSetupRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem replayGraphSetupSetLive (live feed saved normal scratch value : ReplayGraphSetupWord) :
    Function.update (replayGraphSetupTapes live feed saved normal scratch) 0 value =
      replayGraphSetupTapes value feed saved normal scratch := by
  funext slot
  fin_cases slot <;> rfl

private theorem replayGraphSetupSetFeed (live feed saved normal scratch value : ReplayGraphSetupWord) :
    Function.update (replayGraphSetupTapes live feed saved normal scratch) 5 value =
      replayGraphSetupTapes live value saved normal scratch := by
  funext slot
  fin_cases slot <;> rfl

private theorem replayGraphSetupSetSaved (live feed saved normal scratch value : ReplayGraphSetupWord) :
    Function.update (replayGraphSetupTapes live feed saved normal scratch) 12 value =
      replayGraphSetupTapes live feed value normal scratch := by
  funext slot
  fin_cases slot <;> rfl

private theorem replayGraphSetupSetNormal (live feed saved normal scratch value : ReplayGraphSetupWord) :
    Function.update (replayGraphSetupTapes live feed saved normal scratch) 13 value =
      replayGraphSetupTapes live feed saved value scratch := by
  funext slot
  fin_cases slot <;> rfl

private theorem replayGraphSetupSetScratch (live feed saved normal scratch value : ReplayGraphSetupWord) :
    Function.update (replayGraphSetupTapes live feed saved normal scratch) 14 value =
      replayGraphSetupTapes live feed saved normal value := by
  funext slot
  fin_cases slot <;> rfl

private def replayGraphSetupPrepare {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .takeCount))
        (encodeSteinerForestOriginalReplayGraphSetup graph suffix) [] [] [] [])
      (replayGraphSetupCfg (some replayGraphSetupNormalizerEntry) suffix
        ((encodeSteinerUnaryGraphHopCodes graph).map replayGraphSetupWire) (replayGraphSetupCount n) [] [])
      (3*n+2*(replayGraphSetupRows graph).length+5) := by
  let count := replayGraphSetupCount n
  let rows := replayGraphSetupRows graph
  let body := rows++replayGraphSetupBoundary::suffix
  let raw := count++replayGraphSetupCountEnd::rows
  let first := replayGraphSetupTapes (count++replayGraphSetupCountEnd::body) [] [] [] []
  have readCount := (replayGraphSetupMovePart .takeCount).runUnary (host := replayGraphSetupProgram) rfl
    replayGraphSetupTally n (replayGraphSetupCountEnd::body) first rfl (by decide) rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .takeCount))
      (count++replayGraphSetupCountEnd::body) [] [] [] [])
    ⟨some (.move .takeRows),replayGraphSetupInitial,
      Function.update (Function.update first 12 ([]++count.reverse++[])) 0 body⟩ (n+1) at readCount
  simp only [List.nil_append,List.append_nil,count,replayGraphSetupCount,List.reverse_replicate,
    first,replayGraphSetupSetSaved,replayGraphSetupSetLive] at readCount
  let second := replayGraphSetupTapes body [] count [] []
  have permitted (value : ReplayGraphSetupSymbol) (present : value ∈ rows) :
      (replayGraphSetupMovePart .takeRows).accept (some value) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp present
    simp [StackPrefixMove.accept,replayGraphSetupMovePart,replayGraphSetupMove,replayGraphSetupWire,replayGraphSetupBoundary]
  have readRows := (replayGraphSetupMovePart .takeRows).run (host := replayGraphSetupProgram) rfl
    rows (replayGraphSetupBoundary::suffix) second rfl permitted rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .takeRows)) body [] count [] [])
    ⟨some (.move .feedRows),replayGraphSetupInitial,
      Function.update (Function.update second 14 ([]++rows.reverse++[])) 0 suffix⟩ (rows.length+1) at readRows
  simp only [List.nil_append,List.append_nil,second,replayGraphSetupSetScratch,replayGraphSetupSetLive] at readRows
  let third := replayGraphSetupTapes suffix [] count [] rows.reverse
  have feedRows := (replayGraphSetupMovePart .feedRows).runAll (host := replayGraphSetupProgram) rfl rows.reverse third rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .feedRows)) suffix [] count [] rows.reverse)
    ⟨some (.copy .count),replayGraphSetupInitial,
      Function.update (Function.update third 5 ([replayGraphSetupCountEnd]++rows.reverse.reverse++[])) 14 []⟩
    (rows.reverse.length+1) at feedRows
  simp only [List.append_nil,List.reverse_reverse,List.singleton_append,List.length_reverse,
    third,replayGraphSetupSetFeed,replayGraphSetupSetScratch] at feedRows
  let fourth := replayGraphSetupTapes suffix (replayGraphSetupCountEnd::rows) count [] []
  have feedCount := (replayGraphSetupCopyPart .count).run (host := replayGraphSetupProgram) rfl rfl count fourth rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.copy .count)) suffix (replayGraphSetupCountEnd::rows) count [] [])
    ⟨some replayGraphSetupNormalizerEntry,replayGraphSetupInitial,Function.update fourth 5
      (count.reverse++replayGraphSetupCountEnd::rows)⟩ (2*count.length+2) at feedCount
  simp only [fourth,count,replayGraphSetupCount,List.reverse_replicate,List.length_replicate,replayGraphSetupSetFeed] at feedCount
  have run := replayGraphSetupThen (replayGraphSetupThen (replayGraphSetupThen readCount readRows) feedRows) feedCount
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .takeCount)) (count++replayGraphSetupCountEnd::body) [] [] [] [])
    (replayGraphSetupCfg (some replayGraphSetupNormalizerEntry) suffix raw count [] [])
    (n+1+(rows.length+1)+(rows.length+1)+(2*n+2)) at run
  rw [show n+1+(rows.length+1)+(rows.length+1)+(2*n+2) = 3*n+2*rows.length+5 by omega] at run
  simpa only [raw,body,count,rows,encodeSteinerForestOriginalReplayGraphSetup,replayGraphSetupRawShape,List.append_assoc,List.cons_append] using run

private noncomputable def replayGraphSetupNormalize {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : ReplayGraphSetupWord) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let canonical := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
    ReplayGraphSetupRun (replayGraphSetupCfg (some replayGraphSetupNormalizerEntry) suffix
        (raw.map replayGraphSetupWire) (replayGraphSetupCount n) [] [])
      (replayGraphSetupCfg (some .seal) suffix [] (replayGraphSetupCount n) (canonical.map replayGraphSetupWire) [])
      (steinerUnaryCanonicalGraphWordClock.eval raw.length) := by
  intro raw canonical
  let extra := replayGraphSetupTapes suffix [] (replayGraphSetupCount n) [] []
  have vacant : ∀ k, extra (replayGraphSetupSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton replayGraphSetupSlots replayGraphSetupTag .seal extra vacant
    (initList ReplayGraphSetupNormalizer raw) 5 raw replayGraphSetupNormalizerEntry replayGraphSetupInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton replayGraphSetupSlots replayGraphSetupTag .seal extra vacant
    (haltList ReplayGraphSetupNormalizer canonical) 0 canonical .seal replayGraphSetupInitial rfl rfl (fun _ => rfl)
  have native := StackIndexEmbedding.mountedReturn_run replayGraphSetupSlots replayGraphSetupTag .seal extra
    (base := ReplayGraphSetupNormalizer.m) (host := replayGraphSetupProgram) (fun _ => rfl)
    (steinerUnaryCanonicalGraphWordMachine_run graph)
  change ReplayGraphSetupRun (StackIndexEmbedding.mountedReturn replayGraphSetupSlots replayGraphSetupTag .seal extra
      (initList ReplayGraphSetupNormalizer raw))
    (StackIndexEmbedding.mountedReturn replayGraphSetupSlots replayGraphSetupTag .seal extra (haltList ReplayGraphSetupNormalizer canonical))
    (steinerUnaryCanonicalGraphWordClock.eval raw.length) at native
  rw [begin,finish] at native
  simpa only [show replayGraphSetupSlots 5 = 5 by rfl,show replayGraphSetupSlots 0 = 13 by rfl,
    extra,replayGraphSetupTag,replayGraphSetupSetFeed,replayGraphSetupSetNormal,replayGraphSetupCfg] using native

private def replayGraphSetupSeal (n : ℕ) (canonical suffix : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some .seal) suffix [] (replayGraphSetupCount n) canonical [])
      (replayGraphSetupCfg (some (.emit .prior)) suffix []
        (replayGraphSetupStatus::(replayGraphSetupCount n++[replayGraphSetupCountEnd])).reverse []
        (replayGraphSetupStatus::canonical).reverse)
      (n+1+((replayGraphSetupStatus::(replayGraphSetupCount n++[replayGraphSetupCountEnd])).length+1)+
        ((replayGraphSetupStatus::canonical).length+1)+1) := by
  let count := replayGraphSetupCount n
  let empty := replayGraphSetupStatus::(count++[replayGraphSetupCountEnd])
  let original := replayGraphSetupStatus::canonical
  have sealed : ReplayGraphSetupRun (replayGraphSetupCfg (some .seal) suffix [] count canonical [])
      (replayGraphSetupCfg (some (.move .createEmpty)) suffix [] count original [replayGraphSetupCountEnd]) 1 := by
    refine replayGraphSetupTick ?_
    change some (⟨some (.move .createEmpty),replayGraphSetupInitial,
      Function.update (Function.update (replayGraphSetupTapes suffix [] count canonical []) 13 original)
        14 [replayGraphSetupCountEnd]⟩ : ReplayGraphSetupHost.Cfg) = _
    rw [replayGraphSetupSetNormal,replayGraphSetupSetScratch]
    rfl
  let first := replayGraphSetupTapes suffix [] count original [replayGraphSetupCountEnd]
  have create := (replayGraphSetupMovePart .createEmpty).runAll (host := replayGraphSetupProgram) rfl count first rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .createEmpty)) suffix [] count original [replayGraphSetupCountEnd])
    ⟨some (.move .saveEmpty),replayGraphSetupInitial,Function.update (Function.update first 14
      ([replayGraphSetupStatus]++count.reverse++[replayGraphSetupCountEnd])) 12 []⟩ (count.length+1) at create
  simp only [first,replayGraphSetupSetScratch,replayGraphSetupSetSaved,count,replayGraphSetupCount,
    List.reverse_replicate,List.length_replicate,List.singleton_append] at create
  let second := replayGraphSetupTapes suffix [] [] original empty
  have saveEmpty := (replayGraphSetupMovePart .saveEmpty).runAll (host := replayGraphSetupProgram) rfl empty second rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .saveEmpty)) suffix [] [] original empty)
    ⟨some (.move .saveOriginal),replayGraphSetupInitial,Function.update (Function.update second 12 ([]++empty.reverse++[])) 14 []⟩
    (empty.length+1) at saveEmpty
  simp only [second,List.nil_append,List.append_nil,replayGraphSetupSetScratch,replayGraphSetupSetSaved] at saveEmpty
  let third := replayGraphSetupTapes suffix [] empty.reverse original []
  have saveOriginal := (replayGraphSetupMovePart .saveOriginal).runAll (host := replayGraphSetupProgram) rfl original third rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .saveOriginal)) suffix [] empty.reverse original [])
    ⟨some (.emit .prior),replayGraphSetupInitial,Function.update (Function.update third 14 ([]++original.reverse++[])) 13 []⟩
    (original.length+1) at saveOriginal
  simp only [third,List.nil_append,List.append_nil,replayGraphSetupSetScratch,replayGraphSetupSetNormal] at saveOriginal
  have run := replayGraphSetupThen (replayGraphSetupThen (replayGraphSetupThen sealed create) saveEmpty) saveOriginal
  change ReplayGraphSetupRun (replayGraphSetupCfg (some .seal) suffix [] count canonical [])
    (replayGraphSetupCfg (some (.emit .prior)) suffix [] empty.reverse [] original.reverse)
    (1+(n+1)+(empty.length+1)+(original.length+1)) at run
  rw [show 1+(n+1)+(empty.length+1)+(original.length+1) =
    n+1+(empty.length+1)+(original.length+1)+1 by omega] at run
  exact run

private def replayGraphSetupEmitMark (part : ReplayGraphSetupEmission) (live saved work : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.emit part)) live [] saved [] work)
      (replayGraphSetupCfg (some (replayGraphSetupEmission part)) (replayGraphSetupBoundary::live) [] saved [] work) 1 := by
  refine replayGraphSetupTick ?_
  change some (⟨some (replayGraphSetupEmission part),replayGraphSetupInitial,
    Function.update (replayGraphSetupTapes live [] saved [] work) 0 (replayGraphSetupBoundary::live)⟩ :
    ReplayGraphSetupHost.Cfg) = _
  rw [replayGraphSetupSetLive]
  rfl

private def replayGraphSetupEmitPrior (live empty original : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.emit .prior)) live [] empty.reverse [] original.reverse)
      (replayGraphSetupCfg (some (.emit .advance)) (empty++replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse)
      (2*empty.length+3) := by
  have mark := replayGraphSetupEmitMark .prior live empty.reverse original.reverse
  let tapes := replayGraphSetupTapes (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse
  have copy := (replayGraphSetupCopyPart .prior).run (host := replayGraphSetupProgram) rfl rfl empty.reverse tapes rfl rfl
  change ReplayGraphSetupRun
    (replayGraphSetupCfg (some (.copy .prior)) (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse)
    ⟨some (.emit .advance),replayGraphSetupInitial,Function.update tapes 0 (empty.reverse.reverse++replayGraphSetupBoundary::live)⟩
    (2*empty.reverse.length+2) at copy
  simp only [tapes,List.reverse_reverse,List.length_reverse,replayGraphSetupSetLive] at copy
  simpa only [replayGraphSetupCfg,show 1+(2*empty.length+2) = 2*empty.length+3 by omega] using replayGraphSetupThen mark copy

private def replayGraphSetupEmitOriginalCopy (feedback : Bool) (live empty original : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.emit (if feedback then .feedback else .advance))) live [] empty.reverse [] original.reverse)
      (replayGraphSetupCfg (some (.emit (if feedback then .completeEmpty else .feedback)))
        (original++replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse)
      (2*original.length+3) := by
  let casePart : ReplayGraphSetupCopy := if feedback then .feedback else .advance
  let startPart : ReplayGraphSetupEmission := if feedback then .feedback else .advance
  let nextPart : ReplayGraphSetupEmission := if feedback then .completeEmpty else .feedback
  let tapes := replayGraphSetupTapes (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse
  have startEq : replayGraphSetupEmission startPart = .copy casePart := by cases feedback <;> rfl
  have finishEq : (replayGraphSetupCopyPart casePart).after = some (.emit nextPart) := by cases feedback <;> rfl
  have scan : replayGraphSetupProgram (replayGraphSetupCopyPart casePart).scan = (replayGraphSetupCopyPart casePart).scanCode := by
    cases feedback <;> rfl
  have restore : replayGraphSetupProgram (replayGraphSetupCopyPart casePart).restore = (replayGraphSetupCopyPart casePart).restorePart.code := by
    cases feedback <;> rfl
  have source : (replayGraphSetupCopyPart casePart).source = 14 := by cases feedback <;> rfl
  have scratch : (replayGraphSetupCopyPart casePart).scratch = 13 := by cases feedback <;> rfl
  have destination : (replayGraphSetupCopyPart casePart).destination = 0 := by cases feedback <;> rfl
  have copy := (replayGraphSetupCopyPart casePart).run (host := replayGraphSetupProgram) scan restore original.reverse tapes
    (by rw [source]; rfl) (by rw [scratch]; rfl)
  have scanEq : (replayGraphSetupCopyPart casePart).scan = .copy casePart := by cases feedback <;> rfl
  have register : (replayGraphSetupCopyPart casePart).initial = replayGraphSetupInitial := by cases feedback <;> rfl
  have lookup : replayGraphSetupTapes (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse 0 =
      replayGraphSetupBoundary::live := rfl
  simp only [scanEq,finishEq,register,destination,tapes,lookup,List.reverse_reverse,List.length_reverse,replayGraphSetupSetLive] at copy
  have mark := replayGraphSetupEmitMark startPart live empty.reverse original.reverse
  rw [startEq] at mark
  simpa only [replayGraphSetupCfg,show 1+(2*original.length+2) = 2*original.length+3 by omega] using replayGraphSetupThen mark copy

private def replayGraphSetupEmitFinal (live empty original : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.emit .completeEmpty)) live [] empty.reverse [] original.reverse)
      (replayGraphSetupCfg none (original++replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::live)) [] [] [] [])
      (empty.length+original.length+4) := by
  let first := replayGraphSetupTapes (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse
  have endEmpty := (replayGraphSetupMovePart .releaseEmpty).runAll (host := replayGraphSetupProgram) rfl empty.reverse first rfl rfl
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .releaseEmpty)) (replayGraphSetupBoundary::live) [] empty.reverse [] original.reverse)
    ⟨some (.emit .completeOriginal),replayGraphSetupInitial,Function.update (Function.update first 0
      ([]++empty.reverse.reverse++replayGraphSetupBoundary::live)) 12 []⟩ (empty.reverse.length+1) at endEmpty
  simp only [first,List.nil_append,List.reverse_reverse,List.length_reverse,replayGraphSetupSetLive,replayGraphSetupSetSaved] at endEmpty
  let second := replayGraphSetupTapes (replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::live)) [] [] [] original.reverse
  have endOriginal := (replayGraphSetupMovePart .releaseOriginal).runAll (host := replayGraphSetupProgram) rfl original.reverse second rfl rfl
  change ReplayGraphSetupRun
    (replayGraphSetupCfg (some (.move .releaseOriginal)) (replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::live)) [] [] [] original.reverse)
    ⟨none,replayGraphSetupInitial,Function.update (Function.update second 0
      ([]++original.reverse.reverse++replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::live))) 14 []⟩
    (original.reverse.length+1) at endOriginal
  simp only [second,List.nil_append,List.reverse_reverse,List.length_reverse,replayGraphSetupSetLive,replayGraphSetupSetScratch] at endOriginal
  have markEmpty := replayGraphSetupEmitMark .completeEmpty live empty.reverse original.reverse
  have markOriginal := replayGraphSetupEmitMark .completeOriginal (empty++replayGraphSetupBoundary::live) [] original.reverse
  have run := replayGraphSetupThen (replayGraphSetupThen (replayGraphSetupThen markEmpty endEmpty) markOriginal) endOriginal
  simpa only [replayGraphSetupCfg,show 1+(empty.length+1)+1+(original.length+1) = empty.length+original.length+4 by omega] using run

private def replayGraphSetupEmitAll (live empty original : ReplayGraphSetupWord) :
    ReplayGraphSetupRun (replayGraphSetupCfg (some (.emit .prior)) live [] empty.reverse [] original.reverse)
      (replayGraphSetupCfg none (original++replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::(
        original++replayGraphSetupBoundary::(original++replayGraphSetupBoundary::(empty++replayGraphSetupBoundary::live)))))
        [] [] [] []) (3*empty.length+5*original.length+13) := by
  let prior := empty++replayGraphSetupBoundary::live
  let advance := original++replayGraphSetupBoundary::prior
  let feedback := original++replayGraphSetupBoundary::advance
  have run := replayGraphSetupThen
    (replayGraphSetupThen (replayGraphSetupThen (replayGraphSetupEmitPrior live empty original)
      (replayGraphSetupEmitOriginalCopy false prior empty original))
      (replayGraphSetupEmitOriginalCopy true advance empty original))
    (replayGraphSetupEmitFinal feedback empty original)
  simpa only [prior,advance,feedback,show 2*empty.length+3+(2*original.length+3)+(2*original.length+3)+
    (empty.length+original.length+4) = 3*empty.length+5*original.length+13 by omega] using run

/-- One graph normalization plus a polynomial for rewinding and producing its graph fields. -/
noncomputable def steinerUnaryForestOriginalReplayGraphSetupClock : Polynomial ℕ :=
  steinerUnaryCanonicalGraphWordClock + Polynomial.C 12 * Polynomial.X^3 + Polynomial.C 16 * Polynomial.X + Polynomial.C 42

private theorem replayGraphSetupNormalizerMonotone : Monotone steinerUnaryCanonicalGraphWordClock.eval := by
  intro x y fits
  change steinerUnaryCanonicalGraphWordClock.eval x ≤ steinerUnaryCanonicalGraphWordClock.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The raw graph is normalized once. The supplied suffix is carried through byte for byte. -/
noncomputable def steinerUnaryForestOriginalReplayGraphSetupMachine_run {n : ℕ}
    (graph : List (Fin n × Fin n)) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerForestOriginalReplayGraphSetup graph suffix
    let output := steinerForestOriginalReplayGraphSetupAnswer graph suffix
    TM2OutputsInTime steinerUnaryForestOriginalReplayGraphSetupMachine input (some output)
      (steinerUnaryForestOriginalReplayGraphSetupClock.eval input.length) := by
  intro input output
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let canonical := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
  let empty := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  let original := steinerForestCanonicalRoundGraphWord graph.toFinset
  let rows := replayGraphSetupRows graph
  have prepare := replayGraphSetupPrepare graph suffix
  have normalize := replayGraphSetupNormalize graph suffix
  have sealRun := replayGraphSetupSeal n (canonical.map replayGraphSetupWire) suffix
  rw [← replayGraphSetupEmptyShape n] at sealRun
  change ReplayGraphSetupRun (replayGraphSetupCfg (some .seal) suffix [] (replayGraphSetupCount n) (canonical.map replayGraphSetupWire) [])
    (replayGraphSetupCfg (some (.emit .prior)) suffix [] empty.reverse [] original.reverse)
    (n+1+(empty.length+1)+(original.length+1)+1) at sealRun
  have emit := replayGraphSetupEmitAll suffix empty original
  have run := replayGraphSetupThen (replayGraphSetupThen (replayGraphSetupThen prepare normalize) sealRun) emit
  change ReplayGraphSetupRun (replayGraphSetupCfg (some (.move .takeCount)) input [] [] [] [])
    (replayGraphSetupCfg none output [] [] [] [])
    (3*n+2*rows.length+5+steinerUnaryCanonicalGraphWordClock.eval raw.length+
      (n+1+(empty.length+1)+(original.length+1)+1)+(3*empty.length+5*original.length+13)) at run
  have begin : replayGraphSetupCfg (some (.move .takeCount)) input [] [] [] [] = initList ReplayGraphSetupHost input := by
    apply congrArg (TM2.Cfg.mk (some (ReplayGraphSetupLabel.move .takeCount)) replayGraphSetupInitial)
    funext slot
    fin_cases slot <;> rfl
  have finish : replayGraphSetupCfg none output [] [] [] [] = haltList ReplayGraphSetupHost output := by
    apply congrArg (TM2.Cfg.mk none replayGraphSetupInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [begin,finish] at run
  have rawLength : raw.length = n+1+rows.length := by
    have shape := congrArg List.length (replayGraphSetupRawShape graph)
    simp only [List.length_map,List.length_append,List.length_cons,replayGraphSetupCount,List.length_replicate] at shape
    change raw.length = n+rows.length+1 at shape
    omega
  have rawFits : raw.length ≤ input.length := by
    simp only [input,encodeSteinerForestOriginalReplayGraphSetup,List.length_append,List.length_map,List.length_cons,raw]
    omega
  have emptyLength : empty.length = n+2 := by
    simp only [empty,replayGraphSetupEmptyShape,List.length_cons,List.length_append,replayGraphSetupCount,List.length_replicate,List.length_nil]
  have originalLength : original.length ≤ n+2+2*n^3 := steinerForestCanonicalRoundGraphWord_length_le graph.toFinset
  have cubed : n^3 ≤ input.length^3 := Nat.pow_le_pow_left (show n ≤ input.length by omega) 3
  have normalizerTime : steinerUnaryCanonicalGraphWordClock.eval raw.length ≤
      steinerUnaryCanonicalGraphWordClock.eval input.length := replayGraphSetupNormalizerMonotone rawFits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalReplayGraphSetupClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  omega

/-- The native graph setup emits the exact initial frame of the complete early replay. -/
noncomputable def steinerUnaryForestOriginalReplayGraphSetupMachine_run_earlyReplay {n : ℕ}
    (h : ℕ) (graph future : List (Fin n × Fin n)) (tape : List Bool) :
    let suffix := steinerForestOriginalScheduledRoundContext h graph [] tape++replayGraphSetupBoundary::
      future.flatMap steinerForestOriginalRoundArrivalWord
    let input := encodeSteinerForestOriginalReplayGraphSetup graph suffix
    TM2OutputsInTime steinerUnaryForestOriginalReplayGraphSetupMachine input
      (some (encodeSteinerForestOriginalEarlyReplay h graph [] tape ∅ future))
      (steinerUnaryForestOriginalReplayGraphSetupClock.eval input.length) := by
  intro suffix input
  exact steinerUnaryForestOriginalReplayGraphSetupMachine_run graph suffix

end OnlineReachabilityPreservers
