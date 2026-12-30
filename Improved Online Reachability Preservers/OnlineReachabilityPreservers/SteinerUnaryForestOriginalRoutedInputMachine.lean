import OnlineReachabilityPreservers.SteinerUnaryForestOriginalArrivalStreamMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyQuotaSetupMachine

/-! Initialize the cutoff and route the original word while retaining its graph and tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev OriginalRoutedSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalRoutedWord := List OriginalRoutedSymbol
private abbrev OriginalRoutedQuota := steinerUnaryForestOriginalEarlyQuotaSetupMachine
private abbrev OriginalRoutedStream := steinerUnaryForestOriginalArrivalStreamMachine

private def originalRoutedBoundary : OriginalRoutedSymbol := Sum.inl ()
private def originalRoutedTally : OriginalRoutedSymbol :=
  ((encodeSteinerOriginalDemandPhase false 1 []).tail.head?).getD originalRoutedBoundary
private def originalRoutedTallies (quota : ℕ) : OriginalRoutedWord := List.replicate quota originalRoutedTally
private def originalRoutedRows {n : ℕ} (arrivals : List (Fin n × Fin n)) : OriginalRoutedWord :=
  arrivals.flatMap steinerForestOriginalRoundArrivalWord

/-- Retain the original graph and finite tape ahead of the complete chronological phase result. -/
def steinerForestOriginalRoutedInputAnswer {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) : OriginalRoutedWord :=
  encodeSteinerForestOriginalReplayContextSetup graph tape []++
    steinerForestOriginalArrivalStreamAnswer (steinerEarlyCutoff n) [] arrivals

/-- The original graph and tape are two separately delimited fields ahead of the unread arrivals. -/
def steinerForestOriginalRoutedInputFields {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    Σ graphWord : OriginalRoutedWord, { tapeWord : OriginalRoutedWord //
      originalRoutedBoundary ∉ graphWord ∧ originalRoutedBoundary ∉ tapeWord ∧
      encodeSteinerForestOriginalReplayContextSetup graph tape [] =
        graphWord++originalRoutedBoundary::(tapeWord++[originalRoutedBoundary]) ∧
      encodeSteinerForestOriginalReplayContextSetup graph tape arrivals =
        graphWord++originalRoutedBoundary::(tapeWord++originalRoutedBoundary::originalRoutedRows arrivals) } := by
  unfold encodeSteinerForestOriginalReplayContextSetup encodeSteinerForestOriginalReplayGraphSetup
  refine ⟨_,⟨_,?_,?_,rfl,rfl⟩⟩
  · intro present
    obtain ⟨atom,_,same⟩ := List.mem_map.mp present
    change Sum.inr _ = originalRoutedBoundary at same
    cases same
  · intro present
    obtain ⟨bit,_,same⟩ := List.mem_map.mp present
    change Sum.inr _ = originalRoutedBoundary at same
    cases same

private theorem originalRoutedVertexLength {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    n ≤ (encodeSteinerForestOriginalReplayContextSetup graph tape arrivals).length := by
  simp only [encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
    encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.length_append,List.length_map,List.length_cons,List.length_replicate]
  omega

private theorem originalRoutedCutoffBound (n : ℕ) : steinerEarlyCutoff n ≤ n^2+1 := by
  change Nat.findGreatest (fun k => k^5 ≤ n^6) (n^2)+1 ≤ n^2+1
  exact Nat.add_le_add_right (Nat.findGreatest_le _) 1

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalRoutedSymbol := OriginalRoutedQuota.Γk₀Fin
private instance : Fintype OriginalRoutedQuota.Λ := OriginalRoutedQuota.ΛFin
private instance : Fintype OriginalRoutedQuota.σ := OriginalRoutedQuota.σFin
private instance : Fintype OriginalRoutedStream.Λ := OriginalRoutedStream.ΛFin
private instance : Fintype OriginalRoutedStream.σ := OriginalRoutedStream.σFin

private inductive OriginalRoutedMove where
  | quota | graph | tape | prepare | restore
  deriving DecidableEq
private instance : Fintype OriginalRoutedMove where
  elems := {.quota,.graph,.tape,.prepare,.restore}
  complete part := by cases part <;> decide

private inductive OriginalRoutedLabel where
  | quota (label : OriginalRoutedQuota.Λ)
  | move (part : OriginalRoutedMove)
  | stream (label : OriginalRoutedStream.Λ)
  deriving Fintype

private abbrev OriginalRoutedRegister := Option OriginalRoutedSymbol × OriginalRoutedQuota.σ × OriginalRoutedStream.σ
private abbrev OriginalRoutedCode :=
  StackMachineTag.Program (Fin 17) OriginalRoutedSymbol OriginalRoutedLabel OriginalRoutedRegister
private def originalRoutedRegister (mark : Option OriginalRoutedSymbol) : OriginalRoutedRegister :=
  (mark,OriginalRoutedQuota.initialState,OriginalRoutedStream.initialState)
private def originalRoutedInitial := originalRoutedRegister none
private def originalRoutedQuotaEntry : OriginalRoutedLabel := .quota OriginalRoutedQuota.main
private def originalRoutedStreamEntry : OriginalRoutedLabel := .stream OriginalRoutedStream.main
private def originalRoutedQuotaSlots : Fin 15 ↪ Fin 17 := Fin.castLEEmb (by decide)
private def originalRoutedStreamSlots : Fin 11 ↪ Fin 17 := Fin.castLEEmb (by decide)

private def originalRoutedQuotaTag : StackMachineTag OriginalRoutedSymbol OriginalRoutedSymbol
    OriginalRoutedQuota.Λ OriginalRoutedLabel OriginalRoutedQuota.σ OriginalRoutedRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .quota
  writeRegister r := (none,r,OriginalRoutedStream.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoutedStreamTag : StackMachineTag OriginalRoutedSymbol OriginalRoutedSymbol
    OriginalRoutedStream.Λ OriginalRoutedLabel OriginalRoutedStream.σ OriginalRoutedRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .stream
  writeRegister r := (none,OriginalRoutedQuota.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoutedMove (source destination : Fin 17) (apart : source ≠ destination)
    (delimiter : Option OriginalRoutedSymbol) (insert : OriginalRoutedWord) (part : OriginalRoutedMove)
    (after : Option OriginalRoutedLabel) : StackPrefixMove (Fin 17) OriginalRoutedSymbol OriginalRoutedLabel OriginalRoutedRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := after
  initial := originalRoutedInitial
  record := originalRoutedRegister
  read := Prod.fst
  read_record _ := rfl

private def originalRoutedContextPart (tape : Bool) :
    StackPrefixMove (Fin 17) OriginalRoutedSymbol OriginalRoutedLabel OriginalRoutedRegister :=
  originalRoutedMove 0 16 (by decide) (some originalRoutedBoundary) [originalRoutedBoundary]
    (if tape then .tape else .graph) (some (.move (if tape then .prepare else .tape)))

private def originalRoutedPart : OriginalRoutedMove →
    StackPrefixMove (Fin 17) OriginalRoutedSymbol OriginalRoutedLabel OriginalRoutedRegister
  | .quota => originalRoutedMove 0 15 (by decide) (some originalRoutedBoundary) [originalRoutedBoundary]
      .quota (some (.move .graph))
  | .graph => originalRoutedContextPart false
  | .tape => originalRoutedContextPart true
  | .prepare => originalRoutedMove 15 0 (by decide) none [originalRoutedBoundary] .prepare (some originalRoutedStreamEntry)
  | .restore => originalRoutedMove 16 0 (by decide) none [] .restore none

private def originalRoutedProgram : OriginalRoutedLabel → OriginalRoutedCode
  | .quota label => StackIndexEmbedding.statement originalRoutedQuotaSlots
      (originalRoutedQuotaTag.returningStatement (.move .quota) (OriginalRoutedQuota.m label))
  | .move part => (originalRoutedPart part).code
  | .stream label => StackIndexEmbedding.statement originalRoutedStreamSlots
      (originalRoutedStreamTag.returningStatement (.move .restore) (OriginalRoutedStream.m label))

/-- Route original demands at the graph's exact early cutoff, retaining the graph and finite tape. -/
abbrev steinerUnaryForestOriginalRoutedInputMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalRoutedSymbol
  Λ := OriginalRoutedLabel
  main := originalRoutedQuotaEntry
  σ := OriginalRoutedRegister
  initialState := originalRoutedInitial
  m := originalRoutedProgram

private abbrev OriginalRoutedHost := steinerUnaryForestOriginalRoutedInputMachine
private def originalRoutedTapes (live quota saved : OriginalRoutedWord) : Fin 17 → OriginalRoutedWord :=
  fun slot => if slot = 0 then live else if slot = 15 then quota else if slot = 16 then saved else []

private def originalRoutedCfg (label : Option OriginalRoutedLabel) (live quota saved : OriginalRoutedWord) : OriginalRoutedHost.Cfg :=
  ⟨label,originalRoutedInitial,originalRoutedTapes live quota saved⟩

private abbrev OriginalRoutedRun (first last : OriginalRoutedHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalRoutedHost.step first (some last) ticks

private def originalRoutedThen {first middle last : OriginalRoutedHost.Cfg} {x y : ℕ}
    (before : OriginalRoutedRun first middle x) (after : OriginalRoutedRun middle last y) : OriginalRoutedRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalRoutedSetLive (live quota saved word : OriginalRoutedWord) :
    Function.update (originalRoutedTapes live quota saved) 0 word = originalRoutedTapes word quota saved := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalRoutedSetQuota (live quota saved word : OriginalRoutedWord) :
    Function.update (originalRoutedTapes live quota saved) 15 word = originalRoutedTapes live word saved := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalRoutedSetSaved (live quota saved word : OriginalRoutedWord) :
    Function.update (originalRoutedTapes live quota saved) 16 word = originalRoutedTapes live quota word := by
  funext slot
  fin_cases slot <;> rfl

private def originalRoutedConfigAt {K L R : Type} [DecidableEq K] (port : K) (register : R)
    (label : Option L) (word : OriginalRoutedWord) : TM2.Cfg (fun _ : K => OriginalRoutedSymbol) L R :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def originalRoutedMount {K L R : Type} [DecidableEq K]
    (slot : K ↪ Fin 17) (port : K) (atZero : slot port = 0)
    (base : L → StackMachineTag.Program K OriginalRoutedSymbol L R)
    (tag : StackMachineTag OriginalRoutedSymbol OriginalRoutedSymbol L OriginalRoutedLabel R OriginalRoutedRegister)
    (write : tag.writeSymbol = id) (childEntry : L) (childRegister : R)
    (register : tag.writeRegister childRegister = originalRoutedInitial) (ret : OriginalRoutedLabel)
    (on : ∀ label, originalRoutedProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label)))
    (saved : OriginalRoutedWord) (vacant : ∀ k, originalRoutedTapes [] [] saved (slot k) = [])
    {input output : OriginalRoutedWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (originalRoutedConfigAt port childRegister (some childEntry) input)
      (some (originalRoutedConfigAt port childRegister none output)) ticks) :
    OriginalRoutedRun (originalRoutedCfg (some (tag.writeLabel childEntry)) input [] saved)
      (originalRoutedCfg (some ret) output [] saved) ticks := by
  let extra := originalRoutedTapes [] [] saved
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (originalRoutedConfigAt port childRegister (some childEntry) input) port input (tag.writeLabel childEntry)
    originalRoutedInitial rfl register (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret extra vacant write
    (originalRoutedConfigAt port childRegister none output) port output ret originalRoutedInitial rfl register (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret extra on run
  rw [start,stop,atZero] at lifted
  change OriginalRoutedRun _ _ ticks at lifted
  simpa only [extra,originalRoutedCfg,originalRoutedSetLive] using lifted

private def originalRoutedSaveQuota (count : ℕ) (following : OriginalRoutedWord) :
    let word := originalRoutedTallies count
    OriginalRoutedRun (originalRoutedCfg (some (.move .quota)) (word++originalRoutedBoundary::following) [] [])
      (originalRoutedCfg (some (.move .graph)) following (originalRoutedBoundary::word.reverse) []) (count+1) := by
  intro word
  let tapes := originalRoutedTapes (word++originalRoutedBoundary::following) [] []
  have moved := (originalRoutedPart .quota).runUnary (host := originalRoutedProgram)
    rfl originalRoutedTally count (originalRoutedBoundary::following) tapes rfl rfl rfl
  change OriginalRoutedRun (originalRoutedCfg (some (.move .quota)) (word++originalRoutedBoundary::following) [] [])
    ⟨some (.move .graph),originalRoutedInitial,
      Function.update (Function.update tapes 15 ([originalRoutedBoundary]++word.reverse++[])) 0 following⟩ (count+1) at moved
  simpa only [originalRoutedCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,List.append_nil,
    originalRoutedSetQuota,originalRoutedSetLive] using moved

private def originalRoutedSaveContext (tape : Bool) (word following quota saved : OriginalRoutedWord)
    (safe : originalRoutedBoundary ∉ word) :
    OriginalRoutedRun (originalRoutedCfg (some (.move (if tape then .tape else .graph)))
      (word++originalRoutedBoundary::following) quota saved)
      (originalRoutedCfg (some (.move (if tape then .prepare else .tape))) following quota
        (originalRoutedBoundary::(word.reverse++saved))) (word.length+1) := by
  let tapes := originalRoutedTapes (word++originalRoutedBoundary::following) quota saved
  have on : originalRoutedProgram (originalRoutedContextPart tape).again = (originalRoutedContextPart tape).code := by
    cases tape <;> rfl
  have accepted (symbol : OriginalRoutedSymbol) (present : symbol ∈ word) :
      (originalRoutedContextPart tape).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalRoutedContextPart,originalRoutedMove,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun same => safe (same ▸ present)
  have moved := (originalRoutedContextPart tape).run (host := originalRoutedProgram)
    on word (originalRoutedBoundary::following) tapes rfl accepted rfl
  change OriginalRoutedRun (originalRoutedCfg (some (.move (if tape then .tape else .graph)))
    (word++originalRoutedBoundary::following) quota saved)
    ⟨some (.move (if tape then .prepare else .tape)),originalRoutedInitial,
      Function.update (Function.update tapes 16 ([originalRoutedBoundary]++word.reverse++saved)) 0 following⟩
    (word.length+1) at moved
  simpa only [originalRoutedCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,originalRoutedSetSaved,
    originalRoutedSetLive] using moved

private def originalRoutedPrepare (word unread saved : OriginalRoutedWord) :
    OriginalRoutedRun (originalRoutedCfg (some (.move .prepare)) unread word.reverse saved)
      (originalRoutedCfg (some originalRoutedStreamEntry) (originalRoutedBoundary::(word++unread)) [] saved)
      (word.length+1) := by
  let tapes := originalRoutedTapes unread word.reverse saved
  have moved := (originalRoutedPart .prepare).runAll (host := originalRoutedProgram) rfl word.reverse tapes rfl rfl
  change OriginalRoutedRun (originalRoutedCfg (some (.move .prepare)) unread word.reverse saved)
    ⟨some originalRoutedStreamEntry,originalRoutedInitial,
      Function.update (Function.update tapes 0 ([originalRoutedBoundary]++word.reverse.reverse++unread)) 15 []⟩
    (word.reverse.length+1) at moved
  simpa only [originalRoutedCfg,tapes,List.singleton_append,List.cons_append,List.nil_append,List.reverse_reverse,List.length_reverse,
    originalRoutedSetLive,originalRoutedSetQuota] using moved

private def originalRoutedRestore (word output : OriginalRoutedWord) :
    OriginalRoutedRun (originalRoutedCfg (some (.move .restore)) output [] word.reverse)
      (originalRoutedCfg none (word++output) [] []) (word.length+1) := by
  let tapes := originalRoutedTapes output [] word.reverse
  have moved := (originalRoutedPart .restore).runAll (host := originalRoutedProgram) rfl word.reverse tapes rfl rfl
  change OriginalRoutedRun (originalRoutedCfg (some (.move .restore)) output [] word.reverse)
    ⟨none,originalRoutedInitial,Function.update (Function.update tapes 0 ([]++word.reverse.reverse++output)) 16 []⟩
    (word.reverse.length+1) at moved
  simpa only [originalRoutedCfg,tapes,List.nil_append,List.reverse_reverse,List.length_reverse,originalRoutedSetLive,
    originalRoutedSetSaved] using moved

private noncomputable def originalRoutedPayloadSize : Polynomial ℕ := Polynomial.X^2+Polynomial.X+Polynomial.C 3

/-- Quota initialization, the complete routing loop, and context transport have a polynomial total clock. -/
noncomputable def steinerUnaryForestOriginalRoutedInputClock : Polynomial ℕ :=
  steinerUnaryForestOriginalEarlyQuotaSetupClock+
    steinerUnaryForestOriginalArrivalStreamClock.comp originalRoutedPayloadSize+
    Polynomial.C 2*Polynomial.X^2+Polynomial.C 2*Polynomial.X+Polynomial.C 10

private theorem originalRoutedEvalMono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro x y ordered
  change clock.eval x ≤ clock.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _)

/-- Run from the original graph, finite tape, and arrival list, with the cutoff computed natively. -/
noncomputable def steinerUnaryForestOriginalRoutedInputMachine_run {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    let output := steinerForestOriginalRoutedInputAnswer graph arrivals tape
    TM2OutputsInTime steinerUnaryForestOriginalRoutedInputMachine input (some output)
      (steinerUnaryForestOriginalRoutedInputClock.eval input.length) := by
  intro input output
  let cutoff := steinerEarlyCutoff n
  let quota := originalRoutedTallies cutoff
  let unread := originalRoutedRows arrivals
  let archive := encodeSteinerForestOriginalReplayContextSetup graph tape []
  let frontier := encodeSteinerForestOriginalArrivalStream cutoff [] arrivals
  let routed := steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals
  obtain ⟨graphWord,⟨tapeWord,safeGraph,safeTape,archiveShape,inputShape⟩⟩ := steinerForestOriginalRoutedInputFields graph arrivals tape
  change archive = graphWord++originalRoutedBoundary::(tapeWord++[originalRoutedBoundary]) at archiveShape
  change input = graphWord++originalRoutedBoundary::(tapeWord++originalRoutedBoundary::unread) at inputShape
  have quotaShape : (quota++[originalRoutedBoundary]).reverse = originalRoutedBoundary::quota.reverse := by
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
  have archiveReverse : archive.reverse =
      originalRoutedBoundary::(tapeWord.reverse++originalRoutedBoundary::graphWord.reverse) := by
    simp only [archiveShape,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_assoc,List.cons_append]
  have frontierShape : originalRoutedBoundary::((quota++[originalRoutedBoundary])++unread) = frontier := by
    change originalRoutedBoundary::((quota++[originalRoutedBoundary])++unread) =
      originalRoutedBoundary::(quota++originalRoutedBoundary::unread)
    simp only [List.append_assoc,List.singleton_append]
  have buildQuota := originalRoutedMount originalRoutedQuotaSlots 0 rfl OriginalRoutedQuota.m originalRoutedQuotaTag rfl
    OriginalRoutedQuota.main OriginalRoutedQuota.initialState rfl (.move .quota) (fun _ => rfl) []
    (fun _ => by simp [originalRoutedTapes])
    (steinerUnaryForestOriginalEarlyQuotaSetupMachine_run_original graph arrivals tape)
  change OriginalRoutedRun (originalRoutedCfg (some originalRoutedQuotaEntry) input [] [])
    (originalRoutedCfg (some (.move .quota)) (quota++originalRoutedBoundary::input) [] []) _ at buildQuota
  have saveQuota := originalRoutedSaveQuota cutoff input
  have saveGraph := originalRoutedSaveContext false graphWord (tapeWord++originalRoutedBoundary::unread)
    (originalRoutedBoundary::quota.reverse) [] safeGraph
  have saveTape := originalRoutedSaveContext true tapeWord unread (originalRoutedBoundary::quota.reverse)
    (originalRoutedBoundary::graphWord.reverse) safeTape
  have prepare := originalRoutedPrepare (quota++[originalRoutedBoundary]) unread archive.reverse
  rw [quotaShape,frontierShape] at prepare
  rw [← archiveReverse] at saveTape
  have vacant (k : Fin 11) : originalRoutedTapes [] [] archive.reverse (originalRoutedStreamSlots k) = [] := by
    fin_cases k <;> rfl
  have route := originalRoutedMount originalRoutedStreamSlots 0 rfl OriginalRoutedStream.m originalRoutedStreamTag rfl
    OriginalRoutedStream.main OriginalRoutedStream.initialState rfl (.move .restore) (fun _ => rfl) archive.reverse vacant
    (steinerUnaryForestOriginalArrivalStreamMachine_run cutoff [] arrivals)
  change OriginalRoutedRun (originalRoutedCfg (some originalRoutedStreamEntry) frontier [] archive.reverse)
    (originalRoutedCfg (some (.move .restore)) routed [] archive.reverse)
    (steinerUnaryForestOriginalArrivalStreamClock.eval frontier.length) at route
  have restore := originalRoutedRestore archive routed
  have front := originalRoutedThen buildQuota saveQuota
  change OriginalRoutedRun (originalRoutedCfg (some originalRoutedQuotaEntry) input [] [])
    (originalRoutedCfg (some (.move .graph)) input (originalRoutedBoundary::quota.reverse) []) _ at front
  rw [← inputShape] at saveGraph
  simp only [List.append_nil] at saveGraph
  have throughTape := originalRoutedThen (originalRoutedThen front saveGraph) saveTape
  have joined := originalRoutedThen (originalRoutedThen (originalRoutedThen throughTape prepare) route) restore
  have start : originalRoutedCfg (some originalRoutedQuotaEntry) input [] [] = initList OriginalRoutedHost input := by
    apply congrArg (TM2.Cfg.mk (some originalRoutedQuotaEntry) originalRoutedInitial)
    funext slot
    fin_cases slot <;> rfl
  have stop : originalRoutedCfg none (archive++routed) [] [] = haltList OriginalRoutedHost output := by
    apply congrArg (TM2.Cfg.mk none originalRoutedInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [start,stop] at joined
  have graphSize : n ≤ input.length := originalRoutedVertexLength graph arrivals tape
  have cutoffSize : cutoff ≤ input.length^2+1 := (originalRoutedCutoffBound n).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left graphSize 2) 1)
  have inputSize : input.length = graphWord.length+tapeWord.length+unread.length+2 := by
    simp only [inputShape,List.length_append,List.length_cons]
    omega
  have archiveSize : archive.length = graphWord.length+tapeWord.length+2 := by
    simp only [archiveShape,List.length_append,List.length_cons,List.length_nil]
    omega
  have framedQuotaSize : (quota++[originalRoutedBoundary]).length = cutoff+1 := by
    simp only [quota,originalRoutedTallies,List.length_append,List.length_replicate,List.length_singleton]
  have frontierSize : frontier.length = cutoff+unread.length+2 := by
    change (encodeSteinerForestOriginalNextArrival ([] : List (Fin n × Fin n)) cutoff unread).length = _
    simp only [encodeSteinerForestOriginalNextArrival_length,List.flatMap_nil,List.length_nil,Nat.zero_add]
  have targetSize : frontier.length ≤ originalRoutedPayloadSize.eval input.length := by
    simp only [originalRoutedPayloadSize,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
    omega
  have startClock := originalRoutedEvalMono steinerUnaryForestOriginalEarlyQuotaSetupClock graphSize
  have loopClock := originalRoutedEvalMono steinerUnaryForestOriginalArrivalStreamClock targetSize
  change steinerUnaryForestOriginalEarlyQuotaSetupClock.eval n ≤
    steinerUnaryForestOriginalEarlyQuotaSetupClock.eval input.length at startClock
  change steinerUnaryForestOriginalArrivalStreamClock.eval frontier.length ≤
    steinerUnaryForestOriginalArrivalStreamClock.eval (originalRoutedPayloadSize.eval input.length) at loopClock
  change OriginalRoutedRun _ _ (steinerUnaryForestOriginalEarlyQuotaSetupClock.eval n+(cutoff+1)+(graphWord.length+1)+
    (tapeWord.length+1)+((quota++[originalRoutedBoundary]).length+1)+steinerUnaryForestOriginalArrivalStreamClock.eval frontier.length+
    (archive.length+1)) at joined
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalRoutedInputClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,framedQuotaSize,archiveSize]
  omega

/-- The preserved context and exact phase reply have quadratic output size in the original input length. -/
theorem steinerForestOriginalRoutedInputAnswer_length_le {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let size := (encodeSteinerForestOriginalReplayContextSetup graph tape arrivals).length
    (steinerForestOriginalRoutedInputAnswer graph arrivals tape).length ≤ 3*size^2+4*size+12 := by
  intro size
  let cutoff := steinerEarlyCutoff n
  let unread := originalRoutedRows arrivals
  let frontier := encodeSteinerForestOriginalArrivalStream cutoff [] arrivals
  let archive := encodeSteinerForestOriginalReplayContextSetup graph tape []
  obtain ⟨graphWord,⟨tapeWord,_,_,archiveShape,inputShape⟩⟩ := steinerForestOriginalRoutedInputFields graph arrivals tape
  have inputSize : size = graphWord.length+tapeWord.length+unread.length+2 := by
    simp only [size,inputShape,List.length_append,List.length_cons,unread]
    omega
  have archiveSize : archive.length = graphWord.length+tapeWord.length+2 := by
    simp only [archive,archiveShape,List.length_append,List.length_cons,List.length_nil]
    omega
  have cutoffSize : cutoff ≤ size^2+1 := (originalRoutedCutoffBound n).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left (originalRoutedVertexLength graph arrivals tape) 2) 1)
  have frontierSize : frontier.length = cutoff+unread.length+2 := by
    change (encodeSteinerForestOriginalNextArrival ([] : List (Fin n × Fin n)) cutoff unread).length = _
    simp only [encodeSteinerForestOriginalNextArrival_length,List.flatMap_nil,List.length_nil,Nat.zero_add]
  have routeSize : (steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals).length ≤ 3*frontier.length+3 :=
    steinerForestOriginalArrivalStreamAnswer_length_le cutoff [] arrivals
  change (archive++steinerForestOriginalArrivalStreamAnswer cutoff [] arrivals).length ≤ _
  rw [List.length_append]
  omega

end OnlineReachabilityPreservers
