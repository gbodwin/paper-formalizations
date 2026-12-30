import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyInputMachine

/-! Recognize first non-self occurrences directly from the next original request and past requests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalFreshSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalFreshWord := List OriginalFreshSymbol
private abbrev OriginalFreshNonself := steinerUnaryForestOriginalDemandNonselfMachine
private abbrev OriginalFreshQuery := steinerUnaryArcQueryMachine
private def originalFreshBoundary : OriginalFreshSymbol := Sum.inl ()

private def originalFreshPrefix {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) : OriginalFreshWord :=
  steinerForestOriginalRoundArrivalWord demand++seen.flatMap steinerForestOriginalRoundArrivalWord

/-- The candidate and revealed requests precede a separator and an untouched suffix. -/
def encodeSteinerForestOriginalDemandFresh {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n))
    (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  originalFreshPrefix demand seen++originalFreshBoundary::suffix

/-- Only a non-self demand absent from the supplied history contributes a new request. -/
def steinerForestOriginalDemandFresh {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) : Bool :=
  decide (demand.1 ≠ demand.2 ∧ demand ∉ seen)

/-- The novelty flag is followed by the unchanged input. -/
def steinerForestOriginalDemandFreshAnswer {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n))
    (suffix : List SteinerForestScheduledLegEndpointSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestOriginalDemandNonselfFlag (steinerForestOriginalDemandFresh demand seen)::
    encodeSteinerForestOriginalDemandFresh demand seen suffix

/-- The novelty flag describes exactly when first-occurrence compaction appends an arriving demand. -/
theorem steinerForestOriginalDemandFresh_append {n : ℕ} (demand : Fin n × Fin n) (past : List (Fin n × Fin n)) :
    distinctNonselfTrace (past++[demand]) =
      if steinerForestOriginalDemandFresh demand (distinctNonselfTrace past) then distinctNonselfTrace past++[demand]
      else distinctNonselfTrace past := by
  let seen := distinctNonselfTrace past
  have step : distinctNonselfTrace (past++[demand]) =
      if demand.1 = demand.2 ∨ demand ∈ seen then seen else seen++[demand] := by
    unfold seen distinctNonselfTrace
    rw [List.foldl_append]
    rfl
  rw [step]
  change (if demand.1 = demand.2 ∨ demand ∈ seen then seen else seen++[demand]) =
    if steinerForestOriginalDemandFresh demand seen then seen++[demand] else seen
  by_cases fresh : demand.1 ≠ demand.2 ∧ demand ∉ seen
  · have skip : ¬ (demand.1 = demand.2 ∨ demand ∈ seen) := not_or.mpr fresh
    simp only [ite_eq_right skip,steinerForestOriginalDemandFresh,decide_eq_true_eq,ite_eq_left fresh]
  · have skip : demand.1 = demand.2 ∨ demand ∈ seen := by
      by_contra no
      exact fresh (not_or.mp no)
    simp only [ite_eq_left skip,steinerForestOriginalDemandFresh,decide_eq_true_eq,ite_eq_right fresh]

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalFreshSymbol := OriginalFreshNonself.Γk₀Fin
private instance : Fintype OriginalFreshNonself.Λ := OriginalFreshNonself.ΛFin
private instance : Fintype OriginalFreshNonself.σ := OriginalFreshNonself.σFin
private instance : Fintype OriginalFreshQuery.Λ := OriginalFreshQuery.ΛFin
private instance : Fintype OriginalFreshQuery.σ := OriginalFreshQuery.σFin

private def originalFreshArrivalWire (field : Option Bool) : OriginalFreshSymbol :=
  let code : SteinerForestWeightedStartupSymbol := match field with
    | none => steinerForestWeightedStartupSymbol (.inl ())
    | some bit => steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some bit))
  let tier : SteinerForestOriginalRankedTierSymbol :=
    Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl code))))))
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl tier))))))

private def originalFreshArrivalRead (symbol : OriginalFreshSymbol) : Option (Option Bool) :=
  if symbol = originalFreshArrivalWire none then some none
  else if symbol = originalFreshArrivalWire (some true) then some (some true)
  else if symbol = originalFreshArrivalWire (some false) then some (some false)
  else none

private theorem originalFreshArrivalRead_write (field : Option Bool) :
    originalFreshArrivalRead (originalFreshArrivalWire field) = some field := by
  cases field with
  | none => rfl
  | some bit => cases bit <;> rfl

private theorem originalFreshArrivalWord {n : ℕ} (demand : Fin n × Fin n) :
    (encodeSteinerUnaryArcRows [steinerUnaryArcValues demand]).map originalFreshArrivalWire =
      steinerForestOriginalRoundArrivalWord demand := by
  change _ = (List.replicate demand.1.val (originalFreshArrivalWire (some true))++[originalFreshArrivalWire none])++
      (List.replicate demand.2.val (originalFreshArrivalWire (some true))++[originalFreshArrivalWire none])
  simp only [encodeSteinerUnaryArcRows_cons,steinerUnaryArcValues,show encodeSteinerUnaryArcRows [] = [] by rfl,
    List.map_append,List.map_cons,List.map_replicate,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]

private theorem originalFreshHistoryWord {n : ℕ} (seen : List (Fin n × Fin n)) :
    (encodeSteinerUnaryArcRows (seen.map steinerUnaryArcValues)).map originalFreshArrivalWire =
      seen.flatMap steinerForestOriginalRoundArrivalWord := by
  induction seen with
  | nil => rfl
  | cons demand seen ih =>
    rw [List.map_cons,← List.singleton_append,encodeSteinerUnaryArcRows_append,List.map_append,originalFreshArrivalWord,ih,List.flatMap_cons]

private theorem originalFreshPrefixShape {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    (encodeSteinerUnaryArcQuery (steinerUnaryArcValues demand,seen.map steinerUnaryArcValues)).map originalFreshArrivalWire =
      originalFreshPrefix demand seen := by
  rw [encodeSteinerUnaryArcQuery_append,List.map_append,originalFreshArrivalWord,originalFreshHistoryWord]
  rfl

private theorem originalFreshPrefixSafe {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    originalFreshBoundary ∉ originalFreshPrefix demand seen := by
  intro present
  rcases List.mem_append.mp present with found | found
  · exact steinerForestOriginalRoundArrivalWord_safe demand found
  · obtain ⟨request,_,on⟩ := List.mem_flatMap.mp found
    exact steinerForestOriginalRoundArrivalWord_safe request on

private theorem originalFreshQueryMember {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    steinerUnaryArcValues demand ∈ seen.map steinerUnaryArcValues ↔ demand ∈ seen := by
  constructor
  · intro present
    obtain ⟨old,on,same⟩ := List.mem_map.mp present
    have equal : old = demand := Prod.ext (Fin.ext (congrArg Prod.fst same)) (Fin.ext (congrArg Prod.snd same))
    exact equal ▸ on
  · intro present
    exact List.mem_map.mpr ⟨demand,present,rfl⟩

private inductive OriginalFreshTest where
  | nonself | membership
  deriving DecidableEq
private instance : Fintype OriginalFreshTest where
  elems := {.nonself,.membership}
  complete stage := by cases stage <;> decide

private inductive OriginalFreshMove where
  | archive | emit (fresh : Bool)
  deriving Fintype
private inductive OriginalFreshLabel where
  | move (stage : OriginalFreshMove) | copy (test : OriginalFreshTest) | restore (test : OriginalFreshTest)
  | nonself (label : OriginalFreshNonself.Λ) | membership (label : OriginalFreshQuery.Λ)
  | decideNonself | drain (different : Bool) | decideMembership | finish (fresh : Bool)
  deriving Fintype

private abbrev OriginalFreshRegister := Option OriginalFreshSymbol × OriginalFreshNonself.σ × OriginalFreshQuery.σ
private abbrev OriginalFreshCode := StackMachineTag.Program (Fin 7) OriginalFreshSymbol OriginalFreshLabel OriginalFreshRegister
private def originalFreshRegister (seen : Option OriginalFreshSymbol) : OriginalFreshRegister :=
  (seen,OriginalFreshNonself.initialState,OriginalFreshQuery.initialState)
private def originalFreshInitial := originalFreshRegister none
private def originalFreshNonselfEntry : OriginalFreshLabel := .nonself OriginalFreshNonself.main
private def originalFreshQueryEntry : OriginalFreshLabel := .membership OriginalFreshQuery.main
private def originalFreshNonselfSlots : Fin 2 ↪ Fin 7 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 7) 5).toEmbedding
private def originalFreshQuerySlots : Fin 4 ↪ Fin 7 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 7) 5).toEmbedding

private def originalFreshNonselfTag : StackMachineTag OriginalFreshSymbol OriginalFreshSymbol OriginalFreshNonself.Λ
    OriginalFreshLabel OriginalFreshNonself.σ OriginalFreshRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .nonself
  writeRegister r := (none,r,OriginalFreshQuery.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalFreshQueryTag : StackMachineTag (Option Bool) OriginalFreshSymbol OriginalFreshQuery.Λ
    OriginalFreshLabel OriginalFreshQuery.σ OriginalFreshRegister where
  writeSymbol := originalFreshArrivalWire
  readSymbol := originalFreshArrivalRead
  writeLabel := .membership
  writeRegister r := (none,OriginalFreshNonself.initialState,r)
  readRegister r := r.2.2
  read_written_symbol := originalFreshArrivalRead_write
  read_written_register _ := rfl

private def originalFreshMove (source destination : Fin 7) (apart : source ≠ destination)
    (boundary : Option OriginalFreshSymbol) (insert : OriginalFreshWord) (stage : OriginalFreshMove)
    (after : Option OriginalFreshLabel) : StackPrefixMove (Fin 7) OriginalFreshSymbol OriginalFreshLabel OriginalFreshRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := boundary
  insert := insert
  again := .move stage
  after := after
  initial := originalFreshInitial
  record := originalFreshRegister
  read := Prod.fst
  read_record _ := rfl

private def originalFreshMovePart : OriginalFreshMove →
    StackPrefixMove (Fin 7) OriginalFreshSymbol OriginalFreshLabel OriginalFreshRegister
  | .archive => originalFreshMove 0 4 (by decide) (some originalFreshBoundary) [] .archive (some (.copy .nonself))
  | .emit fresh => originalFreshMove 4 0 (by decide) none [steinerForestOriginalDemandNonselfFlag fresh] (.emit fresh) none

private def originalFreshCopyPart (test : OriginalFreshTest) :
    StackWordCopy (Fin 7) OriginalFreshSymbol OriginalFreshLabel OriginalFreshRegister where
  source := 4
  scratch := 6
  destination := 5
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy test
  restore := .restore test
  after := some (match test with | .nonself => originalFreshNonselfEntry | .membership => originalFreshQueryEntry)
  initial := originalFreshInitial
  record := originalFreshRegister
  read := Prod.fst
  read_record _ := rfl

private def originalFreshNext (label : OriginalFreshLabel) : OriginalFreshCode :=
  load (fun _ => originalFreshInitial) (goto fun _ => label)
private def originalFreshDrainNext (different : Bool) : OriginalFreshLabel := if different then .copy .membership else .finish false

private def originalFreshProgram : OriginalFreshLabel → OriginalFreshCode
  | .move stage => (originalFreshMovePart stage).code
  | .copy test => (originalFreshCopyPart test).scanCode
  | .restore test => (originalFreshCopyPart test).restorePart.code
  | .nonself label => StackIndexEmbedding.statement originalFreshNonselfSlots
      (originalFreshNonselfTag.returningStatement .decideNonself (OriginalFreshNonself.m label))
  | .membership label => StackIndexEmbedding.statement originalFreshQuerySlots
      (originalFreshQueryTag.returningStatement .decideMembership (OriginalFreshQuery.m label))
  | .decideNonself => pop 5 (fun _ => originalFreshRegister) <|
      branch (fun r => decide (r.1 = some (steinerForestOriginalDemandNonselfFlag true)))
        (originalFreshNext (.drain true)) (originalFreshNext (.drain false))
  | .drain different => pop 5 (fun _ => originalFreshRegister) <|
      branch (fun r => r.1.isSome) (originalFreshNext (.drain different)) (originalFreshNext (originalFreshDrainNext different))
  | .decideMembership => pop 5 (fun _ => originalFreshRegister) <|
      branch (fun r => decide (r.1 = some (originalFreshArrivalWire (some false))))
        (originalFreshNext (.finish true)) (originalFreshNext (.finish false))
  | .finish fresh => push 0 (fun _ => originalFreshBoundary) (originalFreshNext (.move (.emit fresh)))

/-- Run the native non-self and arc membership tests while preserving the input words. -/
abbrev steinerUnaryForestOriginalDemandFreshMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalFreshSymbol
  Λ := OriginalFreshLabel
  main := .move .archive
  σ := OriginalFreshRegister
  initialState := originalFreshInitial
  m := originalFreshProgram

private abbrev OriginalFreshHost := steinerUnaryForestOriginalDemandFreshMachine

private def originalFreshTapes (live saved work : OriginalFreshWord) : Fin 7 → List OriginalFreshSymbol :=
  fun slot => if slot = 0 then live else if slot = 4 then saved else if slot = 5 then work else []

private def originalFreshCfg (state : Option OriginalFreshLabel) (live saved work : OriginalFreshWord) : OriginalFreshHost.Cfg :=
  ⟨state,originalFreshInitial,originalFreshTapes live saved work⟩

private abbrev OriginalFreshRun (first last : OriginalFreshHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime OriginalFreshHost.step first (some last) ticks

private def originalFreshTick {first last : OriginalFreshHost.Cfg}
    (step : OriginalFreshHost.step first = some last) : OriginalFreshRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def originalFreshThen {first middle last : OriginalFreshHost.Cfg} {x y : ℕ}
    (before : OriginalFreshRun first middle x) (after : OriginalFreshRun middle last y) : OriginalFreshRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem originalFreshSetLive (live saved work word : OriginalFreshWord) :
    Function.update (originalFreshTapes live saved work) 0 word = originalFreshTapes word saved work := by
  funext slot
  fin_cases slot <;> rfl
private theorem originalFreshSetSaved (live saved work word : OriginalFreshWord) :
    Function.update (originalFreshTapes live saved work) 4 word = originalFreshTapes live word work := by
  funext slot
  fin_cases slot <;> rfl
private theorem originalFreshSetWork (live saved work word : OriginalFreshWord) :
    Function.update (originalFreshTapes live saved work) 5 word = originalFreshTapes live saved word := by
  funext slot
  fin_cases slot <;> rfl

private def originalFreshArchive {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) (suffix : OriginalFreshWord) :
    let word := originalFreshPrefix demand seen
    OriginalFreshRun (originalFreshCfg (some (.move .archive)) (encodeSteinerForestOriginalDemandFresh demand seen suffix) [] [])
      (originalFreshCfg (some (.copy .nonself)) suffix word.reverse []) (word.length+1) := by
  intro word
  let live := encodeSteinerForestOriginalDemandFresh demand seen suffix
  let tapes := originalFreshTapes live [] []
  have permitted (symbol : OriginalFreshSymbol) (present : symbol ∈ word) :
      (originalFreshMovePart .archive).accept (some symbol) = true := by
    simp only [StackPrefixMove.accept,originalFreshMovePart,originalFreshMove,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact fun eq => originalFreshPrefixSafe demand seen (eq ▸ present)
  have run := (originalFreshMovePart .archive).run (host := originalFreshProgram) rfl word (originalFreshBoundary::suffix) tapes rfl permitted rfl
  change OriginalFreshRun (originalFreshCfg (some (.move .archive)) live [] [])
    ⟨some (.copy .nonself),originalFreshInitial,
      Function.update (Function.update tapes 4 ([]++word.reverse++[])) 0 suffix⟩ (word.length+1) at run
  simpa only [originalFreshCfg,tapes,List.nil_append,List.append_nil,originalFreshSetSaved,originalFreshSetLive] using run

private def originalFreshCopy (test : OriginalFreshTest) (suffix word : OriginalFreshWord) :
    OriginalFreshRun (originalFreshCfg (some (.copy test)) suffix word.reverse [])
      (originalFreshCfg (originalFreshCopyPart test).after suffix word.reverse word) (2*word.length+2) := by
  let tapes := originalFreshTapes suffix word.reverse []
  have run := (originalFreshCopyPart test).run (host := originalFreshProgram) rfl rfl word.reverse tapes rfl rfl
  change OriginalFreshRun (originalFreshCfg (some (.copy test)) suffix word.reverse [])
    ⟨(originalFreshCopyPart test).after,originalFreshInitial,Function.update tapes 5 (word.reverse.reverse++[])⟩
    (2*word.reverse.length+2) at run
  simpa only [originalFreshCfg,List.reverse_reverse,List.length_reverse,List.append_nil,tapes,originalFreshSetWork] using run

private noncomputable def originalFreshNonselfRun {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) (suffix : OriginalFreshWord) :
    let word := originalFreshPrefix demand seen
    let history := seen.flatMap steinerForestOriginalRoundArrivalWord
    let reply := steinerForestOriginalDemandNonselfFlag (decide (demand.1 ≠ demand.2))::history
    OriginalFreshRun (originalFreshCfg (some originalFreshNonselfEntry) suffix word.reverse word)
      (originalFreshCfg (some .decideNonself) suffix word.reverse reply) (2*word.length) := by
  intro word history reply
  let extra := originalFreshTapes suffix word.reverse []
  have vacant : ∀ k, extra (originalFreshNonselfSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton originalFreshNonselfSlots originalFreshNonselfTag .decideNonself extra vacant rfl
    (initList OriginalFreshNonself word) 0 word originalFreshNonselfEntry originalFreshInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton originalFreshNonselfSlots originalFreshNonselfTag .decideNonself extra vacant rfl
    (haltList OriginalFreshNonself reply) 0 reply .decideNonself originalFreshInitial rfl rfl (fun _ => rfl)
  have native := StackIndexEmbedding.mountedReturn_run originalFreshNonselfSlots originalFreshNonselfTag .decideNonself extra
    (base := OriginalFreshNonself.m) (host := originalFreshProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalDemandNonselfMachine_run demand history)
  change OriginalFreshRun
    (StackIndexEmbedding.mountedReturn originalFreshNonselfSlots originalFreshNonselfTag .decideNonself extra (initList OriginalFreshNonself word))
    (StackIndexEmbedding.mountedReturn originalFreshNonselfSlots originalFreshNonselfTag .decideNonself extra (haltList OriginalFreshNonself reply))
    (steinerUnaryForestOriginalDemandNonselfClock.eval word.length) at native
  rw [start,stop] at native
  simpa only [show originalFreshNonselfSlots 0 = 5 by rfl,extra,originalFreshSetWork,originalFreshCfg,
    steinerUnaryForestOriginalDemandNonselfClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using native

private noncomputable def originalFreshMembershipRun {n : ℕ} (demand : Fin n × Fin n) (seen : List (Fin n × Fin n)) (suffix : OriginalFreshWord) :
    let word := originalFreshPrefix demand seen
    OriginalFreshRun (originalFreshCfg (some originalFreshQueryEntry) suffix word.reverse word)
      (originalFreshCfg (some .decideMembership) suffix word.reverse [originalFreshArrivalWire (some (decide (demand ∈ seen)))])
      (3*word.length+1) := by
  intro word
  let data : SteinerUnaryArcQuery := (steinerUnaryArcValues demand,seen.map steinerUnaryArcValues)
  let query := encodeSteinerUnaryArcQuery data
  let answer := steinerUnaryArcQueryAnswer data
  let extra := originalFreshTapes suffix word.reverse []
  have vacant : ∀ k, extra (originalFreshQuerySlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have dataEq : query.map originalFreshArrivalWire = word := originalFreshPrefixShape demand seen
  have answerEq : answer.map originalFreshArrivalWire = [originalFreshArrivalWire (some (decide (demand ∈ seen)))] := by
    simp only [answer,data,steinerUnaryArcQueryAnswer,originalFreshQueryMember,List.map_cons,List.map_nil]
  have lengthEq : query.length = word.length := by
    simpa only [List.length_map] using congrArg List.length dataEq
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton originalFreshQuerySlots originalFreshQueryTag .decideMembership extra vacant
    (initList OriginalFreshQuery query) 0 query originalFreshQueryEntry originalFreshInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton originalFreshQuerySlots originalFreshQueryTag .decideMembership extra vacant
    (haltList OriginalFreshQuery answer) 0 answer .decideMembership originalFreshInitial rfl rfl (fun _ => rfl)
  have native := StackIndexEmbedding.mountedReturn_run originalFreshQuerySlots originalFreshQueryTag .decideMembership extra
    (base := OriginalFreshQuery.m) (host := originalFreshProgram) (fun _ => rfl) (steinerUnaryArcQueryMachine_run data)
  change OriginalFreshRun
    (StackIndexEmbedding.mountedReturn originalFreshQuerySlots originalFreshQueryTag .decideMembership extra (initList OriginalFreshQuery query))
    (StackIndexEmbedding.mountedReturn originalFreshQuerySlots originalFreshQueryTag .decideMembership extra (haltList OriginalFreshQuery answer))
    (3*query.length+1) at native
  rw [start,stop,lengthEq] at native
  simpa only [show originalFreshQuerySlots 0 = 5 by rfl,extra,originalFreshQueryTag,dataEq,answerEq,originalFreshSetWork,originalFreshCfg] using native

private def originalFreshReadNonself (different : Bool) (suffix saved history : OriginalFreshWord) :
    OriginalFreshRun (originalFreshCfg (some .decideNonself) suffix saved (steinerForestOriginalDemandNonselfFlag different::history))
      (originalFreshCfg (some (.drain different)) suffix saved history) 1 := by
  cases different <;> apply originalFreshTick <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl

private def originalFreshDrain (different : Bool) (suffix saved history : OriginalFreshWord) :
    OriginalFreshRun (originalFreshCfg (some (.drain different)) suffix saved history)
      (originalFreshCfg (some (originalFreshDrainNext different)) suffix saved []) (history.length+1) := by
  induction history with
  | nil =>
    apply originalFreshTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl
  | cons symbol rest ih =>
    have one : OriginalFreshRun (originalFreshCfg (some (.drain different)) suffix saved (symbol::rest))
        (originalFreshCfg (some (.drain different)) suffix saved rest) 1 := by
      apply originalFreshTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk _ originalFreshInitial)
      funext slot
      fin_cases slot <;> rfl
    rw [List.length_cons,show rest.length+1+1 = 1+(rest.length+1) by omega]
    exact originalFreshThen one ih

private def originalFreshReadMembership (found : Bool) (suffix saved : OriginalFreshWord) :
    OriginalFreshRun (originalFreshCfg (some .decideMembership) suffix saved [originalFreshArrivalWire (some found)])
      (originalFreshCfg (some (.finish (!found))) suffix saved []) 1 := by
  cases found <;> apply originalFreshTick <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl

private def originalFreshEmit (fresh : Bool) (suffix word : OriginalFreshWord) :
    OriginalFreshRun (originalFreshCfg (some (.finish fresh)) suffix word.reverse [])
      (originalFreshCfg none (steinerForestOriginalDemandNonselfFlag fresh::(word++originalFreshBoundary::suffix)) [] [])
      (word.length+2) := by
  have mark : OriginalFreshRun (originalFreshCfg (some (.finish fresh)) suffix word.reverse [])
      (originalFreshCfg (some (.move (.emit fresh))) (originalFreshBoundary::suffix) word.reverse []) 1 := by
    apply originalFreshTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl
  let tapes := originalFreshTapes (originalFreshBoundary::suffix) word.reverse []
  have emit := (originalFreshMovePart (.emit fresh)).runAll (host := originalFreshProgram) rfl word.reverse tapes rfl rfl
  change OriginalFreshRun (originalFreshCfg (some (.move (.emit fresh))) (originalFreshBoundary::suffix) word.reverse [])
    ⟨none,originalFreshInitial,Function.update (Function.update tapes 0
      ([steinerForestOriginalDemandNonselfFlag fresh]++word.reverse.reverse++originalFreshBoundary::suffix)) 4 []⟩
    (word.reverse.length+1) at emit
  simp only [tapes,List.reverse_reverse,List.length_reverse,List.singleton_append,originalFreshSetLive,originalFreshSetSaved] at emit
  simpa only [originalFreshCfg,List.cons_append,show 1+(word.length+1) = word.length+2 by omega] using originalFreshThen mark emit

/-- The novelty check is linear in the candidate and history, independently of the opaque suffix. -/
noncomputable def steinerUnaryForestOriginalDemandFreshClock : Polynomial ℕ := Polynomial.C 12*Polynomial.X

/-- Test the next original demand for novelty while keeping the original frame byte for byte. -/
noncomputable def steinerUnaryForestOriginalDemandFreshMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerForestOriginalDemandFresh demand seen suffix
    let output := steinerForestOriginalDemandFreshAnswer demand seen suffix
    let prefixSize := (encodeSteinerForestOriginalDemandFresh demand seen []).length
    TM2OutputsInTime steinerUnaryForestOriginalDemandFreshMachine input (some output)
      (steinerUnaryForestOriginalDemandFreshClock.eval prefixSize) := by
  intro input output prefixSize
  let word := originalFreshPrefix demand seen
  let history := seen.flatMap steinerForestOriginalRoundArrivalWord
  let different := decide (demand.1 ≠ demand.2)
  have archive := originalFreshArchive demand seen suffix
  have copy := originalFreshCopy .nonself suffix word
  have nonself := originalFreshNonselfRun demand seen suffix
  have read := originalFreshReadNonself different suffix word.reverse history
  have drain := originalFreshDrain different suffix word.reverse history
  have checked := originalFreshThen (originalFreshThen (originalFreshThen (originalFreshThen archive copy) nonself) read) drain
  change OriginalFreshRun (originalFreshCfg (some (.move .archive)) input [] [])
    (originalFreshCfg (some (originalFreshDrainNext different)) suffix word.reverse [])
    (word.length+1+(2*word.length+2)+2*word.length+1+(history.length+1)) at checked
  have historyLength : history.length ≤ word.length := by
    simp only [word,history,originalFreshPrefix,List.length_append]
    omega
  have run : OriginalFreshRun (originalFreshCfg (some (.move .archive)) input [] []) (originalFreshCfg none output [] [])
      (12*(word.length+1)) := by
    by_cases apart : demand.1 ≠ demand.2
    · have proceed : originalFreshDrainNext different = .copy .membership := by
        simp [originalFreshDrainNext,different,apart]
      rw [proceed] at checked
      have test := originalFreshCopy .membership suffix word
      have member := originalFreshMembershipRun demand seen suffix
      have verdict := originalFreshReadMembership (decide (demand ∈ seen)) suffix word.reverse
      have finish := originalFreshEmit (!(decide (demand ∈ seen))) suffix word
      have exactFlag : steinerForestOriginalDemandFresh demand seen = !(decide (demand ∈ seen)) := by
        simp [steinerForestOriginalDemandFresh,apart,decide_not]
      have result := originalFreshThen (originalFreshThen (originalFreshThen (originalFreshThen checked test) member) verdict) finish
      rw [show output = steinerForestOriginalDemandNonselfFlag (!(decide (demand ∈ seen)))::(word++originalFreshBoundary::suffix) by
        simp only [output,steinerForestOriginalDemandFreshAnswer,exactFlag]; rfl]
      refine ⟨result.toEvalsTo,result.steps_le_m.trans ?_⟩
      change word.length+1+(2*word.length+2)+2*word.length+1+(history.length+1)+
        (2*word.length+2)+(3*word.length+1)+1+(word.length+2) ≤ 12*(word.length+1)
      omega
    · have stop : originalFreshDrainNext different = .finish false := by
        simp [originalFreshDrainNext,different,apart]
      rw [stop] at checked
      have exactFlag : steinerForestOriginalDemandFresh demand seen = false := by
        simp [steinerForestOriginalDemandFresh,apart]
      have result := originalFreshThen checked (originalFreshEmit false suffix word)
      rw [show output = steinerForestOriginalDemandNonselfFlag false::(word++originalFreshBoundary::suffix) by
        simp only [output,steinerForestOriginalDemandFreshAnswer,exactFlag]; rfl]
      refine ⟨result.toEvalsTo,result.steps_le_m.trans ?_⟩
      change word.length+1+(2*word.length+2)+2*word.length+1+(history.length+1)+(word.length+2) ≤ 12*(word.length+1)
      omega
  have begin : originalFreshCfg (some (.move .archive)) input [] [] = initList OriginalFreshHost input := by
    apply congrArg (TM2.Cfg.mk (some (OriginalFreshLabel.move .archive)) originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl
  have finish : originalFreshCfg none output [] [] = haltList OriginalFreshHost output := by
    apply congrArg (TM2.Cfg.mk none originalFreshInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [begin,finish] at run
  have lengthEq : prefixSize = word.length+1 := by
    simp only [prefixSize,encodeSteinerForestOriginalDemandFresh,word,List.length_append,List.length_cons,List.length_nil]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalDemandFreshClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,lengthEq,le_refl]

end OnlineReachabilityPreservers
