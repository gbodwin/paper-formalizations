import OnlineReachabilityPreservers.SteinerUnaryIntervalVertexSummaryMachine

/-! Use the interval size and sampled hub to determine the late routing mode. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateIntervalRouteSymbol := SteinerGraphSeedStartSymbol
private abbrev LateIntervalRouteWord := List LateIntervalRouteSymbol
private def lateIntervalRouteTally : LateIntervalRouteSymbol := steinerGraphSeedWordSymbol (some true)
private def lateIntervalRouteEnd : LateIntervalRouteSymbol := steinerGraphSeedWordSymbol none
private def lateIntervalRouteBoundary : LateIntervalRouteSymbol := Sum.inl ()
private def lateIntervalRoutePresent (present : Bool) : LateIntervalRouteSymbol := Sum.inr (Sum.inl present)
private def lateIntervalRouteHub : LateIntervalRouteSymbol := Sum.inr (Sum.inr (Sum.inl true))
private def lateIntervalRouteThin : LateIntervalRouteSymbol := Sum.inr (Sum.inr (Sum.inl false))
private def lateIntervalRouteMissedThick : LateIntervalRouteSymbol := steinerGraphSeedWordSymbol (some false)
private def lateIntervalRouteTallies (value : ℕ) : LateIntervalRouteWord := List.replicate value lateIntervalRouteTally
private def lateIntervalRouteField (value : ℕ) : LateIntervalRouteWord := lateIntervalRouteTallies value++[lateIntervalRouteEnd]

/-- A late request has an eligible hub, is thin, or is thick without a sampled hub. -/
inductive SteinerLateIntervalRoute (n : ℕ) where
  | hub (vertex : Fin n)
  | thin
  | missedThick

/-- A sampled hit is used whenever available. Otherwise compare the interval with the thickness cutoff. -/
def steinerLateIntervalRoute {n : ℕ} (threshold count : ℕ) (sampled : Option (Fin n)) : SteinerLateIntervalRoute n :=
  match sampled with
  | some vertex => .hub vertex
  | none => if threshold < count then .missedThick else .thin

/-- Feed the actual all-vertex and sampled summaries after the unary thickness threshold. -/
def encodeSteinerUnaryLateIntervalRoute {n : ℕ} (threshold count : ℕ) (first : Option (Fin n))
    (sampleCount : ℕ) (sampled : Option (Fin n)) (suffix : LateIntervalRouteWord) : LateIntervalRouteWord :=
  lateIntervalRouteField threshold++(steinerUnaryIntervalVertexSummaryReply count first++lateIntervalRouteBoundary::
    (steinerUnaryIntervalVertexSummaryReply sampleCount sampled++lateIntervalRouteBoundary::suffix))

/-- Return the mode and, for a hub hit, the exact vertex field ahead of the preserved suffix. -/
def steinerUnaryLateIntervalRouteReply {n : ℕ} (route : SteinerLateIntervalRoute n) (suffix : LateIntervalRouteWord) : LateIntervalRouteWord :=
  match route with
  | .hub vertex => lateIntervalRouteHub::(lateIntervalRouteField vertex.val++lateIntervalRouteBoundary::suffix)
  | .thin => lateIntervalRouteThin::lateIntervalRouteBoundary::suffix
  | .missedThick => lateIntervalRouteMissedThick::lateIntervalRouteBoundary::suffix

private def lateIntervalRouteSummaryRest {n : ℕ} (first : Option (Fin n)) : LateIntervalRouteWord :=
  match first with
  | none => [lateIntervalRoutePresent false]
  | some vertex => lateIntervalRoutePresent true::lateIntervalRouteField vertex.val

private theorem lateIntervalRouteRestSafe {n : ℕ} (first : Option (Fin n)) :
    lateIntervalRouteBoundary ∉ lateIntervalRouteSummaryRest first := by
  cases first with
  | none => simp [lateIntervalRouteSummaryRest,lateIntervalRoutePresent,lateIntervalRouteBoundary]
  | some vertex =>
    intro inside
    rcases List.mem_cons.mp inside with status | data
    · cases status
    · rcases List.mem_append.mp data with tallies | delimiter
      · have impossible := List.eq_of_mem_replicate tallies
        cases impossible
      · have impossible := List.mem_singleton.mp delimiter
        cases impossible

private instance : DecidableEq LateIntervalRouteSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateIntervalRouteSymbol := steinerUnaryIntervalVertexSummaryMachine.Γk₀Fin

private inductive LateIntervalRouteLabel where
  | saveThreshold
  | compare (alreadyLarger : Bool)
  | clear (larger : Bool)
  | skip (sampleCount : Bool) (larger : Bool)
  | choose (larger : Bool)
  deriving Fintype

private abbrev LateIntervalRouteRegister := Option LateIntervalRouteSymbol
private abbrev LateIntervalRouteCode := StackMachineTag.Program (Fin 2) LateIntervalRouteSymbol LateIntervalRouteLabel LateIntervalRouteRegister

private def lateIntervalRouteSave : StackPrefixMove (Fin 2) LateIntervalRouteSymbol LateIntervalRouteLabel LateIntervalRouteRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some lateIntervalRouteEnd
  insert := []
  again := .saveThreshold
  after := some (.compare false)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def lateIntervalRouteNext (label : LateIntervalRouteLabel) : LateIntervalRouteCode :=
  load (fun _ => none) (goto fun _ => label)
private def lateIntervalRouteReturn (out : LateIntervalRouteSymbol) : LateIntervalRouteCode :=
  push 0 (fun _ => out) (load (fun _ => none) halt)
private def lateIntervalRouteSkipMark (sampleCount : Bool) : LateIntervalRouteSymbol :=
  if sampleCount then lateIntervalRouteEnd else lateIntervalRouteBoundary
private def lateIntervalRouteAfterSkip (sampleCount larger : Bool) : LateIntervalRouteLabel :=
  if sampleCount then .choose larger else .skip true larger

private def lateIntervalRouteProgram : LateIntervalRouteLabel → LateIntervalRouteCode
  | .saveThreshold => lateIntervalRouteSave.code
  | .compare larger => pop 0 (fun _ => id) <|
      branch (fun value => decide (value = some lateIntervalRouteEnd))
        (lateIntervalRouteNext (.clear larger))
        (if larger then lateIntervalRouteNext (.compare true)
          else pop 1 (fun _ => id) <| branch Option.isSome
            (lateIntervalRouteNext (.compare false)) (lateIntervalRouteNext (.compare true)))
  | .clear larger => pop 1 (fun _ => id) <| branch Option.isSome
      (lateIntervalRouteNext (.clear larger)) (lateIntervalRouteNext (.skip false larger))
  | .skip sampleCount larger => pop 0 (fun _ => id) <|
      branch (fun value => decide (value = some (lateIntervalRouteSkipMark sampleCount)))
        (lateIntervalRouteNext (lateIntervalRouteAfterSkip sampleCount larger))
        (lateIntervalRouteNext (.skip sampleCount larger))
  | .choose larger => pop 0 (fun _ => id) <|
      branch (fun value => decide (value = some (lateIntervalRoutePresent true)))
        (lateIntervalRouteReturn lateIntervalRouteHub)
        (lateIntervalRouteReturn (if larger then lateIntervalRouteMissedThick else lateIntervalRouteThin))

/-- Read the two native summaries and classify the late request without reading the preserved suffix. -/
abbrev steinerUnaryLateIntervalRouteMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := LateIntervalRouteSymbol
  Λ := LateIntervalRouteLabel
  main := .saveThreshold
  σ := LateIntervalRouteRegister
  initialState := none
  m := lateIntervalRouteProgram

private abbrev LateIntervalRouteHost := steinerUnaryLateIntervalRouteMachine
private def lateIntervalRouteTapes (live threshold : LateIntervalRouteWord) : Fin 2 → LateIntervalRouteWord :=
  fun port => if port=0 then live else threshold
private def lateIntervalRouteCfg (label : Option LateIntervalRouteLabel) (live threshold : LateIntervalRouteWord) : LateIntervalRouteHost.Cfg :=
  ⟨label,none,lateIntervalRouteTapes live threshold⟩

private abbrev LateIntervalRouteRun (first last : LateIntervalRouteHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime LateIntervalRouteHost.step first (some last) ticks

private def lateIntervalRouteOne {first last : LateIntervalRouteHost.Cfg}
    (step : LateIntervalRouteHost.step first = some last) : LateIntervalRouteRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def lateIntervalRouteThen {first middle last : LateIntervalRouteHost.Cfg} {x y : ℕ}
    (before : LateIntervalRouteRun first middle x) (after : LateIntervalRouteRun middle last y) : LateIntervalRouteRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem lateIntervalRouteSetLive (live threshold word : LateIntervalRouteWord) :
    Function.update (lateIntervalRouteTapes live threshold) 0 word = lateIntervalRouteTapes word threshold := by
  funext port
  fin_cases port <;> rfl
private theorem lateIntervalRouteSetThreshold (live threshold word : LateIntervalRouteWord) :
    Function.update (lateIntervalRouteTapes live threshold) 1 word = lateIntervalRouteTapes live word := by
  funext port
  fin_cases port <;> rfl

private def lateIntervalRouteSaveRun (threshold : ℕ) (live : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some .saveThreshold) (lateIntervalRouteField threshold++live) [])
      (lateIntervalRouteCfg (some (.compare false)) live (lateIntervalRouteTallies threshold)) (threshold+1) := by
  let word := lateIntervalRouteTallies threshold
  let tapes := lateIntervalRouteTapes (lateIntervalRouteField threshold++live) []
  have shape : tapes 0 = List.replicate threshold lateIntervalRouteTally++lateIntervalRouteEnd::live := by
    simp only [tapes,lateIntervalRouteTapes,ite_true,lateIntervalRouteField,lateIntervalRouteTallies,List.append_assoc,List.singleton_append]
  have run := lateIntervalRouteSave.runUnary (host := lateIntervalRouteProgram) rfl lateIntervalRouteTally threshold
    (lateIntervalRouteEnd::live) tapes shape rfl rfl
  change LateIntervalRouteRun (lateIntervalRouteCfg (some .saveThreshold) (lateIntervalRouteField threshold++live) [])
    ⟨some (.compare false),none,Function.update (Function.update tapes 1 ([]++word.reverse++[])) 0 live⟩ (threshold+1) at run
  simpa only [lateIntervalRouteCfg,tapes,word,lateIntervalRouteTallies,List.reverse_replicate,List.nil_append,List.append_nil,
    lateIntervalRouteSetThreshold,lateIntervalRouteSetLive] using run

private def lateIntervalRouteCompareOne (larger : Bool) (live threshold : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.compare larger)) (lateIntervalRouteTally::live) threshold)
      (lateIntervalRouteCfg (some (.compare (larger || threshold.isEmpty))) live
        (if larger then threshold else threshold.tail)) 1 := by
  cases larger <;> cases threshold <;> apply lateIntervalRouteOne <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ none)
    funext port
    fin_cases port <;> rfl

private def lateIntervalRouteCompareDone (larger : Bool) (live threshold : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.compare larger)) (lateIntervalRouteEnd::live) threshold)
      (lateIntervalRouteCfg (some (.clear larger)) live threshold) 1 := by
  apply lateIntervalRouteOne
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (LateIntervalRouteLabel.clear larger)) none)
  funext port
  fin_cases port <;> rfl

private def lateIntervalRouteCompareHigh (count : ℕ) (live : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.compare true)) (lateIntervalRouteField count++live) [])
      (lateIntervalRouteCfg (some (.clear true)) live []) (count+1) := by
  induction count with
  | zero => exact lateIntervalRouteCompareDone true live []
  | succ count ih =>
    have one := lateIntervalRouteCompareOne true (lateIntervalRouteField count++live) []
    have more := lateIntervalRouteThen one ih
    simpa only [lateIntervalRouteField,lateIntervalRouteTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using more

private def lateIntervalRouteCompareRun (count threshold : ℕ) (live : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.compare false)) (lateIntervalRouteField count++live)
      (lateIntervalRouteTallies threshold))
      (lateIntervalRouteCfg (some (.clear (decide (threshold<count)))) live (lateIntervalRouteTallies (threshold-count))) (count+1) := by
  induction count generalizing threshold with
  | zero =>
    simpa only [Nat.not_lt_zero,decide_false,Nat.sub_zero,Nat.zero_add,lateIntervalRouteField,lateIntervalRouteTallies,
      List.replicate_zero,List.nil_append,List.singleton_append] using
      lateIntervalRouteCompareDone false live (lateIntervalRouteTallies threshold)
  | succ count ih =>
    have inputShape : lateIntervalRouteField (count+1)++live = lateIntervalRouteTally::(lateIntervalRouteField count++live) := by
      simp only [lateIntervalRouteField,lateIntervalRouteTallies,List.replicate_succ,List.cons_append]
    cases threshold with
    | zero =>
      have one := lateIntervalRouteCompareOne false (lateIntervalRouteField count++live) []
      have more := lateIntervalRouteThen one (lateIntervalRouteCompareHigh count live)
      have beyond : decide (0 < count+1) = true := decide_eq_true (by omega)
      simpa only [inputShape,beyond,Nat.zero_sub,lateIntervalRouteTallies,List.replicate_zero,Nat.add_comm 1] using more
    | succ threshold =>
      have one := lateIntervalRouteCompareOne false (lateIntervalRouteField count++live)
        (lateIntervalRouteTally::lateIntervalRouteTallies threshold)
      have more := lateIntervalRouteThen one (ih threshold)
      simpa only [inputShape,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub,lateIntervalRouteTallies,List.replicate_succ,
        Nat.add_comm 1] using more

private def lateIntervalRouteClearRun (larger : Bool) (live threshold : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.clear larger)) live threshold)
      (lateIntervalRouteCfg (some (.skip false larger)) live []) (threshold.length+1) := by
  induction threshold with
  | nil =>
    apply lateIntervalRouteOne
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (LateIntervalRouteLabel.skip false larger)) none)
    funext port
    fin_cases port <;> rfl
  | cons symbol rest ih =>
    have one : LateIntervalRouteRun (lateIntervalRouteCfg (some (.clear larger)) live (symbol::rest))
        (lateIntervalRouteCfg (some (.clear larger)) live rest) 1 := by
      apply lateIntervalRouteOne
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (LateIntervalRouteLabel.clear larger)) none)
      funext port
      fin_cases port <;> rfl
    simpa only [List.length_cons,Nat.add_comm 1] using lateIntervalRouteThen one ih

private def lateIntervalRouteSkipRun (sampleCount larger : Bool) (word live : LateIntervalRouteWord)
    (safe : lateIntervalRouteSkipMark sampleCount ∉ word) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.skip sampleCount larger))
      (word++lateIntervalRouteSkipMark sampleCount::live) [])
      (lateIntervalRouteCfg (some (lateIntervalRouteAfterSkip sampleCount larger)) live []) (word.length+1) := by
  induction word with
  | nil =>
    cases sampleCount <;> apply lateIntervalRouteOne <;> apply congrArg some
    all_goals
      apply congrArg (TM2.Cfg.mk _ none)
      funext port
      fin_cases port <;> rfl
  | cons value rest ih =>
    let after := rest++lateIntervalRouteSkipMark sampleCount::live
    have different : decide (some value = some (lateIntervalRouteSkipMark sampleCount)) = false :=
      decide_eq_false (fun eq => safe (Option.some.inj eq ▸ List.mem_cons_self))
    have one : LateIntervalRouteRun (lateIntervalRouteCfg (some (.skip sampleCount larger)) (value::after) [])
        (lateIntervalRouteCfg (some (.skip sampleCount larger)) after []) 1 := by
      apply lateIntervalRouteOne
      change some (TM2.stepAux (lateIntervalRouteProgram (.skip sampleCount larger)) none
        (lateIntervalRouteTapes (value::after) [])) = _
      simp only [lateIntervalRouteProgram,TM2.stepAux,
        show lateIntervalRouteTapes (value::after) [] 0 = value::after by rfl,
        List.head?_cons,List.tail_cons,id_eq,different,Bool.cond_false,lateIntervalRouteNext,lateIntervalRouteSetLive,lateIntervalRouteCfg]
      rfl
    have available : lateIntervalRouteSkipMark sampleCount ∉ rest := fun point => safe (List.mem_cons_of_mem value point)
    have used := lateIntervalRouteThen one (ih available)
    simpa only [after,List.cons_append,List.length_cons,Nat.add_comm 1] using used

private def lateIntervalRouteChooseRun {n : ℕ} (threshold count : ℕ) (sampled : Option (Fin n)) (suffix : LateIntervalRouteWord) :
    LateIntervalRouteRun (lateIntervalRouteCfg (some (.choose (decide (threshold<count))))
      (lateIntervalRouteSummaryRest sampled++lateIntervalRouteBoundary::suffix) [])
      (lateIntervalRouteCfg none (steinerUnaryLateIntervalRouteReply (steinerLateIntervalRoute threshold count sampled) suffix) [])
      1 := by
  cases sampled <;> by_cases larger : threshold<count
  all_goals
    simp only [lateIntervalRouteSummaryRest,steinerLateIntervalRoute,steinerUnaryLateIntervalRouteReply,larger,
      ite_true,ite_false,decide_true,decide_false,List.cons_append]
    apply lateIntervalRouteOne
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none none)
    funext port
    fin_cases port <;> rfl

private theorem lateIntervalRouteSummaryShape {n : ℕ} (count : ℕ) (first : Option (Fin n)) :
    steinerUnaryIntervalVertexSummaryReply count first = lateIntervalRouteField count++lateIntervalRouteSummaryRest first := by
  cases first <;> rfl

/-- Classify the exact supplied summaries in linear time in the encoded prefix, independently of the suffix. -/
def steinerUnaryLateIntervalRouteMachine_run {n : ℕ} (threshold count : ℕ) (first : Option (Fin n))
    (sampleCount : ℕ) (sampled : Option (Fin n)) (suffix : LateIntervalRouteWord) :
    let input := encodeSteinerUnaryLateIntervalRoute threshold count first sampleCount sampled suffix
    let output := steinerUnaryLateIntervalRouteReply (steinerLateIntervalRoute threshold count sampled) suffix
    let inspected := (encodeSteinerUnaryLateIntervalRoute threshold count first sampleCount sampled []).length
    TM2OutputsInTime steinerUnaryLateIntervalRouteMachine input (some output) (2*inspected) := by
  intro input output inspected
  let larger := decide (threshold<count)
  let fullRest := lateIntervalRouteSummaryRest first
  let tested := lateIntervalRouteSummaryRest sampled++lateIntervalRouteBoundary::suffix
  let sampledWord := lateIntervalRouteField sampleCount++tested
  let remaining := fullRest++lateIntervalRouteBoundary::sampledWord
  let fullWord := lateIntervalRouteField count++remaining
  have inputShape : input = lateIntervalRouteField threshold++fullWord := by
    simp only [input,encodeSteinerUnaryLateIntervalRoute,lateIntervalRouteSummaryShape,fullWord,remaining,sampledWord,tested,fullRest,
      List.append_assoc]
  have setup := lateIntervalRouteSaveRun threshold fullWord
  have compare := lateIntervalRouteCompareRun count threshold remaining
  have clear := lateIntervalRouteClearRun larger remaining (lateIntervalRouteTallies (threshold-count))
  have skipFull := lateIntervalRouteSkipRun false larger fullRest sampledWord (lateIntervalRouteRestSafe first)
  have sampleSafe : lateIntervalRouteEnd ∉ lateIntervalRouteTallies sampleCount := by
    intro inside
    exact (show lateIntervalRouteEnd ≠ lateIntervalRouteTally from by decide) (List.eq_of_mem_replicate inside)
  have skipSample := lateIntervalRouteSkipRun true larger (lateIntervalRouteTallies sampleCount) tested sampleSafe
  have sampleShape : sampledWord = lateIntervalRouteTallies sampleCount++lateIntervalRouteEnd::tested := by
    simp only [sampledWord,lateIntervalRouteField,List.append_assoc,List.singleton_append]
  change LateIntervalRouteRun (lateIntervalRouteCfg (some (.skip true larger))
    (lateIntervalRouteTallies sampleCount++lateIntervalRouteEnd::tested) [])
    (lateIntervalRouteCfg (some (.choose larger)) tested []) _ at skipSample
  rw [← sampleShape] at skipSample
  have choose := lateIntervalRouteChooseRun threshold count sampled suffix
  have joined := lateIntervalRouteThen (lateIntervalRouteThen (lateIntervalRouteThen (lateIntervalRouteThen
    (lateIntervalRouteThen setup compare) clear) skipFull) skipSample) choose
  have begin : lateIntervalRouteCfg (some .saveThreshold) (lateIntervalRouteField threshold++fullWord) [] =
      initList LateIntervalRouteHost input := by
    rw [inputShape]
    apply congrArg (TM2.Cfg.mk (some LateIntervalRouteLabel.saveThreshold) none)
    funext port
    fin_cases port <;> rfl
  have endRun : lateIntervalRouteCfg none output [] = haltList LateIntervalRouteHost output := by
    apply congrArg (TM2.Cfg.mk none none)
    funext port
    fin_cases port <;> rfl
  change LateIntervalRouteRun _ (lateIntervalRouteCfg none output [])
    (threshold+1+(count+1)+((lateIntervalRouteTallies (threshold-count)).length+1)+
      (fullRest.length+1)+((lateIntervalRouteTallies sampleCount).length+1)+1) at joined
  rw [begin,endRun] at joined
  have size : inspected = threshold+count+fullRest.length+sampleCount+(lateIntervalRouteSummaryRest sampled).length+5 := by
    simp only [inspected,encodeSteinerUnaryLateIntervalRoute,lateIntervalRouteSummaryShape,lateIntervalRouteField,
      lateIntervalRouteTallies,List.length_append,List.length_cons,List.length_nil,List.length_replicate,fullRest]
    omega
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [lateIntervalRouteTallies,List.length_replicate]
  omega

end OnlineReachabilityPreservers
