import OnlineReachabilityPreservers.SteinerUnaryForestCanonicalRoundServiceMachine

/-! Recover the last original demand from the immutable encoded early-round context. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalLastDemandSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalLastDemandStartup := SteinerForestWeightedStartupSymbol

private def originalLastDemandFixed (token : SteinerForestOriginalRankedTierSymbol) : OriginalLastDemandSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl token))))))

private def originalLastDemandCapacity (token : SteinerWeightedRoundingContextSymbol) : SteinerForestOriginalRankedTierSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))))

private def originalLastDemandWire (token : OriginalLastDemandStartup) : OriginalLastDemandSymbol :=
  originalLastDemandFixed (originalLastDemandCapacity (.inl token))

private def originalLastDemandTierRead : SteinerForestOriginalRankedTierSymbol → Option OriginalLastDemandStartup
  | .inr (.inl (.inr (.inl (.inr (.inr (.inl atom)))))) => some atom
  | _ => none

/-- The capacity input carries the original chronological terminal word inside the context. -/
def steinerForestOriginalRoundStartupAtom : SteinerForestScheduledLegEndpointSymbol → Option SteinerForestWeightedStartupSymbol
  | .inr (.inr (.inr (.inr (.inl (.inr (.inl atom)))))) => originalLastDemandTierRead atom
  | _ => none

private def originalLastDemandOuter : OriginalLastDemandSymbol := originalLastDemandWire steinerForestWeightedStartupBoundary

private def originalLastDemandSeparator : OriginalLastDemandSymbol :=
  originalLastDemandWire (steinerForestWeightedStartupSymbol (.inl ()))

private def originalLastDemandTally : OriginalLastDemandSymbol :=
  originalLastDemandWire (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some true)))

private def originalLastDemandInputField (value : ℕ) : List OriginalLastDemandSymbol :=
  List.replicate value originalLastDemandTally++[originalLastDemandSeparator]

private def originalLastDemandTerminal {n : ℕ} (request : Fin n × Fin n) : List OriginalLastDemandSymbol :=
  originalLastDemandInputField request.1.val++originalLastDemandInputField request.2.val

private def originalLastDemandCapacityBoundary : OriginalLastDemandSymbol :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))

private def originalLastDemandGraphAddress (atom : Option Bool) : SteinerForestOriginalRankedTierSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr atom))))))

private def originalLastDemandSeedAddress (token : SteinerGraphSeedStartSymbol) : SteinerForestOriginalRankedTierSymbol :=
  Sum.inr <| Sum.inl <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr <| Sum.inr token

private theorem originalLastDemandContextParts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    ∃ suffix, context = (encodeSteinerUnaryForestOriginalStartup h graph).map originalLastDemandWire++
      originalLastDemandOuter::(arrivals.flatMap originalLastDemandTerminal++suffix) ∧
      suffix.filterMap steinerForestOriginalRoundStartupAtom = [] := by
  intro context
  let joined : SteinerForestOriginalRankedTierSymbol := Sum.inr (Sum.inl (Sum.inl ()))
  let endGraph : SteinerForestOriginalRankedTierSymbol := Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))
  let endSeed : SteinerForestOriginalRankedTierSymbol :=
    Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
  let rawGraph := encodeSteinerUnaryGraphQueryFrame (n,graph.map steinerUnaryArcValues)
  let rawSeed := encodeSteinerUnaryGraphSeedStart graph tape
  let laterHead := [joined, Sum.inl ()]++rawGraph.map originalLastDemandGraphAddress++[endGraph]
  let laterTail := endSeed::rawSeed.map originalLastDemandSeedAddress
  let suffix := laterHead.map originalLastDemandFixed++
    originalLastDemandCapacityBoundary::(laterTail.map originalLastDemandFixed++[originalLastDemandCapacityBoundary])
  refine ⟨suffix,?_,?_⟩
  · have head : steinerForestOriginalTierPacketHead h graph arrivals =
        (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map originalLastDemandCapacity++laterHead := by
      simp only [steinerForestOriginalTierPacketHead,encodeSteinerUnaryGraphHopCodes,rawGraph,laterHead,List.map_map,List.append_assoc]
      rfl
    have tail : steinerForestOriginalTierPacketTail graph tape = laterTail := by
      simp only [steinerForestOriginalTierPacketTail,rawSeed,laterTail]
      rfl
    change (steinerForestOriginalTierPacketHead h graph arrivals).map originalLastDemandFixed++
      originalLastDemandCapacityBoundary::((steinerForestOriginalTierPacketTail graph tape).map originalLastDemandFixed++
        [originalLastDemandCapacityBoundary]) = _
    rw [head,tail]
    simp only [encodeSteinerUnaryForestOriginalCapacities,encodeSteinerUnaryForestOriginalFinalTable,
      encodeSteinerUnaryForestOriginalWeightedInput,List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append]
    congr 2
    rw [List.map_flatMap]
    apply congrArg (fun rows : List OriginalLastDemandSymbol => rows++suffix)
    apply congrArg (fun f : (Fin n × Fin n) → List OriginalLastDemandSymbol => arrivals.flatMap f)
    funext request
    change ((List.replicate request.1.val
      (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some true))))++
      steinerForestWeightedStartupSymbol (.inl ())::((List.replicate request.2.val
        (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some true))))++
        [steinerForestWeightedStartupSymbol (.inl ())])).map _ = _
    simp only [originalLastDemandTerminal,originalLastDemandInputField,List.map_append,List.map_cons,List.map_replicate,
      List.map_nil,List.append_assoc,List.singleton_append]
    rfl
  · simp only [suffix,laterHead,laterTail,List.map_append,List.map_cons,List.map_nil,List.map_map,
      List.filterMap_append,List.filterMap_cons,List.filterMap_map,List.filterMap_nil]
    change ([] : List OriginalLastDemandStartup)++rawGraph.filterMap (fun _ => none)++[]++
      ([]++rawSeed.filterMap (fun _ => none)++[]) = []
    simp only [List.filterMap_none,List.append_nil]

private def originalLastDemandBoundary : OriginalLastDemandSymbol := Sum.inl ()
private def originalLastDemandKeyWire (token : SteinerUnaryCappedRowsSymbol) : OriginalLastDemandSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))
private def originalLastDemandKeyMark : OriginalLastDemandSymbol := originalLastDemandKeyWire (Sum.inr none)
private def originalLastDemandKeyTally : OriginalLastDemandSymbol := originalLastDemandKeyWire (Sum.inr (some true))

private def originalLastDemandKeys {n : ℕ} (request : Fin n × Fin n) : List OriginalLastDemandSymbol :=
  (encodeSteinerUnaryRoundPriorVector [request.2.val,request.1.val]).map originalLastDemandKeyWire

/-- The newest demand is serialized in solver key order, followed by the whole original context. -/
def steinerForestOriginalLastDemandAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (arrivals.getLast?.map originalLastDemandKeys).getD []++originalLastDemandBoundary::
    steinerForestOriginalScheduledRoundContext h graph arrivals tape

/-- The keys and separator match the service frame with the original context as payload. -/
theorem steinerForestOriginalLastDemandAnswer_service {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (request : Fin n × Fin n) (last : arrivals.getLast? = some request) :
    steinerForestOriginalLastDemandAnswer h graph arrivals tape =
      encodeSteinerForestCanonicalRoundService request.1 request.2 (steinerForestOriginalScheduledRoundContext h graph arrivals tape) := by
  rw [steinerForestOriginalLastDemandAnswer,last]
  rfl

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalLastDemandSymbol := steinerUnaryForestCanonicalRoundServiceMachine.Γk₀Fin

private inductive ForestOriginalLastDemandLabel where
  | copy | restore | seek | drain | emit
  | field (target : Bool)
  deriving Fintype

private abbrev OriginalLastDemandRegister := Option OriginalLastDemandSymbol
private abbrev OriginalLastDemandCode :=
  StackMachineTag.Program (Fin 3) OriginalLastDemandSymbol ForestOriginalLastDemandLabel OriginalLastDemandRegister

private def originalLastDemandCopy :
    StackWordCopy (Fin 3) OriginalLastDemandSymbol ForestOriginalLastDemandLabel OriginalLastDemandRegister where
  source := 0
  scratch := 2
  destination := 1
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .seek
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalLastDemandEmit :
    StackPrefixMove (Fin 3) OriginalLastDemandSymbol ForestOriginalLastDemandLabel OriginalLastDemandRegister where
  source := 2
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalLastDemandNext (label : ForestOriginalLastDemandLabel) : OriginalLastDemandCode :=
  load (fun _ => none) (goto fun _ => label)

private def originalLastDemandAfterField : Bool → OriginalLastDemandCode
  | true => pop 1 (fun _ seen => seen) <|
      push 2 (fun _ => originalLastDemandKeyMark) (originalLastDemandNext (.field false))
  | false => push 2 (fun _ => originalLastDemandKeyMark) (originalLastDemandNext .drain)

private def originalLastDemandProgram : ForestOriginalLastDemandLabel → OriginalLastDemandCode
  | .copy => originalLastDemandCopy.scanCode
  | .restore => originalLastDemandCopy.restorePart.code
  | .seek => pop 1 (fun _ seen => seen) <|
      branch (fun r => decide (r = some originalLastDemandSeparator))
        (originalLastDemandNext (.field true))
        (branch (fun r => r.isSome && decide (r ≠ some originalLastDemandOuter))
          (originalLastDemandNext .seek) (originalLastDemandNext .drain))
  | .field target => peek 1 (fun _ seen => seen) <|
      branch (fun r => decide (r = some originalLastDemandTally))
        (pop 1 (fun _ seen => seen) <|
          push 2 (fun _ => originalLastDemandKeyTally) (originalLastDemandNext (.field target)))
        (originalLastDemandAfterField target)
  | .drain => pop 1 (fun _ seen => seen) <|
      branch Option.isSome (originalLastDemandNext .drain)
        (push 0 (fun _ => originalLastDemandBoundary) (originalLastDemandNext .emit))
  | .emit => originalLastDemandEmit.code

/-- Scan the original context backward to get the most recent source and target. -/
abbrev steinerUnaryForestOriginalLastDemandMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalLastDemandSymbol
  Λ := ForestOriginalLastDemandLabel
  σ := OriginalLastDemandRegister
  m := originalLastDemandProgram
  main := .copy
  initialState := none

private abbrev OriginalLastDemandHost := steinerUnaryForestOriginalLastDemandMachine

/-- The key word is extracted in linear time while keeping the original context unchanged. -/
noncomputable def steinerUnaryForestOriginalLastDemandClock : Polynomial ℕ := Polynomial.C 4*Polynomial.X+Polynomial.C 5

private def originalLastDemandTapes (context pending keys : List OriginalLastDemandSymbol) :
    Fin 3 → List OriginalLastDemandSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 2 keys) 1 pending) 0 context

private def originalLastDemandCfg (label : Option ForestOriginalLastDemandLabel)
    (context pending keys : List OriginalLastDemandSymbol) : OriginalLastDemandHost.Cfg :=
  ⟨label,none,originalLastDemandTapes context pending keys⟩

private abbrev OriginalLastDemandRun (a b : OriginalLastDemandHost.Cfg) (time : ℕ) :=
  EvalsToInTime OriginalLastDemandHost.step a (some b) time

private def originalLastDemandThen {a b c : OriginalLastDemandHost.Cfg} {x y : ℕ}
    (first : OriginalLastDemandRun a b x) (second : OriginalLastDemandRun b c y) : OriginalLastDemandRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalLastDemandTick {a b : OriginalLastDemandHost.Cfg}
    (one : OriginalLastDemandHost.step a = some b) : OriginalLastDemandRun a b 1 :=
  ⟨⟨1,one⟩,le_rfl⟩

private theorem originalLastDemandPending (context pending keys : List OriginalLastDemandSymbol) :
    originalLastDemandTapes context pending keys 1 = pending := by
  simp only [originalLastDemandTapes,Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),Function.update_self]

private theorem originalLastDemandKeysTape (context pending keys : List OriginalLastDemandSymbol) :
    originalLastDemandTapes context pending keys 2 = keys := by
  simp only [originalLastDemandTapes,Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),Function.update_self]

private theorem originalLastDemandLive (context pending keys : List OriginalLastDemandSymbol) :
    originalLastDemandTapes context pending keys 0 = context := Function.update_self ..

private theorem originalLastDemandSetPending (context pending keys next : List OriginalLastDemandSymbol) :
    Function.update (originalLastDemandTapes context pending keys) 1 next = originalLastDemandTapes context next keys := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalLastDemandSetKeys (context pending keys next : List OriginalLastDemandSymbol) :
    Function.update (originalLastDemandTapes context pending keys) 2 next = originalLastDemandTapes context pending next := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalLastDemandSetLive (context pending keys next : List OriginalLastDemandSymbol) :
    Function.update (originalLastDemandTapes context pending keys) 0 next = originalLastDemandTapes next pending keys :=
  Function.update_idem ..

private theorem originalLastDemandSingleton (label : Option ForestOriginalLastDemandLabel) (word : List OriginalLastDemandSymbol) :
    originalLastDemandCfg label word [] [] = ⟨label,none,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label none)
  simp only [originalLastDemandTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 3 => []) 0 word slot

private def originalLastDemandCopyRun (context : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some .copy) context [] [])
      (originalLastDemandCfg (some .seek) context context.reverse []) (2*context.length+2) := by
  have run := originalLastDemandCopy.run (host := originalLastDemandProgram) rfl rfl context
    (originalLastDemandTapes context [] []) rfl rfl
  change OriginalLastDemandRun (originalLastDemandCfg (some .copy) context [] [])
    ⟨some .seek,none,Function.update (originalLastDemandTapes context [] []) 1 (context.reverse++[])⟩
    (2*context.length+2) at run
  rwa [List.append_nil,originalLastDemandSetPending] at run

private def originalLastDemandSkipRun (context skipped rest : List OriginalLastDemandSymbol)
    (clean : ∀ token ∈ skipped, token ≠ originalLastDemandSeparator ∧ token ≠ originalLastDemandOuter) :
    OriginalLastDemandRun (originalLastDemandCfg (some .seek) context (skipped++rest) [])
      (originalLastDemandCfg (some .seek) context rest []) skipped.length := by
  induction skipped with
  | nil => exact EvalsToInTime.refl _ _
  | cons token skipped ih =>
    have disjoint := clean token (List.mem_cons_self ..)
    have separator : decide (some token = some originalLastDemandSeparator) = false :=
      decide_eq_false (fun eq => disjoint.1 (Option.some.inj eq))
    have outer : decide (some token ≠ some originalLastDemandOuter) = true :=
      decide_eq_true (fun eq => disjoint.2 (Option.some.inj eq))
    have tick : OriginalLastDemandRun (originalLastDemandCfg (some .seek) context (token::(skipped++rest)) [])
        (originalLastDemandCfg (some .seek) context (skipped++rest) []) 1 := by
      apply originalLastDemandTick
      change some (TM2.stepAux (originalLastDemandProgram .seek) none (originalLastDemandTapes context
        (token::(skipped++rest)) [])) = _
      simp only [originalLastDemandProgram,TM2.stepAux,originalLastDemandPending,List.head?_cons,List.tail_cons,
        separator,outer,Bool.cond_false,Bool.cond_true,Option.isSome_some,Bool.true_and,originalLastDemandSetPending]
      rfl
    simpa only [List.length_cons,List.cons_append,Nat.add_comm] using
      originalLastDemandThen tick (ih (fun t mem => clean t (List.mem_cons_of_mem _ mem)))

private def originalLastDemandBegin (context rest : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some .seek) context (originalLastDemandSeparator::rest) [])
      (originalLastDemandCfg (some (.field true)) context rest []) 1 := by
  apply originalLastDemandTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (.field true) : Option ForestOriginalLastDemandLabel) none)
  rw [originalLastDemandPending,originalLastDemandSetPending]
  rfl

private def originalLastDemandNoArrival (context rest : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some .seek) context (originalLastDemandOuter::rest) [])
      (originalLastDemandCfg (some .drain) context rest []) 1 := by
  apply originalLastDemandTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some ForestOriginalLastDemandLabel.drain) none)
  rw [originalLastDemandPending,originalLastDemandSetPending]
  rfl

private def originalLastDemandCountRun (target : Bool) (n : ℕ) (context rest keys : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some (.field target)) context
      (List.replicate n originalLastDemandTally++rest) keys)
      (originalLastDemandCfg (some (.field target)) context rest (List.replicate n originalLastDemandKeyTally++keys)) n := by
  induction n generalizing keys with
  | zero => exact EvalsToInTime.refl _ _
  | succ n ih =>
    let pending := List.replicate n originalLastDemandTally++rest
    have tick : OriginalLastDemandRun (originalLastDemandCfg (some (.field target)) context (originalLastDemandTally::pending) keys)
        (originalLastDemandCfg (some (.field target)) context pending (originalLastDemandKeyTally::keys)) 1 := by
      apply originalLastDemandTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (.field target) : Option ForestOriginalLastDemandLabel) none)
      rw [originalLastDemandPending,originalLastDemandSetPending,originalLastDemandKeysTape,originalLastDemandSetKeys]
      rfl
    have run := originalLastDemandThen tick (ih (originalLastDemandKeyTally::keys))
    simpa only [pending,Nat.add_comm,List.replicate_succ' (a := originalLastDemandKeyTally),List.append_assoc,List.singleton_append,
      show List.replicate (n+1) originalLastDemandTally = originalLastDemandTally::List.replicate n originalLastDemandTally from rfl,
      List.cons_append,List.nil_append] using run

private def originalLastDemandEndTarget (context rest keys : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some (.field true)) context (originalLastDemandSeparator::rest) keys)
      (originalLastDemandCfg (some (.field false)) context rest (originalLastDemandKeyMark::keys)) 1 := by
  apply originalLastDemandTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (.field false) : Option ForestOriginalLastDemandLabel) none)
  rw [originalLastDemandPending,originalLastDemandSetPending,originalLastDemandKeysTape,originalLastDemandSetKeys]
  rfl

private def originalLastDemandEndSource (context rest keys : List OriginalLastDemandSymbol)
    (ended : rest.head? ≠ some originalLastDemandTally) :
    OriginalLastDemandRun (originalLastDemandCfg (some (.field false)) context rest keys)
      (originalLastDemandCfg (some .drain) context rest (originalLastDemandKeyMark::keys)) 1 := by
  apply originalLastDemandTick
  change some (TM2.stepAux (originalLastDemandProgram (.field false)) none (originalLastDemandTapes context rest keys)) = _
  have no : decide (rest.head? = some originalLastDemandTally) = false := decide_eq_false ended
  simp only [originalLastDemandProgram,TM2.stepAux,originalLastDemandPending,no,Bool.cond_false,
    originalLastDemandAfterField,originalLastDemandKeysTape,originalLastDemandSetKeys]
  rfl

private def originalLastDemandDrainRun (context rest keys : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some .drain) context rest keys)
      (originalLastDemandCfg (some .emit) (originalLastDemandBoundary::context) [] keys) (rest.length+1) := by
  induction rest with
  | nil =>
    simp only [List.length_nil,Nat.zero_add]
    apply originalLastDemandTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ForestOriginalLastDemandLabel.emit) none)
    rw [originalLastDemandPending,originalLastDemandSetPending,originalLastDemandLive,originalLastDemandSetLive]
    rfl
  | cons token rest ih =>
    have tick : OriginalLastDemandRun (originalLastDemandCfg (some .drain) context (token::rest) keys)
        (originalLastDemandCfg (some .drain) context rest keys) 1 := by
      apply originalLastDemandTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some ForestOriginalLastDemandLabel.drain) none)
      rw [originalLastDemandPending,originalLastDemandSetPending]
      rfl
    simpa only [List.length_cons,Nat.add_comm] using originalLastDemandThen tick ih

private def originalLastDemandEmitRun (context keys : List OriginalLastDemandSymbol) :
    OriginalLastDemandRun (originalLastDemandCfg (some .emit) (originalLastDemandBoundary::context) [] keys.reverse)
      (originalLastDemandCfg none (keys++originalLastDemandBoundary::context) [] []) (keys.length+1) := by
  let tapes := originalLastDemandTapes (originalLastDemandBoundary::context) [] keys.reverse
  have run := originalLastDemandEmit.runAll (host := originalLastDemandProgram) rfl keys.reverse tapes rfl rfl
  have after : originalLastDemandEmit.afterTapes keys.reverse [] tapes =
      originalLastDemandTapes (keys++originalLastDemandBoundary::context) [] [] := by
    change Function.update (Function.update tapes 0 ([]++keys.reverse.reverse++originalLastDemandBoundary::context)) 2 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,originalLastDemandSetLive,originalLastDemandSetKeys]
  rwa [after,List.length_reverse] at run

private theorem originalLastDemandSkipClean (suffix : List OriginalLastDemandSymbol)
    (clean : suffix.filterMap steinerForestOriginalRoundStartupAtom = []) :
    ∀ token ∈ suffix.reverse, token ≠ originalLastDemandSeparator ∧ token ≠ originalLastDemandOuter := by
  intro token member
  have blank := List.forall_none_of_filterMap_eq_nil clean token (List.mem_reverse.mp member)
  constructor <;> intro same <;> subst token <;> cases blank

private theorem originalLastDemandPriorMark {n : ℕ} (front : List OriginalLastDemandSymbol)
    (prior : List (Fin n × Fin n)) :
    (front++originalLastDemandOuter::prior.flatMap originalLastDemandTerminal).reverse.head? ≠
      some originalLastDemandTally := by
  rw [← List.getLast?_eq_head?_reverse]
  induction prior using List.reverseRecOn with
  | nil =>
    simp only [List.flatMap_nil,List.getLast?_append,List.getLast?_singleton,Option.some_or,ne_eq,Option.some.injEq]
    decide
  | append_singleton prior demand _ =>
    have shape : (front++originalLastDemandOuter::((prior++[demand]).flatMap originalLastDemandTerminal)) =
        ((front++originalLastDemandOuter::prior.flatMap originalLastDemandTerminal)++
          originalLastDemandInputField demand.1.val++List.replicate demand.2.val originalLastDemandTally)++
          [originalLastDemandSeparator] := by
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,originalLastDemandTerminal,
        originalLastDemandInputField,List.cons_append,List.append_assoc]
    rw [shape]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,ne_eq,Option.some.injEq]
    decide

private theorem originalLastDemandKeyParts {n : ℕ} (request : Fin n × Fin n) :
    originalLastDemandKeys request = List.replicate request.2.val originalLastDemandKeyTally++
      originalLastDemandKeyMark::(List.replicate request.1.val originalLastDemandKeyTally++[originalLastDemandKeyMark]) := by
  simp only [originalLastDemandKeys,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
  rfl

private def originalLastDemandRunEmpty (context starter suffix : List OriginalLastDemandSymbol)
    (shape : context = starter++originalLastDemandOuter::suffix)
    (clean : suffix.filterMap steinerForestOriginalRoundStartupAtom = []) :
    TM2OutputsInTime OriginalLastDemandHost context (some (originalLastDemandBoundary::context))
      (steinerUnaryForestOriginalLastDemandClock.eval context.length) := by
  have reverse : context.reverse = suffix.reverse++originalLastDemandOuter::starter.reverse := by
    simp only [shape,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  have copy := originalLastDemandCopyRun context
  rw [reverse] at copy
  have seek := originalLastDemandSkipRun context suffix.reverse (originalLastDemandOuter::starter.reverse)
    (originalLastDemandSkipClean suffix clean)
  have none := originalLastDemandNoArrival context starter.reverse
  have clear := originalLastDemandDrainRun context starter.reverse []
  have emit := originalLastDemandEmitRun context []
  have run := originalLastDemandThen (originalLastDemandThen (originalLastDemandThen
    (originalLastDemandThen copy seek) none) clear) emit
  rw [originalLastDemandSingleton,originalLastDemandSingleton] at run
  have total : context.length = starter.length+suffix.length+1 := by
    simp only [shape,List.length_append,List.length_cons]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*context.length+2+suffix.reverse.length+1+(starter.reverse.length+1)+([].length+1) ≤
    steinerUnaryForestOriginalLastDemandClock.eval context.length
  simp only [List.length_nil,List.length_reverse,steinerUnaryForestOriginalLastDemandClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private def originalLastDemandRunPresent {n : ℕ} (request : Fin n × Fin n)
    (context prior suffix : List OriginalLastDemandSymbol)
    (shape : context = prior++originalLastDemandTerminal request++suffix)
    (noTally : prior.reverse.head? ≠ some originalLastDemandTally)
    (clean : suffix.filterMap steinerForestOriginalRoundStartupAtom = []) :
    TM2OutputsInTime OriginalLastDemandHost context (some (originalLastDemandKeys request++originalLastDemandBoundary::context))
      (steinerUnaryForestOriginalLastDemandClock.eval context.length) := by
  let s := request.1.val
  let t := request.2.val
  let tail := List.replicate s originalLastDemandTally++prior.reverse
  let first := List.replicate t originalLastDemandTally++originalLastDemandSeparator::tail
  have reverse : context.reverse = suffix.reverse++originalLastDemandSeparator::first := by
    simp only [shape,originalLastDemandTerminal,originalLastDemandInputField,List.reverse_append,List.reverse_replicate,
      List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,first,tail,s,t]
  have copy := originalLastDemandCopyRun context
  rw [reverse] at copy
  have seek := originalLastDemandSkipRun context suffix.reverse (originalLastDemandSeparator::first)
    (originalLastDemandSkipClean suffix clean)
  have start := originalLastDemandBegin context first
  have target := originalLastDemandCountRun true t context (originalLastDemandSeparator::tail) []
  simp only [List.append_nil] at target
  have middle := originalLastDemandEndTarget context tail (List.replicate t originalLastDemandKeyTally)
  have source := originalLastDemandCountRun false s context prior.reverse
    (originalLastDemandKeyMark::List.replicate t originalLastDemandKeyTally)
  have last := originalLastDemandEndSource context prior.reverse
    (List.replicate s originalLastDemandKeyTally++originalLastDemandKeyMark::List.replicate t originalLastDemandKeyTally) noTally
  have keys : (originalLastDemandKeys request).reverse = originalLastDemandKeyMark::
      (List.replicate s originalLastDemandKeyTally++originalLastDemandKeyMark::List.replicate t originalLastDemandKeyTally) := by
    simp only [originalLastDemandKeyParts,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,s,t]
  rw [← keys] at last
  have clear := originalLastDemandDrainRun context prior.reverse (originalLastDemandKeys request).reverse
  have emit := originalLastDemandEmitRun context (originalLastDemandKeys request)
  have run := originalLastDemandThen (originalLastDemandThen (originalLastDemandThen (originalLastDemandThen
    (originalLastDemandThen (originalLastDemandThen (originalLastDemandThen
      (originalLastDemandThen copy seek) start) target) middle) source) last) clear) emit
  rw [originalLastDemandSingleton,originalLastDemandSingleton] at run
  have total : context.length = prior.length+s+t+suffix.length+2 := by
    simp only [shape,originalLastDemandTerminal,originalLastDemandInputField,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,s,t]
    omega
  have keyLength : (originalLastDemandKeys request).length = s+t+2 := by
    simp only [originalLastDemandKeyParts,List.length_append,List.length_replicate,List.length_cons,List.length_nil,s,t]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*context.length+2+suffix.reverse.length+1+t+1+s+1+(prior.reverse.length+1)+
    ((originalLastDemandKeys request).length+1) ≤ steinerUnaryForestOriginalLastDemandClock.eval context.length
  simp only [List.length_reverse,steinerUnaryForestOriginalLastDemandClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Extract the actual last arrival from the context and keep the entire context word intact. -/
noncomputable def steinerUnaryForestOriginalLastDemandMachine_run {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime OriginalLastDemandHost context (some (steinerForestOriginalLastDemandAnswer h graph arrivals tape))
      (steinerUnaryForestOriginalLastDemandClock.eval context.length) := by
  intro context
  let starter := (encodeSteinerUnaryForestOriginalStartup h graph).map originalLastDemandWire
  let parts := originalLastDemandContextParts h graph arrivals tape
  let suffix := Classical.choose parts
  have clean : suffix.filterMap steinerForestOriginalRoundStartupAtom = [] := (Classical.choose_spec parts).2
  have shape : context = starter++originalLastDemandOuter::(arrivals.flatMap originalLastDemandTerminal++suffix) :=
    (Classical.choose_spec parts).1
  cases last : arrivals.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp last
    have frame : steinerForestOriginalLastDemandAnswer h graph arrivals tape = originalLastDemandBoundary::context := by
      rw [steinerForestOriginalLastDemandAnswer,last]
      rfl
    rw [frame]
    simp only [empty,List.flatMap_nil,List.nil_append] at shape
    exact originalLastDemandRunEmpty context starter suffix shape clean
  | some demand =>
    let cut := List.getLast?_eq_some_iff.mp last
    let arrivalsBefore := Classical.choose cut
    have supplied : arrivals = arrivalsBefore++[demand] := Classical.choose_spec cut
    let prior := starter++originalLastDemandOuter::arrivalsBefore.flatMap originalLastDemandTerminal
    have framed : context = prior++originalLastDemandTerminal demand++suffix := by
      simp only [shape,supplied,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.cons_append,List.append_assoc,prior]
    have frame : steinerForestOriginalLastDemandAnswer h graph arrivals tape =
        originalLastDemandKeys demand++originalLastDemandBoundary::context := by
      rw [steinerForestOriginalLastDemandAnswer,last]
      rfl
    rw [frame]
    exact originalLastDemandRunPresent demand context prior suffix framed (originalLastDemandPriorMark starter arrivalsBefore) clean

noncomputable def steinerUnaryForestOriginalLastDemandSize : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound OriginalLastDemandHost)*steinerUnaryForestOriginalLastDemandClock

/-- The framed context has a polynomial length bound in the original serialized context. -/
theorem steinerForestOriginalLastDemandAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    (steinerForestOriginalLastDemandAnswer h graph arrivals tape).length ≤
      steinerUnaryForestOriginalLastDemandSize.eval context.length := by
  simpa only [steinerUnaryForestOriginalLastDemandSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le OriginalLastDemandHost (steinerUnaryForestOriginalLastDemandMachine_run h graph arrivals tape)


/-- Serialize one original arrival in the weighted context's chronological alphabet. -/
def steinerForestOriginalRoundArrivalWord {n : ℕ} (demand : Fin n × Fin n) :
    List SteinerForestScheduledLegEndpointSymbol := originalLastDemandTerminal demand

/-- The chronological field follows the original graph and precedes the other round fields. -/
def steinerForestOriginalRoundChronology {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryForestOriginalWeightedInput h graph arrivals).map originalLastDemandWire

/-- This marker immediately follows the complete original weighted input field. -/
def steinerForestOriginalRoundChronologyEnd : SteinerForestScheduledLegEndpointSymbol :=
  originalLastDemandFixed (Sum.inr (Sum.inl (Sum.inl ())))

theorem steinerForestOriginalRoundChronology_safe {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    steinerForestOriginalRoundChronologyEnd ∉ steinerForestOriginalRoundChronology h graph arrivals := by
  intro member
  obtain ⟨token,_,eq⟩ := List.mem_map.mp member
  cases eq

/-- The original graph, fair tape, and remaining fields give the same suffix for all arrival prefixes. -/
theorem steinerForestOriginalRoundContext_chronologyCut {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) :
    ∃ suffix, ∀ arrivals,
      steinerForestOriginalScheduledRoundContext h graph arrivals tape =
        steinerForestOriginalRoundChronology h graph arrivals++steinerForestOriginalRoundChronologyEnd::suffix := by
  let joined : SteinerForestOriginalRankedTierSymbol := Sum.inr (Sum.inl (Sum.inl ()))
  let endGraph : SteinerForestOriginalRankedTierSymbol := Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))
  let rawGraph := encodeSteinerUnaryGraphQueryFrame (n,graph.map steinerUnaryArcValues)
  let remaining : List SteinerForestOriginalRankedTierSymbol :=
    Sum.inl ()::(rawGraph.map originalLastDemandGraphAddress++[endGraph])
  let tail := steinerForestOriginalTierPacketTail graph tape
  let suffix := remaining.map originalLastDemandFixed++
    originalLastDemandCapacityBoundary::(tail.map originalLastDemandFixed++[originalLastDemandCapacityBoundary])
  refine ⟨suffix,fun arrivals => ?_⟩
  have head : steinerForestOriginalTierPacketHead h graph arrivals =
      (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map originalLastDemandCapacity++joined::remaining := by
    simp only [steinerForestOriginalTierPacketHead,encodeSteinerUnaryGraphHopCodes,rawGraph,remaining,List.map_map,
      List.append_assoc,List.cons_append,List.nil_append]
    rfl
  change (steinerForestOriginalTierPacketHead h graph arrivals).map originalLastDemandFixed++
      originalLastDemandCapacityBoundary::(tail.map originalLastDemandFixed++[originalLastDemandCapacityBoundary]) = _
  rw [head]
  simp only [steinerForestOriginalRoundChronology,steinerForestOriginalRoundChronologyEnd,encodeSteinerUnaryForestOriginalCapacities,
    encodeSteinerUnaryForestOriginalFinalTable,List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append,
    suffix,joined]
  rfl

/-- Appending a demand adds exactly its two serialized endpoint fields. -/
theorem steinerForestOriginalRoundChronology_append {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (demand : Fin n × Fin n) :
    steinerForestOriginalRoundChronology h graph (arrivals++[demand]) =
      steinerForestOriginalRoundChronology h graph arrivals++steinerForestOriginalRoundArrivalWord demand := by
  simp only [steinerForestOriginalRoundChronology,encodeSteinerUnaryForestOriginalWeightedInput,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_cons,List.append_assoc,List.cons_append]
  congr 3
  change ((List.replicate demand.1.val
    (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some true))))++
    steinerForestWeightedStartupSymbol (.inl ())::((List.replicate demand.2.val
      (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some true))))++
      [steinerForestWeightedStartupSymbol (.inl ())])).map originalLastDemandWire = _
  simp only [steinerForestOriginalRoundArrivalWord,originalLastDemandTerminal,originalLastDemandInputField,List.map_append,
    List.map_cons,List.map_replicate,List.map_nil,List.append_assoc,List.singleton_append]
  rfl

/-- Every raw new arrival word is disjoint from the outer context framing marker. -/
theorem steinerForestOriginalRoundArrivalWord_safe {n : ℕ} (demand : Fin n × Fin n) :
    (Sum.inl () : SteinerForestScheduledLegEndpointSymbol) ∉ steinerForestOriginalRoundArrivalWord demand := by
  intro found
  simp only [steinerForestOriginalRoundArrivalWord,originalLastDemandTerminal,originalLastDemandInputField,
    List.mem_append,List.mem_replicate,List.mem_singleton] at found
  rcases found with (⟨_,same⟩|same)|(⟨_,same⟩|same) <;> cases same

end OnlineReachabilityPreservers
