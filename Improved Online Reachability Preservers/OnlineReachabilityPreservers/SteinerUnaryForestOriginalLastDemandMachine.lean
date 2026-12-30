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

/-- The next original demand contributes at least its two endpoint separators. -/
theorem steinerForestOriginalRoundArrivalWord_length {n : ℕ} (demand : Fin n × Fin n) :
    (steinerForestOriginalRoundArrivalWord demand).length = demand.1.val+demand.2.val+2 := by
  simp only [steinerForestOriginalRoundArrivalWord,originalLastDemandTerminal,originalLastDemandInputField,
    List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- The first symbol of the comparison reply records whether the original endpoints differ. -/
def steinerForestOriginalDemandNonselfFlag (different : Bool) : SteinerForestScheduledLegEndpointSymbol :=
  Sum.inr (Sum.inr (Sum.inl (some (.decided different))))

private inductive OriginalDemandNonselfLabel where
  | count | compare (pastCount : Bool) | drain (different : Bool)
  deriving Fintype

private abbrev OriginalDemandNonselfCode :=
  StackMachineTag.Program (Fin 2) OriginalLastDemandSymbol OriginalDemandNonselfLabel OriginalLastDemandRegister

private def originalDemandNonselfNext (label : OriginalDemandNonselfLabel) : OriginalDemandNonselfCode :=
  load (fun _ => none) (goto fun _ => label)

private def originalDemandNonselfProgram : OriginalDemandNonselfLabel → OriginalDemandNonselfCode
  | .count => pop 0 (fun _ seen => seen) <|
      branch (fun seen => decide (seen = some originalLastDemandTally))
        (push 1 (fun _ => originalLastDemandTally) (originalDemandNonselfNext .count))
        (originalDemandNonselfNext (.compare false))
  | .compare pastCount => pop 0 (fun _ seen => seen) <|
      branch (fun seen => decide (seen = some originalLastDemandTally))
        (pop 1 (fun _ seen => seen) <|
          branch (fun seen => pastCount || seen.isNone)
            (originalDemandNonselfNext (.compare true)) (originalDemandNonselfNext (.compare false)))
        (originalDemandNonselfNext (.drain pastCount))
  | .drain different => pop 1 (fun _ seen => seen) <|
      branch Option.isSome (originalDemandNonselfNext (.drain true))
        (push 0 (fun _ => steinerForestOriginalDemandNonselfFlag different) (load (fun _ => none) halt))

/-- Decide if the next raw original demand is non-self and carry the untouched suffix. -/
abbrev steinerUnaryForestOriginalDemandNonselfMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalLastDemandSymbol
  Λ := OriginalDemandNonselfLabel
  σ := OriginalLastDemandRegister
  m := originalDemandNonselfProgram
  main := .count
  initialState := none

private abbrev OriginalDemandNonselfHost := steinerUnaryForestOriginalDemandNonselfMachine
private def originalDemandNonselfTapes (input count : List OriginalLastDemandSymbol) : Fin 2 → List OriginalLastDemandSymbol :=
  Function.update (Function.update (fun _ => []) 1 count) 0 input
private def originalDemandNonselfCfg (state : Option OriginalDemandNonselfLabel) (input : List OriginalLastDemandSymbol)
    (count : ℕ) : OriginalDemandNonselfHost.Cfg :=
  ⟨state,none,originalDemandNonselfTapes input (List.replicate count originalLastDemandTally)⟩

private abbrev OriginalDemandNonselfRun (a b : OriginalDemandNonselfHost.Cfg) (time : ℕ) :=
  EvalsToInTime OriginalDemandNonselfHost.step a (some b) time
private def originalDemandNonselfTick {a b : OriginalDemandNonselfHost.Cfg}
    (step : OriginalDemandNonselfHost.step a = some b) : OriginalDemandNonselfRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩
private def originalDemandNonselfThen {a b c : OriginalDemandNonselfHost.Cfg} {x y : ℕ}
    (first : OriginalDemandNonselfRun a b x) (second : OriginalDemandNonselfRun b c y) :
    OriginalDemandNonselfRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem originalDemandNonselfInput (input count : List OriginalLastDemandSymbol) :
    originalDemandNonselfTapes input count 0 = input := Function.update_self ..
private theorem originalDemandNonselfCount (input count : List OriginalLastDemandSymbol) :
    originalDemandNonselfTapes input count 1 = count := by
  simp only [originalDemandNonselfTapes,Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),Function.update_self]
private theorem originalDemandNonselfSetInput (input count next : List OriginalLastDemandSymbol) :
    Function.update (originalDemandNonselfTapes input count) 0 next = originalDemandNonselfTapes next count :=
  Function.update_idem ..
private theorem originalDemandNonselfSetCount (input count next : List OriginalLastDemandSymbol) :
    Function.update (originalDemandNonselfTapes input count) 1 next = originalDemandNonselfTapes input next := by
  funext slot
  fin_cases slot <;> rfl

private theorem originalDemandNonselfSingleton (state : Option OriginalDemandNonselfLabel) (input : List OriginalLastDemandSymbol) :
    originalDemandNonselfCfg state input 0 = ⟨state,none,fun slot => if slot = 0 then input else []⟩ := by
  apply congrArg (TM2.Cfg.mk state none)
  simp only [originalDemandNonselfTapes,List.replicate_zero,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 2 => []) 0 input slot

private theorem originalDemandNonselfSeparatorPresent :
    decide (some originalLastDemandSeparator = some originalLastDemandTally) = false := by decide

private def originalDemandNonselfCountRun (length count : ℕ) (rest : List OriginalLastDemandSymbol) :
    OriginalDemandNonselfRun
      (originalDemandNonselfCfg (some .count) (originalLastDemandInputField length++rest) count)
      (originalDemandNonselfCfg (some (.compare false)) rest (length+count)) (length+1) := by
  induction length generalizing count with
  | zero =>
    simp only [originalLastDemandInputField,List.replicate_zero,List.nil_append,List.singleton_append,Nat.zero_add]
    apply originalDemandNonselfTick
    change some (TM2.stepAux (originalDemandNonselfProgram .count) none (originalDemandNonselfTapes
      (originalLastDemandSeparator::rest) (List.replicate count originalLastDemandTally))) = _
    simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfInput,List.head?_cons,List.tail_cons,
      originalDemandNonselfSeparatorPresent,Bool.cond_false,originalDemandNonselfNext,originalDemandNonselfSetInput]
    rfl
  | succ length ih =>
    let pending := originalLastDemandInputField length++rest
    have step : OriginalDemandNonselfRun (originalDemandNonselfCfg (some .count) (originalLastDemandTally::pending) count)
        (originalDemandNonselfCfg (some .count) pending (count+1)) 1 := by
      apply originalDemandNonselfTick
      change some (TM2.stepAux (originalDemandNonselfProgram .count) none (originalDemandNonselfTapes
        (originalLastDemandTally::pending) (List.replicate count originalLastDemandTally))) = _
      simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfInput,List.head?_cons,List.tail_cons,
        originalDemandNonselfNext,originalDemandNonselfSetInput,
        originalDemandNonselfCount,originalDemandNonselfSetCount]
      rfl
    have next := originalDemandNonselfThen step (ih (count+1))
    have total : length+(count+1) = length+1+count := by omega
    change OriginalDemandNonselfRun (originalDemandNonselfCfg (some .count) (originalLastDemandTally::pending) count)
      (originalDemandNonselfCfg (some (.compare false)) rest (length+1+count)) (length+1+1)
    simpa only [total,Nat.add_comm 1] using next

private def originalDemandNonselfCompareRun (length count : ℕ) (past : Bool) (rest : List OriginalLastDemandSymbol) :
    OriginalDemandNonselfRun
      (originalDemandNonselfCfg (some (.compare past)) (originalLastDemandInputField length++rest) count)
      (originalDemandNonselfCfg (some (.drain (past || decide (count < length)))) rest (count-length)) (length+1) := by
  induction length generalizing count past with
  | zero =>
    simp only [originalLastDemandInputField,List.replicate_zero,List.nil_append,List.singleton_append,Nat.sub_zero,
      Nat.not_lt_zero,decide_false,Bool.or_false]
    apply originalDemandNonselfTick
    change some (TM2.stepAux (originalDemandNonselfProgram (.compare past)) none (originalDemandNonselfTapes
      (originalLastDemandSeparator::rest) (List.replicate count originalLastDemandTally))) = _
    simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfInput,List.head?_cons,List.tail_cons,
      originalDemandNonselfSeparatorPresent,Bool.cond_false,originalDemandNonselfNext,originalDemandNonselfSetInput]
    rfl
  | succ length ih =>
    let pending := originalLastDemandInputField length++rest
    cases count with
    | zero =>
      have tick : OriginalDemandNonselfRun
          (originalDemandNonselfCfg (some (.compare past)) (originalLastDemandTally::pending) 0)
          (originalDemandNonselfCfg (some (.compare true)) pending 0) 1 := by
        apply originalDemandNonselfTick
        change some (TM2.stepAux (originalDemandNonselfProgram (.compare past)) none
          (originalDemandNonselfTapes (originalLastDemandTally::pending) [])) = _
        simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfInput,List.head?_cons,List.tail_cons,
          originalDemandNonselfNext,originalDemandNonselfSetInput,
          originalDemandNonselfCount,originalDemandNonselfSetCount,List.head?_nil,List.tail_nil,Option.isNone_none,Bool.or_true,
          Bool.cond_true]
        rfl
      change OriginalDemandNonselfRun (originalDemandNonselfCfg (some (.compare past)) (originalLastDemandTally::pending) 0)
        (originalDemandNonselfCfg (some (.drain (past || decide (0 < length+1)))) rest (0-(length+1))) (length+1+1)
      simpa only [Nat.zero_lt_succ,decide_true,Bool.or_true,Bool.true_or,Nat.zero_sub,Nat.add_comm 1] using
        originalDemandNonselfThen tick (ih 0 true)
    | succ count =>
      have tick : OriginalDemandNonselfRun
          (originalDemandNonselfCfg (some (.compare past)) (originalLastDemandTally::pending) (count+1))
          (originalDemandNonselfCfg (some (.compare past)) pending count) 1 := by
        apply originalDemandNonselfTick
        change some (TM2.stepAux (originalDemandNonselfProgram (.compare past)) none (originalDemandNonselfTapes
          (originalLastDemandTally::pending) (originalLastDemandTally::List.replicate count originalLastDemandTally))) = _
        simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfInput,List.head?_cons,List.tail_cons,
          originalDemandNonselfNext,originalDemandNonselfSetInput,
          originalDemandNonselfCount,originalDemandNonselfSetCount,Option.isNone_some,Bool.or_false]
        cases past <;> rfl
      change OriginalDemandNonselfRun (originalDemandNonselfCfg (some (.compare past)) (originalLastDemandTally::pending) (count+1))
        (originalDemandNonselfCfg (some (.drain (past || decide (count+1 < length+1)))) rest ((count+1)-(length+1))) (length+1+1)
      simpa only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub,Nat.add_comm 1] using
        originalDemandNonselfThen tick (ih count past)

private def originalDemandNonselfDrainRun (count : ℕ) (different : Bool) (rest : List OriginalLastDemandSymbol) :
    OriginalDemandNonselfRun (originalDemandNonselfCfg (some (.drain different)) rest count)
      (originalDemandNonselfCfg none (steinerForestOriginalDemandNonselfFlag (different || decide (0 < count))::rest) 0)
      (count+1) := by
  induction count generalizing different with
  | zero =>
    simp only [lt_self_iff_false,decide_false,Bool.or_false]
    apply originalDemandNonselfTick
    change some (TM2.stepAux (originalDemandNonselfProgram (.drain different)) none (originalDemandNonselfTapes rest [])) = _
    simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfCount,List.head?_nil,List.tail_nil,
      Option.isSome_none,Bool.cond_false,originalDemandNonselfSetCount,originalDemandNonselfInput,originalDemandNonselfSetInput]
    rfl
  | succ count ih =>
    have tick : OriginalDemandNonselfRun (originalDemandNonselfCfg (some (.drain different)) rest (count+1))
        (originalDemandNonselfCfg (some (.drain true)) rest count) 1 := by
      apply originalDemandNonselfTick
      change some (TM2.stepAux (originalDemandNonselfProgram (.drain different)) none
        (originalDemandNonselfTapes rest (originalLastDemandTally::List.replicate count originalLastDemandTally))) = _
      simp only [originalDemandNonselfProgram,TM2.stepAux,originalDemandNonselfCount,List.head?_cons,List.tail_cons,
        Option.isSome_some,Bool.cond_true,originalDemandNonselfNext,originalDemandNonselfSetCount]
      rfl
    simpa only [Nat.zero_lt_succ,decide_true,Bool.or_true,Bool.true_or,Nat.add_comm 1] using
      originalDemandNonselfThen tick (ih true)

/-- Endpoint comparison uses at most twice the original word length. -/
noncomputable def steinerUnaryForestOriginalDemandNonselfClock : Polynomial ℕ := Polynomial.C 2*Polynomial.X

/-- The native comparison reads exactly the next two endpoint fields and leaves every following symbol untouched. -/
noncomputable def steinerUnaryForestOriginalDemandNonselfMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (suffix : List OriginalLastDemandSymbol) :
    let input := steinerForestOriginalRoundArrivalWord demand++suffix
    let reply := steinerForestOriginalDemandNonselfFlag (decide (demand.1 ≠ demand.2))::suffix
    TM2OutputsInTime OriginalDemandNonselfHost input (some reply)
      (steinerUnaryForestOriginalDemandNonselfClock.eval input.length) := by
  intro input reply
  let source := demand.1.val
  let target := demand.2.val
  have measure : input.length = source+target+2+suffix.length := by
    simp only [input,List.length_append,steinerForestOriginalRoundArrivalWord_length,source,target]
  have pair : input = originalLastDemandInputField source++(originalLastDemandInputField target++suffix) := by
    simp only [input,steinerForestOriginalRoundArrivalWord,originalLastDemandTerminal,List.append_assoc,source,target]
  have count := originalDemandNonselfCountRun source 0 (originalLastDemandInputField target++suffix)
  rw [Nat.add_zero,← pair] at count
  have compare := originalDemandNonselfCompareRun target source false suffix
  simp only [Bool.false_or] at compare
  have drained := originalDemandNonselfDrainRun (source-target) (decide (source < target)) suffix
  have flag : (decide (source < target) || decide (0 < source-target)) = decide (demand.1 ≠ demand.2) := by
    rw [← Bool.decide_or,decide_eq_decide]
    change (demand.1.val < demand.2.val ∨ 0 < demand.1.val-demand.2.val) ↔ demand.1 ≠ demand.2
    constructor
    · intro order same
      rw [same] at order
      omega
    · intro different
      have values : demand.1.val ≠ demand.2.val := fun eq => different (Fin.ext eq)
      omega
  rw [flag] at drained
  have run := originalDemandNonselfThen (originalDemandNonselfThen count compare) drained
  rw [originalDemandNonselfSingleton,originalDemandNonselfSingleton] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalDemandNonselfClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,measure]
  omega

private inductive OriginalArrivalFrameLabel where
  | scan (target : Bool) | mark | restore
  deriving Fintype

private abbrev OriginalArrivalFrameCode :=
  StackMachineTag.Program (Fin 2) OriginalLastDemandSymbol OriginalArrivalFrameLabel OriginalLastDemandRegister

private def originalArrivalFrameAfter (target : Bool) : OriginalArrivalFrameLabel :=
  if target then .mark else .scan true
private def originalArrivalFrameScan (target : Bool) :
    StackPrefixMove (Fin 2) OriginalLastDemandSymbol OriginalArrivalFrameLabel OriginalLastDemandRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some originalLastDemandSeparator
  insert := [originalLastDemandSeparator]
  again := .scan target
  after := some (originalArrivalFrameAfter target)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalArrivalFrameRestore :
    StackPrefixMove (Fin 2) OriginalLastDemandSymbol OriginalArrivalFrameLabel OriginalLastDemandRegister where
  source := 1
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalArrivalFrameProgram : OriginalArrivalFrameLabel → OriginalArrivalFrameCode
  | .scan target => (originalArrivalFrameScan target).code
  | .mark => push 0 (fun _ => originalLastDemandBoundary) (goto fun _ => .restore)
  | .restore => originalArrivalFrameRestore.code

/-- Insert an outer boundary immediately after the next actual original demand. -/
abbrev steinerUnaryForestOriginalArrivalFrameMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalLastDemandSymbol
  Λ := OriginalArrivalFrameLabel
  σ := OriginalLastDemandRegister
  m := originalArrivalFrameProgram
  main := .scan false
  initialState := none

private abbrev OriginalArrivalFrameHost := steinerUnaryForestOriginalArrivalFrameMachine
private def originalArrivalFrameCfg (state : Option OriginalArrivalFrameLabel) (input saved : List OriginalLastDemandSymbol) :
    OriginalArrivalFrameHost.Cfg :=
  ⟨state,none,originalDemandNonselfTapes input saved⟩

private abbrev OriginalArrivalFrameRun (a b : OriginalArrivalFrameHost.Cfg) (steps : ℕ) :=
  EvalsToInTime OriginalArrivalFrameHost.step a (some b) steps
private def originalArrivalFrameThen {a b c : OriginalArrivalFrameHost.Cfg} {x y : ℕ}
    (first : OriginalArrivalFrameRun a b x) (second : OriginalArrivalFrameRun b c y) : OriginalArrivalFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem originalArrivalFrameSingleton (state : Option OriginalArrivalFrameLabel) (input : List OriginalLastDemandSymbol) :
    originalArrivalFrameCfg state input [] = ⟨state,none,fun slot => if slot = 0 then input else []⟩ := by
  apply congrArg (TM2.Cfg.mk state none)
  simp only [originalDemandNonselfTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 2 => []) 0 input slot

private def originalArrivalFrameField (target : Bool) (count : ℕ) (rest saved : List OriginalLastDemandSymbol) :
    OriginalArrivalFrameRun (originalArrivalFrameCfg (some (.scan target)) (originalLastDemandInputField count++rest) saved)
      (originalArrivalFrameCfg (some (originalArrivalFrameAfter target)) rest ((originalLastDemandInputField count).reverse++saved))
      (count+1) := by
  let word := List.replicate count originalLastDemandTally
  let tapes := originalDemandNonselfTapes (word++originalLastDemandSeparator::rest) saved
  let field := originalArrivalFrameScan target
  have keep : ∀ token ∈ word, field.accept (some token) = true := by
    intro token member
    obtain rfl := List.eq_of_mem_replicate member
    change decide (some originalLastDemandTally ≠ some originalLastDemandSeparator) = true
    decide
  have run := field.run (host := originalArrivalFrameProgram) rfl word (originalLastDemandSeparator::rest) tapes rfl keep rfl
  change OriginalArrivalFrameRun
    (originalArrivalFrameCfg (some (.scan target)) (word++originalLastDemandSeparator::rest) saved)
    ⟨some (originalArrivalFrameAfter target),none,
      Function.update (Function.update tapes 1 ([originalLastDemandSeparator]++word.reverse++saved)) 0 rest⟩ (word.length+1) at run
  simp only [tapes,originalDemandNonselfSetCount,originalDemandNonselfSetInput,word,List.length_replicate] at run
  simpa only [originalArrivalFrameCfg,originalLastDemandInputField,List.append_assoc,List.singleton_append,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,word] using run

private def originalArrivalFrameMark (rest saved : List OriginalLastDemandSymbol) :
    OriginalArrivalFrameRun (originalArrivalFrameCfg (some .mark) rest saved)
      (originalArrivalFrameCfg (some .restore) (originalLastDemandBoundary::rest) saved) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (originalArrivalFrameProgram .mark) none (originalDemandNonselfTapes rest saved)) = _
  rw [originalArrivalFrameProgram,TM2.stepAux,originalDemandNonselfInput,originalDemandNonselfSetInput]
  rfl

private def originalArrivalFrameEmit (word rest : List OriginalLastDemandSymbol) :
    OriginalArrivalFrameRun
      (originalArrivalFrameCfg (some .restore) (originalLastDemandBoundary::rest) word.reverse)
      (originalArrivalFrameCfg none (word++originalLastDemandBoundary::rest) []) (word.length+1) := by
  let tapes := originalDemandNonselfTapes (originalLastDemandBoundary::rest) word.reverse
  have emit := originalArrivalFrameRestore.runAll (host := originalArrivalFrameProgram) rfl word.reverse tapes
    (originalDemandNonselfCount ..) rfl
  change OriginalArrivalFrameRun
    (originalArrivalFrameCfg (some .restore) (originalLastDemandBoundary::rest) word.reverse)
    ⟨none,none,Function.update (Function.update tapes 0 (word.reverse.reverse++originalLastDemandBoundary::rest)) 1 []⟩
    (word.reverse.length+1) at emit
  simpa only [tapes,originalArrivalFrameCfg,List.reverse_reverse,List.length_reverse,
    originalDemandNonselfSetInput,originalDemandNonselfSetCount] using emit

/-- Even with an arbitrary suffix, enclosing the next demand needs two passes over that demand alone. -/
def steinerUnaryForestOriginalArrivalFrameMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let word := steinerForestOriginalRoundArrivalWord demand
    TM2OutputsInTime OriginalArrivalFrameHost (word++suffix) (some (word++(Sum.inl ())::suffix)) (2*word.length+2) := by
  intro word
  let source := originalLastDemandInputField demand.1.val
  let target := originalLastDemandInputField demand.2.val
  have first := originalArrivalFrameField false demand.1.val (target++suffix) []
  simp only [List.append_nil] at first
  have second := originalArrivalFrameField true demand.2.val suffix source.reverse
  have shape : word.reverse = target.reverse++source.reverse := List.reverse_append
  rw [← shape] at second
  have mark := originalArrivalFrameMark suffix word.reverse
  have emit := originalArrivalFrameEmit word suffix
  have run := originalArrivalFrameThen (originalArrivalFrameThen (originalArrivalFrameThen first second) mark) emit
  have inputEq : source++(target++suffix) = word++suffix := (List.append_assoc source target suffix).symm
  rw [inputEq,originalArrivalFrameSingleton,originalArrivalFrameSingleton] at run
  have ticks : demand.1.val+1+(demand.2.val+1)+1+(word.length+1) = 2*word.length+2 := by
    have inputLength := steinerForestOriginalRoundArrivalWord_length demand
    change word.length = demand.1.val+demand.2.val+2 at inputLength
    omega
  rwa [ticks] at run

end OnlineReachabilityPreservers
