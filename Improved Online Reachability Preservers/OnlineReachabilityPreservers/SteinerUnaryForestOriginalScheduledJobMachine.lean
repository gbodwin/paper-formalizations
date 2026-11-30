import OnlineReachabilityPreservers.SteinerUnaryForestScheduledJobDispatchMachine

/-! Run one original scheduled job with no separate input copy of the route graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalScheduledJobSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalScheduledJobChoice := SteinerForestScheduledJobChoiceSymbol

private def originalScheduledJobChoiceWire (token : OriginalScheduledJobChoice) : OriginalScheduledJobSymbol :=
  Sum.inr (Sum.inr token)
private def originalScheduledJobGraphWire (token : SteinerUnaryCappedRowsSymbol) : OriginalScheduledJobSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))
private def originalScheduledJobBoundary : OriginalScheduledJobSymbol := Sum.inl ()
private def originalScheduledJobFixed (token : SteinerForestOriginalRankedTierSymbol) : OriginalScheduledJobChoice :=
  Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl token))))

private def originalScheduledJobTierGraph : SteinerForestOriginalRankedTierSymbol → Option SteinerUnaryCappedRowsSymbol
  | .inr (.inl (.inr (.inr (.inr (.inl (.inr atom)))))) => some (.inr atom)
  | _ => none

private def originalScheduledJobReadGraph : OriginalScheduledJobSymbol → Option OriginalScheduledJobSymbol
  | .inr (.inr (.inr (.inr (.inl (.inr (.inl token)))))) =>
      (originalScheduledJobTierGraph token).map originalScheduledJobGraphWire
  | _ => none

private def originalScheduledJobTierGraphWire (atom : Option Bool) : SteinerForestOriginalRankedTierSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr atom))))))

private def originalScheduledJobTierCapacityWire
    (atom : SteinerWeightedRoundingContextSymbol) :
    SteinerForestOriginalRankedTierSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))))

/-- The original fixed context and raw schedule suffice to run a job and expand its chosen route. -/
def encodeSteinerForestOriginalScheduledJob (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (stream : SteinerForestRoundingJobStream) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerForestScheduledJobChoice h graph arrivals tape stream).map originalScheduledJobChoiceWire

private theorem originalScheduledJobFixedHead {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    ((steinerForestOriginalTierPacketHead h graph arrivals).map (originalScheduledJobChoiceWire ∘ originalScheduledJobFixed)).filterMap
      originalScheduledJobReadGraph = (encodeSteinerUnaryGraphHopCodes graph).map originalScheduledJobGraphWire := by
  let capacity := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let raw := encodeSteinerUnaryGraphQueryFrame (n,graph.map steinerUnaryArcValues)
  have fields : steinerForestOriginalTierPacketHead h graph arrivals =
      capacity.map originalScheduledJobTierCapacityWire++[Sum.inr (Sum.inl (Sum.inl ())),Sum.inl ()]++
        raw.map originalScheduledJobTierGraphWire++[Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))] := by
    unfold steinerForestOriginalTierPacketHead encodeSteinerUnaryGraphHopCodes
    simp only [List.map_map]
    rfl
  rw [fields]
  simp only [encodeSteinerUnaryGraphHopCodes,List.map_append,List.map_map,List.filterMap_append,List.filterMap_map]
  change capacity.filterMap (fun _ => none)++[]++raw.filterMap (fun atom => some (originalScheduledJobGraphWire (.inr atom)))++[] =
    raw.map (fun atom => originalScheduledJobGraphWire (.inr atom))
  simp only [List.filterMap_none,List.nil_append,List.append_nil,List.filterMap_eq_map']

private theorem originalScheduledJobFixedTail {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    ((steinerForestOriginalTierPacketTail graph tape).map (originalScheduledJobChoiceWire ∘ originalScheduledJobFixed)).filterMap
      originalScheduledJobReadGraph = [] := by
  unfold steinerForestOriginalTierPacketTail
  simp only [List.map_cons,List.map_map,List.filterMap_cons,List.filterMap_map]
  change (encodeSteinerUnaryGraphSeedStart graph tape).filterMap (fun _ => none) = []
  simp only [List.filterMap_none]

/-- Pulling out the graph tags recovers the complete original word, including isolated vertices and duplicate arc rows. -/
theorem steinerForestOriginalScheduledJob_graphWord {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (stream : SteinerForestRoundingJobStream) :
    (encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream).filterMap originalScheduledJobReadGraph =
      (encodeSteinerUnaryGraphHopCodes graph).map originalScheduledJobGraphWire := by
  let head := steinerForestOriginalTierPacketHead h graph arrivals
  let tail := steinerForestOriginalTierPacketTail graph tape
  let encodeFixed := originalScheduledJobChoiceWire ∘ originalScheduledJobFixed
  let divider := originalScheduledJobChoiceWire (Sum.inr (Sum.inl ()))
  let jobWire : SteinerForestRoundingJobLegSymbol → OriginalScheduledJobSymbol :=
    fun token => originalScheduledJobChoiceWire (Sum.inr (Sum.inr (Sum.inr token)))
  have shape : encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream =
      head.map encodeFixed++divider::(tail.map encodeFixed++divider::(encodeSteinerForestRoundingJobStream stream).map jobWire) := by
    unfold encodeSteinerForestOriginalScheduledJob encodeSteinerForestScheduledJobChoice encodeSteinerForestRawScheduledTier
    change (((head.map (fun token => Sum.inr (Sum.inl (Sum.inr (Sum.inl token))))++
      (Sum.inl () : SteinerForestScheduledTierFrameSymbol)::(tail.map (fun token => Sum.inr (Sum.inl (Sum.inr (Sum.inl token))))++
        [Sum.inl ()]))++(encodeSteinerForestRoundingJobStream stream).map (fun token => Sum.inr (Sum.inr token))).map
        (Sum.inr : SteinerForestScheduledTierFrameSymbol → OriginalScheduledJobChoice)).map originalScheduledJobChoiceWire = _
    simp only [List.map_append,List.map_cons,List.map_map,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [shape]
  simp only [List.filterMap_append,List.filterMap_cons,originalScheduledJobFixedHead h graph arrivals,
    originalScheduledJobFixedTail graph tape,head,tail,encodeFixed,divider,List.filterMap_map]
  change (encodeSteinerUnaryGraphHopCodes graph).map originalScheduledJobGraphWire++
    ([]++(encodeSteinerForestRoundingJobStream stream).filterMap (fun _ => none)) = _
  simp only [List.filterMap_none,List.append_nil]

private abbrev OriginalScheduledJobChooser (h : ℕ) := steinerUnaryForestScheduledJobChoiceMachine h
private abbrev OriginalScheduledJobDispatch := steinerUnaryForestScheduledJobDispatchMachine
private abbrev OriginalScheduledJobChoiceLabel := (OriginalScheduledJobChooser 0).Λ
private abbrev OriginalScheduledJobChoiceRegister := (OriginalScheduledJobChooser 0).σ
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq OriginalScheduledJobChoice :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalScheduledJobSymbol := OriginalScheduledJobDispatch.Γk₀Fin
private instance : Fintype OriginalScheduledJobChoiceLabel := (OriginalScheduledJobChooser 0).ΛFin
private instance : Fintype OriginalScheduledJobChoiceRegister := (OriginalScheduledJobChooser 0).σFin
private instance : Fintype OriginalScheduledJobDispatch.Λ := OriginalScheduledJobDispatch.ΛFin
private instance : Fintype OriginalScheduledJobDispatch.σ := OriginalScheduledJobDispatch.σFin

private inductive OriginalScheduledJobLabel where
  | scan | restore | separate | feedGraph
  | choice (label : OriginalScheduledJobChoiceLabel)
  | dispatch (label : OriginalScheduledJobDispatch.Λ)
  | finish
  deriving Fintype

private abbrev OriginalScheduledJobRegister :=
  Option OriginalScheduledJobSymbol × OriginalScheduledJobChoiceRegister × OriginalScheduledJobDispatch.σ
private abbrev OriginalScheduledJobCode :=
  StackMachineTag.Program (Fin 94) OriginalScheduledJobSymbol OriginalScheduledJobLabel OriginalScheduledJobRegister
private def originalScheduledJobRegister (seen : Option OriginalScheduledJobSymbol) : OriginalScheduledJobRegister :=
  (seen,(OriginalScheduledJobChooser 0).initialState,OriginalScheduledJobDispatch.initialState)
private def originalScheduledJobInitial := originalScheduledJobRegister none
private def originalScheduledJobChoiceEntry : OriginalScheduledJobLabel := .choice (OriginalScheduledJobChooser 0).main
private def originalScheduledJobDispatchEntry : OriginalScheduledJobLabel := .dispatch OriginalScheduledJobDispatch.main
private def originalScheduledJobChoiceSlots : Fin 92 ↪ Fin 94 := Fin.castLEEmb (by decide)
private def originalScheduledJobDispatchSlots : Fin 37 ↪ Fin 94 := Fin.castLEEmb (by decide)

private def originalScheduledJobChoiceTag : StackMachineTag OriginalScheduledJobChoice OriginalScheduledJobSymbol
    OriginalScheduledJobChoiceLabel OriginalScheduledJobLabel OriginalScheduledJobChoiceRegister OriginalScheduledJobRegister where
  writeSymbol := originalScheduledJobChoiceWire
  readSymbol
    | .inr (.inr token) => some token
    | _ => none
  writeRegister r := (none,r,OriginalScheduledJobDispatch.initialState)
  readRegister r := r.2.1
  writeLabel := .choice
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalScheduledJobDispatchTag : StackMachineTag OriginalScheduledJobSymbol OriginalScheduledJobSymbol
    OriginalScheduledJobDispatch.Λ OriginalScheduledJobLabel OriginalScheduledJobDispatch.σ OriginalScheduledJobRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(OriginalScheduledJobChooser 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .dispatch
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalScheduledJobTransfer (source : Fin 94) (apart : source ≠ 0)
    (again next : OriginalScheduledJobLabel) :
    StackPrefixMove (Fin 94) OriginalScheduledJobSymbol OriginalScheduledJobLabel OriginalScheduledJobRegister where
  source := source
  destination := 0
  apart := apart
  delimiter := none
  insert := []
  again := again
  after := some next
  initial := originalScheduledJobInitial
  record := originalScheduledJobRegister
  read := Prod.fst
  read_record _ := rfl

private def originalScheduledJobRestore := originalScheduledJobTransfer 93 (by decide) .restore originalScheduledJobChoiceEntry
private def originalScheduledJobFeed := originalScheduledJobTransfer 92 (by decide) .feedGraph originalScheduledJobDispatchEntry

private def originalScheduledJobNext (label : OriginalScheduledJobLabel) : OriginalScheduledJobCode :=
  load (fun _ => originalScheduledJobInitial) (goto fun _ => label)
private def originalScheduledJobSeenGraph (r : OriginalScheduledJobRegister) : Option OriginalScheduledJobSymbol :=
  r.1.bind originalScheduledJobReadGraph

private def originalScheduledJobProgram (h : ℕ) : OriginalScheduledJobLabel → OriginalScheduledJobCode
  | .scan => pop 0 (fun _ => originalScheduledJobRegister) <|
      branch (fun r => r.1.isSome)
        (push 93 (fun r => r.1.getD default) <|
          branch (fun r => (originalScheduledJobSeenGraph r).isSome)
            (push 92 (fun r => (originalScheduledJobSeenGraph r).getD default) (originalScheduledJobNext .scan))
            (originalScheduledJobNext .scan))
        (originalScheduledJobNext .restore)
  | .restore => originalScheduledJobRestore.code
  | .choice label => StackIndexEmbedding.statement originalScheduledJobChoiceSlots
      (originalScheduledJobChoiceTag.returningStatement .separate ((OriginalScheduledJobChooser h).m label))
  | .separate => push 0 (fun _ => originalScheduledJobBoundary) (originalScheduledJobNext .feedGraph)
  | .feedGraph => originalScheduledJobFeed.code
  | .dispatch label => StackIndexEmbedding.statement originalScheduledJobDispatchSlots
      (originalScheduledJobDispatchTag.returningStatement .finish (OriginalScheduledJobDispatch.m label))
  | .finish => halt

/-- Use the actual original choice input, retaining its graph field for the native route dispatcher. -/
abbrev steinerUnaryForestOriginalScheduledJobMachine (h : ℕ) : FinTM2 where
  K := Fin 94
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalScheduledJobSymbol
  Λ := OriginalScheduledJobLabel
  σ := OriginalScheduledJobRegister
  m := originalScheduledJobProgram h
  main := .scan
  initialState := originalScheduledJobInitial

private abbrev OriginalScheduledJobHost := steinerUnaryForestOriginalScheduledJobMachine
private def originalScheduledJobTapes (live graph backup : List OriginalScheduledJobSymbol) :
    Fin 94 → List OriginalScheduledJobSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 93 backup) 92 graph) 0 live

private def originalScheduledJobCfg (h : ℕ) (label : Option OriginalScheduledJobLabel)
    (live graph backup : List OriginalScheduledJobSymbol) : (OriginalScheduledJobHost h).Cfg :=
  ⟨label,originalScheduledJobInitial,originalScheduledJobTapes live graph backup⟩

private abbrev OriginalScheduledJobRun {h : ℕ} (a b : (OriginalScheduledJobHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (OriginalScheduledJobHost h).step a (some b) time

private def originalScheduledJobThen {h : ℕ} {a b c : (OriginalScheduledJobHost h).Cfg} {x y : ℕ}
    (first : OriginalScheduledJobRun (h := h) a b x) (second : OriginalScheduledJobRun (h := h) b c y) :
    OriginalScheduledJobRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalScheduledJobTick {h : ℕ} {a b : (OriginalScheduledJobHost h).Cfg}
    (step : (OriginalScheduledJobHost h).step a = some b) : OriginalScheduledJobRun (h := h) a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private theorem originalScheduledJobReadLive (live graph backup : List OriginalScheduledJobSymbol) :
    originalScheduledJobTapes live graph backup 0 = live := Function.update_self ..

private theorem originalScheduledJobReadView (live graph backup : List OriginalScheduledJobSymbol) :
    originalScheduledJobTapes live graph backup 92 = graph := by
  simp only [originalScheduledJobTapes,Function.update_of_ne (by decide : (92 : Fin 94) ≠ 0),Function.update_self]

private theorem originalScheduledJobReadBackup (live graph backup : List OriginalScheduledJobSymbol) :
    originalScheduledJobTapes live graph backup 93 = backup := by
  simp only [originalScheduledJobTapes,Function.update_of_ne (by decide : (93 : Fin 94) ≠ 0),
    Function.update_of_ne (by decide : (93 : Fin 94) ≠ 92),Function.update_self]

private theorem originalScheduledJobSetLive (live graph backup word : List OriginalScheduledJobSymbol) :
    Function.update (originalScheduledJobTapes live graph backup) 0 word = originalScheduledJobTapes word graph backup := by
  simp only [originalScheduledJobTapes,Function.update_idem]

private theorem originalScheduledJobSetView (live graph backup word : List OriginalScheduledJobSymbol) :
    Function.update (originalScheduledJobTapes live graph backup) 92 word = originalScheduledJobTapes live word backup := by
  unfold originalScheduledJobTapes
  rw [Function.update_comm (by decide : (0 : Fin 94) ≠ 92),Function.update_idem]

private theorem originalScheduledJobSetBackup (live graph backup word : List OriginalScheduledJobSymbol) :
    Function.update (originalScheduledJobTapes live graph backup) 93 word = originalScheduledJobTapes live graph word := by
  unfold originalScheduledJobTapes
  rw [Function.update_comm (by decide : (0 : Fin 94) ≠ 93),Function.update_comm (by decide : (92 : Fin 94) ≠ 93),
    Function.update_idem]

private def originalScheduledJobScanRun (h : ℕ) (word graph backup : List OriginalScheduledJobSymbol) :
    OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .scan) word graph backup)
      (originalScheduledJobCfg h (some .restore) [] ((word.filterMap originalScheduledJobReadGraph).reverse++graph)
        (word.reverse++backup)) (word.length+1) := by
  induction word generalizing graph backup with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.filterMap_nil,List.reverse_nil,List.nil_append]
    apply originalScheduledJobTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some OriginalScheduledJobLabel.restore) originalScheduledJobInitial)
    exact originalScheduledJobSetLive [] graph backup []
  | cons token word ih =>
    have tickRaw (nextGraph : List OriginalScheduledJobSymbol)
        (values : nextGraph = (originalScheduledJobReadGraph token).toList++graph) :
        OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .scan) (token::word) graph backup)
          (originalScheduledJobCfg h (some .scan) word nextGraph (token::backup)) 1 := by
      rw [values]
      apply originalScheduledJobTick
      change some (TM2.stepAux (originalScheduledJobProgram h .scan) originalScheduledJobInitial
        (originalScheduledJobTapes (token::word) graph backup)) = _
      simp only [originalScheduledJobProgram,TM2.stepAux,originalScheduledJobReadLive,List.head?_cons,List.tail_cons,
        originalScheduledJobRegister,Option.isSome_some,Bool.cond_true,Option.getD_some,originalScheduledJobSetLive,
        originalScheduledJobReadBackup,originalScheduledJobSetBackup,originalScheduledJobSeenGraph,Option.bind_some]
      cases originalScheduledJobReadGraph token with
      | none => rfl
      | some piece =>
        simp only [Option.isSome_some,Bool.cond_true,Option.getD_some,originalScheduledJobReadView,
          originalScheduledJobSetView,Option.toList_some,List.singleton_append]
        rfl
    let nextGraph := (originalScheduledJobReadGraph token).toList++graph
    have tick := tickRaw nextGraph rfl
    have run := originalScheduledJobThen tick (ih nextGraph (token::backup))
    have view : ((token::word).filterMap originalScheduledJobReadGraph).reverse++graph =
        (word.filterMap originalScheduledJobReadGraph).reverse++nextGraph := by
      cases found : originalScheduledJobReadGraph token <;> simp [nextGraph,found,List.append_assoc]
    rw [view]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using run

private def originalScheduledJobRestoreRun (h : ℕ) (word graph : List OriginalScheduledJobSymbol) :
    OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .restore) [] graph word.reverse)
      (originalScheduledJobCfg h (some originalScheduledJobChoiceEntry) word graph []) (word.length+1) := by
  let tapes := originalScheduledJobTapes [] graph word.reverse
  have run := originalScheduledJobRestore.runAll (host := originalScheduledJobProgram h) rfl word.reverse tapes
    (originalScheduledJobReadBackup [] graph word.reverse) rfl
  have after : originalScheduledJobRestore.afterTapes word.reverse [] tapes = originalScheduledJobTapes word graph [] := by
    change Function.update (Function.update tapes 0 ([]++word.reverse.reverse++[])) 93 [] = _
    simp only [tapes,List.nil_append,List.append_nil,List.reverse_reverse,originalScheduledJobSetLive,originalScheduledJobSetBackup]
  rw [after,List.length_reverse] at run
  exact run

private def originalScheduledJobFrame (h : ℕ) (reply word : List OriginalScheduledJobSymbol) :
    OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .separate) reply word.reverse [])
      (originalScheduledJobCfg h (some originalScheduledJobDispatchEntry) (word++originalScheduledJobBoundary::reply) [] [])
      (word.length+2) := by
  let delimited := originalScheduledJobBoundary::reply
  have divider : OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .separate) reply word.reverse [])
      (originalScheduledJobCfg h (some .feedGraph) delimited word.reverse []) 1 := by
    apply originalScheduledJobTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some OriginalScheduledJobLabel.feedGraph) originalScheduledJobInitial)
    rw [originalScheduledJobReadLive,originalScheduledJobSetLive]
  let tapes := originalScheduledJobTapes delimited word.reverse []
  have transfer := originalScheduledJobFeed.runAll (host := originalScheduledJobProgram h) rfl word.reverse tapes
    (originalScheduledJobReadView delimited word.reverse []) rfl
  have transferred : originalScheduledJobFeed.afterTapes word.reverse [] tapes =
      originalScheduledJobTapes (word++delimited) [] [] := by
    change Function.update (Function.update tapes 0 ([]++word.reverse.reverse++delimited)) 92 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,originalScheduledJobSetLive,originalScheduledJobSetView]
  rw [transferred,List.length_reverse] at transfer
  have feed : OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .feedGraph) delimited word.reverse [])
      (originalScheduledJobCfg h (some originalScheduledJobDispatchEntry) (word++delimited) [] []) (word.length+1) := transfer
  have run := originalScheduledJobThen divider feed
  simpa only [delimited,show 1+(word.length+1) = word.length+2 by omega] using run

private noncomputable def originalScheduledJobChoiceRun (h : ℕ) {input reply : List OriginalScheduledJobChoice} {time : ℕ}
    (native : TM2OutputsInTime (OriginalScheduledJobChooser h) input (some reply) time) (graph : List OriginalScheduledJobSymbol) :
    OriginalScheduledJobRun (h := h)
      (originalScheduledJobCfg h (some originalScheduledJobChoiceEntry) (input.map originalScheduledJobChoiceWire) graph [])
      (originalScheduledJobCfg h (some .separate) (reply.map originalScheduledJobChoiceWire) graph []) time := by
  let extra : Fin 94 → List OriginalScheduledJobSymbol := Function.update (fun _ => []) 92 graph
  have vacant (slot : Fin 92) : extra (originalScheduledJobChoiceSlots slot) = [] := by
    apply Function.update_of_ne
    intro same
    have val : slot.val = 92 := congrArg Fin.val same
    omega
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton originalScheduledJobChoiceSlots originalScheduledJobChoiceTag .separate extra vacant
    (initList (OriginalScheduledJobChooser h) input) 0 input originalScheduledJobChoiceEntry originalScheduledJobInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton originalScheduledJobChoiceSlots originalScheduledJobChoiceTag .separate extra vacant
    (haltList (OriginalScheduledJobChooser h) reply) 0 reply .separate originalScheduledJobInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalScheduledJobChoiceSlots originalScheduledJobChoiceTag .separate extra
    (base := (OriginalScheduledJobChooser h).m) (host := originalScheduledJobProgram h) (fun _ => rfl) native
  rw [begin,finish] at run
  have tapes (word : List OriginalScheduledJobChoice) :
      Function.update extra (originalScheduledJobChoiceSlots 0) (word.map originalScheduledJobChoiceTag.writeSymbol) =
        originalScheduledJobTapes (word.map originalScheduledJobChoiceWire) graph [] := by
    rw [originalScheduledJobTapes,Function.update_eq_self]
    rfl
  rw [tapes,tapes] at run
  exact run

private noncomputable def originalScheduledJobDispatchRun (h : ℕ) {input output : List OriginalScheduledJobSymbol} {time : ℕ}
    (native : TM2OutputsInTime OriginalScheduledJobDispatch input (some output) time) :
    OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some originalScheduledJobDispatchEntry) input [] [])
      (originalScheduledJobCfg h none output [] []) (time+1) := by
  let extra : Fin 94 → List OriginalScheduledJobSymbol := fun _ => []
  have vacant (slot : Fin 37) : extra (originalScheduledJobDispatchSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_singleton originalScheduledJobDispatchSlots originalScheduledJobDispatchTag .finish extra vacant rfl
    (initList OriginalScheduledJobDispatch input) 0 input originalScheduledJobDispatchEntry originalScheduledJobInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton originalScheduledJobDispatchSlots originalScheduledJobDispatchTag .finish extra vacant rfl
    (haltList OriginalScheduledJobDispatch output) 0 output .finish originalScheduledJobInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalScheduledJobDispatchSlots originalScheduledJobDispatchTag .finish extra
    (base := OriginalScheduledJobDispatch.m) (host := originalScheduledJobProgram h) (fun _ => rfl) native
  rw [begin,finish] at run
  have tapes (word : List OriginalScheduledJobSymbol) :
      Function.update extra (originalScheduledJobDispatchSlots 0) word = originalScheduledJobTapes word [] [] := by
    rw [originalScheduledJobTapes,Function.update_eq_self,Function.update_eq_self]
    rfl
  rw [tapes,tapes] at run
  have finishTick : OriginalScheduledJobRun (h := h) (originalScheduledJobCfg h (some .finish) output [] [])
      (originalScheduledJobCfg h none output [] []) 1 := originalScheduledJobTick (h := h) rfl
  exact originalScheduledJobThen run finishTick

private theorem originalScheduledJobSingleton (h : ℕ) (label : Option OriginalScheduledJobLabel) (word : List OriginalScheduledJobSymbol) :
    originalScheduledJobCfg h label word [] [] =
      ⟨label,originalScheduledJobInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label originalScheduledJobInitial)
  rw [originalScheduledJobTapes,Function.update_eq_self,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 94 => []) 0 word slot

private theorem originalScheduledJobClock_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def originalScheduledJobDispatchBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+steinerUnaryForestRawScheduledTierFrameSize h+Polynomial.C 2

/-- Copying the original input and its graph adds linear work to the two original workers. -/
noncomputable def steinerUnaryForestOriginalScheduledJobClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestScheduledJobChoiceClock h+
    steinerUnaryForestScheduledJobDispatchClock.comp (originalScheduledJobDispatchBound h)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 5

private noncomputable def originalScheduledJobCompose (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (stream : SteinerForestRoundingJobStream) (reply : List OriginalScheduledJobChoice)
    (result : List OriginalScheduledJobSymbol)
    (chosen : let raw := encodeSteinerForestScheduledJobChoice h graph arrivals tape stream
      TM2OutputsInTime (OriginalScheduledJobChooser h) raw (some reply)
        ((steinerUnaryForestScheduledJobChoiceClock h).eval raw.length))
    (fit : reply.length ≤
      (steinerUnaryForestRawScheduledTierFrameSize h).eval (encodeSteinerForestScheduledJobChoice h graph arrivals tape stream).length+1)
    (dispatch : let ready := encodeSteinerForestScheduledJobDispatch graph reply
      TM2OutputsInTime OriginalScheduledJobDispatch ready (some result) (steinerUnaryForestScheduledJobDispatchClock.eval ready.length)) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream
    TM2OutputsInTime (OriginalScheduledJobHost h) raw (some result) ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) := by
  let choice := encodeSteinerForestScheduledJobChoice h graph arrivals tape stream
  let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream
  let view := (encodeSteinerUnaryGraphHopCodes graph).map originalScheduledJobGraphWire
  let prepared := encodeSteinerForestScheduledJobDispatch graph reply
  have frame : view++originalScheduledJobBoundary::reply.map originalScheduledJobChoiceWire = prepared := rfl
  have scan := originalScheduledJobScanRun h raw [] []
  rw [steinerForestOriginalScheduledJob_graphWord h graph arrivals tape stream,List.append_nil,List.append_nil] at scan
  have restore := originalScheduledJobRestoreRun h raw view.reverse
  have checked := originalScheduledJobChoiceRun h chosen view.reverse
  have prepare := originalScheduledJobFrame h (reply.map originalScheduledJobChoiceWire) view
  rw [frame] at prepare
  have expand := originalScheduledJobDispatchRun h dispatch
  have run := originalScheduledJobThen (originalScheduledJobThen (originalScheduledJobThen (originalScheduledJobThen scan restore)
    checked) prepare) expand
  rw [originalScheduledJobSingleton,originalScheduledJobSingleton] at run
  have same : choice.length = raw.length := (List.length_map ..).symm
  have viewFit : view.length ≤ raw.length := by
    change ((encodeSteinerUnaryGraphHopCodes graph).map originalScheduledJobGraphWire).length ≤ raw.length
    rw [← steinerForestOriginalScheduledJob_graphWord h graph arrivals tape stream]
    exact List.length_filterMap_le _ _
  have prefixSize : prepared.length = view.length+reply.length+1 := by
    rw [← frame]
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have prefixFit : prepared.length ≤ (originalScheduledJobDispatchBound h).eval raw.length := by
    rw [← same] at *
    simp only [originalScheduledJobDispatchBound,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X]
    change reply.length ≤ (steinerUnaryForestRawScheduledTierFrameSize h).eval choice.length+1 at fit
    omega
  have budget := originalScheduledJobClock_mono steinerUnaryForestScheduledJobDispatchClock prefixFit
  change steinerUnaryForestScheduledJobDispatchClock.eval prepared.length ≤
    steinerUnaryForestScheduledJobDispatchClock.eval ((originalScheduledJobDispatchBound h).eval raw.length) at budget
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change raw.length+1+(raw.length+1)+(steinerUnaryForestScheduledJobChoiceClock h).eval choice.length+(view.length+2)+
    (steinerUnaryForestScheduledJobDispatchClock.eval prepared.length+1) ≤ (steinerUnaryForestOriginalScheduledJobClock h).eval raw.length
  rw [same]
  simp only [steinerUnaryForestOriginalScheduledJobClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X]
  omega

/-- An empty original schedule performs no leg expansion and returns its dedicated marker. -/
noncomputable def steinerUnaryForestOriginalScheduledJobMachine_run_finished (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,[]⟩
    TM2OutputsInTime (OriginalScheduledJobHost h) raw (some [Sum.inr (Sum.inr (Sum.inl (some .finished)))])
      ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) :=
  originalScheduledJobCompose h graph arrivals tape ⟨n,[]⟩ [Sum.inl (some .finished)] _
    (steinerUnaryForestScheduledJobChoiceMachine_run_finished h graph arrivals tape) (by simp)
    (steinerUnaryForestScheduledJobDispatchMachine_run_finished graph)

/-- The exact native original job consumes its own graph, arrivals, fair tape and original schedule. -/
noncomputable def steinerUnaryForestOriginalScheduledJobMachine_run_original (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (kind : SteinerForestScheduledTierOutcome)
    (known : let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
      let reply := steinerForestScheduledTierOriginalReply h graph tape job member
      let output := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
      steinerForestScheduledTierOutcome output.head? = some kind) (isJob : kind ≠ .finished) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,job::rest⟩
    TM2OutputsInTime (OriginalScheduledJobHost h) raw (some (steinerForestScheduledJobDispatchAnswer h graph job member rest kind))
      ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) :=
  originalScheduledJobCompose h graph arrivals tape ⟨n,job::rest⟩ _ _
    (steinerUnaryForestScheduledJobChoiceMachine_run_original h graph arrivals tape job member rest kind known isJob)
    (Nat.le_succ_of_le (steinerForestScheduledJobChoiceAnswer_length_le h graph arrivals tape job member rest kind))
    (steinerUnaryForestScheduledJobDispatchMachine_run_original h graph job member rest kind isJob)

private noncomputable def originalScheduledJobDecode {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (bits : List Bool) :=
  decodeCompleteSteinerSeed graph.toFinset h
    (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
    (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) bits

/-- On a full decode the status is the original mathematical job decision. Short sampling and short decoding stay distinct. -/
noncomputable def steinerForestOriginalScheduledJobOutcome {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) :
    SteinerForestScheduledTierOutcome :=
  let budget := steinerBitBudget graph.toFinset h
  if tape.length < budget then .sampleShort
  else (originalScheduledJobDecode h graph (tape.take budget)).elim .decodeShort
    (fun decoded => .decided (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals decoded.1.1 job member).isSome)

private theorem originalScheduledJobSelectedHistory (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (arrivals : List (Fin n × Fin n)) (samples : EarlyRoundSample G h) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G)
    (selected : (steinerForestOriginalRoundingJobDecision h G arrivals samples job member).isSome = true) :
    (steinerForestScheduledTierCoordinates h G job member).labels ≠ [] := by
  classical
  let data := steinerForestOriginalRoundingJobData h G job member
  let node := heightForestHistory data.2.2
  let root := heightForestRoot data.2.2
  let side := heightForestSide data.2.2
  let sample := samples data.1 root data.2.1
  change (if node.val ≠ [] ∧ sample.1.val < 2^data.2.1.val ∧ forestLegSelected G (forestFractionalRun G h arrivals).1
      (forestScale G h) root data.2.1 sample side node then some (heightForestLegArc root side node) else none).isSome = true at selected
  split at selected
  next chosen =>
    intro empty
    exact chosen.1 (List.map_eq_nil_iff.mp empty)
  next unchosen =>
    simp at selected

private noncomputable def originalScheduledJobDecodedRun (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) {decoded} (success : originalScheduledJobDecode h graph (List.ofFn seed) = some decoded) :
    let chosen := (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals decoded.1.1 job member).isSome
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals (List.ofFn seed++unread) ⟨n,job::rest⟩
    TM2OutputsInTime (OriginalScheduledJobHost h) raw
      (some (steinerForestScheduledJobDispatchAnswer h graph job member rest (.decided chosen)))
      ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) := by
  intro selected raw
  let tape := List.ofFn seed++unread
  let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
  let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
  let kind : SteinerForestScheduledTierOutcome := .decided selected
  let reply := steinerForestScheduledJobChoiceAnswer h kind coords stream
  have unchanged : (selected && !coords.labels.isEmpty) = selected := by
    cases passed : selected with
    | false => rfl
    | true =>
      have nonempty := originalScheduledJobSelectedHistory h graph.toFinset arrivals decoded.1.1 job member passed
      cases labelWord : coords.labels with
      | nil => exact (nonempty labelWord).elim
      | cons label tail => rfl
  have correct : steinerForestScheduledJobChoice kind (!coords.labels.isEmpty) = kind := by
    change SteinerForestScheduledTierOutcome.decided (selected && !coords.labels.isEmpty) = .decided selected
    rw [unchanged]
  have first := steinerUnaryForestScheduledJobChoiceMachine_run_decoded h graph arrivals seed unread job member rest success
  have prepared : TM2OutputsInTime (OriginalScheduledJobChooser h) (encodeSteinerForestScheduledJobChoice h graph arrivals tape stream)
      (some reply) ((steinerUnaryForestScheduledJobChoiceClock h).eval (encodeSteinerForestScheduledJobChoice h graph arrivals tape stream).length) := by
    unfold reply steinerForestScheduledJobChoiceAnswer
    rw [correct]
    exact first
  have isJob : kind ≠ .finished := by
    change SteinerForestScheduledTierOutcome.decided selected ≠ .finished
    intro wrong
    cases wrong
  have last := steinerUnaryForestScheduledJobDispatchMachine_run_original h graph job member rest kind isJob
  exact originalScheduledJobCompose h graph arrivals tape stream reply _ prepared
    (Nat.le_succ_of_le (steinerForestScheduledJobChoiceAnswer_length_le h graph arrivals tape job member rest kind)) last

/-- For every finite fair tape, the complete job dispatch agrees with the source decision or its exact exhaustion case. -/
noncomputable def steinerUnaryForestOriginalScheduledJobMachine_run (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,job::rest⟩
    let kind := steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member
    TM2OutputsInTime (OriginalScheduledJobHost h) raw (some (steinerForestScheduledJobDispatchAnswer h graph job member rest kind))
      ((steinerUnaryForestOriginalScheduledJobClock h).eval raw.length) := by
  dsimp only
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · rw [show steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member = .sampleShort from
      ite_eq_left short]
    exact steinerUnaryForestOriginalScheduledJobMachine_run_original h graph arrivals tape job member rest .sampleShort
      (steinerForestScheduledTierOutcome_sampleShort h graph arrivals tape job member rest short) (by decide)
  · let budget := steinerBitBudget graph.toFinset h
    let used := tape.take budget
    have enough : budget ≤ tape.length := Nat.le_of_not_gt short
    have size : used.length = budget := by simp [used,Nat.min_eq_left enough]
    let seed (i : Fin budget) : Bool := used.get (Fin.cast size.symm i)
    have measured : List.ofFn seed = used := by
      apply List.ext_getElem
      · simp [size]
      · intro i _ _
        simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
    let unread := tape.drop budget
    have splitTape : List.ofFn seed++unread = tape := by rw [measured]; exact List.take_append_drop budget tape
    cases decoded : originalScheduledJobDecode h graph used with
    | none =>
      have value : steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member = .decodeShort := by
        have tag : originalScheduledJobDecode h graph (tape.take (steinerBitBudget graph.toFinset h)) = none := decoded
        simp only [steinerForestOriginalScheduledJobOutcome,ite_eq_right short,tag,Option.elim]
      rw [value]
      have failed : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = none := by
        let early := finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl
        rw [measured,← steinerGraphSeedFieldsOfTape_source h graph early (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset)]
        change (originalScheduledJobDecode h graph used).map _ = none
        rw [decoded]
        rfl
      rw [← splitTape]
      exact steinerUnaryForestOriginalScheduledJobMachine_run_original h graph arrivals (List.ofFn seed++unread)
        job member rest .decodeShort
        (steinerForestScheduledTierOutcome_decodeShort h graph arrivals seed unread job member rest failed) (by decide)
    | some value =>
      have outcome : steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member =
          .decided (steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals value.1.1 job member).isSome := by
        have tag : originalScheduledJobDecode h graph (tape.take (steinerBitBudget graph.toFinset h)) = some value := decoded
        simp only [steinerForestOriginalScheduledJobOutcome,ite_eq_right short,tag,Option.elim]
      have success : originalScheduledJobDecode h graph (List.ofFn seed) = some value := by rw [measured,decoded]
      rw [outcome,← splitTape]
      exact originalScheduledJobDecodedRun h graph arrivals seed unread job member rest success

/-- The original job's complete output has polynomial length at fixed forest height. -/
noncomputable def steinerUnaryForestOriginalScheduledJobSize (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (OriginalScheduledJobHost h))*steinerUnaryForestOriginalScheduledJobClock h

theorem steinerForestOriginalScheduledJobAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset)
    (rest : List SteinerForestRoundingJob) :
    let raw := encodeSteinerForestOriginalScheduledJob h graph arrivals tape ⟨n,job::rest⟩
    let kind := steinerForestOriginalScheduledJobOutcome h graph arrivals tape job member
    (steinerForestScheduledJobDispatchAnswer h graph job member rest kind).length ≤
      (steinerUnaryForestOriginalScheduledJobSize h).eval raw.length := by
  simpa only [steinerUnaryForestOriginalScheduledJobSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le (OriginalScheduledJobHost h)
      (steinerUnaryForestOriginalScheduledJobMachine_run h graph arrivals tape job member rest)

private def originalScheduledJobUntagGraph : OriginalScheduledJobSymbol → Option SteinerUnaryCappedRowsSymbol
  | .inr (.inl (.inr (.inr atom))) => some atom
  | _ => none

/-- Recover graph atoms in the untagged alphabet of the native schedule generator. -/
def steinerForestOriginalScheduledJobGraphAtom (symbol : SteinerForestScheduledLegEndpointSymbol) :
    Option SteinerUnaryCappedRowsSymbol :=
  (originalScheduledJobReadGraph symbol).bind originalScheduledJobUntagGraph

/-- The original context exposes the complete raw input for graph-derived scheduling. -/
theorem steinerForestOriginalScheduledJob_graphAtoms {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) (stream : SteinerForestRoundingJobStream) :
    (encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream).filterMap steinerForestOriginalScheduledJobGraphAtom =
      encodeSteinerUnaryGraphHopCodes graph := by
  change (encodeSteinerForestOriginalScheduledJob h graph arrivals tape stream).filterMap
    (fun symbol => (originalScheduledJobReadGraph symbol).bind originalScheduledJobUntagGraph) = _
  rw [← List.filterMap_filterMap,steinerForestOriginalScheduledJob_graphWord,List.filterMap_map]
  change (encodeSteinerUnaryGraphHopCodes graph).filterMap some = _
  rw [List.filterMap_some]

end OnlineReachabilityPreservers
