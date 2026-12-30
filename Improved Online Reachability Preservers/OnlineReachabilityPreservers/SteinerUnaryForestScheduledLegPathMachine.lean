import OnlineReachabilityPreservers.SteinerUnaryForestScheduledLegEndpointsMachine

/-! Execute the exact original route from a selected leg and canonical graph words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ScheduledLegPathSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ScheduledLegPathEndpoint := steinerUnaryForestScheduledLegEndpointsMachine
private abbrev ScheduledLegPathRoute := steinerUnaryGraphShortestPathMachine
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype ScheduledLegPathSymbol := ScheduledLegPathEndpoint.Γk₀Fin
private instance : Fintype ScheduledLegPathEndpoint.Λ := ScheduledLegPathEndpoint.ΛFin
private instance : Fintype ScheduledLegPathEndpoint.σ := ScheduledLegPathEndpoint.σFin
private instance : Fintype ScheduledLegPathRoute.Λ := ScheduledLegPathRoute.ΛFin
private instance : Fintype ScheduledLegPathRoute.σ := ScheduledLegPathRoute.σFin

private def scheduledLegPathRouteWire (token : SteinerGraphSeedStartSymbol) : ScheduledLegPathSymbol := Sum.inr (Sum.inl token)
private def scheduledLegPathJobWire (token : SteinerForestScheduledJobChoiceSymbol) : ScheduledLegPathSymbol := Sum.inr (Sum.inr token)
private def scheduledLegPathBoundary : ScheduledLegPathSymbol := Sum.inl ()
private def scheduledLegPathRowsWire (token : SteinerUnaryCappedRowsSymbol) : ScheduledLegPathSymbol :=
  scheduledLegPathRouteWire (Sum.inr (Sum.inr token))

/-- Keep the graph header and canonical arc rows available to the selected leg. -/
def steinerForestScheduledLegPathGraphWord {n : ℕ} (graph : List (Fin n × Fin n)) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)).map scheduledLegPathRowsWire

/-- The selected original leg and its continuation follow a canonical graph frame. -/
def encodeSteinerForestScheduledLegPath {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (later : List SteinerForestScheduledJobChoiceSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  steinerForestScheduledLegPathGraphWord graph++scheduledLegPathBoundary::encodeSteinerForestScheduledLegEndpointInput coords later

/-- The exact original route is followed by the untouched remaining job stream. -/
def steinerForestScheduledLegPathAnswer {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n)
    (later : List SteinerForestScheduledJobChoiceSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryScoredPathAnswer ((routePath graph.toFinset source target).map (List.map steinerUnaryArcValues))).map scheduledLegPathRouteWire++
    scheduledLegPathBoundary::later.map scheduledLegPathJobWire

private inductive ScheduledLegPathMove where
  | saveGraph | feedGraph | saveKeys | feedKeys | savePath | emitPath
  deriving DecidableEq

private instance : Fintype ScheduledLegPathMove where
  elems := {.saveGraph,.feedGraph,.saveKeys,.feedKeys,.savePath,.emitPath}
  complete move := by cases move <;> decide

private inductive ScheduledLegPathLabel where
  | move (phase : ScheduledLegPathMove)
  | endpoint (label : ScheduledLegPathEndpoint.Λ)
  | path (label : ScheduledLegPathRoute.Λ)
  | separate
  deriving Fintype

private abbrev ScheduledLegPathRegister := Option ScheduledLegPathSymbol × ScheduledLegPathEndpoint.σ × ScheduledLegPathRoute.σ
private abbrev ScheduledLegPathCode := StackMachineTag.Program (Fin 34) ScheduledLegPathSymbol ScheduledLegPathLabel ScheduledLegPathRegister

private def scheduledLegPathRegister (seen : Option ScheduledLegPathSymbol) : ScheduledLegPathRegister :=
  (seen,ScheduledLegPathEndpoint.initialState,ScheduledLegPathRoute.initialState)
private def scheduledLegPathInitial := scheduledLegPathRegister none
private def scheduledLegPathEndpointEntry : ScheduledLegPathLabel := .endpoint ScheduledLegPathEndpoint.main
private def scheduledLegPathRouteEntry : ScheduledLegPathLabel := .path ScheduledLegPathRoute.main
private def scheduledLegPathEndpointSlots : Fin 5 ↪ Fin 34 := Fin.castLEEmb (by decide)
private def scheduledLegPathRouteSlots : Fin 32 ↪ Fin 34 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 34) 32).toEmbedding

private def scheduledLegPathEndpointTag : StackMachineTag ScheduledLegPathSymbol ScheduledLegPathSymbol ScheduledLegPathEndpoint.Λ
    ScheduledLegPathLabel ScheduledLegPathEndpoint.σ ScheduledLegPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ScheduledLegPathRoute.initialState)
  readRegister r := r.2.1
  writeLabel := .endpoint
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scheduledLegPathRouteTag : StackMachineTag SteinerGraphSeedStartSymbol ScheduledLegPathSymbol ScheduledLegPathRoute.Λ
    ScheduledLegPathLabel ScheduledLegPathRoute.σ ScheduledLegPathRegister where
  writeSymbol := scheduledLegPathRouteWire
  readSymbol
    | .inr (.inl token) => some token
    | _ => none
  writeRegister r := (none,ScheduledLegPathEndpoint.initialState,r)
  readRegister r := r.2.2
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scheduledLegPathMove (source destination : Fin 34) (apart : source ≠ destination) (stop : Option ScheduledLegPathSymbol)
    (phase : ScheduledLegPathMove) (next : Option ScheduledLegPathLabel) :
    StackPrefixMove (Fin 34) ScheduledLegPathSymbol ScheduledLegPathLabel ScheduledLegPathRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := .move phase
  after := next
  initial := scheduledLegPathInitial
  record := scheduledLegPathRegister
  read := Prod.fst
  read_record _ := rfl

private def scheduledLegPathTransfer : ScheduledLegPathMove → StackPrefixMove (Fin 34) ScheduledLegPathSymbol ScheduledLegPathLabel ScheduledLegPathRegister
  | .saveGraph => scheduledLegPathMove 0 33 (by decide) (some scheduledLegPathBoundary) .saveGraph (some (.move .feedGraph))
  | .feedGraph => scheduledLegPathMove 33 5 (by decide) none .feedGraph (some scheduledLegPathEndpointEntry)
  | .saveKeys => scheduledLegPathMove 0 33 (by decide) (some scheduledLegPathBoundary) .saveKeys (some (.move .feedKeys))
  | .feedKeys => scheduledLegPathMove 33 5 (by decide) none .feedKeys (some scheduledLegPathRouteEntry)
  | .savePath => scheduledLegPathMove 32 33 (by decide) none .savePath (some (.move .emitPath))
  | .emitPath => scheduledLegPathMove 33 0 (by decide) none .emitPath none

private def scheduledLegPathProgram : ScheduledLegPathLabel → ScheduledLegPathCode
  | .move phase => (scheduledLegPathTransfer phase).code
  | .endpoint label => StackIndexEmbedding.statement scheduledLegPathEndpointSlots
      (scheduledLegPathEndpointTag.returningStatement (.move .saveKeys) (ScheduledLegPathEndpoint.m label))
  | .path label => StackIndexEmbedding.statement scheduledLegPathRouteSlots
      (scheduledLegPathRouteTag.returningStatement .separate (ScheduledLegPathRoute.m label))
  | .separate => push 0 (fun _ => scheduledLegPathBoundary)
      (load (fun _ => scheduledLegPathInitial) (goto fun _ => .move .savePath))

/-- Mount the native route worker while keeping the raw later job stream on a separate tape. -/
abbrev steinerUnaryForestScheduledLegPathMachine : FinTM2 where
  K := Fin 34
  k₀ := 0
  k₁ := 0
  Γ _ := ScheduledLegPathSymbol
  Λ := ScheduledLegPathLabel
  σ := ScheduledLegPathRegister
  m := scheduledLegPathProgram
  main := .move .saveGraph
  initialState := scheduledLegPathInitial

private abbrev ScheduledLegPathHost := steinerUnaryForestScheduledLegPathMachine
private def scheduledLegPathTapes (fields : List (Fin 34 × List ScheduledLegPathSymbol)) : Fin 34 → List ScheduledLegPathSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])
private def scheduledLegPathCfg (label : Option ScheduledLegPathLabel) (fields : List (Fin 34 × List ScheduledLegPathSymbol)) : ScheduledLegPathHost.Cfg :=
  ⟨label,scheduledLegPathInitial,scheduledLegPathTapes fields⟩
private abbrev ScheduledLegPathRun (a b : ScheduledLegPathHost.Cfg) (time : ℕ) := EvalsToInTime ScheduledLegPathHost.step a (some b) time
private def scheduledLegPathThen {a b c : ScheduledLegPathHost.Cfg} {x y : ℕ}
    (first : ScheduledLegPathRun a b x) (second : ScheduledLegPathRun b c y) : ScheduledLegPathRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def scheduledLegPathWhole (phase : ScheduledLegPathMove) (word : List ScheduledLegPathSymbol)
    (a b : List (Fin 34 × List ScheduledLegPathSymbol)) (delimiter : (scheduledLegPathTransfer phase).delimiter = none)
    (input : scheduledLegPathTapes a (scheduledLegPathTransfer phase).source = word)
    (output : (scheduledLegPathTransfer phase).afterTapes word [] (scheduledLegPathTapes a) = scheduledLegPathTapes b) :
    ScheduledLegPathRun (scheduledLegPathCfg (some (.move phase)) a) (scheduledLegPathCfg (scheduledLegPathTransfer phase).after b) (word.length+1) := by
  let part := scheduledLegPathTransfer phase
  have again : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = scheduledLegPathInitial := by cases phase <;> rfl
  have on : scheduledLegPathProgram part.again = part.code := by rw [again]; rfl
  have run := part.runAll (host := scheduledLegPathProgram) on word (scheduledLegPathTapes a) input delimiter
  rw [again,initial,show part.afterTapes word [] _ = _ from output] at run
  exact run

private def scheduledLegPathPrefix (phase : ScheduledLegPathMove) (word rest : List ScheduledLegPathSymbol)
    (a b : List (Fin 34 × List ScheduledLegPathSymbol))
    (delimiter : (scheduledLegPathTransfer phase).delimiter = some scheduledLegPathBoundary)
    (input : scheduledLegPathTapes a (scheduledLegPathTransfer phase).source = word++scheduledLegPathBoundary::rest)
    (output : (scheduledLegPathTransfer phase).afterTapes word (scheduledLegPathBoundary::rest) (scheduledLegPathTapes a) = scheduledLegPathTapes b)
    (valid : ∀ t ∈ word, t ≠ scheduledLegPathBoundary) :
    ScheduledLegPathRun (scheduledLegPathCfg (some (.move phase)) a) (scheduledLegPathCfg (scheduledLegPathTransfer phase).after b) (word.length+1) := by
  let part := scheduledLegPathTransfer phase
  have again : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = scheduledLegPathInitial := by cases phase <;> rfl
  have on : scheduledLegPathProgram part.again = part.code := by rw [again]; rfl
  have allowed (t : ScheduledLegPathSymbol) (mem : t ∈ word) : part.accept (some t) = true := by
    change decide (some t ≠ part.delimiter) = true
    rw [show part.delimiter = _ from delimiter]
    exact decide_eq_true (fun same => valid t mem (Option.some.inj same))
  have stop : part.accept (scheduledLegPathBoundary::rest).head? = false := by
    change decide (some scheduledLegPathBoundary ≠ part.delimiter) = false
    rw [show part.delimiter = _ from delimiter]
    rfl
  have run := part.run (host := scheduledLegPathProgram) on word (scheduledLegPathBoundary::rest) (scheduledLegPathTapes a) input allowed stop
  rw [again,initial,show part.afterTapes word (scheduledLegPathBoundary::rest) _ = _ from output] at run
  exact run

private theorem scheduledLegPathTagged (word : List SteinerGraphSeedStartSymbol) (letter : ScheduledLegPathSymbol)
    (mem : letter ∈ word.map scheduledLegPathRouteWire) : letter ≠ scheduledLegPathBoundary := by
  obtain ⟨token,_,rfl⟩ := List.mem_map.mp mem
  intro same
  cases same

private def scheduledLegPathPrepare (graph : List SteinerGraphSeedStartSymbol) (input : List ScheduledLegPathSymbol) :
    let word := graph.map scheduledLegPathRouteWire
    ScheduledLegPathRun (scheduledLegPathCfg (some (.move .saveGraph)) [(0,word++scheduledLegPathBoundary::input)])
      (scheduledLegPathCfg (some scheduledLegPathEndpointEntry) [(0,input),(5,word)]) (2*graph.length+2) := by
  let word := graph.map scheduledLegPathRouteWire
  let raw := word++scheduledLegPathBoundary::input
  have save := scheduledLegPathPrefix .saveGraph word input [(0,raw)] [(0,input),(33,word.reverse)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(0,raw)]) 33 ([]++word.reverse++[])) 0 input = _
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,
      Function.update_comm (by decide : (33 : Fin 34) ≠ 0),Function.update_idem]) (scheduledLegPathTagged graph)
  have feed := scheduledLegPathWhole .feedGraph word.reverse [(0,input),(33,word.reverse)] [(0,input),(5,word)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(0,input),(33,word.reverse)]) 5 ([]++word.reverse.reverse++[])) 33 [] = _
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,List.reverse_reverse,
      Function.update_comm (by decide : (33 : Fin 34) ≠ 5),Function.update_comm (by decide : (33 : Fin 34) ≠ 0),
      Function.update_comm (by decide : (5 : Fin 34) ≠ 0),Function.update_idem]
    exact Function.update_eq_self 33 _)
  have run := scheduledLegPathThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [word,List.length_reverse,List.length_map]
  omega

private noncomputable def scheduledLegPathEndpointStage (coords : SteinerForestSeedLegCoordinates)
    (later : List SteinerForestScheduledJobChoiceSymbol) (hasHistory : coords.labels ≠ []) (graph : List ScheduledLegPathSymbol) :
    let input := encodeSteinerForestScheduledLegEndpointInput coords later
    let output := steinerForestScheduledLegEndpointAnswer coords later
    ScheduledLegPathRun (scheduledLegPathCfg (some scheduledLegPathEndpointEntry) [(0,input),(5,graph)])
      (scheduledLegPathCfg (some (.move .saveKeys)) [(0,output),(5,graph)]) (4*input.length+15) := by
  let input := encodeSteinerForestScheduledLegEndpointInput coords later
  let output := steinerForestScheduledLegEndpointAnswer coords later
  let extra := scheduledLegPathTapes [(5,graph)]
  have vacant (slot : Fin 5) : extra (scheduledLegPathEndpointSlots slot) = [] := by
    change Function.update (fun _ : Fin 34 => ([] : List ScheduledLegPathSymbol)) 5 graph (scheduledLegPathEndpointSlots slot) = []
    apply Function.update_of_ne
    intro eq
    have index : slot.val = 5 := congrArg Fin.val eq
    have bound := slot.isLt
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton scheduledLegPathEndpointSlots scheduledLegPathEndpointTag (.move .saveKeys) extra vacant rfl
    (initList ScheduledLegPathEndpoint input) 0 input scheduledLegPathEndpointEntry scheduledLegPathInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton scheduledLegPathEndpointSlots scheduledLegPathEndpointTag (.move .saveKeys) extra vacant rfl
    (haltList ScheduledLegPathEndpoint output) 0 output (.move .saveKeys) scheduledLegPathInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run scheduledLegPathEndpointSlots scheduledLegPathEndpointTag (.move .saveKeys) extra
    (base := ScheduledLegPathEndpoint.m) (host := scheduledLegPathProgram) (fun _ => rfl)
    (steinerUnaryForestScheduledLegEndpointsMachine_run coords later hasHistory)
  rw [begin,finish] at run
  exact run

private def scheduledLegPathFeedKeys (keys : List SteinerGraphSeedStartSymbol) (graph later : List ScheduledLegPathSymbol) :
    let word := keys.map scheduledLegPathRouteWire
    ScheduledLegPathRun (scheduledLegPathCfg (some (.move .saveKeys)) [(0,word++scheduledLegPathBoundary::later),(5,graph)])
      (scheduledLegPathCfg (some scheduledLegPathRouteEntry) [(5,word++graph),(0,later)]) (2*keys.length+2) := by
  let word := keys.map scheduledLegPathRouteWire
  let raw := word++scheduledLegPathBoundary::later
  have save := scheduledLegPathPrefix .saveKeys word later [(0,raw),(5,graph)] [(0,later),(33,word.reverse),(5,graph)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(0,raw),(5,graph)]) 33 ([]++word.reverse++[])) 0 later = _
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,
      Function.update_comm (by decide : (33 : Fin 34) ≠ 0),Function.update_idem]) (scheduledLegPathTagged keys)
  have feed := scheduledLegPathWhole .feedKeys word.reverse [(0,later),(33,word.reverse),(5,graph)] [(5,word++graph),(0,later)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(0,later),(33,word.reverse),(5,graph)]) 5 ([]++word.reverse.reverse++graph)) 33 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases worker : slot = 5
    · subst slot; rfl
    by_cases scratch : slot = 33
    · subst slot; rfl
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne worker,Function.update_of_ne scratch])
  have run := scheduledLegPathThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [word,List.length_reverse,List.length_map]
  omega

private noncomputable def scheduledLegPathRouteStage {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (native : TM2OutputsInTime ScheduledLegPathRoute input (some output) time) (later : List ScheduledLegPathSymbol) :
    ScheduledLegPathRun (scheduledLegPathCfg (some scheduledLegPathRouteEntry) [(5,input.map scheduledLegPathRouteWire),(0,later)])
      (scheduledLegPathCfg (some .separate) [(32,output.map scheduledLegPathRouteWire),(0,later)]) time := by
  let extra := scheduledLegPathTapes [(0,later)]
  have vacant (slot : Fin 32) : extra (scheduledLegPathRouteSlots slot) = [] := by
    change Function.update (fun _ : Fin 34 => ([] : List ScheduledLegPathSymbol)) 0 later (scheduledLegPathRouteSlots slot) = []
    apply Function.update_of_ne
    fin_cases slot <;> decide
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledLegPathRouteSlots scheduledLegPathRouteTag .separate extra vacant
    (initList ScheduledLegPathRoute input) 5 input scheduledLegPathRouteEntry scheduledLegPathInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton scheduledLegPathRouteSlots scheduledLegPathRouteTag .separate extra vacant
    (haltList ScheduledLegPathRoute output) 0 output .separate scheduledLegPathInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run scheduledLegPathRouteSlots scheduledLegPathRouteTag .separate extra
    (base := ScheduledLegPathRoute.m) (host := scheduledLegPathProgram) (fun _ => rfl) native
  rw [begin,finish] at run
  exact run

private def scheduledLegPathFinish (path : List SteinerGraphSeedStartSymbol) (later : List ScheduledLegPathSymbol) :
    let word := path.map scheduledLegPathRouteWire
    ScheduledLegPathRun (scheduledLegPathCfg (some .separate) [(32,word),(0,later)])
      (scheduledLegPathCfg none [(0,word++scheduledLegPathBoundary::later)]) (2*path.length+3) := by
  let word := path.map scheduledLegPathRouteWire
  let tail := scheduledLegPathBoundary::later
  have separate : ScheduledLegPathRun (scheduledLegPathCfg (some .separate) [(32,word),(0,later)])
      (scheduledLegPathCfg (some (.move .savePath)) [(32,word),(0,tail)]) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .savePath) : Option ScheduledLegPathLabel) scheduledLegPathInitial)
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_comm (by decide : (32 : Fin 34) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 34) ≠ 32),Function.update_self,Function.update_idem,tail]
  have save := scheduledLegPathWhole .savePath word [(32,word),(0,tail)] [(33,word.reverse),(0,tail)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(32,word),(0,tail)]) 33 ([]++word.reverse++[])) 32 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases worker : slot = 32
    · subst slot; rfl
    by_cases scratch : slot = 33
    · subst slot; rfl
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne worker,Function.update_of_ne scratch])
  have emit := scheduledLegPathWhole .emitPath word.reverse [(33,word.reverse),(0,tail)] [(0,word++tail)] rfl rfl (by
    change Function.update (Function.update (scheduledLegPathTapes [(33,word.reverse),(0,tail)]) 0 ([]++word.reverse.reverse++tail)) 33 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases scratch : slot = 33
    · subst slot; rfl
    simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne scratch])
  have run := scheduledLegPathThen (scheduledLegPathThen separate save) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [word,List.length_reverse,List.length_map]
  omega

private def scheduledLegPathHopWire (token : SteinerUnaryCappedRowsSymbol) : SteinerGraphSeedStartSymbol := Sum.inr (Sum.inr token)
private def scheduledLegPathKeys (source target : ℕ) : List SteinerGraphSeedStartSymbol :=
  (encodeSteinerUnaryRoundPriorVector [target,source]).map scheduledLegPathHopWire
private def scheduledLegPathGraph {n : ℕ} (graph : List (Fin n × Fin n)) : List SteinerGraphSeedStartSymbol :=
  (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)).map scheduledLegPathHopWire

private theorem scheduledLegPathGraphWord_eq {n : ℕ} (graph : List (Fin n × Fin n)) :
    steinerForestScheduledLegPathGraphWord graph = (scheduledLegPathGraph graph).map scheduledLegPathRouteWire := by
  simp only [steinerForestScheduledLegPathGraphWord,scheduledLegPathGraph,List.map_map]
  rfl

private theorem scheduledLegPathEndpoint_eq (coords : SteinerForestSeedLegCoordinates) (later : List SteinerForestScheduledJobChoiceSymbol)
    (source target : ℕ) (ends : steinerForestScheduledLegEndpoints coords = (source,target)) :
    steinerForestScheduledLegEndpointAnswer coords later = (scheduledLegPathKeys source target).map scheduledLegPathRouteWire++
      scheduledLegPathBoundary::later.map scheduledLegPathJobWire := by
  rw [steinerForestScheduledLegEndpointAnswer,ends]
  simp only [scheduledLegPathKeys,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.map_append,
    List.map_replicate,List.map_cons,List.map_map,List.append_nil,List.append_assoc,List.cons_append]
  rfl

private theorem scheduledLegPathRoute_eq {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath (steinerPresentArcQueries graph.toFinset) source target =
      scheduledLegPathKeys source.val target.val++scheduledLegPathGraph graph := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,scheduledLegPathKeys,scheduledLegPathGraph,List.map_append]
  rfl

private theorem scheduledLegPathVertices {n : ℕ} (graph : List (Fin n × Fin n)) : n ≤ (scheduledLegPathGraph graph).length := by
  simp only [scheduledLegPathGraph,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame_length]
  omega

private theorem scheduledLegPathPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

private noncomputable def scheduledLegPathRoutePolynomial := steinerUnaryGraphShortestPathMachine_polytime.time
private noncomputable def scheduledLegPathInputPolynomial : Polynomial ℕ := Polynomial.C 3*Polynomial.X+Polynomial.C 2
private abbrev scheduledLegPathPushBound := steinerFinTM2PushBound ScheduledLegPathRoute

/-- One accepted leg expands in uniform polynomial time in its whole framed input. -/
noncomputable def steinerUnaryForestScheduledLegPathClock : Polynomial ℕ :=
  Polynomial.C 16*Polynomial.X+Polynomial.C 32+
    Polynomial.C (1+2*scheduledLegPathPushBound)*(scheduledLegPathRoutePolynomial.comp scheduledLegPathInputPolynomial)

private theorem scheduledLegPathSingleton (label : Option ScheduledLegPathLabel) (word : List ScheduledLegPathSymbol) :
    scheduledLegPathCfg label [(0,word)] = ⟨label,scheduledLegPathInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label scheduledLegPathInitial)
  funext slot
  by_cases live : slot = 0
  · subst slot; rfl
  · simp only [scheduledLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,ite_eq_right live]

/-- A selected leg and prepared canonical graph produce the original route and the exact untouched later jobs. -/
noncomputable def steinerUnaryForestScheduledLegPathMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (later : List SteinerForestScheduledJobChoiceSymbol) (hasHistory : coords.labels ≠ [])
    (source target : Fin n) (ends : steinerForestScheduledLegEndpoints coords = (source.val,target.val)) :
    let raw := encodeSteinerForestScheduledLegPath graph coords later
    TM2OutputsInTime steinerUnaryForestScheduledLegPathMachine raw (some (steinerForestScheduledLegPathAnswer graph source target later))
      (steinerUnaryForestScheduledLegPathClock.eval raw.length) := by
  let context := scheduledLegPathGraph graph
  let raw := encodeSteinerForestScheduledLegPath graph coords later
  let X := raw.length
  let input := encodeSteinerForestScheduledLegEndpointInput coords later
  let keys := scheduledLegPathKeys source.val target.val
  let schedule := later.map scheduledLegPathJobWire
  let canonical := steinerPresentArcQueries graph.toFinset
  let routeInput := encodeSteinerUnaryGraphShortestPath canonical source target
  let path := encodeSteinerUnaryScoredPathAnswer ((routePath graph.toFinset source target).map (List.map steinerUnaryArcValues))
  have prep := scheduledLegPathPrepare context input
  have endpoint := scheduledLegPathEndpointStage coords later hasHistory (context.map scheduledLegPathRouteWire)
  rw [scheduledLegPathEndpoint_eq coords later source.val target.val ends] at endpoint
  have frame := scheduledLegPathFeedKeys keys (context.map scheduledLegPathRouteWire) schedule
  have routeDecompose : routeInput = keys++context := scheduledLegPathRoute_eq graph source target
  have handoff : keys.map scheduledLegPathRouteWire++context.map scheduledLegPathRouteWire = routeInput.map scheduledLegPathRouteWire := by
    rw [routeDecompose,List.map_append]
  dsimp only at frame
  rw [handoff] at frame
  have native : TM2OutputsInTime ScheduledLegPathRoute routeInput (some path) (scheduledLegPathRoutePolynomial.eval routeInput.length) := by
    rw [show path = steinerUnaryGraphShortestPathAnswer canonical source target from (steinerUnaryGraphShortestPathAnswer_canonical _ _ _).symm]
    have proof := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,canonical,source,target⟩
    change TM2OutputsInTime ScheduledLegPathRoute (routeInput.map id)
      (some ((steinerUnaryGraphShortestPathAnswer canonical source target).map id)) (scheduledLegPathRoutePolynomial.eval routeInput.length) at proof
    simpa only [List.map_id] using proof
  have runPath := scheduledLegPathRouteStage native schedule
  have finish := scheduledLegPathFinish path schedule
  have run := scheduledLegPathThen (scheduledLegPathThen (scheduledLegPathThen (scheduledLegPathThen prep endpoint) frame) runPath) finish
  have rawShape : raw = context.map scheduledLegPathRouteWire++scheduledLegPathBoundary::input := by
    unfold raw encodeSteinerForestScheduledLegPath
    rw [scheduledLegPathGraphWord_eq]
  rw [← rawShape,scheduledLegPathSingleton,scheduledLegPathSingleton] at run
  have rawLength : X = context.length+input.length+1 := by
    change raw.length = _
    rw [rawShape]
    simp only [List.length_append,List.length_map,List.length_cons]
    omega
  have keyLength : keys.length = target.val+source.val+2 := by
    simp only [keys,scheduledLegPathKeys,List.length_map,encodeSteinerUnaryRoundPriorVector_length,List.sum_cons,List.sum_nil,
      Nat.add_zero,List.length_cons,List.length_nil]
  have contextCount : n ≤ context.length := scheduledLegPathVertices graph
  have fits : routeInput.length ≤ 3*X+2 := by
    have shape : routeInput.length = keys.length+context.length := by
      rw [routeDecompose,List.length_append]
    have sourceFits := source.isLt
    have targetFits := target.isLt
    omega
  have work : scheduledLegPathRoutePolynomial.eval routeInput.length ≤ scheduledLegPathRoutePolynomial.eval (3*X+2) :=
    scheduledLegPathPolyMono scheduledLegPathRoutePolynomial fits
  have pathSize := steinerFinTM2OutputLength_le ScheduledLegPathRoute native
  have outFits : path.length ≤ (3*X+2)+scheduledLegPathPushBound*scheduledLegPathRoutePolynomial.eval (3*X+2) :=
    pathSize.trans (Nat.add_le_add fits (Nat.mul_le_mul_left _ work))
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (2*context.length+2)+(4*input.length+15)+(2*keys.length+2)+scheduledLegPathRoutePolynomial.eval routeInput.length+
    (2*path.length+3) ≤ steinerUnaryForestScheduledLegPathClock.eval X
  simp only [steinerUnaryForestScheduledLegPathClock,scheduledLegPathInputPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  have sourceFits := source.isLt
  have targetFits := target.isLt
  omega

/-- On a selected original job, use its typed source and target in the exact native run. -/
noncomputable def steinerUnaryForestScheduledLegPathMachine_run_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (nonempty : (steinerForestScheduledTierCoordinates h graph.toFinset job member).labels ≠ []) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let v := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
    let arc := heightForestLegArc (heightForestRoot v) (heightForestSide v) (heightForestHistory v)
    let source := heightForestLabel arc.1
    let target := heightForestLabel arc.2
    let later := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map (fun token : SteinerForestRoundingJobLegSymbol =>
      (Sum.inr (Sum.inr (Sum.inr token)) : SteinerForestScheduledJobChoiceSymbol))
    let raw := encodeSteinerForestScheduledLegPath graph coords later
    TM2OutputsInTime steinerUnaryForestScheduledLegPathMachine raw (some (steinerForestScheduledLegPathAnswer graph source target later))
      (steinerUnaryForestScheduledLegPathClock.eval raw.length) := by
  intro coords v arc source target later raw
  exact steinerUnaryForestScheduledLegPathMachine_run graph coords later nonempty source target
    (steinerForestScheduledLegEndpoints_original h graph.toFinset job member)

end OnlineReachabilityPreservers
