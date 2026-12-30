import OnlineReachabilityPreservers.SteinerUnaryCanonicalGraphWordMachine
import OnlineReachabilityPreservers.SteinerUnaryForestScheduledLegPathMachine

/-! Expand a chosen forest leg directly from the original graph encoding. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawLegPathSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RawLegPathCanon := steinerUnaryCanonicalGraphWordMachine
private abbrev RawLegPathWorker := steinerUnaryForestScheduledLegPathMachine
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RawLegPathSymbol := RawLegPathWorker.Γk₀Fin
private instance : Fintype RawLegPathCanon.Λ := RawLegPathCanon.ΛFin
private instance : Fintype RawLegPathCanon.σ := RawLegPathCanon.σFin
private instance : Fintype RawLegPathWorker.Λ := RawLegPathWorker.ΛFin
private instance : Fintype RawLegPathWorker.σ := RawLegPathWorker.σFin

private def rawLegPathGraphWire (token : SteinerUnaryCappedRowsSymbol) : RawLegPathSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr token)))
private def rawLegPathBoundary : RawLegPathSymbol := Sum.inl ()

/-- The original graph word precedes the selected original leg reply. -/
def encodeSteinerForestRawScheduledLegPath {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (later : List SteinerForestScheduledJobChoiceSymbol) : List SteinerForestScheduledLegEndpointSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map rawLegPathGraphWire++rawLegPathBoundary::encodeSteinerForestScheduledLegEndpointInput coords later

/-- Native graph normalization gives exactly the graph-word field used by the route stage. -/
theorem steinerForestRawScheduledLegPathCanonicalWord {n : ℕ} (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)).map rawLegPathGraphWire =
      steinerForestScheduledLegPathGraphWord graph := rfl

private inductive RawLegPathMove where
  | saveInput | feedInput | saveGraph | emitGraph
  deriving DecidableEq
private instance : Fintype RawLegPathMove where
  elems := {.saveInput,.feedInput,.saveGraph,.emitGraph}
  complete phase := by cases phase <;> decide

private inductive RawLegPathLabel where
  | move (part : RawLegPathMove)
  | canon (label : RawLegPathCanon.Λ)
  | route (label : RawLegPathWorker.Λ)
  | separate | finish
  deriving Fintype

private abbrev RawLegPathRegister := Option RawLegPathSymbol × RawLegPathCanon.σ × RawLegPathWorker.σ
private abbrev RawLegPathCode := StackMachineTag.Program (Fin 36) RawLegPathSymbol RawLegPathLabel RawLegPathRegister
private def rawLegPathRegister (seen : Option RawLegPathSymbol) : RawLegPathRegister := (seen,RawLegPathCanon.initialState,RawLegPathWorker.initialState)
private def rawLegPathInitial := rawLegPathRegister none
private def rawLegPathCanonEntry : RawLegPathLabel := .canon RawLegPathCanon.main
private def rawLegPathRouteEntry : RawLegPathLabel := .route RawLegPathWorker.main
private def rawLegPathCanonSlots : Fin 12 ↪ Fin 36 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 36) 35).toEmbedding
private def rawLegPathRouteSlots : Fin 34 ↪ Fin 36 := Fin.castLEEmb (by decide)

private def rawLegPathCanonTag : StackMachineTag SteinerUnaryCappedRowsSymbol RawLegPathSymbol RawLegPathCanon.Λ
    RawLegPathLabel RawLegPathCanon.σ RawLegPathRegister where
  writeSymbol := rawLegPathGraphWire
  readSymbol
    | .inr (.inl (.inr (.inr token))) => some token
    | _ => none
  writeRegister r := (none,r,RawLegPathWorker.initialState)
  readRegister r := r.2.1
  writeLabel := .canon
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawLegPathRouteTag : StackMachineTag RawLegPathSymbol RawLegPathSymbol RawLegPathWorker.Λ
    RawLegPathLabel RawLegPathWorker.σ RawLegPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,RawLegPathCanon.initialState,r)
  readRegister r := r.2.2
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawLegPathMove (source destination : Fin 36) (apart : source ≠ destination) (stop : Option RawLegPathSymbol)
    (phase : RawLegPathMove) (next : RawLegPathLabel) :
    StackPrefixMove (Fin 36) RawLegPathSymbol RawLegPathLabel RawLegPathRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := stop
  insert := []
  again := .move phase
  after := some next
  initial := rawLegPathInitial
  record := rawLegPathRegister
  read := Prod.fst
  read_record _ := rfl

private def rawLegPathTransfer : RawLegPathMove → StackPrefixMove (Fin 36) RawLegPathSymbol RawLegPathLabel RawLegPathRegister
  | .saveInput => rawLegPathMove 0 34 (by decide) (some rawLegPathBoundary) .saveInput (.move .feedInput)
  | .feedInput => rawLegPathMove 34 5 (by decide) none .feedInput rawLegPathCanonEntry
  | .saveGraph => rawLegPathMove 35 34 (by decide) none .saveGraph (.move .emitGraph)
  | .emitGraph => rawLegPathMove 34 0 (by decide) none .emitGraph rawLegPathRouteEntry

private def rawLegPathProgram : RawLegPathLabel → RawLegPathCode
  | .move phase => (rawLegPathTransfer phase).code
  | .canon label => StackIndexEmbedding.statement rawLegPathCanonSlots
      (rawLegPathCanonTag.returningStatement .separate (RawLegPathCanon.m label))
  | .route label => StackIndexEmbedding.statement rawLegPathRouteSlots
      (rawLegPathRouteTag.returningStatement .finish (RawLegPathWorker.m label))
  | .separate => push 0 (fun _ => rawLegPathBoundary) (load (fun _ => rawLegPathInitial) (goto fun _ => .move .saveGraph))
  | .finish => halt

/-- Normalize the actual graph, then run the selected leg on its exact normalized word. -/
abbrev steinerUnaryForestRawScheduledLegPathMachine : FinTM2 where
  K := Fin 36
  k₀ := 0
  k₁ := 0
  Γ _ := RawLegPathSymbol
  Λ := RawLegPathLabel
  σ := RawLegPathRegister
  m := rawLegPathProgram
  main := .move .saveInput
  initialState := rawLegPathInitial

private abbrev RawLegPathHost := steinerUnaryForestRawScheduledLegPathMachine
private def rawLegPathTapes (fields : List (Fin 36 × List RawLegPathSymbol)) : Fin 36 → List RawLegPathSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])
private def rawLegPathCfg (label : Option RawLegPathLabel) (fields : List (Fin 36 × List RawLegPathSymbol)) : RawLegPathHost.Cfg :=
  ⟨label,rawLegPathInitial,rawLegPathTapes fields⟩
private abbrev RawLegPathRun (a b : RawLegPathHost.Cfg) (time : ℕ) := EvalsToInTime RawLegPathHost.step a (some b) time
private def rawLegPathThen {a b c : RawLegPathHost.Cfg} {x y : ℕ} (first : RawLegPathRun a b x) (second : RawLegPathRun b c y) : RawLegPathRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def rawLegPathTick {a b : RawLegPathHost.Cfg} (step : RawLegPathHost.step a = some b) : RawLegPathRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def rawLegPathWhole (phase : RawLegPathMove) (word : List RawLegPathSymbol)
    (a b : List (Fin 36 × List RawLegPathSymbol)) (delimiter : (rawLegPathTransfer phase).delimiter = none)
    (input : rawLegPathTapes a (rawLegPathTransfer phase).source = word)
    (output : (rawLegPathTransfer phase).afterTapes word [] (rawLegPathTapes a) = rawLegPathTapes b) :
    RawLegPathRun (rawLegPathCfg (some (.move phase)) a) (rawLegPathCfg (rawLegPathTransfer phase).after b) (word.length+1) := by
  let part := rawLegPathTransfer phase
  have again : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = rawLegPathInitial := by cases phase <;> rfl
  have on : rawLegPathProgram part.again = part.code := by rw [again]; rfl
  have run := part.runAll (host := rawLegPathProgram) on word (rawLegPathTapes a) input delimiter
  rw [again,initial,show part.afterTapes word [] _ = _ from output] at run
  exact run

private def rawLegPathPrepare (graph : List SteinerUnaryCappedRowsSymbol) (selected : List RawLegPathSymbol) :
    let word := graph.map rawLegPathGraphWire
    RawLegPathRun (rawLegPathCfg (some (.move .saveInput)) [(0,word++rawLegPathBoundary::selected)])
      (rawLegPathCfg (some rawLegPathCanonEntry) [(5,word),(0,selected)]) (2*graph.length+2) := by
  let word := graph.map rawLegPathGraphWire
  let raw := word++rawLegPathBoundary::selected
  let part := rawLegPathTransfer .saveInput
  let tapes := rawLegPathTapes [(0,raw)]
  have allowed (token : RawLegPathSymbol) (mem : token ∈ word) : part.accept (some token) = true := by
    obtain ⟨letter,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have save := part.run (host := rawLegPathProgram) rfl word (rawLegPathBoundary::selected) tapes rfl allowed rfl
  have saved : part.afterTapes word (rawLegPathBoundary::selected) tapes = rawLegPathTapes [(0,selected),(34,word.reverse)] := by
    change Function.update (Function.update tapes 34 ([]++word.reverse++[])) 0 selected = _
    simp only [tapes,rawLegPathTapes,List.foldr_cons,List.foldr_nil,List.nil_append,List.append_nil,
      Function.update_comm (by decide : (34 : Fin 36) ≠ 0),Function.update_idem]
  rw [saved] at save
  have feed := rawLegPathWhole .feedInput word.reverse [(0,selected),(34,word.reverse)] [(5,word),(0,selected)] rfl rfl (by
    change Function.update (Function.update (rawLegPathTapes [(0,selected),(34,word.reverse)]) 5 ([]++word.reverse.reverse++[])) 34 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases worker : slot = 5
    · subst slot; rfl
    by_cases scratch : slot = 34
    · subst slot; rfl
    simp only [rawLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne worker,Function.update_of_ne scratch])
  have run := rawLegPathThen save feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [word,List.length_map,List.length_reverse]
  omega

private noncomputable def rawLegPathCanonStage {n : ℕ} (graph : List (Fin n × Fin n)) (selected : List RawLegPathSymbol) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let canonical := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
    RawLegPathRun (rawLegPathCfg (some rawLegPathCanonEntry) [(5,raw.map rawLegPathGraphWire),(0,selected)])
      (rawLegPathCfg (some .separate) [(35,canonical.map rawLegPathGraphWire),(0,selected)]) (steinerUnaryCanonicalGraphWordClock.eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let canonical := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
  let extra := rawLegPathTapes [(0,selected)]
  have vacant (slot : Fin 12) : extra (rawLegPathCanonSlots slot) = [] := by
    change Function.update (fun _ : Fin 36 => ([] : List RawLegPathSymbol)) 0 selected (rawLegPathCanonSlots slot) = []
    apply Function.update_of_ne
    fin_cases slot <;> decide
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton rawLegPathCanonSlots rawLegPathCanonTag .separate extra vacant
    (initList RawLegPathCanon raw) 5 raw rawLegPathCanonEntry rawLegPathInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton rawLegPathCanonSlots rawLegPathCanonTag .separate extra vacant
    (haltList RawLegPathCanon canonical) 0 canonical .separate rawLegPathInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rawLegPathCanonSlots rawLegPathCanonTag .separate extra
    (base := RawLegPathCanon.m) (host := rawLegPathProgram) (fun _ => rfl) (steinerUnaryCanonicalGraphWordMachine_run graph)
  rw [begin,finish] at run
  exact run

private def rawLegPathFrame (canonical : List SteinerUnaryCappedRowsSymbol) (selected : List RawLegPathSymbol) :
    let word := canonical.map rawLegPathGraphWire
    RawLegPathRun (rawLegPathCfg (some .separate) [(35,word),(0,selected)])
      (rawLegPathCfg (some rawLegPathRouteEntry) [(0,word++rawLegPathBoundary::selected)]) (2*canonical.length+3) := by
  let word := canonical.map rawLegPathGraphWire
  let tail := rawLegPathBoundary::selected
  have delimiter : RawLegPathRun (rawLegPathCfg (some .separate) [(35,word),(0,selected)])
      (rawLegPathCfg (some (.move .saveGraph)) [(35,word),(0,tail)]) 1 := by
    refine rawLegPathTick ?_
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (RawLegPathLabel.move .saveGraph)) rawLegPathInitial)
    simp only [rawLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_comm (by decide : (35 : Fin 36) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 36) ≠ 35),Function.update_self,Function.update_idem,tail]
  have save := rawLegPathWhole .saveGraph word [(35,word),(0,tail)] [(34,word.reverse),(0,tail)] rfl rfl (by
    change Function.update (Function.update (rawLegPathTapes [(35,word),(0,tail)]) 34 ([]++word.reverse++[])) 35 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases worker : slot = 35
    · subst slot; rfl
    by_cases scratch : slot = 34
    · subst slot; rfl
    simp only [rawLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne worker,Function.update_of_ne scratch])
  have emit := rawLegPathWhole .emitGraph word.reverse [(34,word.reverse),(0,tail)] [(0,word++tail)] rfl rfl (by
    change Function.update (Function.update (rawLegPathTapes [(34,word.reverse),(0,tail)]) 0 ([]++word.reverse.reverse++tail)) 34 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0
    · subst slot; rfl
    by_cases scratch : slot = 34
    · subst slot; rfl
    simp only [rawLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,Function.update_of_ne scratch])
  have run := rawLegPathThen (rawLegPathThen delimiter save) emit
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [word,List.length_reverse,List.length_map]
  omega

private noncomputable def rawLegPathRouteStage {input output : List RawLegPathSymbol} {time : ℕ}
    (native : TM2OutputsInTime RawLegPathWorker input (some output) time) :
    RawLegPathRun (rawLegPathCfg (some rawLegPathRouteEntry) [(0,input)])
      (rawLegPathCfg none [(0,output)]) (time+1) := by
  let extra := rawLegPathTapes []
  have vacant (slot : Fin 34) : extra (rawLegPathRouteSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_singleton rawLegPathRouteSlots rawLegPathRouteTag .finish extra vacant rfl
    (initList RawLegPathWorker input) 0 input rawLegPathRouteEntry rawLegPathInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton rawLegPathRouteSlots rawLegPathRouteTag .finish extra vacant rfl
    (haltList RawLegPathWorker output) 0 output .finish rawLegPathInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rawLegPathRouteSlots rawLegPathRouteTag .finish extra
    (base := RawLegPathWorker.m) (host := rawLegPathProgram) (fun _ => rfl) native
  rw [begin,finish] at run
  have finishRun : RawLegPathRun (rawLegPathCfg (some .finish) [(0,output)]) (rawLegPathCfg none [(0,output)]) 1 := rawLegPathTick rfl
  exact rawLegPathThen run finishRun

private theorem rawLegPathPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def rawLegPathFrameBound : Polynomial ℕ := Polynomial.C 2*Polynomial.X+Polynomial.C 2*Polynomial.X^3+Polynomial.C 1

/-- The graph normalization and exact selected path both have uniform polynomial bounds. -/
noncomputable def steinerUnaryForestRawScheduledLegPathClock : Polynomial ℕ :=
  steinerUnaryCanonicalGraphWordClock+steinerUnaryForestScheduledLegPathClock.comp rawLegPathFrameBound+
    Polynomial.C 4*Polynomial.X+Polynomial.C 4*Polynomial.X^3+Polynomial.C 6

private theorem rawLegPathSingleton (label : Option RawLegPathLabel) (word : List RawLegPathSymbol) :
    rawLegPathCfg label [(0,word)] = ⟨label,rawLegPathInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label rawLegPathInitial)
  funext slot
  by_cases live : slot = 0
  · subst slot; rfl
  · simp only [rawLegPathTapes,List.foldr_cons,List.foldr_nil,Function.update_of_ne live,ite_eq_right live]

/-- The original graph and a selected original history produce its exact path and the untouched later jobs. -/
noncomputable def steinerUnaryForestRawScheduledLegPathMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (later : List SteinerForestScheduledJobChoiceSymbol) (hasHistory : coords.labels ≠ [])
    (source target : Fin n) (ends : steinerForestScheduledLegEndpoints coords = (source.val,target.val)) :
    let raw := encodeSteinerForestRawScheduledLegPath graph coords later
    TM2OutputsInTime steinerUnaryForestRawScheduledLegPathMachine raw (some (steinerForestScheduledLegPathAnswer graph source target later))
      (steinerUnaryForestRawScheduledLegPathClock.eval raw.length) := by
  let rawGraph := encodeSteinerUnaryGraphHopCodes graph
  let canonical := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
  let selected := encodeSteinerForestScheduledLegEndpointInput coords later
  let raw := encodeSteinerForestRawScheduledLegPath graph coords later
  let ready := encodeSteinerForestScheduledLegPath graph coords later
  let X := raw.length
  have first := rawLegPathPrepare rawGraph selected
  have normalize := rawLegPathCanonStage graph selected
  have prepare := rawLegPathFrame canonical selected
  have handoff : canonical.map rawLegPathGraphWire++rawLegPathBoundary::selected = ready := rfl
  dsimp only at prepare
  rw [handoff] at prepare
  have path := rawLegPathRouteStage (steinerUnaryForestScheduledLegPathMachine_run graph coords later hasHistory source target ends)
  have run := rawLegPathThen (rawLegPathThen (rawLegPathThen first normalize) prepare) path
  rw [rawLegPathSingleton,rawLegPathSingleton] at run
  have rawLength : X = rawGraph.length+selected.length+1 := by
    change (rawGraph.map rawLegPathGraphWire++rawLegPathBoundary::selected).length = _
    simp only [List.length_append,List.length_map,List.length_cons]
    omega
  have rawFits : rawGraph.length ≤ X := by omega
  have canonSize := steinerUnaryCanonicalGraphWord_length_le graph
  change canonical.length ≤ rawGraph.length+2*rawGraph.length^3 at canonSize
  have cubed := Nat.pow_le_pow_left rawFits 3
  have canonFits : canonical.length ≤ X+2*X^3 := by omega
  have readyLength : ready.length = canonical.length+selected.length+1 := by
    rw [← handoff]
    simp only [List.length_append,List.length_map,List.length_cons]
    omega
  have readyFits : ready.length ≤ rawLegPathFrameBound.eval X := by
    simp only [rawLegPathFrameBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have normTime := rawLegPathPolyMono steinerUnaryCanonicalGraphWordClock rawFits
  have pathTime := rawLegPathPolyMono steinerUnaryForestScheduledLegPathClock readyFits
  change steinerUnaryCanonicalGraphWordClock.eval rawGraph.length ≤ steinerUnaryCanonicalGraphWordClock.eval X at normTime
  change steinerUnaryForestScheduledLegPathClock.eval ready.length ≤ steinerUnaryForestScheduledLegPathClock.eval (rawLegPathFrameBound.eval X) at pathTime
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (2*rawGraph.length+2)+steinerUnaryCanonicalGraphWordClock.eval rawGraph.length+(2*canonical.length+3)+
    (steinerUnaryForestScheduledLegPathClock.eval ready.length+1) ≤ steinerUnaryForestRawScheduledLegPathClock.eval X
  simp only [steinerUnaryForestRawScheduledLegPathClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The raw selected reply from the checker is the actual input to original-graph expansion. -/
noncomputable def steinerUnaryForestRawScheduledLegPathMachine_run_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (nonempty : (steinerForestScheduledTierCoordinates h graph.toFinset job member).labels ≠ []) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let v := (steinerForestOriginalRoundingJobData h graph.toFinset job member).2.2
    let arc := heightForestLegArc (heightForestRoot v) (heightForestSide v) (heightForestHistory v)
    let later := (encodeSteinerForestRoundingJobStream ⟨n,rest⟩).map (fun token : SteinerForestRoundingJobLegSymbol =>
      (Sum.inr (Sum.inr (Sum.inr token)) : SteinerForestScheduledJobChoiceSymbol))
    let raw := (encodeSteinerUnaryGraphHopCodes graph).map rawLegPathGraphWire++rawLegPathBoundary::
      (steinerForestScheduledJobChoiceAnswer h (.decided true) coords ⟨n,job::rest⟩).map (fun token => Sum.inr (Sum.inr token))
    TM2OutputsInTime steinerUnaryForestRawScheduledLegPathMachine raw
      (some (steinerForestScheduledLegPathAnswer graph (heightForestLabel arc.1) (heightForestLabel arc.2) later))
      (steinerUnaryForestRawScheduledLegPathClock.eval raw.length) := by
  intro coords v arc later raw
  have inputShape : encodeSteinerForestScheduledLegEndpointInput coords later =
      (steinerForestScheduledJobChoiceAnswer h (.decided true) coords ⟨n,job::rest⟩).map (fun token => Sum.inr (Sum.inr token)) :=
    encodeSteinerForestScheduledLegEndpointInput_original h graph.toFinset job member rest nonempty
  dsimp only [raw]
  rw [← inputShape]
  exact steinerUnaryForestRawScheduledLegPathMachine_run graph coords later nonempty (heightForestLabel arc.1) (heightForestLabel arc.2)
    (steinerForestScheduledLegEndpoints_original h graph.toFinset job member)

end OnlineReachabilityPreservers
