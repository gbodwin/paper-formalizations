import OnlineReachabilityPreservers.SteinerUnaryIntervalVertexQueryMachine
import OnlineReachabilityPreservers.SteinerUnaryLateIntervalRouteMachine

/-! Compute the late routing decision from the original-graph interval queries. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateQuerySymbol := SteinerGraphSeedStartSymbol
private abbrev LateQueryWord := List LateQuerySymbol
private abbrev LateQueryWorker := steinerUnaryIntervalVertexQueryMachine
private abbrev LateQueryRouter := steinerUnaryLateIntervalRouteMachine
private def lateQueryBoundary : LateQuerySymbol := steinerGraphSeedEarlyDivider
private def lateQuerySeparator : LateQuerySymbol := .inl ()
private def lateQueryThreshold (threshold : ℕ) : LateQueryWord :=
  List.replicate threshold (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]

/-- Frame both original-graph queries and the threshold. The suffix can contain arbitrary symbols. -/
def encodeSteinerUnaryLateIntervalQuery {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (samples : List (Fin n)) (threshold : ℕ) (suffix : LateQueryWord) : LateQueryWord :=
  encodeSteinerUnaryIntervalVertices graph demand (List.finRange n) ++ lateQueryBoundary ::
    (encodeSteinerUnaryIntervalVertices graph demand samples ++ lateQueryBoundary ::
      (lateQueryThreshold threshold ++ lateQueryBoundary :: suffix))

private instance : DecidableEq LateQuerySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateQuerySymbol := LateQueryWorker.Γk₀Fin
private instance : Fintype LateQueryWorker.Λ := LateQueryWorker.ΛFin
private instance : Fintype LateQueryWorker.σ := LateQueryWorker.σFin
private instance : Fintype LateQueryRouter.Λ := LateQueryRouter.ΛFin
private instance : Fintype LateQueryRouter.σ := LateQueryRouter.σFin

private inductive LateQueryTransfer where
  | split (sample : Bool)
  | release (sample : Bool)
  | archiveFull
  | splitThreshold
  | archiveSample
  | releaseSample
  | releaseFull
  | releaseThreshold
  deriving Fintype

private inductive LateQueryLabel where
  | transfer (which : LateQueryTransfer)
  | query (sample : Bool) (state : LateQueryWorker.Λ)
  | openSuffix
  | route (state : LateQueryRouter.Λ)
  | finish
  deriving Fintype

private abbrev LateQueryRegister := Option LateQuerySymbol × LateQueryWorker.σ × LateQueryRouter.σ
private def lateQueryInitial : LateQueryRegister := (none, LateQueryWorker.initialState, LateQueryRouter.initialState)
private abbrev LateQueryCode := StackMachineTag.Program (Fin 49) LateQuerySymbol LateQueryLabel LateQueryRegister

private def lateQuerySlots : Fin 46 ↪ Fin 49 := Fin.castLEEmb (by decide)
private def lateQueryRouteSlots : Fin 2 ↪ Fin 49 where
  toFun port := if port = 0 then 48 else 1
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def lateQueryQueryTag (sample : Bool) : StackMachineTag LateQuerySymbol LateQuerySymbol
    LateQueryWorker.Λ LateQueryLabel LateQueryWorker.σ LateQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .query sample
  writeRegister state := (none, state, LateQueryRouter.initialState)
  readRegister := fun state => state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateQueryRouteTag : StackMachineTag LateQuerySymbol LateQuerySymbol
    LateQueryRouter.Λ LateQueryLabel LateQueryRouter.σ LateQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .route
  writeRegister state := (none, LateQueryWorker.initialState, state)
  readRegister := fun state => state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateQueryReturn (sample : Bool) : LateQueryLabel :=
  .transfer (if sample then .splitThreshold else .archiveFull)

private def lateQueryMove (source destination : Fin 49) (apart : source ≠ destination)
    (delimiter : Option LateQuerySymbol) (insert : LateQueryWord) (which : LateQueryTransfer) (after : LateQueryLabel) :
    StackPrefixMove (Fin 49) LateQuerySymbol LateQueryLabel LateQueryRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer which
  after := some after
  initial := lateQueryInitial
  record seen := (seen, LateQueryWorker.initialState, LateQueryRouter.initialState)
  read := Prod.fst
  read_record _ := rfl

private def lateQueryPart (which : LateQueryTransfer) : StackPrefixMove (Fin 49) LateQuerySymbol LateQueryLabel LateQueryRegister :=
  match which with
  | .split sample => lateQueryMove 48 46 (by decide) (some lateQueryBoundary) [] which (.transfer (.release sample))
  | .release sample => lateQueryMove 46 5 (by decide) none [] which (.query sample LateQueryWorker.main)
  | .archiveFull => lateQueryMove 45 47 (by decide) none [] which (.transfer (.split true))
  | .splitThreshold => lateQueryMove 48 46 (by decide) (some lateQueryBoundary) [] which .openSuffix
  | .archiveSample => lateQueryMove 45 5 (by decide) none [] which (.transfer .releaseSample)
  | .releaseSample => lateQueryMove 5 48 (by decide) none [lateQuerySeparator] which (.transfer .releaseFull)
  | .releaseFull => lateQueryMove 47 48 (by decide) none [] which (.transfer .releaseThreshold)
  | .releaseThreshold => lateQueryMove 46 48 (by decide) none [] which (.route LateQueryRouter.main)

private def lateQueryProgram : LateQueryLabel → LateQueryCode
  | .transfer which => (lateQueryPart which).code
  | .query sample state => StackIndexEmbedding.statement lateQuerySlots
      ((lateQueryQueryTag sample).returningStatement (lateQueryReturn sample) (LateQueryWorker.m state))
  | .openSuffix => push 48 (fun _ => lateQuerySeparator) (goto fun _ => .transfer .archiveSample)
  | .route state => StackIndexEmbedding.statement lateQueryRouteSlots
      (lateQueryRouteTag.returningStatement .finish (LateQueryRouter.m state))
  | .finish => halt

/-- Compute both native summaries and feed them to the native routing test. -/
abbrev steinerUnaryLateIntervalQueryMachine : FinTM2 where
  K := Fin 49
  k₀ := 48
  k₁ := 48
  Γ _ := LateQuerySymbol
  Λ := LateQueryLabel
  main := .transfer (.split false)
  σ := LateQueryRegister
  initialState := lateQueryInitial
  m := lateQueryProgram

private abbrev LateQueryHost := steinerUnaryLateIntervalQueryMachine
private abbrev LateQueryTapes := Fin 49 → LateQueryWord
private def lateQueryTapes (frame full work input output : LateQueryWord) : LateQueryTapes :=
  fun port => if port = 48 then frame else if port = 47 then full else if port = 46 then work
    else if port = 5 then input else if port = 45 then output else []

private def lateQueryCfg (label : Option LateQueryLabel) (tapes : LateQueryTapes) : LateQueryHost.Cfg :=
  ⟨label, lateQueryInitial, tapes⟩
private abbrev LateQueryRun (first last : LateQueryHost.Cfg) (steps : ℕ) :=
  EvalsToInTime LateQueryHost.step first (some last) steps

private def lateQueryOne {first last : LateQueryHost.Cfg} (step : LateQueryHost.step first = some last) :
    LateQueryRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def lateQueryThen {first middle last : LateQueryHost.Cfg} {x y : ℕ}
    (before : LateQueryRun first middle x) (after : LateQueryRun middle last y) : LateQueryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem lateQuerySetFrame (frame full work input output data : LateQueryWord) :
    Function.update (lateQueryTapes frame full work input output) 48 data = lateQueryTapes data full work input output := by
  funext port
  by_cases atFrame : port = 48
  · subst port; rfl
  · simp only [Function.update_apply,lateQueryTapes,atFrame,ite_false]

private theorem lateQuerySetFull (frame full work input output data : LateQueryWord) :
    Function.update (lateQueryTapes frame full work input output) 47 data = lateQueryTapes frame data work input output := by
  funext port
  by_cases atFull : port = 47
  · subst port; rfl
  · simp only [Function.update_apply,lateQueryTapes,atFull,ite_false]

private theorem lateQuerySetWork (frame full work input output data : LateQueryWord) :
    Function.update (lateQueryTapes frame full work input output) 46 data = lateQueryTapes frame full data input output := by
  funext port
  by_cases atWork : port = 46
  · subst port; rfl
  · simp only [Function.update_apply,lateQueryTapes,atWork,ite_false]

private theorem lateQuerySetInput (frame full work input output data : LateQueryWord) :
    Function.update (lateQueryTapes frame full work input output) 5 data = lateQueryTapes frame full work data output := by
  funext port
  by_cases atInput : port = 5
  · subst port; rfl
  · simp only [Function.update_apply,lateQueryTapes,atInput,ite_false]

private theorem lateQuerySetOutput (frame full work input output data : LateQueryWord) :
    Function.update (lateQueryTapes frame full work input output) 45 data = lateQueryTapes frame full work input data := by
  funext port
  by_cases atOutput : port = 45
  · subst port; rfl
  · simp only [Function.update_apply,lateQueryTapes,atOutput,ite_false]

private theorem lateQueryPartAgain (which : LateQueryTransfer) : (lateQueryPart which).again = .transfer which := by
  cases which <;> rfl

private theorem lateQueryPartInitial (which : LateQueryTransfer) : (lateQueryPart which).initial = lateQueryInitial := by
  cases which <;> rfl

private def lateQuerySplitRun (which : LateQueryTransfer) (word rest : LateQueryWord) (tapes : LateQueryTapes)
    (separator : (lateQueryPart which).delimiter = some lateQueryBoundary)
    (shape : tapes (lateQueryPart which).source = word ++ lateQueryBoundary :: rest)
    (safe : lateQueryBoundary ∉ word) :
    let part := lateQueryPart which
    LateQueryRun (lateQueryCfg (some (.transfer which)) tapes)
      (lateQueryCfg part.after (Function.update (Function.update tapes part.destination
        (part.insert ++ word.reverse ++ tapes part.destination)) part.source rest)) (word.length + 1) := by
  intro part
  have on : lateQueryProgram part.again = part.code := by rw [lateQueryPartAgain]; rfl
  have marked : part.delimiter = some lateQueryBoundary := separator
  have accept (value : LateQuerySymbol) (present : value ∈ word) : part.accept (some value) = true := by
    simp only [StackPrefixMove.accept,marked]
    exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ present))
  have stop : part.accept (some lateQueryBoundary) = false := by
    simp only [StackPrefixMove.accept,marked,ne_eq,not_true_eq_false,decide_false]
  have run := part.run (host := lateQueryProgram) on word (lateQueryBoundary :: rest) tapes shape accept stop
  simpa only [part,lateQueryPartAgain,lateQueryPartInitial,StackPrefixMove.afterTapes,List.tail_cons,lateQueryCfg,
    LateQueryRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalQueryMachine] using run

private def lateQueryMoveAll (which : LateQueryTransfer) (word : LateQueryWord) (tapes : LateQueryTapes)
    (whole : (lateQueryPart which).delimiter = none) (shape : tapes (lateQueryPart which).source = word) :
    let part := lateQueryPart which
    LateQueryRun (lateQueryCfg (some (.transfer which)) tapes)
      (lateQueryCfg part.after (Function.update (Function.update tapes part.destination
        (part.insert ++ word.reverse ++ tapes part.destination)) part.source [])) (word.length + 1) := by
  intro part
  have on : lateQueryProgram part.again = part.code := by rw [lateQueryPartAgain]; rfl
  have run := part.runAll (host := lateQueryProgram) on word tapes shape whole
  simpa only [part,lateQueryPartAgain,lateQueryPartInitial,StackPrefixMove.afterTapes,List.tail_nil,lateQueryCfg,
    LateQueryRun,FinTM2.step,FinTM2.Cfg,steinerUnaryLateIntervalQueryMachine] using run

private def lateQueryLoad (sample : Bool) (word rest full : LateQueryWord) (safe : lateQueryBoundary ∉ word) :
    LateQueryRun (lateQueryCfg (some (.transfer (.split sample))) (lateQueryTapes (word ++ lateQueryBoundary :: rest) full [] [] []))
      (lateQueryCfg (some (.query sample LateQueryWorker.main)) (lateQueryTapes rest full [] word [])) (2 * word.length + 2) := by
  let source := lateQueryTapes (word ++ lateQueryBoundary :: rest) full [] [] []
  let reversed := lateQueryTapes rest full word.reverse [] []
  have split := lateQuerySplitRun (.split sample) word rest source rfl rfl safe
  change LateQueryRun (lateQueryCfg (some (.transfer (.split sample))) source)
    (lateQueryCfg (some (.transfer (.release sample))) (Function.update
      (Function.update source 46 (word.reverse ++ [])) 48 rest)) _ at split
  simp only [source,lateQuerySetWork,lateQuerySetFrame,List.append_nil] at split
  have release := lateQueryMoveAll (.release sample) word.reverse reversed rfl rfl
  change LateQueryRun (lateQueryCfg (some (.transfer (.release sample))) reversed)
    (lateQueryCfg (some (.query sample LateQueryWorker.main)) (Function.update
      (Function.update reversed 5 (word.reverse.reverse ++ [])) 46 [])) _ at release
  simp only [reversed,lateQuerySetInput,lateQuerySetWork,List.reverse_reverse,List.length_reverse,List.append_nil] at release
  convert lateQueryThen split release using 1
  omega

private noncomputable def lateQueryAsk (sample : Bool) (frame full : LateQueryWord) {input output : LateQueryWord} {ticks : ℕ}
    (run : TM2OutputsInTime LateQueryWorker input (some output) ticks) :
    LateQueryRun (lateQueryCfg (some (.query sample LateQueryWorker.main)) (lateQueryTapes frame full [] input []))
      (lateQueryCfg (some (lateQueryReturn sample)) (lateQueryTapes frame full [] [] output)) ticks := by
  let extra := lateQueryTapes frame full [] [] []
  have clear (port : Fin 46) : extra (lateQuerySlots port) = [] := by
    have lt : (lateQuerySlots port).val < 46 := port.isLt
    have offFrame : lateQuerySlots port ≠ 48 := fun equal => by rw [equal] at lt; omega
    have offFull : lateQuerySlots port ≠ 47 := fun equal => by rw [equal] at lt; omega
    simp only [extra,lateQueryTapes,offFrame,offFull,ite_false,ite_self]
  have start := StackIndexEmbedding.mountedReturn_singleton lateQuerySlots (lateQueryQueryTag sample) (lateQueryReturn sample)
    extra clear rfl (initList LateQueryWorker input) LateQueryWorker.k₀ input (.query sample LateQueryWorker.main)
    lateQueryInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton lateQuerySlots (lateQueryQueryTag sample) (lateQueryReturn sample)
    extra clear rfl (haltList LateQueryWorker output) LateQueryWorker.k₁ output (lateQueryReturn sample)
    lateQueryInitial rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run lateQuerySlots (lateQueryQueryTag sample) (lateQueryReturn sample)
    extra (base := LateQueryWorker.m) (host := lateQueryProgram) (fun _ => rfl) run
  rw [start,stop] at lifted
  change LateQueryRun (lateQueryCfg (some (.query sample LateQueryWorker.main)) (Function.update extra 5 input))
    (lateQueryCfg (some (lateQueryReturn sample)) (Function.update extra 45 output)) _ at lifted
  simpa only [extra,lateQuerySetInput,lateQuerySetOutput] using lifted

private def lateQuerySaveFull (frame output : LateQueryWord) :
    LateQueryRun (lateQueryCfg (some (lateQueryReturn false)) (lateQueryTapes frame [] [] [] output))
      (lateQueryCfg (some (.transfer (.split true))) (lateQueryTapes frame output.reverse [] [] [])) (output.length + 1) := by
  let tapes := lateQueryTapes frame [] [] [] output
  have saved := lateQueryMoveAll .archiveFull output tapes rfl rfl
  change LateQueryRun (lateQueryCfg (some (lateQueryReturn false)) tapes)
    (lateQueryCfg (some (.transfer (.split true))) (Function.update
      (Function.update tapes 47 (output.reverse ++ [])) 45 [])) _ at saved
  simpa only [tapes,lateQuerySetFull,lateQuerySetOutput,List.append_nil] using saved

private def lateQueryAssemble (threshold full sample suffix : LateQueryWord) (safe : lateQueryBoundary ∉ threshold) :
    LateQueryRun (lateQueryCfg (some (lateQueryReturn true))
      (lateQueryTapes (threshold ++ lateQueryBoundary :: suffix) full.reverse [] [] sample))
      (lateQueryCfg (some (.route LateQueryRouter.main))
        (lateQueryTapes (threshold ++ (full ++ lateQuerySeparator :: (sample ++ lateQuerySeparator :: suffix))) [] [] [] []))
      (2 * threshold.length + full.length + 2 * sample.length + 6) := by
  let start := lateQueryTapes (threshold ++ lateQueryBoundary :: suffix) full.reverse [] [] sample
  let saved := lateQueryTapes suffix full.reverse threshold.reverse [] sample
  let withSeparator := lateQuerySeparator :: suffix
  let opened := lateQueryTapes withSeparator full.reverse threshold.reverse [] sample
  let reversed := lateQueryTapes withSeparator full.reverse threshold.reverse sample.reverse []
  let withSample := lateQuerySeparator :: (sample ++ withSeparator)
  let restored := lateQueryTapes withSample full.reverse threshold.reverse [] []
  let withFull := full ++ withSample
  let almost := lateQueryTapes withFull [] threshold.reverse [] []
  have split := lateQuerySplitRun .splitThreshold threshold suffix start rfl rfl safe
  change LateQueryRun (lateQueryCfg (some (lateQueryReturn true)) start)
    (lateQueryCfg (some .openSuffix) (Function.update (Function.update start 46 (threshold.reverse ++ [])) 48 suffix)) _ at split
  simp only [start,lateQuerySetWork,lateQuerySetFrame,List.append_nil] at split
  have openRun : LateQueryRun (lateQueryCfg (some .openSuffix) saved)
      (lateQueryCfg (some (.transfer .archiveSample)) opened) 1 := by
    apply lateQueryOne
    change some (lateQueryCfg (some (.transfer .archiveSample)) (Function.update saved 48 withSeparator)) = _
    simp only [saved,opened,lateQuerySetFrame]
  have archive := lateQueryMoveAll .archiveSample sample opened rfl rfl
  change LateQueryRun (lateQueryCfg (some (.transfer .archiveSample)) opened)
    (lateQueryCfg (some (.transfer .releaseSample)) (Function.update (Function.update opened 5 (sample.reverse ++ [])) 45 [])) _ at archive
  simp only [opened,lateQuerySetInput,lateQuerySetOutput,List.append_nil] at archive
  have releaseSample := lateQueryMoveAll .releaseSample sample.reverse reversed rfl rfl
  change LateQueryRun (lateQueryCfg (some (.transfer .releaseSample)) reversed)
    (lateQueryCfg (some (.transfer .releaseFull))
      (Function.update (Function.update reversed 48 (lateQuerySeparator :: (sample.reverse.reverse ++ withSeparator))) 5 [])) _ at releaseSample
  simp only [reversed,lateQuerySetFrame,lateQuerySetInput,List.reverse_reverse,List.length_reverse] at releaseSample
  have releaseFull := lateQueryMoveAll .releaseFull full.reverse restored rfl rfl
  change LateQueryRun (lateQueryCfg (some (.transfer .releaseFull)) restored)
    (lateQueryCfg (some (.transfer .releaseThreshold)) (Function.update
      (Function.update restored 48 (full.reverse.reverse ++ withSample)) 47 [])) _ at releaseFull
  simp only [restored,lateQuerySetFrame,lateQuerySetFull,List.reverse_reverse,List.length_reverse] at releaseFull
  have releaseThreshold := lateQueryMoveAll .releaseThreshold threshold.reverse almost rfl rfl
  change LateQueryRun (lateQueryCfg (some (.transfer .releaseThreshold)) almost)
    (lateQueryCfg (some (.route LateQueryRouter.main)) (Function.update
      (Function.update almost 48 (threshold.reverse.reverse ++ withFull)) 46 [])) _ at releaseThreshold
  simp only [almost,lateQuerySetFrame,lateQuerySetWork,List.reverse_reverse,List.length_reverse] at releaseThreshold
  have whole := lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen split openRun) archive)
    releaseSample) releaseFull) releaseThreshold
  convert whole using 1
  omega

private theorem lateQuerySingleton (word : LateQueryWord) :
    lateQueryTapes word [] [] [] [] = fun port => if port = 48 then word else [] := by
  funext port
  simp only [lateQueryTapes,ite_self]

private noncomputable def lateQueryRoute {input output : LateQueryWord} {ticks : ℕ}
    (run : TM2OutputsInTime LateQueryRouter input (some output) ticks) :
    LateQueryRun (lateQueryCfg (some (.route LateQueryRouter.main)) (lateQueryTapes input [] [] [] []))
      (lateQueryCfg (some .finish) (lateQueryTapes output [] [] [] [])) ticks := by
  let blank : LateQueryTapes := fun _ => []
  have start := StackIndexEmbedding.mountedReturn_singleton lateQueryRouteSlots lateQueryRouteTag .finish
    blank (fun _ => rfl) rfl (initList LateQueryRouter input) LateQueryRouter.k₀ input (.route LateQueryRouter.main)
    lateQueryInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton lateQueryRouteSlots lateQueryRouteTag .finish
    blank (fun _ => rfl) rfl (haltList LateQueryRouter output) LateQueryRouter.k₁ output .finish
    lateQueryInitial rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run lateQueryRouteSlots lateQueryRouteTag .finish
    blank (base := LateQueryRouter.m) (host := lateQueryProgram) (fun _ => rfl) run
  rw [start,stop] at lifted
  change LateQueryRun (lateQueryCfg (some (.route LateQueryRouter.main)) (Function.update blank 48 input))
    (lateQueryCfg (some .finish) (Function.update blank 48 output)) _ at lifted
  have sole (word : LateQueryWord) : Function.update blank 48 word = lateQueryTapes word [] [] [] [] := by
    rw [lateQuerySingleton]
    exact funext (Function.update_apply blank 48 word)
  simpa only [sole] using lifted

private theorem lateQueryThresholdSafe (threshold : ℕ) : lateQueryBoundary ∉ lateQueryThreshold threshold := by
  intro inside
  rcases List.mem_append.mp inside with tally | ending
  · have equal := List.eq_of_mem_replicate tally
    cases equal
  · have equal := List.mem_singleton.mp ending
    cases equal

private theorem lateQueryFrameSafe {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (candidates : List (Fin n)) : lateQueryBoundary ∉ encodeSteinerUnaryIntervalVertices graph demand candidates := by
  change lateQueryBoundary ∉ (lateQueryThreshold demand.1.val ++ (lateQueryThreshold demand.2.val ++
    (encodeSteinerUnaryIntervalVertexSummary candidates ++ lateQuerySeparator ::
      (encodeSteinerUnaryGraphHopCodes graph).map (Sum.inr ∘ Sum.inr))))
  intro inside
  rcases List.mem_append.mp inside with first | remaining
  · exact lateQueryThresholdSafe demand.1.val first
  rcases List.mem_append.mp remaining with second | rows
  · exact lateQueryThresholdSafe demand.2.val second
  rcases List.mem_append.mp rows with candidate | graphWord
  · rcases List.mem_map.mp candidate with ⟨_,_,equal⟩
    cases equal
  rcases List.mem_cons.mp graphWord with separator | arc
  · cases separator
  · rcases List.mem_map.mp arc with ⟨_,_,equal⟩
    cases equal

/-- Two interval queries, linear transport of the encoded fields, and one routing test. -/
noncomputable def steinerUnaryLateIntervalQueryClock : Polynomial ℕ :=
  Polynomial.C 2 * steinerUnaryIntervalVertexQueryClock + Polynomial.C 6 * Polynomial.X + Polynomial.C 16

private theorem lateQueryEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- On a sorted sample, route by the exact interval cardinality and least eligible sampled hub. -/
noncomputable def steinerUnaryLateIntervalQueryMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (samples : List (Fin n)) (ordered : samples.Pairwise (· ≤ ·))
    (threshold : ℕ) (suffix : LateQueryWord) :
    let input := encodeSteinerUnaryLateIntervalQuery graph demand samples threshold suffix
    let count := (reachInterval graph.toFinset demand).card
    let sampled := hitHub graph.toFinset samples.toFinset demand
    let output := steinerUnaryLateIntervalRouteReply (steinerLateIntervalRoute threshold count sampled) suffix
    let prefixLength := (encodeSteinerUnaryLateIntervalQuery graph demand samples threshold []).length
    TM2OutputsInTime steinerUnaryLateIntervalQueryMachine input (some output)
      (steinerUnaryLateIntervalQueryClock.eval prefixLength) := by
  intro input count sampled output prefixLength
  let fullQuery := encodeSteinerUnaryIntervalVertices graph demand (List.finRange n)
  let sampleQuery := encodeSteinerUnaryIntervalVertices graph demand samples
  let fullFirst := (steinerIntervalVertices graph demand (List.finRange n)).head?
  let sampleCount := (steinerIntervalVertices graph demand samples).length
  let full := steinerUnaryIntervalVertexSummaryReply count fullFirst
  let sample := steinerUnaryIntervalVertexSummaryReply sampleCount sampled
  let quota := lateQueryThreshold threshold
  let afterSample := quota ++ lateQueryBoundary :: suffix
  let afterFull := sampleQuery ++ lateQueryBoundary :: afterSample
  let routePrefix := (encodeSteinerUnaryLateIntervalRoute threshold count fullFirst sampleCount sampled []).length
  let clock := steinerUnaryIntervalVertexQueryClock
  have loadFull := lateQueryLoad false fullQuery afterFull [] (lateQueryFrameSafe graph demand (List.finRange n))
  have queryFull := lateQueryAsk false afterFull [] (steinerUnaryIntervalVertexQueryMachine_run_all graph demand)
  have saveFull := lateQuerySaveFull afterFull full
  have loadSample := lateQueryLoad true sampleQuery afterSample full.reverse (lateQueryFrameSafe graph demand samples)
  have querySample := lateQueryAsk true afterSample full.reverse
    (steinerUnaryIntervalVertexQueryMachine_run_sampled graph demand samples ordered)
  have assemble := lateQueryAssemble quota full sample suffix (lateQueryThresholdSafe threshold)
  have route := lateQueryRoute (steinerUnaryLateIntervalRouteMachine_run threshold count fullFirst sampleCount sampled suffix)
  have halt : LateQueryRun (lateQueryCfg (some .finish) (lateQueryTapes output [] [] [] []))
      (lateQueryCfg none (lateQueryTapes output [] [] [] [])) 1 := lateQueryOne rfl
  have executed := lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen (lateQueryThen
    loadFull queryFull) saveFull) loadSample) querySample) assemble) route) halt
  change LateQueryRun (lateQueryCfg (some (.transfer (.split false))) (lateQueryTapes input [] [] [] []))
    (lateQueryCfg none (lateQueryTapes output [] [] [] []))
    (2 * fullQuery.length + 2 + clock.eval fullQuery.length + (full.length + 1) +
      (2 * sampleQuery.length + 2) + clock.eval sampleQuery.length +
      (2 * quota.length + full.length + 2 * sample.length + 6) + (2 * routePrefix) + 1) at executed
  have entry : lateQueryCfg (some (.transfer (.split false))) (lateQueryTapes input [] [] [] []) = initList LateQueryHost input :=
    congrArg (TM2.Cfg.mk (some (LateQueryLabel.transfer (.split false))) lateQueryInitial) (lateQuerySingleton input)
  have final : lateQueryCfg none (lateQueryTapes output [] [] [] []) = haltList LateQueryHost output :=
    congrArg (TM2.Cfg.mk none lateQueryInitial) (lateQuerySingleton output)
  rw [entry,final] at executed
  have prefixSize : prefixLength = fullQuery.length + sampleQuery.length + quota.length + 3 := by
    simp only [prefixLength,encodeSteinerUnaryLateIntervalQuery,fullQuery,sampleQuery,quota,List.length_append,List.length_cons,List.length_nil]
    omega
  have routeSize : routePrefix = quota.length + full.length + sample.length + 2 := by
    change (quota ++ (full ++ lateQuerySeparator :: (sample ++ [lateQuerySeparator]))).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have fullBound : full.length ≤ fullQuery.length := by
    simpa only [full,fullQuery,fullFirst,count,steinerUnaryIntervalVertexQueryAnswer,steinerIntervalVertices_finRange_length] using
      steinerUnaryIntervalVertexQueryAnswer_length_le graph demand (List.finRange n)
  have sampleBound : sample.length ≤ sampleQuery.length := by
    simpa only [sample,sampleQuery,sampleCount,sampled,steinerUnaryIntervalVertexQueryAnswer,
      steinerIntervalVertices_head?_eq_hitHub graph demand samples ordered] using
      steinerUnaryIntervalVertexQueryAnswer_length_le graph demand samples
  have fullTime : clock.eval fullQuery.length ≤ clock.eval prefixLength :=
    lateQueryEvalMono clock (show fullQuery.length ≤ prefixLength by omega)
  have sampleTime : clock.eval sampleQuery.length ≤ clock.eval prefixLength :=
    lateQueryEvalMono clock (show sampleQuery.length ≤ prefixLength by omega)
  refine ⟨executed.toEvalsTo,executed.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateIntervalQueryClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change _ ≤ 2 * clock.eval prefixLength + 6 * prefixLength + 16
  omega

end OnlineReachabilityPreservers
