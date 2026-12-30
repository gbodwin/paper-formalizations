import OnlineReachabilityPreservers.SteinerUnaryIntervalVertexSummaryMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Compute the interval size and first passing candidate from the original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev IntervalVertexQuerySymbol := SteinerGraphSeedStartSymbol
private abbrev IntervalVertexQueryWord := List IntervalVertexQuerySymbol
private abbrev IntervalVertexQueryRows := steinerUnaryIntervalRowsMachine
private abbrev IntervalVertexQuerySummary := steinerUnaryIntervalVertexSummaryMachine

/-- Summarize the supplied candidates that are in the demand's reachability interval. -/
def steinerUnaryIntervalVertexQueryAnswer {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (candidates : List (Fin n)) : IntervalVertexQueryWord :=
  let passing := steinerIntervalVertices graph demand candidates
  steinerUnaryIntervalVertexSummaryReply passing.length passing.head?

private instance : Fintype IntervalVertexQuerySymbol := IntervalVertexQueryRows.Γk₀Fin
private instance : Fintype IntervalVertexQueryRows.Λ := IntervalVertexQueryRows.ΛFin
private instance : Fintype IntervalVertexQueryRows.σ := IntervalVertexQueryRows.σFin
private instance : Fintype IntervalVertexQuerySummary.Λ := IntervalVertexQuerySummary.ΛFin
private instance : Fintype IntervalVertexQuerySummary.σ := IntervalVertexQuerySummary.σFin

private inductive IntervalVertexQueryLabel where
  | rows (state : IntervalVertexQueryRows.Λ)
  | summary (state : IntervalVertexQuerySummary.Λ)
  | finish
  deriving Fintype

private abbrev IntervalVertexQueryRegister := IntervalVertexQueryRows.σ × IntervalVertexQuerySummary.σ
private abbrev IntervalVertexQueryCode :=
  StackMachineTag.Program (Fin 46) IntervalVertexQuerySymbol IntervalVertexQueryLabel IntervalVertexQueryRegister
private def intervalVertexQueryInitial : IntervalVertexQueryRegister :=
  (IntervalVertexQueryRows.initialState,IntervalVertexQuerySummary.initialState)
private def intervalVertexQueryRowsEntry : IntervalVertexQueryLabel := .rows IntervalVertexQueryRows.main
private def intervalVertexQuerySummaryEntry : IntervalVertexQueryLabel := .summary IntervalVertexQuerySummary.main
private def intervalVertexQueryRowsSlots : Fin 46 ↪ Fin 46 := Function.Embedding.refl _

private def intervalVertexQuerySummarySlots : Fin 3 ↪ Fin 46 where
  toFun k := if k=0 then 45 else Fin.castLE (by decide : 3 ≤ 46) k
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def intervalVertexQueryRowsTag : StackMachineTag IntervalVertexQuerySymbol IntervalVertexQuerySymbol
    IntervalVertexQueryRows.Λ IntervalVertexQueryLabel IntervalVertexQueryRows.σ IntervalVertexQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .rows
  writeRegister register := (register,IntervalVertexQuerySummary.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intervalVertexQuerySummaryTag : StackMachineTag IntervalVertexQuerySymbol IntervalVertexQuerySymbol
    IntervalVertexQuerySummary.Λ IntervalVertexQueryLabel IntervalVertexQuerySummary.σ IntervalVertexQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .summary
  writeRegister register := (IntervalVertexQueryRows.initialState,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intervalVertexQueryProgram : IntervalVertexQueryLabel → IntervalVertexQueryCode
  | .rows state => StackIndexEmbedding.statement intervalVertexQueryRowsSlots
      (intervalVertexQueryRowsTag.returningStatement intervalVertexQuerySummaryEntry (IntervalVertexQueryRows.m state))
  | .summary state => StackIndexEmbedding.statement intervalVertexQuerySummarySlots
      (intervalVertexQuerySummaryTag.returningStatement .finish (IntervalVertexQuerySummary.m state))
  | .finish => TM2.Stmt.halt

/-- Run the exact interval loop and summarize its returned native word. -/
abbrev steinerUnaryIntervalVertexQueryMachine : FinTM2 where
  K := Fin 46
  k₀ := 5
  k₁ := 45
  Γ _ := IntervalVertexQuerySymbol
  Λ := IntervalVertexQueryLabel
  main := intervalVertexQueryRowsEntry
  σ := IntervalVertexQueryRegister
  initialState := intervalVertexQueryInitial
  m := intervalVertexQueryProgram

private abbrev IntervalVertexQueryHost := steinerUnaryIntervalVertexQueryMachine
private def intervalVertexQueryBlank : Fin 46 → IntervalVertexQueryWord := fun _ => []
private def intervalVertexQueryCfg (label : Option IntervalVertexQueryLabel) (port : Fin 46) (word : IntervalVertexQueryWord) :
    IntervalVertexQueryHost.Cfg :=
  ⟨label,intervalVertexQueryInitial,Function.update intervalVertexQueryBlank port word⟩

private abbrev IntervalVertexQueryRun (first last : IntervalVertexQueryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime IntervalVertexQueryHost.step first (some last) ticks

private def intervalVertexQueryThen {first middle last : IntervalVertexQueryHost.Cfg} {x y : ℕ}
    (before : IntervalVertexQueryRun first middle x) (after : IntervalVertexQueryRun middle last y) :
    IntervalVertexQueryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def intervalVertexQueryConfigAt {K L R : Type} [DecidableEq K] (port : K) (register : R)
    (label : Option L) (word : IntervalVertexQueryWord) : TM2.Cfg (fun _ : K => IntervalVertexQuerySymbol) L R :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def intervalVertexQueryMount {K L R : Type} [DecidableEq K]
    (slot : K ↪ Fin 46) (inputPort outputPort : K)
    (base : L → StackMachineTag.Program K IntervalVertexQuerySymbol L R)
    (tag : StackMachineTag IntervalVertexQuerySymbol IntervalVertexQuerySymbol L IntervalVertexQueryLabel R IntervalVertexQueryRegister)
    (write : tag.writeSymbol = id) (baseEntry : L) (baseRegister : R)
    (register : tag.writeRegister baseRegister = intervalVertexQueryInitial) (ret : IntervalVertexQueryLabel)
    (on : ∀ label, intervalVertexQueryProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label)))
    {input output : IntervalVertexQueryWord} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (intervalVertexQueryConfigAt inputPort baseRegister (some baseEntry) input)
      (some (intervalVertexQueryConfigAt outputPort baseRegister none output)) ticks) :
    IntervalVertexQueryRun (intervalVertexQueryCfg (some (tag.writeLabel baseEntry)) (slot inputPort) input)
      (intervalVertexQueryCfg (some ret) (slot outputPort) output) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton slot tag ret intervalVertexQueryBlank (fun _ => rfl) write
    (intervalVertexQueryConfigAt inputPort baseRegister (some baseEntry) input) inputPort input (tag.writeLabel baseEntry)
    intervalVertexQueryInitial rfl register (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton slot tag ret intervalVertexQueryBlank (fun _ => rfl) write
    (intervalVertexQueryConfigAt outputPort baseRegister none output) outputPort output ret
    intervalVertexQueryInitial rfl register (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run slot tag ret intervalVertexQueryBlank on run
  rw [start,stop] at lifted
  exact lifted

private theorem intervalVertexQueryFilterLength {n : ℕ} (keep : Fin n → Bool) (candidates : List (Fin n)) :
    (encodeSteinerUnaryIntervalVertexSummary (candidates.filter keep)).length ≤
      (encodeSteinerUnaryIntervalVertexSummary candidates).length := by
  induction candidates with
  | nil => rfl
  | cons v rest ih =>
    rw [List.filter_cons,encodeSteinerUnaryIntervalVertexSummary_cons_length]
    by_cases passes : keep v = true
    · simp only [passes,ite_true,encodeSteinerUnaryIntervalVertexSummary_cons_length]
      omega
    · simp only [ite_eq_right passes]
      omega

private theorem intervalVertexQueryIntermediateSize {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (candidates : List (Fin n)) :
    (encodeSteinerUnaryIntervalVertexSummary (steinerIntervalVertices graph demand candidates)).length ≤
      (encodeSteinerUnaryIntervalVertices graph demand candidates).length := by
  have filtered := intervalVertexQueryFilterLength (fun v => decide (v ∈ reachInterval graph.toFinset demand)) candidates
  refine filtered.trans ?_
  simp only [encodeSteinerUnaryIntervalVertices,encodeSteinerUnaryIntervalCandidates,encodeSteinerUnaryIntervalVertexSummary,
    List.length_append,List.length_cons]
  omega

private noncomputable def intervalVertexQueryRowsClock : Polynomial ℕ := steinerUnaryIntervalRowsMachine_candidates_polytime.time

/-- The checked interval clock followed by a linear scan of at most the original input length. -/
noncomputable def steinerUnaryIntervalVertexQueryClock : Polynomial ℕ := intervalVertexQueryRowsClock+Polynomial.C 3*Polynomial.X+Polynomial.C 7

private noncomputable def intervalVertexQueryRowsRun {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (candidates : List (Fin n)) :
    let input := encodeSteinerUnaryIntervalVertices graph demand candidates
    let word := encodeSteinerUnaryIntervalVertexSummary (steinerIntervalVertices graph demand candidates)
    TM2OutputsInTime IntervalVertexQueryRows input (some word) (intervalVertexQueryRowsClock.eval input.length) := by
  intro input word
  let probes := candidates.map (fun v => (v,v))
  have shape : (probes.filter (steinerIntervalArcDecision graph demand)) =
      (steinerIntervalVertices graph demand candidates).map (fun v => (v,v)) := by
    simp only [probes,List.filter_map,Function.comp_def,steinerIntervalVertices,steinerIntervalArcDecision_diagonal]
  have run := steinerUnaryIntervalRowsMachine_candidates_polytime.outputsFun ⟨n,graph,probes,demand⟩
  change TM2OutputsInTime IntervalVertexQueryRows (input.map id)
    (some ((encodeSteinerUnaryCutRowStream (probes.filter (steinerIntervalArcDecision graph demand))).map id))
    (intervalVertexQueryRowsClock.eval input.length) at run
  simpa only [List.map_id,shape,word,encodeSteinerUnaryIntervalVertexSummary] using run

/-- The original candidate query returns its exact count and first passing vertex in polynomial time. -/
noncomputable def steinerUnaryIntervalVertexQueryMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (candidates : List (Fin n)) :
    let input := encodeSteinerUnaryIntervalVertices graph demand candidates
    let output := steinerUnaryIntervalVertexQueryAnswer graph demand candidates
    TM2OutputsInTime steinerUnaryIntervalVertexQueryMachine input (some output) (steinerUnaryIntervalVertexQueryClock.eval input.length) := by
  intro input output
  let passing := steinerIntervalVertices graph demand candidates
  let word := encodeSteinerUnaryIntervalVertexSummary passing
  have rows := intervalVertexQueryMount intervalVertexQueryRowsSlots IntervalVertexQueryRows.k₀ IntervalVertexQueryRows.k₁
    IntervalVertexQueryRows.m intervalVertexQueryRowsTag rfl IntervalVertexQueryRows.main IntervalVertexQueryRows.initialState rfl
    intervalVertexQuerySummaryEntry (fun _ => rfl) (intervalVertexQueryRowsRun graph demand candidates)
  have values := intervalVertexQueryMount intervalVertexQuerySummarySlots 0 0 IntervalVertexQuerySummary.m
    intervalVertexQuerySummaryTag rfl IntervalVertexQuerySummary.main IntervalVertexQuerySummary.initialState rfl .finish
    (fun _ => rfl) (steinerUnaryIntervalVertexSummaryMachine_run passing)
  have stop : IntervalVertexQueryRun (intervalVertexQueryCfg (some .finish) 45 output)
      (intervalVertexQueryCfg none 45 output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have joined := intervalVertexQueryThen (intervalVertexQueryThen rows values) stop
  have singleton (label : Option IntervalVertexQueryLabel) (port : Fin 46) (data : IntervalVertexQueryWord) :
      (intervalVertexQueryCfg label port data).stk = fun k => if k = port then data else [] := by
    funext k
    exact Function.update_apply (fun _ : Fin 46 => []) port data k
  have begin : intervalVertexQueryCfg (some intervalVertexQueryRowsEntry) 5 input = initList IntervalVertexQueryHost input :=
    congrArg (TM2.Cfg.mk (some intervalVertexQueryRowsEntry) intervalVertexQueryInitial)
      (singleton (some intervalVertexQueryRowsEntry) 5 input)
  have endRun : intervalVertexQueryCfg none 45 output = haltList IntervalVertexQueryHost output :=
    congrArg (TM2.Cfg.mk none intervalVertexQueryInitial) (singleton none 45 output)
  change IntervalVertexQueryRun (intervalVertexQueryCfg (some intervalVertexQueryRowsEntry) 5 input)
    (intervalVertexQueryCfg none 45 output) (intervalVertexQueryRowsClock.eval input.length+(3*word.length+6)+1) at joined
  rw [begin,endRun] at joined
  have fits : word.length ≤ input.length := intervalVertexQueryIntermediateSize graph demand candidates
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnaryIntervalVertexQueryClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- On all vertices the returned tally is exactly the thickness cardinality. -/
noncomputable def steinerUnaryIntervalVertexQueryMachine_run_all {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    let input := encodeSteinerUnaryIntervalVertices graph demand (List.finRange n)
    let output := steinerUnaryIntervalVertexSummaryReply (reachInterval graph.toFinset demand).card
      (steinerIntervalVertices graph demand (List.finRange n)).head?
    TM2OutputsInTime steinerUnaryIntervalVertexQueryMachine input (some output) (steinerUnaryIntervalVertexQueryClock.eval input.length) := by
  intro input output
  simpa only [steinerUnaryIntervalVertexQueryAnswer,steinerIntervalVertices_finRange_length,output] using
    steinerUnaryIntervalVertexQueryMachine_run graph demand (List.finRange n)

/-- For a nondecreasing sample the optional returned vertex is exactly the formalization's selected hub. -/
noncomputable def steinerUnaryIntervalVertexQueryMachine_run_sampled {n : ℕ} (graph : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (samples : List (Fin n)) (ordered : samples.Pairwise (· ≤ ·)) :
    let input := encodeSteinerUnaryIntervalVertices graph demand samples
    let output := steinerUnaryIntervalVertexSummaryReply (steinerIntervalVertices graph demand samples).length
      (hitHub graph.toFinset samples.toFinset demand)
    TM2OutputsInTime steinerUnaryIntervalVertexQueryMachine input (some output) (steinerUnaryIntervalVertexQueryClock.eval input.length) := by
  intro input output
  simpa only [steinerUnaryIntervalVertexQueryAnswer,steinerIntervalVertices_head?_eq_hitHub graph demand samples ordered,output] using
    steinerUnaryIntervalVertexQueryMachine_run graph demand samples

private theorem intervalVertexQueryCountFits {n : ℕ} (rows : List (Fin n)) :
    rows.length ≤ (encodeSteinerUnaryIntervalVertexSummary rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons first rest smaller =>
    rw [encodeSteinerUnaryIntervalVertexSummary_cons_length]
    simp only [List.length_cons]
    omega

private theorem intervalVertexQueryReplyFits {n : ℕ} (rows : List (Fin n)) :
    (steinerUnaryIntervalVertexSummaryReply rows.length rows.head?).length ≤
      (encodeSteinerUnaryIntervalVertexSummary rows).length + 2 := by
  cases rows with
  | nil => exact Nat.le_refl 2
  | cons first rest =>
    let tally := steinerGraphSeedWordSymbol (some true)
    let ending := steinerGraphSeedWordSymbol none
    let present : IntervalVertexQuerySymbol := .inr (.inl true)
    change ((List.replicate (rest.length + 1) tally ++ [ending]) ++
      present :: (List.replicate first.val tally ++ [ending])).length ≤ _
    have remaining := intervalVertexQueryCountFits rest
    rw [encodeSteinerUnaryIntervalVertexSummary_cons_length]
    simp only [List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega

/-- The native reply fits in the original query's encoded length. -/
theorem steinerUnaryIntervalVertexQueryAnswer_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (candidates : List (Fin n)) :
    (steinerUnaryIntervalVertexQueryAnswer graph demand candidates).length ≤
      (encodeSteinerUnaryIntervalVertices graph demand candidates).length := by
  let passing := steinerIntervalVertices graph demand candidates
  have filtered := intervalVertexQueryFilterLength (fun v => decide (v ∈ reachInterval graph.toFinset demand)) candidates
  refine (intervalVertexQueryReplyFits passing).trans ((Nat.add_le_add_right filtered 2).trans ?_)
  let tally := steinerGraphSeedWordSymbol (some true)
  let ending := steinerGraphSeedWordSymbol none
  let boundary : IntervalVertexQuerySymbol := .inl ()
  change (encodeSteinerUnaryIntervalVertexSummary candidates).length + 2 ≤
    ((List.replicate demand.1.val tally ++ [ending]) ++
      ((List.replicate demand.2.val tally ++ [ending]) ++
        (encodeSteinerUnaryIntervalVertexSummary candidates ++ boundary ::
          ((encodeSteinerUnaryGraphHopCodes graph).map (Sum.inr ∘ Sum.inr))))).length
  simp only [List.length_append,List.length_cons,List.length_map,List.length_replicate,List.length_nil]
  omega

end OnlineReachabilityPreservers
