import OnlineReachabilityPreservers.SteinerUnaryGraphReachBatchMachine
import OnlineReachabilityPreservers.SteinerUnaryPriorityAlignment
import OnlineReachabilityPreservers.SteinerUnaryPriorityQueryRowsMachine

/-! Compute the complete target-predecessor flag word from one saved directed graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev TargetReachFlagsSymbol := SteinerGraphSeedStartSymbol
private abbrev TargetReachFlagsWord := List TargetReachFlagsSymbol
private abbrev TargetReachFlagsRows := steinerUnaryPriorityQueryRowsMachine
private abbrev TargetReachFlagsBatch := steinerUnaryGraphReachBatchMachine
private def targetReachFlagsDivider : TargetReachFlagsSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq TargetReachFlagsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype TargetReachFlagsSymbol := TargetReachFlagsRows.Γk₀Fin
private instance : Fintype TargetReachFlagsRows.Λ := TargetReachFlagsRows.ΛFin
private instance : Fintype TargetReachFlagsRows.σ := TargetReachFlagsRows.σFin
private instance : Fintype TargetReachFlagsBatch.Λ := TargetReachFlagsBatch.ΛFin
private instance : Fintype TargetReachFlagsBatch.σ := TargetReachFlagsBatch.σFin

private inductive TargetReachFlagsLabel where
  | rows (state : TargetReachFlagsRows.Λ)
  | transfer (restore : Bool)
  | mark
  | reach (state : TargetReachFlagsBatch.Λ)
  | finish
  deriving Fintype

private abbrev TargetReachFlagsRegister := Option TargetReachFlagsSymbol × TargetReachFlagsRows.σ × TargetReachFlagsBatch.σ
private abbrev TargetReachFlagsCode := StackMachineTag.Program (Fin 41) TargetReachFlagsSymbol
  TargetReachFlagsLabel TargetReachFlagsRegister
private def targetReachFlagsInitial : TargetReachFlagsRegister := (none,TargetReachFlagsRows.initialState,TargetReachFlagsBatch.initialState)

private def targetReachFlagsRowsEntry : TargetReachFlagsRows.Λ :=
  (steinerUnaryPriorityQueryRowsStart false [] []).l.getD TargetReachFlagsRows.main

private def targetReachFlagsTransfer (restore : Bool) : StackPrefixMove (Fin 41) TargetReachFlagsSymbol
    TargetReachFlagsLabel TargetReachFlagsRegister where
  source := if restore then 39 else 4
  destination := if restore then 0 else 39
  apart := by cases restore <;> decide
  delimiter := none
  insert := []
  again := .transfer restore
  after := some (if restore then .reach TargetReachFlagsBatch.main else .mark)
  initial := targetReachFlagsInitial
  record := fun seen => (seen,targetReachFlagsInitial.2)
  read := Prod.fst
  read_record _ := rfl

private def targetReachFlagsRowsPorts (p : Fin 5) : Fin 41 :=
  if p=1 then 40 else ⟨p.val,p.isLt.trans (by decide)⟩
private def targetReachFlagsRowsSlots : Fin 5 ↪ Fin 41 where
  toFun := targetReachFlagsRowsPorts
  inj' := by
    change ∀ a b : Fin 5, targetReachFlagsRowsPorts a=targetReachFlagsRowsPorts b → a=b
    decide

private def targetReachFlagsBatchPorts (p : Fin 38) : Fin 41 :=
  if p=3 then 38 else ⟨p.val,p.isLt.trans (by decide)⟩
private def targetReachFlagsBatchSlots : Fin 38 ↪ Fin 41 where
  toFun := targetReachFlagsBatchPorts
  inj' := by
    change ∀ a b : Fin 38, targetReachFlagsBatchPorts a=targetReachFlagsBatchPorts b → a=b
    decide

private def targetReachFlagsRowsTag : StackMachineTag TargetReachFlagsSymbol TargetReachFlagsSymbol
    TargetReachFlagsRows.Λ TargetReachFlagsLabel TargetReachFlagsRows.σ TargetReachFlagsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,TargetReachFlagsBatch.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .rows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def targetReachFlagsBatchTag : StackMachineTag TargetReachFlagsSymbol TargetReachFlagsSymbol
    TargetReachFlagsBatch.Λ TargetReachFlagsLabel TargetReachFlagsBatch.σ TargetReachFlagsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,TargetReachFlagsRows.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .reach
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def targetReachFlagsProgram : TargetReachFlagsLabel → TargetReachFlagsCode
  | .rows state => StackIndexEmbedding.statement targetReachFlagsRowsSlots <|
      targetReachFlagsRowsTag.returningStatement (.transfer false) (TargetReachFlagsRows.m state)
  | .transfer restore => (targetReachFlagsTransfer restore).code
  | .mark => push 0 (fun _ => targetReachFlagsDivider) (goto fun _ => .transfer true)
  | .reach state => StackIndexEmbedding.statement targetReachFlagsBatchSlots <|
      targetReachFlagsBatchTag.returningStatement .finish (TargetReachFlagsBatch.m state)
  | .finish => halt

/-- Generate all queries of the form candidate to target and return their native reachability bits. -/
abbrev steinerUnaryTargetReachFlagsMachine : FinTM2 where
  K := Fin 41
  k₀ := 0
  k₁ := 37
  Γ _ := TargetReachFlagsSymbol
  Λ := TargetReachFlagsLabel
  σ := TargetReachFlagsRegister
  m := targetReachFlagsProgram
  main := .rows targetReachFlagsRowsEntry
  initialState := targetReachFlagsInitial

private abbrev TargetReachFlagsHost := steinerUnaryTargetReachFlagsMachine
private abbrev TargetReachFlagsTapes := Fin 41 → TargetReachFlagsWord
private structure TargetReachFlagsFields where
  queue : TargetReachFlagsWord := []
  rows : TargetReachFlagsWord := []
  answer : TargetReachFlagsWord := []
  graph : TargetReachFlagsWord := []
  reversed : TargetReachFlagsWord := []
  target : TargetReachFlagsWord := []
private def targetReachFlagsTapes (f : TargetReachFlagsFields) : TargetReachFlagsTapes :=
  fun p => if p=0 then f.queue else if p=4 then f.rows else if p=37 then f.answer else if p=38 then f.graph
    else if p=39 then f.reversed else if p=40 then f.target else []
private def targetReachFlagsCfg (label : Option TargetReachFlagsLabel) (f : TargetReachFlagsFields) : TargetReachFlagsHost.Cfg :=
  ⟨label,targetReachFlagsInitial,targetReachFlagsTapes f⟩
private abbrev TargetReachFlagsRun (first last : TargetReachFlagsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime TargetReachFlagsHost.step first (some last) ticks

/-- Start with candidate ranks, the original graph word and the target key on separate tapes. -/
def steinerUnaryTargetReachFlagsStart (ranks graph target : TargetReachFlagsWord) : TargetReachFlagsHost.Cfg :=
  targetReachFlagsCfg (some (.rows targetReachFlagsRowsEntry)) {queue := ranks,graph,target}

/-- Return all flags in vertex order, while keeping the graph and target key. -/
def steinerUnaryTargetReachFlagsHalted (graph target answer : TargetReachFlagsWord) : TargetReachFlagsHost.Cfg :=
  targetReachFlagsCfg none {graph,target,answer}

private def targetReachFlagsThen {first middle last : TargetReachFlagsHost.Cfg} {x y : ℕ}
    (before : TargetReachFlagsRun first middle x) (after : TargetReachFlagsRun middle last y) :
    TargetReachFlagsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem targetReachFlagsRowsTapes (f : TargetReachFlagsFields) (t : Fin 5 → TargetReachFlagsWord)
    (atSlots : ∀ i, t i = targetReachFlagsTapes f (targetReachFlagsRowsSlots i)) :
    StackIndexEmbedding.tapesAt targetReachFlagsRowsSlots (fun i => (t i).map id)
      (targetReachFlagsTapes {answer := f.answer,graph := f.graph,reversed := f.reversed}) =
      targetReachFlagsTapes f := by
  funext p
  by_cases used : ∃ i, targetReachFlagsRowsSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 5) : targetReachFlagsRowsSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [targetReachFlagsTapes,show p≠0 from (outside 0).symm,
      show p≠4 from (outside 4).symm,show p≠40 from (outside 1).symm,ite_false]

private noncomputable def targetReachFlagsRowsRun {n : ℕ} (target : Fin n) (graph : TargetReachFlagsWord) :
    let key := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let rows := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityReachQueries target)
    TargetReachFlagsRun (steinerUnaryTargetReachFlagsStart ranks graph key)
      (targetReachFlagsCfg (some (.transfer false)) {graph,target := key,rows})
      (steinerUnaryPriorityQueryRowsClock.eval (key.length+ranks.length)) := by
  intro key ranks rows
  let first := steinerUnaryPriorityQueryRowsStart false ranks key
  let last := steinerUnaryPriorityQueryRowsHalted key rows
  let extra := targetReachFlagsTapes {graph}
  let next := TargetReachFlagsLabel.transfer false
  let mount := StackIndexEmbedding.mountedReturn targetReachFlagsRowsSlots targetReachFlagsRowsTag next extra
  have child := StackIndexEmbedding.mountedReturn_run targetReachFlagsRowsSlots targetReachFlagsRowsTag next extra
    (base := TargetReachFlagsRows.m) (host := targetReachFlagsProgram) (fun _ => rfl)
    (steinerUnaryPriorityQueryRowsMachine_run false target (List.finRange n))
  have entered : mount first = steinerUnaryTargetReachFlagsStart ranks graph key := by
    apply congrArg (fun t : TargetReachFlagsTapes =>
      (⟨some (.rows targetReachFlagsRowsEntry),targetReachFlagsInitial,t⟩ : TargetReachFlagsHost.Cfg))
    apply targetReachFlagsRowsTapes {queue := ranks,graph,target := key} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = targetReachFlagsCfg (some next) {graph,target := key,rows} := by
    apply congrArg (fun t : TargetReachFlagsTapes => (⟨some next,targetReachFlagsInitial,t⟩ : TargetReachFlagsHost.Cfg))
    apply targetReachFlagsRowsTapes {graph,target := key,rows} last.stk
    intro i
    fin_cases i <;> rfl
  change TargetReachFlagsRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem targetReachFlagsSetQueue (f : TargetReachFlagsFields) (word : TargetReachFlagsWord) :
    Function.update (targetReachFlagsTapes f) 0 word=targetReachFlagsTapes {f with queue := word} := by
  funext p
  by_cases same : p=0
  · subst p
    rfl
  · simp [targetReachFlagsTapes,same]
private theorem targetReachFlagsSetRows (f : TargetReachFlagsFields) (word : TargetReachFlagsWord) :
    Function.update (targetReachFlagsTapes f) 4 word=targetReachFlagsTapes {f with rows := word} := by
  funext p
  by_cases same : p=4
  · subst p
    rfl
  · simp [targetReachFlagsTapes,same]
private theorem targetReachFlagsSetReversed (f : TargetReachFlagsFields) (word : TargetReachFlagsWord) :
    Function.update (targetReachFlagsTapes f) 39 word=targetReachFlagsTapes {f with reversed := word} := by
  funext p
  by_cases same : p=39
  · subst p
    rfl
  · simp [targetReachFlagsTapes,same]

private def targetReachFlagsFrame (graph target rows : TargetReachFlagsWord) :
    TargetReachFlagsRun (targetReachFlagsCfg (some (.transfer false)) {graph,target,rows})
      (targetReachFlagsCfg (some (.reach TargetReachFlagsBatch.main))
        {graph,target,queue := rows++[targetReachFlagsDivider]}) (2*rows.length+3) := by
  let start : TargetReachFlagsFields := {graph,target,rows}
  let stashed : TargetReachFlagsFields := {graph,target,reversed := rows.reverse}
  let marked : TargetReachFlagsFields := {stashed with queue := [targetReachFlagsDivider]}
  have reverse := (targetReachFlagsTransfer false).runAll (host := targetReachFlagsProgram) rfl rows
    (targetReachFlagsTapes start) rfl rfl
  change TargetReachFlagsRun (targetReachFlagsCfg (some (.transfer false)) start)
    ⟨some .mark,targetReachFlagsInitial,Function.update
      (Function.update (targetReachFlagsTapes start) 39 ([]++rows.reverse++[])) 4 []⟩ (rows.length+1) at reverse
  simp only [List.nil_append,List.append_nil,targetReachFlagsSetRows,targetReachFlagsSetReversed] at reverse
  have mark : TargetReachFlagsRun (targetReachFlagsCfg (some .mark) stashed)
      (targetReachFlagsCfg (some (.transfer true)) marked) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some (.transfer true),targetReachFlagsInitial,Function.update
      (targetReachFlagsTapes stashed) 0 [targetReachFlagsDivider]⟩ : TargetReachFlagsHost.Cfg) = _
    rw [targetReachFlagsSetQueue]
    rfl
  have restore := (targetReachFlagsTransfer true).runAll (host := targetReachFlagsProgram) rfl rows.reverse
    (targetReachFlagsTapes marked) rfl rfl
  change TargetReachFlagsRun (targetReachFlagsCfg (some (.transfer true)) marked)
    ⟨some (.reach TargetReachFlagsBatch.main),targetReachFlagsInitial,Function.update
      (Function.update (targetReachFlagsTapes marked) 0 ([]++rows.reverse.reverse++[targetReachFlagsDivider])) 39 []⟩
    (rows.reverse.length+1) at restore
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,targetReachFlagsSetQueue,targetReachFlagsSetReversed] at restore
  have all := targetReachFlagsThen (targetReachFlagsThen reverse mark) restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem targetReachFlagsBatchTapes (f : TargetReachFlagsFields) (t : Fin 38 → TargetReachFlagsWord)
    (atSlots : ∀ i, t i = targetReachFlagsTapes f (targetReachFlagsBatchSlots i)) :
    StackIndexEmbedding.tapesAt targetReachFlagsBatchSlots (fun i => (t i).map id)
      (targetReachFlagsTapes {target := f.target,reversed := f.reversed}) =
      targetReachFlagsTapes f := by
  funext p
  by_cases used : ∃ i, targetReachFlagsBatchSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 38) : targetReachFlagsBatchSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [targetReachFlagsTapes,show p≠0 from (outside 0).symm,show p≠4 from (outside 4).symm,
      show p≠37 from (outside 37).symm,show p≠38 from (outside 3).symm,ite_false]

private noncomputable def targetReachFlagsBatchRun {n : ℕ} (graph : List (Fin n × Fin n)) (target : Fin n) :
    let key := encodeSteinerUnaryPriorityQueryKey target.val
    let raw := steinerUnarySccConnectorGraphWord graph
    let demands := steinerUnaryPriorityReachQueries target
    let rows := encodeSteinerUnaryCutRowStream demands
    let answer := steinerUnaryGraphReachBatchAnswer graph demands
    TargetReachFlagsRun (targetReachFlagsCfg (some (.reach TargetReachFlagsBatch.main))
      {graph := raw,target := key,queue := rows++[targetReachFlagsDivider]})
      (targetReachFlagsCfg (some .finish) {graph := raw,target := key,answer})
      (steinerUnaryGraphReachBatchClock.eval (raw.length+rows.length)) := by
  intro key raw demands rows answer
  let queue := encodeSteinerUnaryGraphReachBatch demands []
  let first := steinerUnaryGraphReachBatchStart queue raw
  let last := steinerUnaryGraphReachBatchHalted [] raw answer
  let extra := targetReachFlagsTapes {target := key}
  let mount := StackIndexEmbedding.mountedReturn targetReachFlagsBatchSlots targetReachFlagsBatchTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run targetReachFlagsBatchSlots targetReachFlagsBatchTag .finish extra
    (base := TargetReachFlagsBatch.m) (host := targetReachFlagsProgram) (fun _ => rfl)
    (steinerUnaryGraphReachBatchMachine_run graph demands [])
  have entered : mount first = targetReachFlagsCfg (some (.reach TargetReachFlagsBatch.main))
      {graph := raw,target := key,queue := rows++[targetReachFlagsDivider]} := by
    apply congrArg (fun t : TargetReachFlagsTapes =>
      (⟨some (.reach TargetReachFlagsBatch.main),targetReachFlagsInitial,t⟩ : TargetReachFlagsHost.Cfg))
    apply targetReachFlagsBatchTapes {graph := raw,target := key,queue := rows++[targetReachFlagsDivider]} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = targetReachFlagsCfg (some .finish) {graph := raw,target := key,answer} := by
    apply congrArg (fun t : TargetReachFlagsTapes => (⟨some .finish,targetReachFlagsInitial,t⟩ : TargetReachFlagsHost.Cfg))
    apply targetReachFlagsBatchTapes {graph := raw,target := key,answer} last.stk
    intro i
    fin_cases i <;> rfl
  change TargetReachFlagsRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem targetReachFlagsClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound building all queries, framing them and computing actual directed reachability. -/
noncomputable def steinerUnaryTargetReachFlagsClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityQueryRowsClock+steinerUnaryGraphReachBatchClock.comp (X^2+Polynomial.C 2*X)+
    Polynomial.C 2*X^2+Polynomial.C 2*X+Polynomial.C 4

/-- With the supplied ascending ranks, return the exact incoming-reachability flags for this graph and target. -/
noncomputable def steinerUnaryTargetReachFlagsMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (target : Fin n) :
    let key := encodeSteinerUnaryPriorityQueryKey target.val
    let raw := steinerUnarySccConnectorGraphWord graph
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let answer := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let size := raw.length+ranks.length+key.length
    TargetReachFlagsRun (steinerUnaryTargetReachFlagsStart ranks raw key)
      (steinerUnaryTargetReachFlagsHalted raw key answer) (steinerUnaryTargetReachFlagsClock.eval size) := by
  intro key raw ranks answer size
  let rows := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityReachQueries target)
  have generate := targetReachFlagsRowsRun target raw
  have frame := targetReachFlagsFrame raw key rows
  have batch := targetReachFlagsBatchRun graph target
  have finish : TargetReachFlagsRun (targetReachFlagsCfg (some .finish) {graph := raw,target := key,answer})
      (steinerUnaryTargetReachFlagsHalted raw key answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := targetReachFlagsThen (targetReachFlagsThen (targetReachFlagsThen generate frame) batch) finish
  have rankCount : n≤ranks.length := by
    simpa only [ranks,List.length_finRange] using steinerUnaryPriorityQueryCandidateCount_le (List.finRange n)
  have rankFit : ranks.length≤size := by dsimp only [size]; omega
  have keyFit : key.length≤size := by dsimp only [size]; omega
  have width : rows.length=key.length*n+ranks.length := by
    simpa only [rows,steinerUnaryPriorityReachQueries,steinerUnaryPriorityQueryRows,Bool.false_eq_true,ite_false,
      List.length_finRange,key,ranks] using steinerUnaryPriorityQueryRows_length false target (List.finRange n)
  have product : key.length*n≤size^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul keyFit (rankCount.trans rankFit)
  have rowFit : rows.length≤size^2+size := by omega
  have batchFit : raw.length+rows.length≤size^2+2*size := by dsimp only [size] at *; omega
  have genClock : steinerUnaryPriorityQueryRowsClock.eval (key.length+ranks.length) ≤
      steinerUnaryPriorityQueryRowsClock.eval size := by
    apply targetReachFlagsClockMono _
    dsimp only [size]
    omega
  have batchClock : steinerUnaryGraphReachBatchClock.eval (raw.length+rows.length) ≤
      steinerUnaryGraphReachBatchClock.eval (size^2+2*size) := targetReachFlagsClockMono _ batchFit
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryPriorityQueryRowsClock.eval (key.length+ranks.length)+(2*rows.length+3)+
    steinerUnaryGraphReachBatchClock.eval (raw.length+rows.length)+1 ≤ _
  simp only [steinerUnaryTargetReachFlagsClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
