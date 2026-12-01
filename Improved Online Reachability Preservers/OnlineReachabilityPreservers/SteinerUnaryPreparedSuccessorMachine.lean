import OnlineReachabilityPreservers.SteinerUnaryPriorityAlignment
import OnlineReachabilityPreservers.SteinerUnaryPriorityQueryRowsMachine
import OnlineReachabilityPreservers.SteinerUnarySavedArcTableMachine

/-! Find the least eligible outgoing successor using a prepared reachability word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PreparedSuccessorArc (n : ℕ) := Fin n × Fin n
private abbrev PreparedSuccessorSymbol := SteinerGraphSeedStartSymbol
private abbrev PreparedSuccessorWord := List PreparedSuccessorSymbol
private abbrev PreparedSuccessorQueries := steinerUnaryPriorityQueryRowsMachine
private abbrev PreparedSuccessorArcs := steinerUnarySavedArcTableMachine
private abbrev PreparedSuccessorScan := steinerUnaryFirstAlignedFlagMachine

private instance : Fintype PreparedSuccessorSymbol := PreparedSuccessorQueries.Γk₀Fin
private instance : Fintype PreparedSuccessorQueries.Λ := PreparedSuccessorQueries.ΛFin
private instance : Fintype PreparedSuccessorQueries.σ := PreparedSuccessorQueries.σFin
private instance : Fintype PreparedSuccessorArcs.Λ := PreparedSuccessorArcs.ΛFin
private instance : Fintype PreparedSuccessorArcs.σ := PreparedSuccessorArcs.σFin
private instance : Fintype PreparedSuccessorScan.Λ := PreparedSuccessorScan.ΛFin
private instance : Fintype PreparedSuccessorScan.σ := PreparedSuccessorScan.σFin

private inductive PreparedSuccessorLabel where
  | queries (state : PreparedSuccessorQueries.Λ)
  | arcFlags (state : PreparedSuccessorArcs.Λ)
  | choose (state : PreparedSuccessorScan.Λ)
  | finish
  deriving Fintype

private abbrev PreparedSuccessorRegister := PreparedSuccessorQueries.σ × PreparedSuccessorArcs.σ × PreparedSuccessorScan.σ
private abbrev PreparedSuccessorCode := StackMachineTag.Program (Fin 14) PreparedSuccessorSymbol
  PreparedSuccessorLabel PreparedSuccessorRegister
private def preparedSuccessorInitial : PreparedSuccessorRegister :=
  (PreparedSuccessorQueries.initialState,PreparedSuccessorArcs.initialState,PreparedSuccessorScan.initialState)

private def preparedSuccessorQueryPorts (port : Fin 5) : Fin 14 :=
  if port=1 then 11 else ⟨port.val,port.isLt.trans (by decide)⟩
private def preparedSuccessorQuerySlots : Fin 5 ↪ Fin 14 where
  toFun := preparedSuccessorQueryPorts
  inj' := by
    change ∀ i j : Fin 5, preparedSuccessorQueryPorts i=preparedSuccessorQueryPorts j → i=j
    decide

private def preparedSuccessorArcSlots : Fin 11 ↪ Fin 14 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) same)

private def preparedSuccessorScanPorts : Fin 3 → Fin 14 := ![4,12,13]
private def preparedSuccessorScanSlots : Fin 3 ↪ Fin 14 where
  toFun := preparedSuccessorScanPorts
  inj' := by
    change ∀ i j : Fin 3, preparedSuccessorScanPorts i=preparedSuccessorScanPorts j → i=j
    decide

private def preparedSuccessorQueryTag : StackMachineTag PreparedSuccessorSymbol PreparedSuccessorSymbol
    PreparedSuccessorQueries.Λ PreparedSuccessorLabel PreparedSuccessorQueries.σ PreparedSuccessorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,PreparedSuccessorArcs.initialState,PreparedSuccessorScan.initialState)
  readRegister := Prod.fst
  writeLabel := .queries
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedSuccessorArcTag : StackMachineTag PreparedSuccessorSymbol PreparedSuccessorSymbol
    PreparedSuccessorArcs.Λ PreparedSuccessorLabel PreparedSuccessorArcs.σ PreparedSuccessorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (PreparedSuccessorQueries.initialState,r,PreparedSuccessorScan.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .arcFlags
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedSuccessorScanTag : StackMachineTag PreparedSuccessorSymbol PreparedSuccessorSymbol
    PreparedSuccessorScan.Λ PreparedSuccessorLabel PreparedSuccessorScan.σ PreparedSuccessorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (PreparedSuccessorQueries.initialState,PreparedSuccessorArcs.initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .choose
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedSuccessorProgram : PreparedSuccessorLabel → PreparedSuccessorCode
  | .queries state => StackIndexEmbedding.statement preparedSuccessorQuerySlots <|
      preparedSuccessorQueryTag.returningStatement (.arcFlags PreparedSuccessorArcs.main) (PreparedSuccessorQueries.m state)
  | .arcFlags state => StackIndexEmbedding.statement preparedSuccessorArcSlots <|
      preparedSuccessorArcTag.returningStatement (.choose PreparedSuccessorScan.main) (PreparedSuccessorArcs.m state)
  | .choose state => StackIndexEmbedding.statement preparedSuccessorScanSlots <|
      preparedSuccessorScanTag.returningStatement .finish (PreparedSuccessorScan.m state)
  | .finish => halt

/-- Generate outgoing queries, obtain their arc flags, and choose the first aligned success. -/
abbrev steinerUnaryPreparedSuccessorMachine : FinTM2 where
  K := Fin 14
  k₀ := 0
  k₁ := 13
  Γ _ := PreparedSuccessorSymbol
  Λ := PreparedSuccessorLabel
  σ := PreparedSuccessorRegister
  m := preparedSuccessorProgram
  main := .queries PreparedSuccessorQueries.main
  initialState := preparedSuccessorInitial

private abbrev PreparedSuccessorHost := steinerUnaryPreparedSuccessorMachine
private abbrev PreparedSuccessorTapes := Fin 14 → PreparedSuccessorWord
private structure PreparedSuccessorFields where
  candidates : PreparedSuccessorWord := []
  queries : PreparedSuccessorWord := []
  adjacency : PreparedSuccessorWord := []
  source : PreparedSuccessorWord := []
  reach : PreparedSuccessorWord := []
  answer : PreparedSuccessorWord := []
private def preparedSuccessorTapes (f : PreparedSuccessorFields) : PreparedSuccessorTapes :=
  fun p => if p=0 then f.candidates else if p=4 then f.queries else if p=8 then f.adjacency
    else if p=11 then f.source else if p=12 then f.reach else if p=13 then f.answer else []
private def preparedSuccessorCfg (label : Option PreparedSuccessorLabel) (f : PreparedSuccessorFields) : PreparedSuccessorHost.Cfg :=
  ⟨label,preparedSuccessorInitial,preparedSuccessorTapes f⟩
private abbrev PreparedSuccessorRun (first last : PreparedSuccessorHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PreparedSuccessorHost.step first (some last) ticks

/-- Start with the complete ascending candidate stream, saved source, graph and reachability bits. -/
def steinerUnaryPreparedSuccessorStart (candidates adjacency source reach : PreparedSuccessorWord) :
    PreparedSuccessorHost.Cfg :=
  preparedSuccessorCfg (some (.queries PreparedSuccessorQueries.main)) {candidates,adjacency,source,reach}

/-- Return the selected index with the source and adjacency unchanged. -/
def steinerUnaryPreparedSuccessorHalted (adjacency source answer : PreparedSuccessorWord) : PreparedSuccessorHost.Cfg :=
  preparedSuccessorCfg none {adjacency,source,answer}

private def preparedSuccessorThen {first middle last : PreparedSuccessorHost.Cfg} {x y : ℕ}
    (before : PreparedSuccessorRun first middle x) (after : PreparedSuccessorRun middle last y) :
    PreparedSuccessorRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem preparedSuccessorQueryTapes (f : PreparedSuccessorFields) (t : Fin 5 → PreparedSuccessorWord)
    (active : ∀ i, t i = preparedSuccessorTapes f (preparedSuccessorQuerySlots i)) :
    StackIndexEmbedding.tapesAt preparedSuccessorQuerySlots (fun i => (t i).map id)
      (preparedSuccessorTapes {adjacency := f.adjacency,reach := f.reach,answer := f.answer}) =
      preparedSuccessorTapes f := by
  funext p
  by_cases used : ∃ i, preparedSuccessorQuerySlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 5) : preparedSuccessorQuerySlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [preparedSuccessorTapes,show p≠0 from (outside 0).symm,
      show p≠4 from (outside 4).symm,show p≠11 from (outside 1).symm,ite_false]

private noncomputable def preparedSuccessorRunQueries {n : ℕ} (source : Fin n) (adjacency reach : PreparedSuccessorWord) :
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let queries := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityArcQueries source)
    PreparedSuccessorRun (steinerUnaryPreparedSuccessorStart ranks adjacency key reach)
      (preparedSuccessorCfg (some (.arcFlags PreparedSuccessorArcs.main)) {adjacency,source := key,reach,queries})
      (steinerUnaryPriorityQueryRowsClock.eval (ranks.length+key.length)) := by
  intro ranks key queries
  let first := steinerUnaryPriorityQueryRowsStart true ranks key
  let last := steinerUnaryPriorityQueryRowsHalted key queries
  let extra := preparedSuccessorTapes {adjacency,reach}
  let next := PreparedSuccessorLabel.arcFlags PreparedSuccessorArcs.main
  let mount := StackIndexEmbedding.mountedReturn preparedSuccessorQuerySlots preparedSuccessorQueryTag next extra
  have native := StackIndexEmbedding.mountedReturn_run preparedSuccessorQuerySlots preparedSuccessorQueryTag next extra
    (base := PreparedSuccessorQueries.m) (host := preparedSuccessorProgram) (fun _ => rfl)
    (steinerUnaryPriorityQueryRowsMachine_run true source (List.finRange n))
  have entered : mount first = steinerUnaryPreparedSuccessorStart ranks adjacency key reach := by
    apply congrArg (fun t : PreparedSuccessorTapes =>
      (⟨some (.queries PreparedSuccessorQueries.main),preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorQueryTapes {candidates := ranks,adjacency,source := key,reach} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = preparedSuccessorCfg (some next) {adjacency,source := key,reach,queries} := by
    apply congrArg (fun t : PreparedSuccessorTapes => (⟨some next,preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorQueryTapes {adjacency,source := key,reach,queries} last.stk
    intro i
    fin_cases i <;> rfl
  change PreparedSuccessorRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  rw [Nat.add_comm ranks.length key.length]
  exact native

private theorem preparedSuccessorArcTapes (f : PreparedSuccessorFields) (t : Fin 11 → PreparedSuccessorWord)
    (active : ∀ i, t i = preparedSuccessorTapes f (preparedSuccessorArcSlots i)) :
    StackIndexEmbedding.tapesAt preparedSuccessorArcSlots (fun i => (t i).map id)
      (preparedSuccessorTapes {source := f.source,reach := f.reach,answer := f.answer}) =
      preparedSuccessorTapes f := by
  funext p
  by_cases low : p.val<11
  · let i : Fin 11 := ⟨p.val,low⟩
    have same : preparedSuccessorArcSlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 11) : preparedSuccessorArcSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [preparedSuccessorTapes,show p≠0 from (outside 0).symm,
      show p≠4 from (outside 4).symm,show p≠8 from (outside 8).symm,ite_false]

private def preparedSuccessorArcFlags {n : ℕ} (arcs : List (PreparedSuccessorArc n)) (source : Fin n) :
    PreparedSuccessorWord :=
  ((steinerUnaryPriorityArcQueries source).map fun arc => some (decide (arc ∈ arcs.toFinset))).map steinerGraphSeedWordSymbol

private noncomputable def preparedSuccessorRunArcFlags {n : ℕ} (arcs : List (PreparedSuccessorArc n)) (source : Fin n)
    (reach : PreparedSuccessorWord) :
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let adjacency := encodeSteinerUnaryCutRowStream arcs
    let queries := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityArcQueries source)
    PreparedSuccessorRun (preparedSuccessorCfg (some (.arcFlags PreparedSuccessorArcs.main))
      {adjacency,source := key,reach,queries})
      (preparedSuccessorCfg (some (.choose PreparedSuccessorScan.main))
        {adjacency,source := key,reach,queries := preparedSuccessorArcFlags arcs source})
      (steinerUnarySavedArcTableClock.eval (adjacency.length+queries.length)) := by
  intro key adjacency queries
  let answer := preparedSuccessorArcFlags arcs source
  let first := steinerUnarySavedArcTableStart adjacency queries
  let last := steinerUnarySavedArcTableHalted adjacency answer
  let extra := preparedSuccessorTapes {source := key,reach}
  let next := PreparedSuccessorLabel.choose PreparedSuccessorScan.main
  let mount := StackIndexEmbedding.mountedReturn preparedSuccessorArcSlots preparedSuccessorArcTag next extra
  have native := StackIndexEmbedding.mountedReturn_run preparedSuccessorArcSlots preparedSuccessorArcTag next extra
    (base := PreparedSuccessorArcs.m) (host := preparedSuccessorProgram) (fun _ => rfl)
    (steinerUnarySavedArcTableMachine_run arcs (steinerUnaryPriorityArcQueries source))
  have entered : mount first = preparedSuccessorCfg (some (.arcFlags PreparedSuccessorArcs.main))
      {adjacency,source := key,reach,queries} := by
    apply congrArg (fun t : PreparedSuccessorTapes =>
      (⟨some (.arcFlags PreparedSuccessorArcs.main),preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorArcTapes {adjacency,source := key,reach,queries} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = preparedSuccessorCfg (some next) {adjacency,source := key,reach,queries := answer} := by
    apply congrArg (fun t : PreparedSuccessorTapes => (⟨some next,preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorArcTapes {adjacency,source := key,reach,queries := answer} last.stk
    intro i
    fin_cases i <;> rfl
  change PreparedSuccessorRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem preparedSuccessorScanTapes (f : PreparedSuccessorFields) (t : Fin 3 → PreparedSuccessorWord)
    (active : ∀ i, t i = preparedSuccessorTapes f (preparedSuccessorScanSlots i)) :
    StackIndexEmbedding.tapesAt preparedSuccessorScanSlots (fun i => (t i).map id)
      (preparedSuccessorTapes {candidates := f.candidates,adjacency := f.adjacency,source := f.source}) =
      preparedSuccessorTapes f := by
  funext p
  by_cases used : ∃ i, preparedSuccessorScanSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 3) : preparedSuccessorScanSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [preparedSuccessorTapes,show p≠4 from (outside 0).symm,
      show p≠12 from (outside 1).symm,show p≠13 from (outside 2).symm,ite_false]

private noncomputable def preparedSuccessorRunScan {n : ℕ} (graph arcs : List (PreparedSuccessorArc n))
    (source target : Fin n) :
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let adjacency := encodeSteinerUnaryCutRowStream arcs
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := (steinerUnaryLeastSuccessor arcs.toFinset (reaches graph.toFinset target) source).map Fin.val
    PreparedSuccessorRun (preparedSuccessorCfg (some (.choose PreparedSuccessorScan.main))
        {adjacency,source := key,reach,queries := preparedSuccessorArcFlags arcs source})
      (preparedSuccessorCfg (some .finish) {adjacency,source := key,answer := encodeSteinerUnaryFirstAlignedFlagRank answer})
      (2*n+4) := by
  intro key adjacency reach answer
  let flags := steinerUnaryPriorityFlags arcs.toFinset (reaches graph.toFinset target) source
  let first := steinerUnaryFirstAlignedFlagStart flags
  let last := steinerUnaryFirstAlignedFlagHalted answer
  let extra := preparedSuccessorTapes {adjacency,source := key}
  let mount := StackIndexEmbedding.mountedReturn preparedSuccessorScanSlots preparedSuccessorScanTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run preparedSuccessorScanSlots preparedSuccessorScanTag .finish extra
    (base := PreparedSuccessorScan.m) (host := preparedSuccessorProgram) (fun _ => rfl)
    (steinerUnaryPriorityFlagsMachine_run graph arcs source target)
  obtain ⟨matchesArcs,matchesReach⟩ := steinerUnaryPriorityFlags_tapes graph arcs source target
  have entered : mount first = preparedSuccessorCfg (some (.choose PreparedSuccessorScan.main))
      {adjacency,source := key,reach,queries := preparedSuccessorArcFlags arcs source} := by
    apply congrArg (fun t : PreparedSuccessorTapes =>
      (⟨some (.choose PreparedSuccessorScan.main),preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorScanTapes {adjacency,source := key,reach,queries := preparedSuccessorArcFlags arcs source} first.stk
    intro i
    fin_cases i
    · exact matchesArcs
    · exact matchesReach
    · rfl
  have returned : mount last = preparedSuccessorCfg (some .finish)
      {adjacency,source := key,answer := encodeSteinerUnaryFirstAlignedFlagRank answer} := by
    apply congrArg (fun t : PreparedSuccessorTapes => (⟨some .finish,preparedSuccessorInitial,t⟩ : PreparedSuccessorHost.Cfg))
    apply preparedSuccessorScanTapes {adjacency,source := key,answer := encodeSteinerUnaryFirstAlignedFlagRank answer} last.stk
    intro i
    fin_cases i <;> rfl
  change PreparedSuccessorRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem preparedSuccessorClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound native query generation, saved adjacency membership, and first-rank selection. -/
noncomputable def steinerUnaryPreparedSuccessorClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityQueryRowsClock+steinerUnarySavedArcTableClock.comp (X^2+Polynomial.C 2*X)+
    Polynomial.C 2*X+Polynomial.C 5

/-- With the exact reaching-candidate flags, the native program returns the least eligible successor. -/
noncomputable def steinerUnaryPreparedSuccessorMachine_run {n : ℕ} (graph arcs : List (PreparedSuccessorArc n))
    (source target : Fin n) :
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let adjacency := encodeSteinerUnaryCutRowStream arcs
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := (steinerUnaryLeastSuccessor arcs.toFinset (reaches graph.toFinset target) source).map Fin.val
    let size := adjacency.length+ranks.length+key.length
    PreparedSuccessorRun (steinerUnaryPreparedSuccessorStart ranks adjacency key reach)
      (steinerUnaryPreparedSuccessorHalted adjacency key (encodeSteinerUnaryFirstAlignedFlagRank answer))
      (steinerUnaryPreparedSuccessorClock.eval size) := by
  intro ranks key adjacency reach answer size
  let queries := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityArcQueries source)
  let result := encodeSteinerUnaryFirstAlignedFlagRank answer
  have prepare := preparedSuccessorRunQueries source adjacency reach
  have flags := preparedSuccessorRunArcFlags arcs source reach
  have scan := preparedSuccessorRunScan graph arcs source target
  have stop : PreparedSuccessorRun (preparedSuccessorCfg (some .finish) {adjacency,source := key,answer := result})
      (steinerUnaryPreparedSuccessorHalted adjacency key result) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := preparedSuccessorThen (preparedSuccessorThen (preparedSuccessorThen prepare flags) scan) stop
  have scheduleSize : n≤ranks.length := by
    simpa only [ranks,List.length_finRange] using steinerUnaryPriorityQueryCandidateCount_le (List.finRange n)
  have ranksFit : ranks.length≤size := by dsimp only [size]; omega
  have keyFit : key.length≤size := by dsimp only [size]; omega
  have querySize : queries.length=key.length*n+ranks.length := by
    simpa only [queries,steinerUnaryPriorityArcQueries,steinerUnaryPriorityQueryRows,
      ite_true,List.length_finRange,key,ranks] using steinerUnaryPriorityQueryRows_length true source (List.finRange n)
  have productFits : key.length*n≤size^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul keyFit (scheduleSize.trans ranksFit)
  have membershipFits : adjacency.length+queries.length ≤ size^2+2*size := by
    rw [querySize]
    dsimp only [size] at *
    omega
  have memberClock : steinerUnarySavedArcTableClock.eval (adjacency.length+queries.length) ≤
      steinerUnarySavedArcTableClock.eval (size^2+2*size) :=
    preparedSuccessorClockMono steinerUnarySavedArcTableClock membershipFits
  have queryClock : steinerUnaryPriorityQueryRowsClock.eval (ranks.length+key.length) ≤
      steinerUnaryPriorityQueryRowsClock.eval size := by
    apply preparedSuccessorClockMono _
    dsimp only [size]
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryPriorityQueryRowsClock.eval (ranks.length+key.length)+
    steinerUnarySavedArcTableClock.eval (adjacency.length+queries.length)+(2*n+4)+1 ≤ _
  simp only [steinerUnaryPreparedSuccessorClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
