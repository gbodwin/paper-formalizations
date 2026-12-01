import OnlineReachabilityPreservers.SteinerUnaryPreparedPriorityMachine
import OnlineReachabilityPreservers.SteinerUnaryPriorityPathAdvanceMachine
import OnlineReachabilityPreservers.SteinerUnaryPriorityPathGateMachine

/-! Execute one guarded move of the old-edge-priority path. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityPathStepArc (n : ℕ) := Fin n × Fin n
private abbrev PriorityPathStepSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityPathStepWord := List PriorityPathStepSymbol
private abbrev PriorityPathStepGate := steinerUnaryPriorityPathGateMachine
private abbrev PriorityPathStepSearch := steinerUnaryPreparedPriorityMachine
private abbrev PriorityPathStepAdvance := steinerUnaryPriorityPathAdvanceMachine
private def priorityPathStepReached : PriorityPathStepSymbol := steinerGraphSeedWordSymbol none
private def priorityPathStepStop : PriorityPathStepSymbol := steinerGraphSeedWordSymbol (some false)
private def priorityPathStepContinue : PriorityPathStepSymbol := steinerGraphSeedWordSymbol (some true)

private instance : DecidableEq PriorityPathStepSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityPathStepSymbol := PriorityPathStepGate.Γk₀Fin
private instance : Fintype PriorityPathStepGate.Λ := PriorityPathStepGate.ΛFin
private instance : Fintype PriorityPathStepGate.σ := PriorityPathStepGate.σFin
private instance : Fintype PriorityPathStepSearch.Λ := PriorityPathStepSearch.ΛFin
private instance : Fintype PriorityPathStepSearch.σ := PriorityPathStepSearch.σFin
private instance : Fintype PriorityPathStepAdvance.Λ := PriorityPathStepAdvance.ΛFin
private instance : Fintype PriorityPathStepAdvance.σ := PriorityPathStepAdvance.σFin

/-- A guarded move reaches the target, stops, or takes the selected priority edge. -/
inductive SteinerUnaryPriorityPathOutcome (n : ℕ) where
  | reached
  | stopped
  | advanced (vertex : Fin n)

/-- The source rule tests the target before fuel, then uses the exact old-edge priority. -/
def steinerUnaryPriorityPathOutcome {n : ℕ} (G H : Arcs (Fin n)) (target : Fin n)
    (fuel : ℕ) (current : Fin n) : SteinerUnaryPriorityPathOutcome n :=
  if current=target then .reached
  else if fuel=0 then .stopped
  else (nextVertex G H (reaches G target) current).elim .stopped .advanced

/-- The result marker distinguishes reaching the target, failure and taking an edge. -/
def encodeSteinerUnaryPriorityPathOutcome {n : ℕ} : SteinerUnaryPriorityPathOutcome n → PriorityPathStepWord
  | .reached => [priorityPathStepReached]
  | .stopped => [priorityPathStepStop]
  | .advanced _ => [priorityPathStepContinue]

private inductive PriorityPathStepLabel where
  | gate (state : PriorityPathStepGate.Λ)
  | gateResult
  | search (state : PriorityPathStepSearch.Λ)
  | searchResult
  | advance (state : PriorityPathStepAdvance.Λ)
  | advanced
  deriving Fintype

private abbrev PriorityPathStepRegister := Option PriorityPathStepSymbol × PriorityPathStepGate.σ ×
  PriorityPathStepSearch.σ × PriorityPathStepAdvance.σ
private abbrev PriorityPathStepCode := StackMachineTag.Program (Fin 35) PriorityPathStepSymbol
  PriorityPathStepLabel PriorityPathStepRegister
private def priorityPathStepInitial : PriorityPathStepRegister :=
  (none,PriorityPathStepGate.initialState,PriorityPathStepSearch.initialState,PriorityPathStepAdvance.initialState)
private def priorityPathStepRecord (symbol : Option PriorityPathStepSymbol) : PriorityPathStepRegister :=
  (symbol,priorityPathStepInitial.2)

private def priorityPathStepGatePorts : Fin 11 → Fin 35 := ![19,20,21,22,23,24,11,29,30,25,32]
private def priorityPathStepGateSlots : Fin 11 ↪ Fin 35 where
  toFun := priorityPathStepGatePorts
  inj' := by
    change ∀ a b : Fin 11, priorityPathStepGatePorts a=priorityPathStepGatePorts b → a=b
    decide

private def priorityPathStepSearchSlots : Fin 19 ↪ Fin 35 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 35 → ℕ) h)

private def priorityPathStepAdvancePorts : Fin 5 → Fin 35 := ![11,13,31,33,34]
private def priorityPathStepAdvanceSlots : Fin 5 ↪ Fin 35 where
  toFun := priorityPathStepAdvancePorts
  inj' := by
    change ∀ a b : Fin 5, priorityPathStepAdvancePorts a=priorityPathStepAdvancePorts b → a=b
    decide

private def priorityPathStepGateTag : StackMachineTag PriorityPathStepSymbol PriorityPathStepSymbol
    PriorityPathStepGate.Λ PriorityPathStepLabel PriorityPathStepGate.σ PriorityPathStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,PriorityPathStepSearch.initialState,PriorityPathStepAdvance.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .gate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityPathStepSearchTag : StackMachineTag PriorityPathStepSymbol PriorityPathStepSymbol
    PriorityPathStepSearch.Λ PriorityPathStepLabel PriorityPathStepSearch.σ PriorityPathStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,PriorityPathStepGate.initialState,s,PriorityPathStepAdvance.initialState)
  readRegister := fun s => s.2.2.1
  writeLabel := .search
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityPathStepAdvanceTag : StackMachineTag PriorityPathStepSymbol PriorityPathStepSymbol
    PriorityPathStepAdvance.Λ PriorityPathStepLabel PriorityPathStepAdvance.σ PriorityPathStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,PriorityPathStepGate.initialState,PriorityPathStepSearch.initialState,s)
  readRegister := fun s => s.2.2.2
  writeLabel := .advance
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityPathStepReset : PriorityPathStepCode → PriorityPathStepCode :=
  load (fun _ => priorityPathStepInitial)
private def priorityPathStepProgram : PriorityPathStepLabel → PriorityPathStepCode
  | .gate state => StackIndexEmbedding.statement priorityPathStepGateSlots <|
      priorityPathStepGateTag.returningStatement .gateResult (PriorityPathStepGate.m state)
  | .gateResult =>
      peek 32 (fun _ seen => priorityPathStepRecord seen) <|
        branch (fun r => decide (r.1=some priorityPathStepContinue))
          (pop 32 (fun _ _ => priorityPathStepInitial) (goto fun _ => .search PriorityPathStepSearch.main))
          (priorityPathStepReset halt)
  | .search state => StackIndexEmbedding.statement priorityPathStepSearchSlots <|
      priorityPathStepSearchTag.returningStatement .searchResult (PriorityPathStepSearch.m state)
  | .searchResult =>
      peek 13 (fun _ seen => priorityPathStepRecord seen) <|
        branch (fun r => decide (r.1=some priorityPathStepStop))
          (pop 13 (fun _ _ => priorityPathStepInitial) (push 32 (fun _ => priorityPathStepStop) halt))
          (priorityPathStepReset (goto fun _ => .advance PriorityPathStepAdvance.main))
  | .advance state => StackIndexEmbedding.statement priorityPathStepAdvanceSlots <|
      priorityPathStepAdvanceTag.returningStatement .advanced (PriorityPathStepAdvance.m state)
  | .advanced => push 32 (fun _ => priorityPathStepContinue) halt

/-- Compose the native gate, old-edge search and optional directed-edge append. -/
abbrev steinerUnaryPriorityPathStepMachine : FinTM2 where
  K := Fin 35
  k₀ := 11
  k₁ := 32
  Γ _ := PriorityPathStepSymbol
  Λ := PriorityPathStepLabel
  σ := PriorityPathStepRegister
  m := priorityPathStepProgram
  main := .gate PriorityPathStepGate.main
  initialState := priorityPathStepInitial

private abbrev PriorityPathStepHost := steinerUnaryPriorityPathStepMachine
private abbrev PriorityPathStepTapes := Fin 35 → PriorityPathStepWord
private structure PriorityPathStepFields where
  old : PriorityPathStepWord := []
  full : PriorityPathStepWord := []
  current : PriorityPathStepWord := []
  chosen : PriorityPathStepWord := []
  ranks : PriorityPathStepWord := []
  reach : PriorityPathStepWord := []
  target : PriorityPathStepWord := []
  fuel : PriorityPathStepWord := []
  path : PriorityPathStepWord := []
  status : PriorityPathStepWord := []
private def priorityPathStepTapes (f : PriorityPathStepFields) : PriorityPathStepTapes :=
  fun p => if p=8 then f.old else if p=11 then f.current else if p=13 then f.chosen else if p=14 then f.full
    else if p=15 then f.ranks else if p=16 then f.reach else if p=29 then f.target else if p=30 then f.fuel
    else if p=31 then f.path else if p=32 then f.status else []
private def priorityPathStepCfg (label : Option PriorityPathStepLabel) (f : PriorityPathStepFields) : PriorityPathStepHost.Cfg :=
  ⟨label,priorityPathStepInitial,priorityPathStepTapes f⟩
private abbrev PriorityPathStepRun (first last : PriorityPathStepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityPathStepHost.step first (some last) ticks

/-- Start at the current vertex and keep the old and full adjacencies available. -/
def steinerUnaryPriorityPathStepStart (old full current ranks reach target fuel path : PriorityPathStepWord) :
    PriorityPathStepHost.Cfg :=
  priorityPathStepCfg (some (.gate PriorityPathStepGate.main)) {old,full,current,ranks,reach,target,fuel,path}

/-- Return the new current key, remaining fuel, reverse path and status along with the shared inputs. -/
def steinerUnaryPriorityPathStepHalted (old full current ranks reach target fuel path status : PriorityPathStepWord) :
    PriorityPathStepHost.Cfg :=
  priorityPathStepCfg none {old,full,current,ranks,reach,target,fuel,path,status}

private def priorityPathStepOne {first last : PriorityPathStepHost.Cfg} (step : PriorityPathStepHost.step first=some last) :
    PriorityPathStepRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityPathStepThen {first middle last : PriorityPathStepHost.Cfg} {x y : ℕ}
    (before : PriorityPathStepRun first middle x) (after : PriorityPathStepRun middle last y) :
    PriorityPathStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityPathStepMountTapes {k : ℕ} (slots : Fin k ↪ Fin 35) (f : PriorityPathStepFields)
    (t : Fin k → PriorityPathStepWord) (extra : PriorityPathStepTapes)
    (atSlots : ∀ i, t i=priorityPathStepTapes f (slots i))
    (passive : ∀ p, (∀ i, slots i≠p) → extra p=priorityPathStepTapes f p) :
    StackIndexEmbedding.tapesAt slots (fun i => (t i).map id) extra=priorityPathStepTapes f := by
  funext p
  by_cases used : ∃ i, slots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin k) : slots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    exact passive p outside

private def priorityPathStepGateExtra (f : PriorityPathStepFields) : PriorityPathStepTapes :=
  priorityPathStepTapes {old := f.old,full := f.full,chosen := f.chosen,ranks := f.ranks,reach := f.reach,path := f.path}
private theorem priorityPathStepGateTapes (f : PriorityPathStepFields) (t : Fin 11 → PriorityPathStepWord)
    (active : ∀ i, t i=priorityPathStepTapes f (priorityPathStepGateSlots i)) :
    StackIndexEmbedding.tapesAt priorityPathStepGateSlots (fun i => (t i).map id) (priorityPathStepGateExtra f) =
      priorityPathStepTapes f := by
  apply priorityPathStepMountTapes _ _ _ _ active
  intro p outside
  simp only [priorityPathStepGateExtra,priorityPathStepTapes,show p≠11 from (outside 6).symm,
    show p≠29 from (outside 7).symm,show p≠30 from (outside 8).symm,show p≠32 from (outside 10).symm,ite_false]

private noncomputable def priorityPathStepGateRun (source target fuel : ℕ) (shared : PriorityPathStepFields) :
    let current := encodeSteinerUnaryPriorityQueryKey source
    let dest := encodeSteinerUnaryPriorityQueryKey target
    let budget := encodeSteinerUnaryPriorityPathFuel fuel
    let remain := encodeSteinerUnaryPriorityPathFuel (if source=target then fuel else fuel-1)
    let initial := {shared with current,target := dest,fuel := budget,status := []}
    let checked := {initial with fuel := remain,status := steinerUnaryPriorityPathGateFlag source target fuel}
    PriorityPathStepRun (priorityPathStepCfg (some (.gate PriorityPathStepGate.main)) initial)
      (priorityPathStepCfg (some .gateResult) checked)
      (steinerUnaryPriorityPathGateClock.eval (current.length+dest.length)) := by
  intro current dest budget remain initial checked
  let first := steinerUnaryPriorityPathGateStart current dest budget
  let last := steinerUnaryPriorityPathGateHalted current dest remain (steinerUnaryPriorityPathGateFlag source target fuel)
  let extra := priorityPathStepGateExtra shared
  let mount := StackIndexEmbedding.mountedReturn priorityPathStepGateSlots priorityPathStepGateTag .gateResult extra
  have native := StackIndexEmbedding.mountedReturn_run priorityPathStepGateSlots priorityPathStepGateTag .gateResult extra
    (base := PriorityPathStepGate.m) (host := priorityPathStepProgram) (fun _ => rfl)
    (steinerUnaryPriorityPathGateMachine_run source target fuel)
  have entered : mount first = priorityPathStepCfg (some (.gate PriorityPathStepGate.main)) initial := by
    apply congrArg (fun t : PriorityPathStepTapes =>
      (⟨some (.gate PriorityPathStepGate.main),priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepGateTapes initial first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityPathStepCfg (some .gateResult) checked := by
    apply congrArg (fun t : PriorityPathStepTapes => (⟨some .gateResult,priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepGateTapes checked last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityPathStepRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def priorityPathStepSearchExtra (f : PriorityPathStepFields) : PriorityPathStepTapes :=
  priorityPathStepTapes {target := f.target,fuel := f.fuel,path := f.path,status := f.status}
private theorem priorityPathStepSearchTapes (f : PriorityPathStepFields) (t : Fin 19 → PriorityPathStepWord)
    (active : ∀ i, t i=priorityPathStepTapes f (priorityPathStepSearchSlots i)) :
    StackIndexEmbedding.tapesAt priorityPathStepSearchSlots (fun i => (t i).map id) (priorityPathStepSearchExtra f) =
      priorityPathStepTapes f := by
  apply priorityPathStepMountTapes _ _ _ _ active
  intro p outside
  simp only [priorityPathStepSearchExtra,priorityPathStepTapes,show p≠8 from (outside 8).symm,
    show p≠11 from (outside 11).symm,show p≠13 from (outside 13).symm,show p≠14 from (outside 14).symm,
    show p≠15 from (outside 15).symm,show p≠16 from (outside 16).symm,ite_false]

private def priorityPathStepShared {n : ℕ} (graph old : List (PriorityPathStepArc n)) (target : Fin n) :
    PriorityPathStepFields :=
  { old := encodeSteinerUnaryCutRowStream old
    full := encodeSteinerUnaryCutRowStream graph
    ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    target := encodeSteinerUnaryPriorityQueryKey target.val }

private noncomputable def priorityPathStepSearchRun {n : ℕ} (graph old : List (PriorityPathStepArc n))
    (source target : Fin n) (fuel path : PriorityPathStepWord) :
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let state := {priorityPathStepShared graph old target with current := key,fuel,path}
    let chosen := encodeSteinerUnaryFirstAlignedFlagRank
      ((nextVertex graph.toFinset old.toFinset (reaches graph.toFinset target) source).map Fin.val)
    PriorityPathStepRun (priorityPathStepCfg (some (.search PriorityPathStepSearch.main)) state)
      (priorityPathStepCfg (some .searchResult) {state with chosen})
      (steinerUnaryPreparedPriorityClock.eval (state.old.length+state.full.length+state.ranks.length+
        key.length+state.reach.length)) := by
  intro key state chosen
  let first := steinerUnaryPreparedPriorityStart state.old state.full key state.ranks state.reach
  let last := steinerUnaryPreparedPriorityHalted state.old state.full key state.ranks state.reach chosen
  let extra := priorityPathStepSearchExtra state
  let mount := StackIndexEmbedding.mountedReturn priorityPathStepSearchSlots priorityPathStepSearchTag .searchResult extra
  have native := StackIndexEmbedding.mountedReturn_run priorityPathStepSearchSlots priorityPathStepSearchTag .searchResult extra
    (base := PriorityPathStepSearch.m) (host := priorityPathStepProgram) (fun _ => rfl)
    (steinerUnaryPreparedPriorityMachine_run graph old source target)
  have entered : mount first = priorityPathStepCfg (some (.search PriorityPathStepSearch.main)) state := by
    apply congrArg (fun t : PriorityPathStepTapes =>
      (⟨some (.search PriorityPathStepSearch.main),priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepSearchTapes state first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityPathStepCfg (some .searchResult) {state with chosen} := by
    apply congrArg (fun t : PriorityPathStepTapes => (⟨some .searchResult,priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepSearchTapes {state with chosen} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityPathStepRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def priorityPathStepAdvanceExtra (f : PriorityPathStepFields) : PriorityPathStepTapes :=
  priorityPathStepTapes
    { old := f.old
      full := f.full
      ranks := f.ranks
      reach := f.reach
      target := f.target
      fuel := f.fuel
      status := f.status }
private theorem priorityPathStepAdvanceTapes (f : PriorityPathStepFields) (t : Fin 5 → PriorityPathStepWord)
    (active : ∀ i, t i=priorityPathStepTapes f (priorityPathStepAdvanceSlots i)) :
    StackIndexEmbedding.tapesAt priorityPathStepAdvanceSlots (fun i => (t i).map id) (priorityPathStepAdvanceExtra f) =
      priorityPathStepTapes f := by
  apply priorityPathStepMountTapes _ _ _ _ active
  intro p outside
  simp only [priorityPathStepAdvanceExtra,priorityPathStepTapes,show p≠11 from (outside 0).symm,
    show p≠13 from (outside 1).symm,show p≠31 from (outside 2).symm,ite_false]

private noncomputable def priorityPathStepAdvanceRun {n : ℕ} (source chosen : Fin n) (shared : PriorityPathStepFields) :
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let v := encodeSteinerUnaryPriorityQueryKey chosen.val
    let row := encodeSteinerUnaryCutRowStream [(source,chosen)]
    let start := {shared with current := u,chosen := v}
    let last := {shared with current := v,chosen := [],path := row.reverse++shared.path}
    PriorityPathStepRun (priorityPathStepCfg (some (.advance PriorityPathStepAdvance.main)) start)
      (priorityPathStepCfg (some .advanced) last)
      (steinerUnaryPriorityPathAdvanceClock.eval (u.length+v.length)) := by
  intro u v row start last
  let first := steinerUnaryPriorityPathAdvanceStart u v shared.path
  let output := steinerUnaryPriorityPathAdvanceHalted v (row.reverse++shared.path)
  let extra := priorityPathStepAdvanceExtra shared
  let mount := StackIndexEmbedding.mountedReturn priorityPathStepAdvanceSlots priorityPathStepAdvanceTag .advanced extra
  have native := StackIndexEmbedding.mountedReturn_run priorityPathStepAdvanceSlots priorityPathStepAdvanceTag .advanced extra
    (base := PriorityPathStepAdvance.m) (host := priorityPathStepProgram) (fun _ => rfl)
    (steinerUnaryPriorityPathAdvanceMachine_run source chosen shared.path)
  have entered : mount first = priorityPathStepCfg (some (.advance PriorityPathStepAdvance.main)) start := by
    apply congrArg (fun t : PriorityPathStepTapes =>
      (⟨some (.advance PriorityPathStepAdvance.main),priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepAdvanceTapes start first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount output = priorityPathStepCfg (some .advanced) last := by
    apply congrArg (fun t : PriorityPathStepTapes => (⟨some .advanced,priorityPathStepInitial,t⟩ : PriorityPathStepHost.Cfg))
    apply priorityPathStepAdvanceTapes last output.stk
    intro i
    fin_cases i <;> rfl
  change PriorityPathStepRun (mount first) (mount output) _ at native
  rw [entered,returned] at native
  exact native

private theorem priorityPathStepSetStatus (f : PriorityPathStepFields) (word : PriorityPathStepWord) :
    Function.update (priorityPathStepTapes f) 32 word=priorityPathStepTapes {f with status := word} := by
  funext p
  by_cases same : p=32
  · subst p
    rfl
  · simp [priorityPathStepTapes,same]
private theorem priorityPathStepSetChosen (f : PriorityPathStepFields) (word : PriorityPathStepWord) :
    Function.update (priorityPathStepTapes f) 13 word=priorityPathStepTapes {f with chosen := word} := by
  funext p
  by_cases same : p=13
  · subst p
    rfl
  · simp [priorityPathStepTapes,same]

private def priorityPathStepStopAtGate (reached : Bool) (f : PriorityPathStepFields) :
    let status := [if reached then priorityPathStepReached else priorityPathStepStop]
    PriorityPathStepRun (priorityPathStepCfg (some .gateResult) {f with status})
      (priorityPathStepCfg none {f with status}) 1 := by
  intro status
  apply priorityPathStepOne
  cases reached <;> rfl

private def priorityPathStepPassGate (f : PriorityPathStepFields) :
    PriorityPathStepRun (priorityPathStepCfg (some .gateResult) {f with status := [priorityPathStepContinue]})
      (priorityPathStepCfg (some (.search PriorityPathStepSearch.main)) {f with status := []}) 1 := by
  apply priorityPathStepOne
  change some (⟨some (.search PriorityPathStepSearch.main),priorityPathStepInitial,Function.update
    (priorityPathStepTapes {f with status := [priorityPathStepContinue]}) 32 []⟩ : PriorityPathStepHost.Cfg) = _
  rw [priorityPathStepSetStatus]
  rfl

private def priorityPathStepStopAtSearch (f : PriorityPathStepFields) (empty : f.status=[]) :
    PriorityPathStepRun (priorityPathStepCfg (some .searchResult) {f with chosen := [priorityPathStepStop]})
      (priorityPathStepCfg none {f with chosen := [],status := [priorityPathStepStop]}) 1 := by
  apply priorityPathStepOne
  change some (⟨none,priorityPathStepInitial,Function.update
    (Function.update (priorityPathStepTapes {f with chosen := [priorityPathStepStop]}) 13 []) 32
    (priorityPathStepStop::f.status)⟩ : PriorityPathStepHost.Cfg) = _
  rw [empty,priorityPathStepSetChosen,priorityPathStepSetStatus]
  rfl

private def priorityPathStepPassSearch (f : PriorityPathStepFields) (rank : ℕ) :
    let chosen := encodeSteinerUnaryFirstAlignedFlagRank (some rank)
    PriorityPathStepRun (priorityPathStepCfg (some .searchResult) {f with chosen})
      (priorityPathStepCfg (some (.advance PriorityPathStepAdvance.main)) {f with chosen}) 1 := by
  intro chosen
  apply priorityPathStepOne
  cases rank <;> rfl

private def priorityPathStepEmitAdvance (f : PriorityPathStepFields) (empty : f.status=[]) :
    PriorityPathStepRun (priorityPathStepCfg (some .advanced) f)
      (priorityPathStepCfg none {f with status := [priorityPathStepContinue]}) 1 := by
  apply priorityPathStepOne
  change some (⟨none,priorityPathStepInitial,Function.update
    (priorityPathStepTapes f) 32 (priorityPathStepContinue::f.status)⟩ : PriorityPathStepHost.Cfg) = _
  rw [empty,priorityPathStepSetStatus]
  rfl

private theorem priorityPathStepClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private theorem priorityPathStepKeyLength {n : ℕ} (vertex : Fin n) :
    (encodeSteinerUnaryPriorityQueryKey vertex.val).length ≤ n := by
  have rank := vertex.isLt
  simp only [encodeSteinerUnaryPriorityQueryKey,List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- A single step has a polynomial clock in its shared words and endpoint keys. -/
noncomputable def steinerUnaryPriorityPathStepClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityPathGateClock+steinerUnaryPreparedPriorityClock+
    steinerUnaryPriorityPathAdvanceClock.comp (Polynomial.C 2*X)+Polynomial.C 3

/-- The native step reports the exact outcome and extends the path precisely when it takes an edge. -/
noncomputable def steinerUnaryPriorityPathStepMachine_run {n : ℕ} (graph old : List (PriorityPathStepArc n))
    (source target : Fin n) (fuel : ℕ) (path : PriorityPathStepWord) :
    let base := priorityPathStepShared graph old target
    let key := encodeSteinerUnaryPriorityQueryKey source.val
    let status := steinerUnaryPriorityPathOutcome graph.toFinset old.toFinset target fuel source
    let cursor := match status with
      | .advanced vertex => encodeSteinerUnaryPriorityQueryKey vertex.val
      | _ => key
    let advanced := match status with
      | .advanced vertex => (encodeSteinerUnaryCutRowStream [(source,vertex)]).reverse++path
      | _ => path
    let remaining := encodeSteinerUnaryPriorityPathFuel (if source=target then fuel else fuel-1)
    let size := base.old.length+base.full.length+base.ranks.length+base.reach.length+key.length+base.target.length
    PriorityPathStepRun (steinerUnaryPriorityPathStepStart base.old base.full key base.ranks base.reach base.target
        (encodeSteinerUnaryPriorityPathFuel fuel) path)
      (steinerUnaryPriorityPathStepHalted base.old base.full cursor base.ranks base.reach base.target remaining advanced
        (encodeSteinerUnaryPriorityPathOutcome status)) (steinerUnaryPriorityPathStepClock.eval size) := by
  intro base key status cursor advanced remaining size
  let shared := {base with path}
  let start := steinerUnaryPriorityPathStepStart base.old base.full key base.ranks base.reach base.target
    (encodeSteinerUnaryPriorityPathFuel fuel) path
  let final := steinerUnaryPriorityPathStepHalted base.old base.full cursor base.ranks base.reach base.target remaining advanced
    (encodeSteinerUnaryPriorityPathOutcome status)
  let gateCost := steinerUnaryPriorityPathGateClock.eval (key.length+base.target.length)
  let searchCost := steinerUnaryPreparedPriorityClock.eval
    (base.old.length+base.full.length+base.ranks.length+key.length+base.reach.length)
  have gateBound : gateCost≤steinerUnaryPriorityPathGateClock.eval size := by
    apply priorityPathStepClockMono _
    dsimp only [size]
    omega
  have searchBound : searchCost≤steinerUnaryPreparedPriorityClock.eval size := by
    apply priorityPathStepClockMono _
    dsimp only [size]
    omega
  have remainingFits : n≤size := by
    have count := steinerUnaryPriorityQueryCandidateCount_le (List.finRange n)
    change (List.finRange n).length≤base.ranks.length at count
    rw [List.length_finRange] at count
    dsimp only [size]
    omega
  have gate := priorityPathStepGateRun source.val target.val fuel shared
  have valSame : source.val=target.val ↔ source=target := Fin.ext_iff.symm
  let state := {shared with current := key,fuel := remaining}
  have toGate : PriorityPathStepRun start
      (priorityPathStepCfg (some .gateResult) {state with status := steinerUnaryPriorityPathGateFlag source.val target.val fuel})
      gateCost := by
    simpa only [start,steinerUnaryPriorityPathStepStart,state,shared,base,priorityPathStepShared,key,gateCost,remaining,valSame]
      using gate
  have monoClock (cost : ℕ)
      (covers : cost≤steinerUnaryPriorityPathGateClock.eval size+steinerUnaryPreparedPriorityClock.eval size+
        steinerUnaryPriorityPathAdvanceClock.eval (2*size)+3) :
      cost≤steinerUnaryPriorityPathStepClock.eval size := by
    simpa only [steinerUnaryPriorityPathStepClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X] using covers
  change PriorityPathStepRun start final _
  by_cases same : source=target
  · have gateFlag : steinerUnaryPriorityPathGateFlag source.val target.val fuel=[priorityPathStepReached] := by
      simp only [steinerUnaryPriorityPathGateFlag,same,ite_true]; rfl
    rw [gateFlag] at toGate
    have stop := priorityPathStepStopAtGate true state
    have all := priorityPathStepThen toGate stop
    have finalState : final=priorityPathStepCfg none {state with status := [priorityPathStepReached]} := by
      simp only [final,cursor,advanced,status,steinerUnaryPriorityPathOutcome,same,ite_true,
        encodeSteinerUnaryPriorityPathOutcome,state,shared,steinerUnaryPriorityPathStepHalted]; rfl
    rw [finalState]
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (monoClock _ (by omega))⟩
  · cases fuel with
    | zero =>
      have gateFlag : steinerUnaryPriorityPathGateFlag source.val target.val 0=[priorityPathStepStop] := by
        simp only [steinerUnaryPriorityPathGateFlag,valSame,same,ite_false,ite_true]; rfl
      rw [gateFlag] at toGate
      have stop := priorityPathStepStopAtGate false state
      have all := priorityPathStepThen toGate stop
      have finalState : final=priorityPathStepCfg none {state with status := [priorityPathStepStop]} := by
        simp only [final,cursor,advanced,status,steinerUnaryPriorityPathOutcome,same,ite_false,ite_true,
          encodeSteinerUnaryPriorityPathOutcome,state,shared,steinerUnaryPriorityPathStepHalted]; rfl
      rw [finalState]
      exact ⟨all.toEvalsTo,all.steps_le_m.trans (monoClock _ (by omega))⟩
    | succ available =>
      have gateFlag : steinerUnaryPriorityPathGateFlag source.val target.val (available+1)=[priorityPathStepContinue] := by
        simp only [steinerUnaryPriorityPathGateFlag,valSame,same,ite_false,Nat.succ_ne_zero]; rfl
      rw [gateFlag] at toGate
      have proceed := priorityPathStepPassGate state
      have search := priorityPathStepSearchRun graph old source target remaining path
      have choose := priorityPathStepThen (priorityPathStepThen toGate proceed) search
      change PriorityPathStepRun start
        (priorityPathStepCfg (some .searchResult) {state with chosen :=
          (encodeSteinerUnaryFirstAlignedFlagRank
            ((nextVertex graph.toFinset old.toFinset (reaches graph.toFinset target) source).map Fin.val))})
        (gateCost+1+searchCost) at choose
      cases selected : nextVertex graph.toFinset old.toFinset (reaches graph.toFinset target) source with
      | none =>
        rw [selected] at choose
        have stop := priorityPathStepStopAtSearch state rfl
        have all := priorityPathStepThen choose stop
        have finalState : final=priorityPathStepCfg none {state with chosen := [],status := [priorityPathStepStop]} := by
          simp only [final,cursor,advanced,status,steinerUnaryPriorityPathOutcome,same,ite_false,Nat.succ_ne_zero,
            selected,Option.elim_none,encodeSteinerUnaryPriorityPathOutcome,state,shared,steinerUnaryPriorityPathStepHalted]
        rw [finalState]
        exact ⟨all.toEvalsTo,all.steps_le_m.trans (monoClock _ (by omega))⟩
      | some vertex =>
        rw [selected] at choose
        let next := encodeSteinerUnaryPriorityQueryKey vertex.val
        let extended := (encodeSteinerUnaryCutRowStream [(source,vertex)]).reverse++path
        have inspect := priorityPathStepPassSearch state vertex.val
        have advance := priorityPathStepAdvanceRun source vertex state
        have output := priorityPathStepEmitAdvance {state with current := next,chosen := [],path := extended} rfl
        have all := priorityPathStepThen (priorityPathStepThen (priorityPathStepThen choose inspect) advance) output
        let finished := {state with current := next,chosen := [],path := extended,status := [priorityPathStepContinue]}
        have finalState : final=priorityPathStepCfg none finished := by
          simp only [final,cursor,advanced,status,steinerUnaryPriorityPathOutcome,same,ite_false,Nat.succ_ne_zero,
            selected,Option.elim_some,encodeSteinerUnaryPriorityPathOutcome,state,shared,steinerUnaryPriorityPathStepHalted,
            next,extended,finished]
        rw [finalState]
        have nextFit : next.length≤n := priorityPathStepKeyLength vertex
        have currentFit : key.length≤size := by dsimp only [size]; omega
        have advanceFit : key.length+next.length≤2*size := by omega
        have advanceBound : steinerUnaryPriorityPathAdvanceClock.eval (key.length+next.length) ≤
            steinerUnaryPriorityPathAdvanceClock.eval (2*size) :=
          priorityPathStepClockMono _ advanceFit
        refine ⟨all.toEvalsTo,all.steps_le_m.trans (monoClock _ ?_)⟩
        change gateCost+1+searchCost+1+steinerUnaryPriorityPathAdvanceClock.eval (key.length+next.length)+1 ≤ _
        omega

end OnlineReachabilityPreservers
