import OnlineReachabilityPreservers.SteinerUnaryPriorityPathStepMachine

/-! Repeat the native guarded priority step and return the exact bounded path. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityPathLoopArc (n : ℕ) := Fin n × Fin n
private abbrev PriorityPathLoopSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityPathLoopWord := List PriorityPathLoopSymbol
private abbrev PriorityPathLoopChild := steinerUnaryPriorityPathStepMachine
private def priorityPathLoopReached : PriorityPathLoopSymbol := steinerGraphSeedWordSymbol none
private def priorityPathLoopContinue : PriorityPathLoopSymbol := steinerGraphSeedWordSymbol (some true)
private def priorityPathLoopSuccess : PriorityPathLoopSymbol := .inl ()

private instance : DecidableEq PriorityPathLoopSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityPathLoopSymbol := PriorityPathLoopChild.Γk₀Fin
private instance : Fintype PriorityPathLoopChild.Λ := PriorityPathLoopChild.ΛFin
private instance : Fintype PriorityPathLoopChild.σ := PriorityPathLoopChild.σFin

/-- A success marker is followed by the accumulated prefix and the remaining path in order. -/
def encodeSteinerUnaryPriorityPathAnswer {n : ℕ} (reversePrefix : PriorityPathLoopWord) :
    Option (List (PriorityPathLoopArc n)) → PriorityPathLoopWord
  | none => []
  | some path => priorityPathLoopSuccess::(reversePrefix.reverse++encodeSteinerUnaryCutRowStream path)

private inductive PriorityPathLoopClear where
  | path | current | fuel
  deriving DecidableEq
private instance : Fintype PriorityPathLoopClear where
  elems := {.path,.current,.fuel}
  complete stage := by cases stage <;> decide

private inductive PriorityPathLoopLabel where
  | step (state : PriorityPathLoopChild.Λ)
  | inspect | emit
  | clear (stage : PriorityPathLoopClear)
  deriving Fintype

private abbrev PriorityPathLoopRegister := Option PriorityPathLoopSymbol × PriorityPathLoopChild.σ
private abbrev PriorityPathLoopProgram := StackMachineTag.Program (Fin 36) PriorityPathLoopSymbol
  PriorityPathLoopLabel PriorityPathLoopRegister
private def priorityPathLoopInitial : PriorityPathLoopRegister := (none,PriorityPathLoopChild.initialState)
private def priorityPathLoopRecord (seen : Option PriorityPathLoopSymbol) : PriorityPathLoopRegister :=
  (seen,PriorityPathLoopChild.initialState)
private def priorityPathLoopGoto (label : PriorityPathLoopLabel) : PriorityPathLoopProgram :=
  load (fun _ => priorityPathLoopInitial) (goto fun _ => label)

private def priorityPathLoopClearPort : PriorityPathLoopClear → Fin 36
  | .path => 31
  | .current => 11
  | .fuel => 30
private def priorityPathLoopClearAfter : PriorityPathLoopClear → Option PriorityPathLoopLabel
  | .path => some (.clear .current)
  | .current => some (.clear .fuel)
  | .fuel => none

private def priorityPathLoopEmit : StackPrefixMove (Fin 36) PriorityPathLoopSymbol PriorityPathLoopLabel PriorityPathLoopRegister where
  source := 31
  destination := 35
  apart := by decide
  delimiter := none
  insert := [priorityPathLoopSuccess]
  again := .emit
  after := some (.clear .current)
  initial := priorityPathLoopInitial
  record := priorityPathLoopRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityPathLoopSlots : Fin 35 ↪ Fin 36 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 36 → ℕ) eq)

private def priorityPathLoopTag : StackMachineTag PriorityPathLoopSymbol PriorityPathLoopSymbol
    PriorityPathLoopChild.Λ PriorityPathLoopLabel PriorityPathLoopChild.σ PriorityPathLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityPathLoopProgram : PriorityPathLoopLabel → PriorityPathLoopProgram
  | .step state => StackIndexEmbedding.statement priorityPathLoopSlots <|
      priorityPathLoopTag.returningStatement .inspect (PriorityPathLoopChild.m state)
  | .inspect =>
      pop 32 (fun _ seen => priorityPathLoopRecord seen) <|
        branch (fun r => decide (r.1=some priorityPathLoopContinue))
          (priorityPathLoopGoto (.step PriorityPathLoopChild.main))
          (branch (fun r => decide (r.1=some priorityPathLoopReached))
            (priorityPathLoopGoto .emit)
            (priorityPathLoopGoto (.clear .path)))
  | .emit => priorityPathLoopEmit.code
  | .clear stage =>
      pop (priorityPathLoopClearPort stage) (fun _ seen => priorityPathLoopRecord seen) <|
        branch (fun r => r.1.isSome)
          (priorityPathLoopGoto (.clear stage))
          (load (fun _ => priorityPathLoopInitial)
            ((priorityPathLoopClearAfter stage).elim halt fun label => goto fun _ => label))

/-- Run the native steps to completion using the exact prepared reaching flags. -/
abbrev steinerUnaryPriorityPathLoopMachine : FinTM2 where
  K := Fin 36
  k₀ := 11
  k₁ := 35
  Γ _ := PriorityPathLoopSymbol
  Λ := PriorityPathLoopLabel
  σ := PriorityPathLoopRegister
  m := priorityPathLoopProgram
  main := .step PriorityPathLoopChild.main
  initialState := priorityPathLoopInitial

private abbrev PriorityPathLoopHost := steinerUnaryPriorityPathLoopMachine
private abbrev PriorityPathLoopTapes := Fin 36 → PriorityPathLoopWord
private structure PriorityPathLoopFields where
  old : PriorityPathLoopWord := []
  full : PriorityPathLoopWord := []
  current : PriorityPathLoopWord := []
  ranks : PriorityPathLoopWord := []
  reach : PriorityPathLoopWord := []
  target : PriorityPathLoopWord := []
  fuel : PriorityPathLoopWord := []
  path : PriorityPathLoopWord := []
  status : PriorityPathLoopWord := []
  output : PriorityPathLoopWord := []
private def priorityPathLoopTapes (f : PriorityPathLoopFields) : PriorityPathLoopTapes :=
  fun p => if p=8 then f.old else if p=11 then f.current else if p=14 then f.full else if p=15 then f.ranks
    else if p=16 then f.reach else if p=29 then f.target else if p=30 then f.fuel else if p=31 then f.path
    else if p=32 then f.status else if p=35 then f.output else []
private def priorityPathLoopCfg (label : Option PriorityPathLoopLabel) (f : PriorityPathLoopFields) : PriorityPathLoopHost.Cfg :=
  ⟨label,priorityPathLoopInitial,priorityPathLoopTapes f⟩
private abbrev PriorityPathLoopRun (first last : PriorityPathLoopHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityPathLoopHost.step first (some last) ticks

/-- Start the loop with the source, target, fuel and shared graph words on separate tapes. -/
def steinerUnaryPriorityPathLoopStart (old full current ranks reach target fuel reversePrefix : PriorityPathLoopWord) :
    PriorityPathLoopHost.Cfg :=
  priorityPathLoopCfg (some (.step PriorityPathLoopChild.main))
    {old,full,current,ranks,reach,target,fuel,path := reversePrefix}

/-- Return the path answer on tape thirty-five and preserve the shared graph and target words. -/
def steinerUnaryPriorityPathLoopHalted (old full ranks reach target output : PriorityPathLoopWord) :
    PriorityPathLoopHost.Cfg :=
  priorityPathLoopCfg none {old,full,ranks,reach,target,output}

private def priorityPathLoopOne {first last : PriorityPathLoopHost.Cfg} (step : PriorityPathLoopHost.step first=some last) :
    PriorityPathLoopRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityPathLoopThen {first middle last : PriorityPathLoopHost.Cfg} {x y : ℕ}
    (before : PriorityPathLoopRun first middle x) (after : PriorityPathLoopRun middle last y) :
    PriorityPathLoopRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def priorityPathLoopClearField (stage : PriorityPathLoopClear) (f : PriorityPathLoopFields)
    (word : PriorityPathLoopWord) : PriorityPathLoopFields :=
  match stage with
  | .path => {f with path := word}
  | .current => {f with current := word}
  | .fuel => {f with fuel := word}

private theorem priorityPathLoopClearTapes (stage : PriorityPathLoopClear) (f : PriorityPathLoopFields)
    (word : PriorityPathLoopWord) :
    Function.update (priorityPathLoopTapes f) (priorityPathLoopClearPort stage) word =
      priorityPathLoopTapes (priorityPathLoopClearField stage f word) := by
  funext p
  cases stage <;> fin_cases p <;> rfl

private theorem priorityPathLoopClearOverwrite (stage : PriorityPathLoopClear) (f : PriorityPathLoopFields)
    (old next : PriorityPathLoopWord) :
    priorityPathLoopClearField stage (priorityPathLoopClearField stage f old) next =
      priorityPathLoopClearField stage f next := by cases stage <;> rfl

private theorem priorityPathLoopClearAt (stage : PriorityPathLoopClear) (f : PriorityPathLoopFields)
    (word : PriorityPathLoopWord) :
    priorityPathLoopTapes (priorityPathLoopClearField stage f word) (priorityPathLoopClearPort stage)=word := by
  cases stage <;> rfl

private def priorityPathLoopClearRun (stage : PriorityPathLoopClear) (f : PriorityPathLoopFields)
    (word : PriorityPathLoopWord) :
    PriorityPathLoopRun (priorityPathLoopCfg (some (.clear stage)) (priorityPathLoopClearField stage f word))
      (priorityPathLoopCfg (priorityPathLoopClearAfter stage) (priorityPathLoopClearField stage f []))
      (word.length+1) := by
  induction word with
  | nil =>
    apply priorityPathLoopOne
    change some (TM2.stepAux (priorityPathLoopProgram (.clear stage)) priorityPathLoopInitial
      (priorityPathLoopTapes (priorityPathLoopClearField stage f []))) = _
    simp only [priorityPathLoopProgram,TM2.stepAux,priorityPathLoopClearAt,List.head?_nil,List.tail_nil,
      priorityPathLoopRecord,Option.isSome_none,Bool.cond_false,priorityPathLoopClearTapes,priorityPathLoopClearOverwrite]
    cases stage <;> rfl
  | cons mark word ih =>
    have popOne : PriorityPathLoopRun
        (priorityPathLoopCfg (some (.clear stage)) (priorityPathLoopClearField stage f (mark::word)))
        (priorityPathLoopCfg (some (.clear stage)) (priorityPathLoopClearField stage f word)) 1 := by
      apply priorityPathLoopOne
      change some (TM2.stepAux (priorityPathLoopProgram (.clear stage)) priorityPathLoopInitial
        (priorityPathLoopTapes (priorityPathLoopClearField stage f (mark::word)))) = _
      simp only [priorityPathLoopProgram,TM2.stepAux,priorityPathLoopClearAt,List.head?_cons,List.tail_cons,
        priorityPathLoopRecord,Option.isSome_some,Bool.cond_true,priorityPathLoopGoto,
        priorityPathLoopClearTapes,priorityPathLoopClearOverwrite]
      rfl
    have all := priorityPathLoopThen popOne ih
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

private theorem priorityPathLoopSetOutput (f : PriorityPathLoopFields) (word : PriorityPathLoopWord) :
    Function.update (priorityPathLoopTapes f) 35 word=priorityPathLoopTapes {f with output := word} := by
  funext p
  by_cases same : p=35
  · subst p
    rfl
  · simp [priorityPathLoopTapes,same]

private def priorityPathLoopEmitRun (f : PriorityPathLoopFields) (empty : f.output=[]) :
    PriorityPathLoopRun (priorityPathLoopCfg (some .emit) f)
      (priorityPathLoopCfg (some (.clear .current))
        {f with path := [],output := priorityPathLoopSuccess::f.path.reverse}) (f.path.length+1) := by
  have emit := priorityPathLoopEmit.runAll (host := priorityPathLoopProgram) rfl f.path (priorityPathLoopTapes f) rfl rfl
  change PriorityPathLoopRun (priorityPathLoopCfg (some .emit) f)
    ⟨some (.clear .current),priorityPathLoopInitial,Function.update
      (Function.update (priorityPathLoopTapes f) 35 ([priorityPathLoopSuccess]++f.path.reverse++f.output)) 31 []⟩
    (f.path.length+1) at emit
  simp only [empty,List.append_nil,List.singleton_append,priorityPathLoopSetOutput] at emit
  have update : Function.update (priorityPathLoopTapes {f with output := priorityPathLoopSuccess::f.path.reverse})
      (31 : Fin 36) []=priorityPathLoopTapes {f with path := [],output := priorityPathLoopSuccess::f.path.reverse} :=
    priorityPathLoopClearTapes .path {f with output := priorityPathLoopSuccess::f.path.reverse} []
  rw [update] at emit
  exact emit

private def priorityPathLoopFinish (success : Bool) (shared : PriorityPathLoopFields) (current fuel path : PriorityPathLoopWord) :
    let input := {shared with current,fuel,path,status := [],output := []}
    let label := if success then PriorityPathLoopLabel.emit else .clear .path
    let answer := if success then priorityPathLoopSuccess::path.reverse else []
    PriorityPathLoopRun (priorityPathLoopCfg (some label) input)
      (steinerUnaryPriorityPathLoopHalted shared.old shared.full shared.ranks shared.reach shared.target answer)
      (path.length+current.length+fuel.length+3) := by
  intro input label answer
  let middle := {input with path := [],output := answer}
  have first : PriorityPathLoopRun (priorityPathLoopCfg (some label) input)
      (priorityPathLoopCfg (some (.clear .current)) middle) (path.length+1) := by
    cases success
    · exact priorityPathLoopClearRun .path input path
    · exact priorityPathLoopEmitRun input rfl
  have clearCurrent := priorityPathLoopClearRun .current middle current
  have clearFuel := priorityPathLoopClearRun .fuel {middle with current := []} fuel
  have all := priorityPathLoopThen (priorityPathLoopThen first clearCurrent) clearFuel
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem priorityPathLoopChildTapes (f : PriorityPathLoopFields) (t : Fin 35 → PriorityPathLoopWord)
    (atSlots : ∀ i, t i=priorityPathLoopTapes f (priorityPathLoopSlots i)) :
    StackIndexEmbedding.tapesAt priorityPathLoopSlots (fun i => (t i).map id) (priorityPathLoopTapes {output := f.output}) =
      priorityPathLoopTapes f := by
  funext p
  by_cases low : p.val<35
  · let i : Fin 35 := ⟨p.val,low⟩
    have same : priorityPathLoopSlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 35) : priorityPathLoopSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityPathLoopTapes,show p≠8 from (outside 8).symm,show p≠11 from (outside 11).symm,
      show p≠14 from (outside 14).symm,show p≠15 from (outside 15).symm,show p≠16 from (outside 16).symm,
      show p≠29 from (outside 29).symm,show p≠30 from (outside 30).symm,show p≠31 from (outside 31).symm,
      show p≠32 from (outside 32).symm,ite_false]

private def priorityPathLoopShared {n : ℕ} (graph old : List (PriorityPathLoopArc n)) (target : Fin n) :
    PriorityPathLoopFields :=
  { old := encodeSteinerUnaryCutRowStream old
    full := encodeSteinerUnaryCutRowStream graph
    ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    target := encodeSteinerUnaryPriorityQueryKey target.val }

private def priorityPathLoopFixedSize (shared : PriorityPathLoopFields) : ℕ :=
  shared.old.length+shared.full.length+shared.ranks.length+shared.reach.length+shared.target.length

private noncomputable def priorityPathLoopStepRun {n : ℕ} (graph old : List (PriorityPathLoopArc n)) (source target : Fin n)
    (fuel : ℕ) (pathSoFar : PriorityPathLoopWord) :
    let shared := priorityPathLoopShared graph old target
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let outcome := steinerUnaryPriorityPathOutcome graph.toFinset old.toFinset target fuel source
    let v := match outcome with
      | .advanced vertex => encodeSteinerUnaryPriorityQueryKey vertex.val
      | _ => u
    let path := match outcome with
      | .advanced vertex => (encodeSteinerUnaryCutRowStream [(source,vertex)]).reverse++pathSoFar
      | _ => pathSoFar
    let remaining := encodeSteinerUnaryPriorityPathFuel (if source=target then fuel else fuel-1)
    let marker := encodeSteinerUnaryPriorityPathOutcome outcome
    PriorityPathLoopRun (steinerUnaryPriorityPathLoopStart shared.old shared.full u shared.ranks shared.reach shared.target
        (encodeSteinerUnaryPriorityPathFuel fuel) pathSoFar)
      (priorityPathLoopCfg (some .inspect) {shared with current := v,fuel := remaining,path,status := marker})
      (steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)) := by
  intro shared u outcome v path remaining marker
  let first := steinerUnaryPriorityPathStepStart shared.old shared.full u shared.ranks shared.reach shared.target
    (encodeSteinerUnaryPriorityPathFuel fuel) pathSoFar
  let last := steinerUnaryPriorityPathStepHalted shared.old shared.full v shared.ranks shared.reach shared.target remaining path marker
  let extra := priorityPathLoopTapes {}
  let mount := StackIndexEmbedding.mountedReturn priorityPathLoopSlots priorityPathLoopTag .inspect extra
  have native := StackIndexEmbedding.mountedReturn_run priorityPathLoopSlots priorityPathLoopTag .inspect extra
    (base := PriorityPathLoopChild.m) (host := priorityPathLoopProgram) (fun _ => rfl)
    (steinerUnaryPriorityPathStepMachine_run graph old source target fuel pathSoFar)
  have entered : mount first = steinerUnaryPriorityPathLoopStart shared.old shared.full u shared.ranks shared.reach shared.target
      (encodeSteinerUnaryPriorityPathFuel fuel) pathSoFar := by
    apply congrArg (fun tapes : PriorityPathLoopTapes =>
      (⟨some (.step PriorityPathLoopChild.main),priorityPathLoopInitial,tapes⟩ : PriorityPathLoopHost.Cfg))
    apply priorityPathLoopChildTapes {shared with current := u,fuel := encodeSteinerUnaryPriorityPathFuel fuel,path := pathSoFar} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityPathLoopCfg (some .inspect) {shared with current := v,fuel := remaining,path,status := marker} := by
    apply congrArg (fun tapes : PriorityPathLoopTapes =>
      (⟨some .inspect,priorityPathLoopInitial,tapes⟩ : PriorityPathLoopHost.Cfg))
    apply priorityPathLoopChildTapes {shared with current := v,fuel := remaining,path,status := marker} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityPathLoopRun (mount first) (mount last)
    (steinerUnaryPriorityPathStepClock.eval
      (shared.old.length+shared.full.length+shared.ranks.length+shared.reach.length+u.length+shared.target.length)) at native
  rw [entered,returned] at native
  have size : shared.old.length+shared.full.length+shared.ranks.length+shared.reach.length+u.length+shared.target.length =
      priorityPathLoopFixedSize shared+u.length := by simp only [priorityPathLoopFixedSize]; omega
  rw [size] at native
  exact native

private def priorityPathLoopAfter {n : ℕ} : SteinerUnaryPriorityPathOutcome n → PriorityPathLoopLabel
  | .reached => .emit
  | .stopped => .clear .path
  | .advanced _ => .step PriorityPathLoopChild.main

private def priorityPathLoopInspect {n : ℕ} (outcome : SteinerUnaryPriorityPathOutcome n) (f : PriorityPathLoopFields) :
    PriorityPathLoopRun (priorityPathLoopCfg (some .inspect) {f with status := encodeSteinerUnaryPriorityPathOutcome outcome})
      (priorityPathLoopCfg (some (priorityPathLoopAfter outcome)) {f with status := []}) 1 := by
  apply priorityPathLoopOne
  cases outcome with
  | reached =>
    apply congrArg some
    apply congrArg (fun t : PriorityPathLoopTapes => (⟨some .emit,priorityPathLoopInitial,t⟩ : PriorityPathLoopHost.Cfg))
    funext p
    fin_cases p <;> rfl
  | stopped =>
    apply congrArg some
    apply congrArg (fun t : PriorityPathLoopTapes => (⟨some (.clear .path),priorityPathLoopInitial,t⟩ : PriorityPathLoopHost.Cfg))
    funext p
    fin_cases p <;> rfl
  | advanced vertex =>
    apply congrArg some
    apply congrArg (fun t : PriorityPathLoopTapes =>
      (⟨some (.step PriorityPathLoopChild.main),priorityPathLoopInitial,t⟩ : PriorityPathLoopHost.Cfg))
    funext p
    fin_cases p <;> rfl

private theorem priorityPathLoopClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

private theorem priorityPathLoopKeyLength {n : ℕ} (u : Fin n) :
    (encodeSteinerUnaryPriorityQueryKey u.val).length≤n := by
  have fits := u.isLt
  simp only [encodeSteinerUnaryPriorityQueryKey,List.length_append,List.length_replicate,List.length_singleton]
  omega

private theorem priorityPathLoopRow {n : ℕ} (edge : PriorityPathLoopArc n) (tail : List (PriorityPathLoopArc n)) :
    encodeSteinerUnaryCutRowStream (edge::tail) =
      encodeSteinerUnaryCutRowStream [edge]++encodeSteinerUnaryCutRowStream tail := by
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues edge]++tail.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem priorityPathLoopPrepend {n : ℕ} (edge : PriorityPathLoopArc n) (pathSoFar : PriorityPathLoopWord)
    (rest : Option (List (PriorityPathLoopArc n))) :
    encodeSteinerUnaryPriorityPathAnswer pathSoFar (rest.map (List.cons edge)) =
      encodeSteinerUnaryPriorityPathAnswer ((encodeSteinerUnaryCutRowStream [edge]).reverse++pathSoFar) rest := by
  cases rest
  · rfl
  · simp only [Option.map_some,encodeSteinerUnaryPriorityPathAnswer]
    rw [priorityPathLoopRow,List.reverse_append,List.reverse_reverse]
    simp only [List.append_assoc]

private theorem priorityPathLoopRowLen {n : ℕ} (u v : Fin n) :
    (encodeSteinerUnaryCutRowStream [(u,v)]).length≤2*n := by
  have hu := u.isLt
  have hv := v.isLt
  simp only [encodeSteinerUnaryCutRowStream,List.length_map,List.map_cons,List.map_nil,
    steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] from rfl,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem priorityPathLoopFuelLen (fuel : ℕ) : (encodeSteinerUnaryPriorityPathFuel fuel).length=fuel :=
  List.length_replicate

private noncomputable def priorityPathLoopFrom {n : ℕ} (graph old : List (PriorityPathLoopArc n)) (target : Fin n)
    (fuel : ℕ) (source : Fin n) (pathSoFar : PriorityPathLoopWord) :
    let shared := priorityPathLoopShared graph old target
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let result := growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target fuel source
    let perStep := steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+n)+2*n+1
    PriorityPathLoopRun (steinerUnaryPriorityPathLoopStart shared.old shared.full u shared.ranks shared.reach shared.target
        (encodeSteinerUnaryPriorityPathFuel fuel) pathSoFar)
      (steinerUnaryPriorityPathLoopHalted shared.old shared.full shared.ranks shared.reach shared.target
        (encodeSteinerUnaryPriorityPathAnswer pathSoFar result))
      ((fuel+1)*perStep+pathSoFar.length+n+fuel+3) := by
  induction fuel using Nat.strongRecOn generalizing source pathSoFar with
  | ind fuel ih =>
    intro shared u result perStep
    let start := steinerUnaryPriorityPathLoopStart shared.old shared.full u shared.ranks shared.reach shared.target
      (encodeSteinerUnaryPriorityPathFuel fuel) pathSoFar
    let last (answer : PriorityPathLoopWord) :=
      steinerUnaryPriorityPathLoopHalted shared.old shared.full shared.ranks shared.reach shared.target answer
    let keyFit : u.length≤n := priorityPathLoopKeyLength source
    have limit : steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length) ≤
        steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+n) :=
      priorityPathLoopClockMono _ (Nat.add_le_add_left keyFit _)
    let cost := steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+n)
    have perShape : perStep=cost+2*n+1 := rfl
    have enough : cost+1 ≤ (fuel+1)*perStep := by
      change cost+1 ≤ (fuel+1)*(cost+2*n+1)
      rw [Nat.succ_mul]
      omega
    let restFuel := encodeSteinerUnaryPriorityPathFuel (if source=target then fuel else fuel-1)
    let doneState := {shared with current := u,fuel := restFuel,path := pathSoFar}
    have checked := priorityPathLoopStepRun graph old source target fuel pathSoFar
    by_cases eq : source=target
    · have reached := priorityPathLoopInspect (.reached : SteinerUnaryPriorityPathOutcome n) doneState
      have stop := priorityPathLoopFinish true shared u restFuel pathSoFar
      have atTarget : steinerUnaryPriorityPathOutcome graph.toFinset old.toFinset target fuel source = .reached := by
        simp [steinerUnaryPriorityPathOutcome,eq]
      have remaining : (if source=target then fuel else fuel-1)=fuel := by simp [eq]
      have check : PriorityPathLoopRun start
          (priorityPathLoopCfg (some .inspect) {doneState with status := encodeSteinerUnaryPriorityPathOutcome (.reached : SteinerUnaryPriorityPathOutcome n)})
          (steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)) := by
        simpa only [start,doneState,restFuel,atTarget,remaining] using checked
      have all := priorityPathLoopThen (priorityPathLoopThen check reached) stop
      have output : result=some [] := by cases fuel <;> simp [result,growFrom,eq]
      have answer : encodeSteinerUnaryPriorityPathAnswer pathSoFar (some ([] : List (PriorityPathLoopArc n))) =
          (if true=true then priorityPathLoopSuccess::pathSoFar.reverse else []) := by
        simp [encodeSteinerUnaryPriorityPathAnswer,
          show encodeSteinerUnaryCutRowStream ([] : List (PriorityPathLoopArc n))=[] from rfl]
      rw [output,answer]
      refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
      simp only [restFuel,remaining,priorityPathLoopFuelLen]
      omega
    · cases fuel with
      | zero =>
        have inspect := priorityPathLoopInspect (.stopped : SteinerUnaryPriorityPathOutcome n) doneState
        have stop := priorityPathLoopFinish false shared u restFuel pathSoFar
        have check : PriorityPathLoopRun start
            (priorityPathLoopCfg (some .inspect)
              {doneState with status := (encodeSteinerUnaryPriorityPathOutcome (.stopped : SteinerUnaryPriorityPathOutcome n))})
            (steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)) := by
          simpa only [start,doneState,restFuel,steinerUnaryPriorityPathOutcome,eq,ite_false,ite_true] using checked
        have all := priorityPathLoopThen (priorityPathLoopThen check inspect) stop
        have output : result=none := by simp [result,growFrom,eq]
        rw [output]
        refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
        simp only [restFuel,eq,ite_false,Nat.zero_sub,priorityPathLoopFuelLen]
        omega
      | succ k =>
        cases selected : nextVertex graph.toFinset old.toFinset (reaches graph.toFinset target) source with
        | none =>
          have inspect := priorityPathLoopInspect (.stopped : SteinerUnaryPriorityPathOutcome n) doneState
          have stop := priorityPathLoopFinish false shared u restFuel pathSoFar
          have check : PriorityPathLoopRun start
              (priorityPathLoopCfg (some .inspect)
                {doneState with status := (encodeSteinerUnaryPriorityPathOutcome (.stopped : SteinerUnaryPriorityPathOutcome n))})
              (steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)) := by
            simpa only [start,doneState,restFuel,steinerUnaryPriorityPathOutcome,eq,ite_false,Nat.succ_ne_zero,
              selected,Option.elim_none] using checked
          have all := priorityPathLoopThen (priorityPathLoopThen check inspect) stop
          have output : result=none := by simp [result,growFrom,eq,selected]
          rw [output]
          refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
          simp only [restFuel,eq,ite_false,Nat.succ_sub_one,priorityPathLoopFuelLen]
          omega
        | some v =>
          let nextKey := encodeSteinerUnaryPriorityQueryKey v.val
          let newPrefix := (encodeSteinerUnaryCutRowStream [(source,v)]).reverse++pathSoFar
          let nextState := {doneState with current := nextKey,path := newPrefix}
          have inspect := priorityPathLoopInspect (.advanced v) nextState
          have check : PriorityPathLoopRun start
              (priorityPathLoopCfg (some .inspect) {nextState with status := encodeSteinerUnaryPriorityPathOutcome (.advanced v)})
              (steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)) := by
            simpa only [start,nextState,doneState,restFuel,steinerUnaryPriorityPathOutcome,eq,ite_false,Nat.succ_ne_zero,
              selected,Option.elim_some,nextKey,newPrefix] using checked
          have later := ih k (Nat.lt_succ_self _) v newPrefix
          let remainder := growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target k v
          have resumed : PriorityPathLoopRun (priorityPathLoopCfg (some (.step PriorityPathLoopChild.main)) nextState)
              (last (encodeSteinerUnaryPriorityPathAnswer newPrefix remainder))
              ((k+1)*perStep+newPrefix.length+n+k+3) := by
            simpa only [nextState,doneState,restFuel,eq,ite_false,Nat.succ_sub_one,last,remainder,nextKey,perStep,shared,
              steinerUnaryPriorityPathLoopStart,priorityPathLoopShared] using later
          have all := priorityPathLoopThen (priorityPathLoopThen check inspect) resumed
          have output : result=remainder.map (List.cons (source,v)) := by
            simp only [result,growFrom,eq,ite_false,selected]
            change (remainder.bind fun tail => some ((source,v)::tail))=remainder.map (List.cons (source,v))
            cases remainder <;> rfl
          rw [output,priorityPathLoopPrepend]
          have length : newPrefix.length≤2*n+pathSoFar.length := by
            simpa only [newPrefix,List.length_append,List.length_reverse] using
              Nat.add_le_add_right (priorityPathLoopRowLen source v) pathSoFar.length
          refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
          change steinerUnaryPriorityPathStepClock.eval (priorityPathLoopFixedSize shared+u.length)+1+
            ((k+1)*perStep+newPrefix.length+n+k+3) ≤ (k+1+1)*perStep+pathSoFar.length+n+(k+1)+3
          have expand : (k+1+1)*perStep=(k+1)*perStep+perStep := Nat.succ_mul (k+1) perStep
          rw [expand,perShape]
          omega

/-- Bound the native path loop in the encoded shared data and fuel lengths. -/
noncomputable def steinerUnaryPriorityPathLoopClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  (X+Polynomial.C 1)*(steinerUnaryPriorityPathStepClock.comp (Polynomial.C 2*X)+Polynomial.C 2*X+Polynomial.C 1)+
    Polynomial.C 2*X+Polynomial.C 3

/-- Return the exact priority path from the prepared reaching flags and bounded fuel. -/
noncomputable def steinerUnaryPriorityPathLoopMachine_run {n : ℕ} (graph old : List (PriorityPathLoopArc n))
    (source target : Fin n) (fuel : ℕ) :
    let shared := priorityPathLoopShared graph old target
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let fuelWord := encodeSteinerUnaryPriorityPathFuel fuel
    let answer := growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target fuel source
    let size := priorityPathLoopFixedSize shared+u.length+fuelWord.length
    PriorityPathLoopRun (steinerUnaryPriorityPathLoopStart shared.old shared.full u shared.ranks shared.reach shared.target fuelWord [])
      (steinerUnaryPriorityPathLoopHalted shared.old shared.full shared.ranks shared.reach shared.target
        (encodeSteinerUnaryPriorityPathAnswer [] answer))
      (steinerUnaryPriorityPathLoopClock.eval size) := by
  intro shared u fuelWord answer size
  have loop := priorityPathLoopFrom graph old target fuel source []
  let P := steinerUnaryPriorityPathStepClock
  have candidates := steinerUnaryPriorityQueryCandidateCount_le (List.finRange n)
  change (List.finRange n).length≤shared.ranks.length at candidates
  rw [List.length_finRange] at candidates
  have nFits : n≤size := by dsimp only [size,priorityPathLoopFixedSize]; omega
  have fixedFits : priorityPathLoopFixedSize shared≤size := by dsimp only [size]; omega
  have fuelFits : fuel≤size := by
    dsimp only [size,fuelWord]
    rw [priorityPathLoopFuelLen]
    omega
  have stepFits : P.eval (priorityPathLoopFixedSize shared+n)≤P.eval (2*size) :=
    priorityPathLoopClockMono P (by omega)
  have clocks : P.eval (priorityPathLoopFixedSize shared+n)+2*n+1≤P.eval (2*size)+2*size+1 := by omega
  have runs := Nat.mul_le_mul (Nat.add_le_add_right fuelFits 1) clocks
  refine ⟨loop.toEvalsTo,loop.steps_le_m.trans ?_⟩
  change (fuel+1)*(P.eval (priorityPathLoopFixedSize shared+n)+2*n+1)+[].length+n+fuel+3 ≤ _
  simp only [steinerUnaryPriorityPathLoopClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X,List.length_nil,Nat.add_zero]
  dsimp only [P] at runs ⊢
  omega

end OnlineReachabilityPreservers
