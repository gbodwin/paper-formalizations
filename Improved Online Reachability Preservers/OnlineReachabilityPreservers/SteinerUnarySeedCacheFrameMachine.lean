import OnlineReachabilityPreservers.SteinerUnaryArcSeedPairMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedInitializationMachine

/-! Assemble the native keyed thin seed cache inside the completed graph
and seed initialization packet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CacheSymbol := SteinerGraphSeedStartSymbol
private abbrev CachePair := steinerUnaryArcSeedPairMachine
private instance : Fintype CachePair.Λ := CachePair.ΛFin
private instance : Fintype CachePair.σ := CachePair.σFin

private inductive CacheScan where
  | graph | arcs | seeds
  deriving DecidableEq

private instance : Fintype CacheScan where
  elems := {.graph,.arcs,.seeds}
  complete := by intro part; cases part <;> simp

private inductive CacheRestore where
  | feedArcs | failedArcs | finish
  deriving DecidableEq

private instance : Fintype CacheRestore where
  elems := {.feedArcs,.failedArcs,.finish}
  complete := by intro part; cases part <;> simp

private inductive CacheLabel where
  | scan (part : CacheScan)
  | inspect
  | restore (part : CacheRestore)
  | pair (label : CachePair.Λ)
  deriving Fintype

private abbrev CacheRegister := Option CacheSymbol × CachePair.σ
private abbrev CacheCode := StackMachineTag.Program (Fin 6) CacheSymbol CacheLabel CacheRegister

private def cacheGraphDivider : CacheSymbol := steinerGraphSeedEarlyDivider
private def cacheUnit : CacheSymbol := Sum.inl ()
private def cacheHubDivider : CacheSymbol := steinerSeedIndexFieldEnd false
private def cacheInitial : CacheRegister := (none,CachePair.initialState)

private def cacheNext (label : CacheLabel) : CacheCode := load (fun _ => cacheInitial) (goto fun _ => label)
private def cacheStop : CacheCode := load (fun _ => cacheInitial) halt
private def cachePop (slot : Fin 6) (rest : CacheCode) : CacheCode :=
  pop slot (fun _ symbol => (symbol,CachePair.initialState)) rest
private def cacheKeep (slot : Fin 6) (rest : CacheCode) : CacheCode :=
  push slot (fun r => r.1.getD cacheUnit) rest

private def cacheScanDivider : CacheScan → CacheSymbol
  | .graph => cacheGraphDivider
  | .arcs => cacheUnit
  | .seeds => cacheHubDivider

private def cacheScanSlot : CacheScan → Fin 6
  | .graph | .seeds => 4
  | .arcs => 5

private def cacheAfterScan : CacheScan → CacheCode
  | .graph => cacheKeep 4 (cacheNext (.scan .arcs))
  | .arcs => cacheNext .inspect
  | .seeds => cacheKeep 4 (push 0 (fun _ => cacheUnit) (cacheNext (.restore .feedArcs)))

private def cacheScanCode (part : CacheScan) : CacheCode :=
  cachePop 0 <| branch (fun r => decide (r.1 = some (cacheScanDivider part)))
    (cacheAfterScan part) (cacheKeep (cacheScanSlot part) (cacheNext (.scan part)))

private def cacheRestoreSlot : CacheRestore → Fin 6
  | .feedArcs | .failedArcs => 5
  | .finish => 4

private def cacheAfterRestore : CacheRestore → CacheCode
  | .feedArcs => cacheNext (.pair CachePair.main)
  | .failedArcs => cacheNext (.restore .finish)
  | .finish => cacheStop

private def cacheRestoreCode (part : CacheRestore) : CacheCode :=
  cachePop (cacheRestoreSlot part) <| branch (fun r => r.1.isSome)
    (cacheKeep 0 (cacheNext (.restore part))) (cacheAfterRestore part)

private def cachePairTag :
    StackMachineTag CacheSymbol CacheSymbol CachePair.Λ CacheLabel CachePair.σ CacheRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .pair
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def cacheSlots : Fin 4 ↪ Fin 6 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) same)

private def cachePairCode : CacheLabel → StackMachineTag.Program (Fin 4) CacheSymbol CacheLabel CacheRegister
  | .pair label => cachePairTag.returningStatement (.restore .finish) (CachePair.m label)
  | _ => halt

private def cacheProgram : CacheLabel → CacheCode
  | .scan part => cacheScanCode part
  | .inspect => peek 0 (fun _ symbol => (symbol,CachePair.initialState)) <|
      branch (fun r => r.1.isSome && decide (r.1 ≠ some cacheUnit))
        (cacheNext (.scan .seeds))
        (push 0 (fun _ => cacheUnit) (cacheNext (.restore .failedArcs)))
  | .restore part => cacheRestoreCode part
  | .pair label => StackIndexEmbedding.statement cacheSlots (cachePairCode (.pair label))

/-- The native postprocessor uses four active pairing stacks and two
archives for the portions of the initializer output outside that run. -/
abbrev steinerUnarySeedCacheFrameMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := CacheSymbol
  Λ := CacheLabel
  σ := CacheRegister
  main := .scan .graph
  initialState := cacheInitial
  m := cacheProgram

private def cacheTapes (live saved arcs : List CacheSymbol) : Fin 6 → List CacheSymbol :=
  ![live,[],[],[],saved,arcs]

private def cacheCfg (label : Option CacheLabel) (live saved arcs : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.Cfg := ⟨label,cacheInitial,cacheTapes live saved arcs⟩

private abbrev CacheRun (a b : steinerUnarySeedCacheFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnarySeedCacheFrameMachine.step a (some b) time

private def cacheOne {a b : steinerUnarySeedCacheFrameMachine.Cfg}
    (move : steinerUnarySeedCacheFrameMachine.step a = some b) : CacheRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def cacheThen {a b c : steinerUnarySeedCacheFrameMachine.Cfg} {x y : ℕ}
    (first : CacheRun a b x) (second : CacheRun b c y) : CacheRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem cacheUpdate0 (live saved arcs new : List CacheSymbol) :
    Function.update (cacheTapes live saved arcs) 0 new = cacheTapes new saved arcs := by
  funext i
  fin_cases i <;> rfl

private theorem cacheUpdate4 (live saved arcs new : List CacheSymbol) :
    Function.update (cacheTapes live saved arcs) 4 new = cacheTapes live new arcs := by
  funext i
  fin_cases i <;> rfl

private theorem cacheUpdate5 (live saved arcs new : List CacheSymbol) :
    Function.update (cacheTapes live saved arcs) 5 new = cacheTapes live saved new := by
  funext i
  fin_cases i <;> rfl

private def cacheScanCfg (part : CacheScan) (live saved other : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.Cfg :=
  match part with
  | .graph | .seeds => cacheCfg (some (.scan part)) live saved other
  | .arcs => cacheCfg (some (.scan part)) live other saved

private def cacheScanEndCfg (part : CacheScan) (live saved other : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.Cfg :=
  match part with
  | .graph => cacheCfg (some (.scan .arcs)) live (cacheGraphDivider::saved) other
  | .arcs => cacheCfg (some .inspect) live other saved
  | .seeds => cacheCfg (some (.restore .feedArcs)) (cacheUnit::live) (cacheHubDivider::saved) other

private theorem cacheScanStep (part : CacheScan) (s : CacheSymbol) (live saved other : List CacheSymbol)
    (separate : s ≠ cacheScanDivider part) :
    steinerUnarySeedCacheFrameMachine.step (cacheScanCfg part (s::live) saved other) =
      some (cacheScanCfg part live (s::saved) other) := by
  have notDivider : decide (some s = some (cacheScanDivider part)) = false := by
    simp [separate]
  cases part <;>
    simp only [cacheScanCfg, FinTM2.step, steinerUnarySeedCacheFrameMachine, cacheCfg, TM2.step, TM2.stepAux,
      cacheProgram, cacheScanCode, cachePop, cacheKeep, cacheNext, cacheUpdate0] <;>
    change some (TM2.stepAux
      (branch (fun r : CacheRegister => decide (r.1 = some (cacheScanDivider _)))
        (cacheAfterScan _) (cacheKeep (cacheScanSlot _) (cacheNext (.scan _))))
      (some s,CachePair.initialState) _) = _ <;>
    simp only [TM2.stepAux,notDivider,Bool.cond_false,cacheScanSlot,cacheKeep,cacheNext,
      cacheUpdate4,cacheUpdate5,Option.getD_some,cacheInitial] <;> rfl

private theorem cacheScanLast (part : CacheScan) (live saved other : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.step (cacheScanCfg part (cacheScanDivider part::live) saved other) =
      some (cacheScanEndCfg part live saved other) := by
  cases part <;>
    simp only [cacheScanCfg, cacheScanEndCfg, FinTM2.step, steinerUnarySeedCacheFrameMachine, cacheCfg,
      TM2.step, TM2.stepAux, cacheProgram, cacheScanCode, cachePop, cacheKeep, cacheNext,
      cacheUpdate0, cacheUpdate4, cacheAfterScan] <;> rfl

private def cacheScanRun (part : CacheScan) (payload live saved other : List CacheSymbol)
    (separate : cacheScanDivider part ∉ payload) :
    CacheRun (cacheScanCfg part (payload++cacheScanDivider part::live) saved other)
      (cacheScanEndCfg part live (payload.reverse++saved) other) (payload.length+1) := by
  induction payload generalizing saved with
  | nil => exact cacheOne (cacheScanLast part live saved other)
  | cons s payload ih =>
    have apart : s ≠ cacheScanDivider part ∧ cacheScanDivider part ∉ payload := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using separate
    have first := cacheOne (cacheScanStep part s (payload++cacheScanDivider part::live) saved other apart.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using cacheThen first (ih (s::saved) apart.2)

private def cacheRestoreCfg (part : CacheRestore) (source live save : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.Cfg :=
  match part with
  | .feedArcs | .failedArcs => cacheCfg (some (.restore part)) live save source
  | .finish => cacheCfg (some (.restore part)) live source save

private def cacheRestoreEndCfg (part : CacheRestore) (live save : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.Cfg :=
  match part with
  | .feedArcs => cacheCfg (some (.pair CachePair.main)) live save []
  | .failedArcs => cacheCfg (some (.restore .finish)) live save []
  | .finish => cacheCfg none live [] save

private theorem cacheRestoreStep (part : CacheRestore) (s : CacheSymbol) (source live save : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.step (cacheRestoreCfg part (s::source) live save) =
      some (cacheRestoreCfg part source (s::live) save) := by
  cases part <;>
    simp only [cacheRestoreCfg, FinTM2.step, steinerUnarySeedCacheFrameMachine, cacheCfg, TM2.step, TM2.stepAux,
      cacheProgram, cacheRestoreCode, cacheRestoreSlot, cachePop, cacheKeep, cacheNext,
      cacheUpdate0, cacheUpdate4, cacheUpdate5] <;> rfl

private theorem cacheRestoreLast (part : CacheRestore) (live save : List CacheSymbol) :
    steinerUnarySeedCacheFrameMachine.step (cacheRestoreCfg part [] live save) =
      some (cacheRestoreEndCfg part live save) := by
  cases part <;>
    simp only [cacheRestoreCfg,cacheRestoreEndCfg,FinTM2.step,steinerUnarySeedCacheFrameMachine,cacheCfg,TM2.step,TM2.stepAux,
      cacheProgram,cacheRestoreCode,cacheRestoreSlot,cachePop,cacheKeep,cacheNext,cacheAfterRestore,
      cacheStop,cacheUpdate0,cacheUpdate4,cacheUpdate5] <;> rfl

private def cacheRestoreRun (part : CacheRestore) (source live save : List CacheSymbol) :
    CacheRun (cacheRestoreCfg part source live save)
      (cacheRestoreEndCfg part (source.reverse++live) save) (source.length+1) := by
  induction source generalizing live with
  | nil => exact cacheOne (cacheRestoreLast part live save)
  | cons s source ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      cacheThen (cacheOne (cacheRestoreStep part s source live save)) (ih (s::live))

private theorem cacheInspectSuccess (s : CacheSymbol) (live saved arcs : List CacheSymbol)
    (different : s ≠ cacheUnit) :
    steinerUnarySeedCacheFrameMachine.step (cacheCfg (some .inspect) (s::live) saved arcs) =
      some (cacheCfg (some (.scan .seeds)) (s::live) saved arcs) := by
  simp only [FinTM2.step,steinerUnarySeedCacheFrameMachine,cacheCfg,TM2.step,TM2.stepAux,cacheProgram]
  change some (TM2.stepAux
    (branch (fun r : CacheRegister => r.1.isSome && decide (r.1 ≠ some cacheUnit)) (cacheNext (.scan .seeds))
      (push 0 (fun _ => cacheUnit) (cacheNext (.restore .failedArcs))))
    (some s,CachePair.initialState) (cacheTapes (s::live) saved arcs)) = _
  simp only [TM2.stepAux,Option.isSome_some,Bool.true_and,ne_eq,Option.some.injEq,decide_not,
    decide_eq_false_iff_not.mpr different,Bool.not_false,Bool.cond_true,cacheNext,cacheInitial]
  rfl

private theorem cacheInspectFailure (live saved arcs : List CacheSymbol)
    (failure : live.head? = none ∨ live.head? = some cacheUnit) :
    steinerUnarySeedCacheFrameMachine.step (cacheCfg (some .inspect) live saved arcs) =
      some (cacheCfg (some (.restore .failedArcs)) (cacheUnit::live) saved arcs) := by
  simp only [FinTM2.step,steinerUnarySeedCacheFrameMachine,cacheCfg,TM2.step,TM2.stepAux,cacheProgram]
  change some (TM2.stepAux
    (branch (fun r : CacheRegister => r.1.isSome && decide (r.1 ≠ some cacheUnit)) (cacheNext (.scan .seeds))
      (push 0 (fun _ => cacheUnit) (cacheNext (.restore .failedArcs))))
    (live.head?,CachePair.initialState) (cacheTapes live saved arcs)) = _
  rcases failure with head | head <;> rw [head] <;>
    simp only [TM2.stepAux,cacheNext,cacheUpdate0] <;> rfl

private noncomputable def cachePairMounted (save : List CacheSymbol) (c : CachePair.Cfg) :
    steinerUnarySeedCacheFrameMachine.Cfg :=
  StackIndexEmbedding.configuration cacheSlots (cacheTapes [] save [])
    (cachePairTag.returningConfiguration (.restore .finish) c)

private theorem cachePairStep (save : List CacheSymbol) {a b : CachePair.Cfg} (move : CachePair.step a = some b) :
    steinerUnarySeedCacheFrameMachine.step (cachePairMounted save a) = some (cachePairMounted save b) := by
  have tagged := cachePairTag.step_embedded_return (.restore .finish) (base := CachePair.m)
    (host := cachePairCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on cacheSlots (base := cachePairCode)
    (cacheTapes [] save []) (cachePairTag.returningConfiguration (.restore .finish) a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem cachePairMountedTapes (save word : List CacheSymbol) (active : Fin 4 → List CacheSymbol)
    (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt cacheSlots active (cacheTapes [] save []) = cacheTapes word save [] := by
  funext i
  by_cases onChild : ∃ j, cacheSlots j = i
  · obtain ⟨j,rfl⟩ := onChild
    rw [StackIndexEmbedding.tapesAt_image,shape]
    fin_cases j <;> rfl
  · have outside : ∀ j, cacheSlots j ≠ i := fun j eq => onChild ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases i <;> try rfl
    exact False.elim (outside 0 rfl)

private theorem cachePairInit (save word : List CacheSymbol) :
    cachePairMounted save (initList CachePair word) = cacheCfg (some (.pair CachePair.main)) word save [] := by
  apply congrArg (fun stk : Fin 6 → List CacheSymbol =>
    (⟨some (.pair CachePair.main),cacheInitial,stk⟩ : steinerUnarySeedCacheFrameMachine.Cfg))
  apply cachePairMountedTapes
  intro i
  change ((initList CachePair word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem cachePairHalt (save word : List CacheSymbol) :
    cachePairMounted save (haltList CachePair word) = cacheCfg (some (.restore .finish)) word save [] := by
  apply congrArg (fun stk : Fin 6 → List CacheSymbol =>
    (⟨some (.restore .finish),cacheInitial,stk⟩ : steinerUnarySeedCacheFrameMachine.Cfg))
  apply cachePairMountedTapes
  intro i
  change ((haltList CachePair word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def cachePairRun {input output : List CacheSymbol} {time : ℕ}
    (save : List CacheSymbol) (run : TM2OutputsInTime CachePair input (some output) time) :
    CacheRun (cacheCfg (some (.pair CachePair.main)) input save [])
      (cacheCfg (some (.restore .finish)) output save []) time := by
  let lift := cachePairMounted save
  have trace := iterate_map_some (base := CachePair.step) lift (fun move => cachePairStep save move)
    run.steps run.evals_in_steps
  change _ = some (cachePairMounted save (haltList CachePair output)) at trace
  unfold lift at trace
  rw [cachePairInit,cachePairHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem cacheInit (word : List CacheSymbol) :
    initList steinerUnarySeedCacheFrameMachine word = cacheCfg (some (.scan .graph)) word [] [] := by
  apply congrArg (fun stk : Fin 6 → List CacheSymbol =>
    (⟨some (.scan .graph),cacheInitial,stk⟩ : steinerUnarySeedCacheFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem cacheHalt (word : List CacheSymbol) :
    haltList steinerUnarySeedCacheFrameMachine word = cacheCfg none word [] [] := by
  apply congrArg (fun stk : Fin 6 → List CacheSymbol =>
    (⟨none,cacheInitial,stk⟩ : steinerUnarySeedCacheFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def cacheArcSymbol (s : SteinerArcMaskSymbol) : CacheSymbol := Sum.inr (Sum.inr s)

private def cacheGraphRows {n : ℕ} (rows : List (Fin n × Fin n)) : List CacheSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map cacheArcSymbol

private def cacheArcRows {n : ℕ} (rows : List (Fin n × Fin n)) : List CacheSymbol :=
  (steinerUnaryCanonicalArcAnswer rows).map cacheArcSymbol

private def cacheSeedPrefix {w n : ℕ} (early : List (Fin (2^w))) (hubs : List (Fin n × ℕ)) :
    List CacheSymbol :=
  encodeSteinerGraphSeedEarlyValues early++steinerGraphSeedEarlyDivider::encodeSteinerSeedIndexUnaryField hubs

/-- The prepared input format is the same as the native initializer's output. -/
def encodeSteinerUnarySeedCacheFrame {n : ℕ} (rows : List (Fin n × Fin n)) (seed : List CacheSymbol) :
    List CacheSymbol :=
  cacheGraphRows rows++cacheGraphDivider::(cacheArcRows rows++cacheUnit::seed)

/-- The original graph and the early and hub seed fields precede the
keyed rows of the thin cache. Both unread tape suffixes remain afterward. -/
def encodeSteinerUnarySeedCacheAnswer {n w v : ℕ} (rows : List (Fin n × Fin n))
    (early : List (Fin (2^w))) (hubs : List (Fin v × ℕ))
    (records : Fin rows.toFinset.card → Fin rows.toFinset.card × ℕ) (tail : List CacheSymbol) :
    List CacheSymbol :=
  cacheGraphRows rows++cacheGraphDivider::
    (cacheSeedPrefix early hubs++cacheHubDivider::
      (encodeSteinerUnaryArcSeedPairedRows (steinerUnaryCanonicalArcSeedPairRequest rows.toFinset records)++
        steinerSeedIndexFieldEnd true::tail))

/-- The previous stage returns precisely the packet accepted by this machine. -/
theorem steinerUnaryGraphSeedInitializationAnswer_cacheFrame (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    steinerUnaryGraphSeedInitializationAnswer h rows tape =
      encodeSteinerUnarySeedCacheFrame rows (steinerUnaryGraphSeedChoicesAnswer h rows tape) := rfl

private theorem cacheGraphSeparate {n : ℕ} (rows : List (Fin n × Fin n)) :
    cacheGraphDivider ∉ cacheGraphRows rows := by
  simp [cacheGraphRows,cacheGraphDivider,cacheArcSymbol,steinerGraphSeedEarlyDivider]

private theorem cacheArcsSeparate {n : ℕ} (rows : List (Fin n × Fin n)) :
    cacheUnit ∉ cacheArcRows rows := by
  simp [cacheArcRows,cacheUnit,cacheArcSymbol]

private theorem cacheIndexSeparate {n : ℕ} (hubs : List (Fin n × ℕ)) (divider : CacheSymbol)
    (tally : divider ≠ steinerGraphSeedWordSymbol (some true))
    (mark : divider ≠ steinerGraphSeedWordSymbol none)
    (rowEnd : divider ≠ Sum.inr (Sum.inr (Sum.inl false))) :
    divider ∉ encodeSteinerSeedIndexUnaryField hubs := by
  intro seen
  obtain ⟨⟨value,count⟩,_,within⟩ := List.mem_flatMap.mp seen
  change divider ∈ List.replicate value.val (steinerGraphSeedWordSymbol (some true))++
    steinerGraphSeedWordSymbol none::(List.replicate count (steinerGraphSeedWordSymbol none)++
      [Sum.inr (Sum.inr (Sum.inl false))]) at within
  simp [tally,mark,rowEnd] at within

private theorem cacheSeedPrefixSeparate {w n : ℕ} (early : List (Fin (2^w))) (hubs : List (Fin n × ℕ)) :
    cacheHubDivider ∉ cacheSeedPrefix early hubs ∧ cacheUnit ∉ cacheSeedPrefix early hubs := by
  have hubsHub := cacheIndexSeparate hubs cacheHubDivider (by decide) (by decide) (by decide)
  have hubsUnit := cacheIndexSeparate hubs cacheUnit (by decide) (by decide) (by decide)
  simp only [cacheSeedPrefix,List.mem_append,List.mem_cons,not_or]
  exact ⟨⟨by simp [encodeSteinerGraphSeedEarlyValues,cacheHubDivider,steinerSeedIndexFieldEnd,
      steinerGraphSeedWordSymbol],by decide,hubsHub⟩,
    ⟨by simp [encodeSteinerGraphSeedEarlyValues,cacheUnit,steinerGraphSeedWordSymbol],by decide,hubsUnit⟩⟩

private def cacheHeader {n : ℕ} (rows : List (Fin n × Fin n)) (seed : List CacheSymbol) :
    CacheRun (initList steinerUnarySeedCacheFrameMachine (encodeSteinerUnarySeedCacheFrame rows seed))
      (cacheCfg (some .inspect) seed (cacheGraphDivider::(cacheGraphRows rows).reverse) (cacheArcRows rows).reverse)
      ((cacheGraphRows rows).length+1+((cacheArcRows rows).length+1)) := by
  have graph := cacheScanRun .graph (cacheGraphRows rows) (cacheArcRows rows++cacheUnit::seed) [] []
    (cacheGraphSeparate rows)
  have arcs := cacheScanRun .arcs (cacheArcRows rows) seed [] (cacheGraphDivider::(cacheGraphRows rows).reverse)
    (cacheArcsSeparate rows)
  rw [cacheInit]
  simp only [List.append_nil,cacheScanCfg,cacheScanEndCfg,cacheScanDivider] at graph arcs
  exact cacheThen graph arcs

/-- On a successful source packet, replace the arc table and the arc
seed field by the exact ordered keyed cache, in linear native time. -/
noncomputable def steinerUnarySeedCacheFrameMachine_decoded {n w v : ℕ} (rows : List (Fin n × Fin n))
    (early : List (Fin (2^w))) (hubs : List (Fin v × ℕ))
    (records : Fin rows.toFinset.card → Fin rows.toFinset.card × ℕ)
    (internal external : List Bool) :
    let tail := internal.map (fun bit => steinerGraphSeedWordSymbol (some bit))++
      cacheUnit::external.map (fun bit => steinerGraphSeedWordSymbol (some bit))
    let fields : SteinerSeedFieldLists w v rows.toFinset.card := (early,hubs,List.ofFn records,internal)
    let input := encodeSteinerUnarySeedCacheFrame rows
      (encodeSteinerGraphSeedAllValuesPacket fields
        (cacheUnit::external.map (fun bit => steinerGraphSeedWordSymbol (some bit))))
    TM2OutputsInTime steinerUnarySeedCacheFrameMachine input
      (some (encodeSteinerUnarySeedCacheAnswer rows early hubs records tail)) (7*input.length) := by
  let G := cacheGraphRows rows
  let A := cacheArcRows rows
  let P := cacheSeedPrefix early hubs
  let S := encodeSteinerSeedIndexUnaryField (List.ofFn records)
  let tail := internal.map (fun bit => steinerGraphSeedWordSymbol (some bit))++
    cacheUnit::external.map (fun bit => steinerGraphSeedWordSymbol (some bit))
  let trailer := steinerSeedIndexFieldEnd true::tail
  let seed := P++cacheHubDivider::(S++trailer)
  let request := steinerUnaryCanonicalArcSeedPairRequest rows.toFinset records
  let keyed := encodeSteinerUnaryArcSeedPairedRows request++trailer
  let restored := cacheHubDivider::(P.reverse++cacheGraphDivider::G.reverse)
  have apart := cacheSeedPrefixSeparate early hubs
  have header := cacheHeader rows seed
  have success : CacheRun (cacheCfg (some .inspect) seed (cacheGraphDivider::G.reverse) A.reverse)
      (cacheCfg (some (.scan .seeds)) seed (cacheGraphDivider::G.reverse) A.reverse) 1 := by
    change CacheRun (cacheCfg _ (P++_) _ _) (cacheCfg _ (P++_) _ _) _
    cases shape : P with
    | nil => exact cacheOne (cacheInspectSuccess cacheHubDivider _ _ _ (by decide))
    | cons symbol rest =>
      have different : symbol ≠ cacheUnit := by
        intro eq
        have member : cacheUnit ∈ P := by
          rw [shape,← eq]
          exact List.mem_cons_self
        exact apart.2 member
      exact cacheOne (cacheInspectSuccess symbol _ _ _ different)
  have scan := cacheScanRun .seeds P (S++trailer) (cacheGraphDivider::G.reverse) A.reverse apart.1
  have feed := cacheRestoreRun .feedArcs A.reverse (cacheUnit::(S++trailer)) restored
  rw [List.reverse_reverse,List.length_reverse] at feed
  have pair := cachePairRun restored (steinerUnaryArcSeedPairMachine_run request tail)
  have pairedInput : encodeSteinerUnaryArcSeedPairInput request tail = A++cacheUnit::(S++trailer) :=
    encodeSteinerUnaryArcSeedPairInput_canonical rows records tail
  rw [pairedInput] at pair
  have finish := cacheRestoreRun .finish restored keyed []
  have obtained := cacheThen (cacheThen (cacheThen (cacheThen (cacheThen header success) scan) feed) pair) finish
  have frame : encodeSteinerUnarySeedCacheFrame rows
      (encodeSteinerGraphSeedAllValuesPacket (w := w) (early,hubs,List.ofFn records,internal)
        (cacheUnit::external.map (fun bit => steinerGraphSeedWordSymbol (some bit)))) =
      encodeSteinerUnarySeedCacheFrame rows seed := by
    simp only [encodeSteinerUnarySeedCacheFrame,encodeSteinerGraphSeedAllValuesPacket,seed,P,
      cacheSeedPrefix,cacheHubDivider,List.append_assoc,List.cons_append]
    rfl
  have ending : restored.reverse++keyed = encodeSteinerUnarySeedCacheAnswer rows early hubs records tail := by
    simp only [restored,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
      List.cons_append,List.nil_append,encodeSteinerUnarySeedCacheAnswer,G,P,keyed,trailer,request]
  change CacheRun (initList steinerUnarySeedCacheFrameMachine (encodeSteinerUnarySeedCacheFrame rows _))
    (haltList steinerUnarySeedCacheFrameMachine (encodeSteinerUnarySeedCacheAnswer rows early hubs records tail)) _
  rw [frame,cacheHalt,← ending]
  refine ⟨obtained.toEvalsTo,obtained.steps_le_m.trans ?_⟩
  simp only [restored,seed,trailer,G,A,List.length_append,List.length_cons,List.length_reverse,
    encodeSteinerUnarySeedCacheFrame]
  omega

/-- A sampling shortage or a decoder exhaustion restores the exact
initializer packet, including the graph and any supplied external tape. -/
noncomputable def steinerUnarySeedCacheFrameMachine_failed {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : List CacheSymbol) (failure : seed.head? = none ∨ seed.head? = some cacheUnit) :
    let input := encodeSteinerUnarySeedCacheFrame rows seed
    TM2OutputsInTime steinerUnarySeedCacheFrameMachine input (some input) (7*input.length) := by
  let G := cacheGraphRows rows
  let A := cacheArcRows rows
  have header := cacheHeader rows seed
  have inspect := cacheOne (cacheInspectFailure seed (cacheGraphDivider::G.reverse) A.reverse failure)
  have arcs := cacheRestoreRun .failedArcs A.reverse (cacheUnit::seed) (cacheGraphDivider::G.reverse)
  rw [List.reverse_reverse,List.length_reverse] at arcs
  have finish := cacheRestoreRun .finish (cacheGraphDivider::G.reverse) (A++cacheUnit::seed) []
  have obtained := cacheThen (cacheThen (cacheThen header inspect) arcs) finish
  change CacheRun (initList steinerUnarySeedCacheFrameMachine (encodeSteinerUnarySeedCacheFrame rows seed))
    (haltList steinerUnarySeedCacheFrameMachine (encodeSteinerUnarySeedCacheFrame rows seed)) _
  rw [cacheHalt]
  have ending : (cacheGraphDivider::G.reverse).reverse++(A++cacheUnit::seed) =
      encodeSteinerUnarySeedCacheFrame rows seed := by
    simp only [List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append,
      encodeSteinerUnarySeedCacheFrame,G,A]
  change CacheRun _ (cacheCfg none ((cacheGraphDivider::G.reverse).reverse++(A++cacheUnit::seed)) [] []) _
    at obtained
  rw [ending] at obtained
  refine ⟨obtained.toEvalsTo,obtained.steps_le_m.trans ?_⟩
  simp only [List.length_append,List.length_cons,List.length_reverse,encodeSteinerUnarySeedCacheFrame,G,A]
  omega

end OnlineReachabilityPreservers
