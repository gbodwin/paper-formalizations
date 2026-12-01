import OnlineReachabilityPreservers.SteinerUnaryGraphSeedCacheMachine
import OnlineReachabilityPreservers.SteinerUnaryLateSeedStatusMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Expose the keyed thin rows and retain the original graph and earlier seed fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinCacheFieldSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinCacheFieldWord := List ThinCacheFieldSymbol
private abbrev ThinCacheFieldPorts := Fin 5
private abbrev ThinCacheFieldRegister := Option ThinCacheFieldSymbol
private instance : Fintype ThinCacheFieldSymbol := steinerUnarySeedCacheFrameMachine.Γk₀Fin
private instance : DecidableEq ThinCacheFieldSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def thinCacheFieldDivider : ThinCacheFieldSymbol := steinerGraphSeedEarlyDivider
private def thinCacheFieldHubEnd : ThinCacheFieldSymbol := steinerSeedIndexFieldEnd false
private def thinCacheFieldFailure : ThinCacheFieldSymbol := Sum.inl ()

private inductive ThinCacheFieldLabel where
  | graph | select | hubs | ready | failed
  deriving DecidableEq

private instance : Fintype ThinCacheFieldLabel where
  elems := {.graph,.select,.hubs,.ready,.failed}
  complete := by intro label; cases label <;> simp

private abbrev ThinCacheFieldCode :=
  StackMachineTag.Program ThinCacheFieldPorts ThinCacheFieldSymbol ThinCacheFieldLabel ThinCacheFieldRegister

private def thinCacheFieldGraphMove : StackPrefixMove ThinCacheFieldPorts ThinCacheFieldSymbol ThinCacheFieldLabel ThinCacheFieldRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinCacheFieldDivider
  insert := []
  again := .graph
  after := some .select
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinCacheFieldHubMove : StackPrefixMove ThinCacheFieldPorts ThinCacheFieldSymbol ThinCacheFieldLabel ThinCacheFieldRegister where
  source := 0
  destination := 3
  apart := by decide
  delimiter := some thinCacheFieldHubEnd
  insert := []
  again := .hubs
  after := some .ready
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinCacheFieldNext (label : ThinCacheFieldLabel) : ThinCacheFieldCode :=
  load (fun _ => none) (goto fun _ => label)

private def thinCacheFieldReturn (status : SteinerLateSeedStatus) : ThinCacheFieldCode :=
  push 4 (fun _ => steinerLateSeedStatusTag status) (load (fun _ => none) halt)

private def thinCacheFieldProgram : ThinCacheFieldLabel → ThinCacheFieldCode
  | .graph => thinCacheFieldGraphMove.code
  | .select => pop 0 (fun _ => id) <|
      branch (fun r => decide (r=some thinCacheFieldDivider)) (thinCacheFieldNext .hubs) <|
        branch (fun r => decide (r=some thinCacheFieldFailure)) (thinCacheFieldNext .failed) <|
          push 2 (fun r => r.getD thinCacheFieldFailure) (thinCacheFieldNext .select)
  | .hubs => thinCacheFieldHubMove.code
  | .ready => thinCacheFieldReturn .ready
  | .failed => peek 0 (fun _ => id) <|
      branch Option.isSome (thinCacheFieldReturn .decoderShort) (thinCacheFieldReturn .sampleShort)

/-- Open the cache header without touching the live keyed rows or either unread bit suffix. -/
abbrev steinerUnaryThinCacheFieldsMachine : FinTM2 where
  K := ThinCacheFieldPorts
  k₀ := 0
  k₁ := 0
  Γ _ := ThinCacheFieldSymbol
  Λ := ThinCacheFieldLabel
  σ := ThinCacheFieldRegister
  main := .graph
  initialState := none
  m := thinCacheFieldProgram

private abbrev ThinCacheFieldHost := steinerUnaryThinCacheFieldsMachine
private structure ThinCacheFieldData where
  live : ThinCacheFieldWord
  graph : ThinCacheFieldWord := []
  earlyOrKeys : ThinCacheFieldWord := []
  hubs : ThinCacheFieldWord := []
  tag : ThinCacheFieldWord := []

private def thinCacheFieldTapes (fields : ThinCacheFieldData) : ThinCacheFieldPorts → ThinCacheFieldWord :=
  ![fields.live,fields.graph,fields.earlyOrKeys,fields.hubs,fields.tag]

private def thinCacheFieldCfg (label : Option ThinCacheFieldLabel) (fields : ThinCacheFieldData) : ThinCacheFieldHost.Cfg :=
  ⟨label,none,thinCacheFieldTapes fields⟩

private abbrev ThinCacheFieldRun (first last : ThinCacheFieldHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinCacheFieldHost.step first (some last) ticks

private def thinCacheFieldThen {first middle last : ThinCacheFieldHost.Cfg} {x y : ℕ}
    (before : ThinCacheFieldRun first middle x) (after : ThinCacheFieldRun middle last y) : ThinCacheFieldRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The input is the actual graph-to-cache output. -/
def steinerUnaryThinCacheFieldsStart (input : ThinCacheFieldWord) : ThinCacheFieldHost.Cfg :=
  thinCacheFieldCfg (some .graph) {live := input}

/-- Keep the three scanned fields in separate reverse archives and return an exact status tag. -/
def steinerUnaryThinCacheFieldsHalted (status : SteinerLateSeedStatus) (graph earlyOrKeys hubs live : ThinCacheFieldWord) :
    ThinCacheFieldHost.Cfg :=
  thinCacheFieldCfg none {live,graph,earlyOrKeys,hubs,tag := [steinerLateSeedStatusTag status]}

private theorem thinCacheFieldSetLive (f : ThinCacheFieldData) (word : ThinCacheFieldWord) :
    Function.update (thinCacheFieldTapes f) 0 word=thinCacheFieldTapes {f with live := word} := by
  funext i; fin_cases i <;> rfl

private theorem thinCacheFieldSetGraph (f : ThinCacheFieldData) (word : ThinCacheFieldWord) :
    Function.update (thinCacheFieldTapes f) 1 word=thinCacheFieldTapes {f with graph := word} := by
  funext i; fin_cases i <;> rfl

private theorem thinCacheFieldSetEarlyOrKeys (f : ThinCacheFieldData) (word : ThinCacheFieldWord) :
    Function.update (thinCacheFieldTapes f) 2 word=thinCacheFieldTapes {f with earlyOrKeys := word} := by
  funext i; fin_cases i <;> rfl

private theorem thinCacheFieldSetHubs (f : ThinCacheFieldData) (word : ThinCacheFieldWord) :
    Function.update (thinCacheFieldTapes f) 3 word=thinCacheFieldTapes {f with hubs := word} := by
  funext i; fin_cases i <;> rfl

private theorem thinCacheFieldSetTag (f : ThinCacheFieldData) (word : ThinCacheFieldWord) :
    Function.update (thinCacheFieldTapes f) 4 word=thinCacheFieldTapes {f with tag := word} := by
  funext i; fin_cases i <;> rfl

/-- The first cache field is exactly the original ordered graph, with its dimension. -/
def steinerUnaryThinCacheGraph {n : ℕ} (rows : List (Fin n × Fin n)) : ThinCacheFieldWord :=
  (encodeSteinerUnaryGraphHopCodes rows).map (Sum.inr ∘ Sum.inr)

/-- The failure packet retains the canonical graph rows before its status marker. -/
def steinerUnaryThinCacheKeys {n : ℕ} (rows : List (Fin n × Fin n)) : ThinCacheFieldWord :=
  (steinerUnaryCanonicalArcAnswer rows).map (Sum.inr ∘ Sum.inr)

private def thinCacheFieldGraphRun {n : ℕ} (rows : List (Fin n × Fin n)) (rest : ThinCacheFieldWord) :
    let graph := steinerUnaryThinCacheGraph rows
    ThinCacheFieldRun (steinerUnaryThinCacheFieldsStart (graph++thinCacheFieldDivider::rest))
      (thinCacheFieldCfg (some .select) {live := rest,graph := graph.reverse}) (graph.length+1) := by
  intro graph
  let start : ThinCacheFieldData := {live := graph++thinCacheFieldDivider::rest}
  have none : thinCacheFieldDivider ∉ graph := by
    simp [graph,steinerUnaryThinCacheGraph,thinCacheFieldDivider,steinerGraphSeedEarlyDivider]
  have run := thinCacheFieldGraphMove.run (host := thinCacheFieldProgram) rfl graph (thinCacheFieldDivider::rest)
    (thinCacheFieldTapes start) rfl (fun symbol present => by
      have different : symbol ≠ thinCacheFieldDivider := fun eq => none (eq ▸ present)
      simp [StackPrefixMove.accept,thinCacheFieldGraphMove,different]) rfl
  change ThinCacheFieldRun (steinerUnaryThinCacheFieldsStart (graph++thinCacheFieldDivider::rest))
    ⟨some .select,Option.none,Function.update (Function.update (thinCacheFieldTapes start) 1 ([]++graph.reverse++[])) 0 rest⟩ _ at run
  simpa only [List.nil_append,List.append_nil,thinCacheFieldSetGraph,thinCacheFieldSetLive,thinCacheFieldCfg,start] using run

private def thinCacheFieldSelectRun (success : Bool) (word remaining graph saved : ThinCacheFieldWord)
    (safeDivider : thinCacheFieldDivider ∉ word) (safeFailure : thinCacheFieldFailure ∉ word) :
    let marker := if success then thinCacheFieldDivider else thinCacheFieldFailure
    ThinCacheFieldRun (thinCacheFieldCfg (some .select) {live := word++marker::remaining,graph,earlyOrKeys := saved})
      (thinCacheFieldCfg (some (if success then .hubs else .failed))
        {live := remaining,graph,earlyOrKeys := word.reverse++saved}) (word.length+1) := by
  induction word generalizing saved with
  | nil =>
    cases success
    · refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .failed,none,Function.update (thinCacheFieldTapes
        {live := thinCacheFieldFailure::remaining,graph,earlyOrKeys := saved}) 0 remaining⟩ : ThinCacheFieldHost.Cfg)=_
      rw [thinCacheFieldSetLive]
      rfl
    · refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .hubs,none,Function.update (thinCacheFieldTapes
        {live := thinCacheFieldDivider::remaining,graph,earlyOrKeys := saved}) 0 remaining⟩ : ThinCacheFieldHost.Cfg)=_
      rw [thinCacheFieldSetLive]
      rfl
  | cons head word ih =>
    intro marker
    have divider : head ≠ thinCacheFieldDivider := fun eq => safeDivider (eq ▸ List.mem_cons_self)
    have failure : head ≠ thinCacheFieldFailure := fun eq => safeFailure (eq ▸ List.mem_cons_self)
    let rest := word++marker::remaining
    let f : ThinCacheFieldData := {live := head::rest,graph,earlyOrKeys := saved}
    have first : ThinCacheFieldRun (thinCacheFieldCfg (some .select) f)
      (thinCacheFieldCfg (some .select) {f with live := rest,earlyOrKeys := head::saved}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (TM2.stepAux (thinCacheFieldProgram .select) none (thinCacheFieldTapes f)) = _
      have opened : thinCacheFieldTapes f 0 = head::rest := rfl
      have savedAt : thinCacheFieldTapes f 2 = saved := rfl
      simp only [thinCacheFieldProgram,TM2.stepAux,opened,List.head?_cons,List.tail_cons,id_eq,
        Option.some.injEq,decide_eq_false divider,decide_eq_false failure,Bool.cond_false,Option.getD_some,
        Function.update_of_ne (by decide : (2 : ThinCacheFieldPorts)≠0),savedAt,thinCacheFieldNext]
      change some (⟨some .select,none,
        Function.update (Function.update (thinCacheFieldTapes f) 0 rest) 2 (head::saved)⟩ : ThinCacheFieldHost.Cfg)=_
      rw [thinCacheFieldSetLive,thinCacheFieldSetEarlyOrKeys]
      rfl
    have more := ih (head::saved) (fun seen => safeDivider (List.mem_cons_of_mem _ seen))
      (fun seen => safeFailure (List.mem_cons_of_mem _ seen))
    simpa only [f,rest,marker,List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using thinCacheFieldThen first more

private def thinCacheFieldHubsRun {v : ℕ} (hubs : List (Fin v × ℕ)) (remaining graph early : ThinCacheFieldWord) :
    let word := encodeSteinerSeedIndexUnaryField hubs
    ThinCacheFieldRun (thinCacheFieldCfg (some .hubs) {live := word++thinCacheFieldHubEnd::remaining,graph,earlyOrKeys := early})
      (steinerUnaryThinCacheFieldsHalted .ready graph early word.reverse remaining) (word.length+2) := by
  intro word
  let start : ThinCacheFieldData := {live := word++thinCacheFieldHubEnd::remaining,graph,earlyOrKeys := early}
  have safe : thinCacheFieldHubEnd ∉ word := by
    intro present
    obtain ⟨⟨value,count⟩,_,within⟩ := List.mem_flatMap.mp present
    change thinCacheFieldHubEnd ∈ List.replicate value.val (steinerGraphSeedWordSymbol (some true))++
      steinerGraphSeedWordSymbol none::(List.replicate count (steinerGraphSeedWordSymbol none)++
        [Sum.inr (Sum.inr (Sum.inl false))]) at within
    simp [thinCacheFieldHubEnd,steinerSeedIndexFieldEnd,steinerGraphSeedWordSymbol] at within
  have scan := thinCacheFieldHubMove.run (host := thinCacheFieldProgram) rfl word (thinCacheFieldHubEnd::remaining)
    (thinCacheFieldTapes start) rfl (fun symbol present => by
      have different : symbol ≠ thinCacheFieldHubEnd := fun eq => safe (eq ▸ present)
      simp [StackPrefixMove.accept,thinCacheFieldHubMove,different]) rfl
  change ThinCacheFieldRun (thinCacheFieldCfg (some .hubs) start)
    ⟨some .ready,none,Function.update (Function.update (thinCacheFieldTapes start) 3 ([]++word.reverse++[])) 0 remaining⟩ _ at scan
  simp only [List.nil_append,List.append_nil,thinCacheFieldSetHubs,thinCacheFieldSetLive] at scan
  have finish : ThinCacheFieldRun (thinCacheFieldCfg (some .ready)
      {live := remaining,graph,earlyOrKeys := early,hubs := word.reverse})
      (steinerUnaryThinCacheFieldsHalted .ready graph early word.reverse remaining) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,none,Function.update (thinCacheFieldTapes
      {live := remaining,graph,earlyOrKeys := early,hubs := word.reverse}) 4
      [steinerLateSeedStatusTag .ready]⟩ : ThinCacheFieldHost.Cfg)=_
    rw [thinCacheFieldSetTag]
    rfl
  simpa only [start,thinCacheFieldCfg,Nat.add_assoc] using thinCacheFieldThen scan finish

/-- The decoded branch returns the full keyed rows and tape suffix after archiving the three header fields. -/
def steinerUnaryThinCacheFieldsMachine_ready {n w v : ℕ} (rows : List (Fin n × Fin n))
    (early : List (Fin (2^w))) (hubs : List (Fin v × ℕ))
    (records : Fin rows.toFinset.card → Fin rows.toFinset.card × ℕ) (suffix : ThinCacheFieldWord) :
    let input := encodeSteinerUnarySeedCacheAnswer rows early hubs records suffix
    let keyed := encodeSteinerUnaryArcSeedPairedRows (steinerUnaryCanonicalArcSeedPairRequest rows.toFinset records)
    let tail := keyed++steinerSeedIndexFieldEnd true::suffix
    ThinCacheFieldRun (steinerUnaryThinCacheFieldsStart input)
      (steinerUnaryThinCacheFieldsHalted .ready (steinerUnaryThinCacheGraph rows).reverse
        (encodeSteinerGraphSeedEarlyValues early).reverse (encodeSteinerSeedIndexUnaryField hubs).reverse tail)
      input.length := by
  intro input keyed tail
  let G := steinerUnaryThinCacheGraph rows
  let E := encodeSteinerGraphSeedEarlyValues early
  let H := encodeSteinerSeedIndexUnaryField hubs
  have layout : input=G++thinCacheFieldDivider::(E++thinCacheFieldDivider::(H++thinCacheFieldHubEnd::tail)) := by
    change (G++thinCacheFieldDivider::((E++thinCacheFieldDivider::H)++thinCacheFieldHubEnd::tail)) = _
    simp only [List.append_assoc,List.cons_append]
  have graph := thinCacheFieldGraphRun rows (E++thinCacheFieldDivider::(H++thinCacheFieldHubEnd::tail))
  have earlyStep := thinCacheFieldSelectRun true E (H++thinCacheFieldHubEnd::tail) G.reverse []
    (by simp [E,encodeSteinerGraphSeedEarlyValues,thinCacheFieldDivider,steinerGraphSeedEarlyDivider,steinerGraphSeedWordSymbol])
    (by simp [E,encodeSteinerGraphSeedEarlyValues,thinCacheFieldFailure,steinerGraphSeedWordSymbol])
  have hubsStep := thinCacheFieldHubsRun hubs tail G.reverse E.reverse
  simp only [ite_true,List.append_nil] at earlyStep
  rw [layout]
  have run := thinCacheFieldThen (thinCacheFieldThen graph earlyStep) hubsStep
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change G.length+1+(E.length+1)+(H.length+2)≤_
  simp only [tail,List.length_append,List.length_cons]
  omega

/-- Both failure packets keep their canonical arc table and unread tape, with distinct returned tags. -/
def steinerUnaryThinCacheFieldsMachine_failed {n : ℕ} (rows : List (Fin n × Fin n)) (external : Option (List Bool)) :
    let seed := external.elim [] fun bits => thinCacheFieldFailure :: bits.map (steinerGraphSeedWordSymbol ∘ some)
    let status := external.elim .sampleShort fun _ => .decoderShort
    let input := encodeSteinerUnarySeedCacheFrame rows seed
    ThinCacheFieldRun (steinerUnaryThinCacheFieldsStart input)
      (steinerUnaryThinCacheFieldsHalted status (steinerUnaryThinCacheGraph rows).reverse
        (steinerUnaryThinCacheKeys rows).reverse [] seed) (input.length+1) := by
  intro seed status input
  let G := steinerUnaryThinCacheGraph rows
  let K := steinerUnaryThinCacheKeys rows
  have layout : input=G++thinCacheFieldDivider::(K++thinCacheFieldFailure::seed) := rfl
  have graph := thinCacheFieldGraphRun rows (K++thinCacheFieldFailure::seed)
  have keys := thinCacheFieldSelectRun false K seed G.reverse []
    (by simp [K,steinerUnaryThinCacheKeys,thinCacheFieldDivider,steinerGraphSeedEarlyDivider])
    (by simp [K,steinerUnaryThinCacheKeys,thinCacheFieldFailure])
  simp only [Bool.false_eq_true,ite_false,List.append_nil] at keys
  have finish : ThinCacheFieldRun (thinCacheFieldCfg (some .failed) {live := seed,graph := G.reverse,earlyOrKeys := K.reverse})
    (steinerUnaryThinCacheFieldsHalted status G.reverse K.reverse [] seed) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have tagged : ThinCacheFieldHost.step (thinCacheFieldCfg (some .failed)
        {live := seed,graph := G.reverse,earlyOrKeys := K.reverse}) =
        some (⟨none,none,Function.update
          (thinCacheFieldTapes {live := seed,graph := G.reverse,earlyOrKeys := K.reverse}) 4
          [steinerLateSeedStatusTag status]⟩ : ThinCacheFieldHost.Cfg) := by
      cases external <;> rfl
    have step : ThinCacheFieldHost.step
        (thinCacheFieldCfg (some .failed) {live := seed,graph := G.reverse,earlyOrKeys := K.reverse}) =
        some (steinerUnaryThinCacheFieldsHalted status G.reverse K.reverse [] seed) := by
      rw [tagged,thinCacheFieldSetTag]
      rfl
    exact step
  rw [layout]
  have run := thinCacheFieldThen (thinCacheFieldThen graph keys) finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change G.length+1+(K.length+1)+1≤_
  simp only [List.length_append,List.length_cons]
  omega

theorem steinerUnaryThinCacheFieldsStart_stk (input : ThinCacheFieldWord) :
    (steinerUnaryThinCacheFieldsStart input).stk = ![input,[],[],[],[]] := rfl

theorem steinerUnaryThinCacheFieldsHalted_stk (status : SteinerLateSeedStatus) (graph earlyOrKeys hubs live : ThinCacheFieldWord) :
    (steinerUnaryThinCacheFieldsHalted status graph earlyOrKeys hubs live).stk =
      ![live,graph,earlyOrKeys,hubs,[steinerLateSeedStatusTag status]] := rfl

end OnlineReachabilityPreservers
