import OnlineReachabilityPreservers.SteinerUnaryResidualGraphMachine

/-! Find the ordered shortest augmenting path in the residual graph of a signed flow table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ResidualRouteSymbol := SteinerGraphSeedStartSymbol
private abbrev ResidualRouteScan := steinerUnaryResidualGraphMachine
private abbrev ResidualRoutePath := steinerUnaryGraphShortestPathMachine
private instance : Fintype ResidualRouteScan.Λ := ResidualRouteScan.ΛFin
private instance : Fintype ResidualRouteScan.σ := ResidualRouteScan.σFin
private instance : Fintype ResidualRoutePath.Λ := ResidualRoutePath.ΛFin
private instance : Fintype ResidualRoutePath.σ := ResidualRoutePath.σFin

private def residualRouteTally : ResidualRouteSymbol := steinerGraphSeedWordSymbol (some true)
private def residualRouteEnd : ResidualRouteSymbol := steinerGraphSeedWordSymbol none
private abbrev residualRouteTallies (n : ℕ) := List.replicate n residualRouteTally
private def residualRouteKey (n : ℕ) : List ResidualRouteSymbol := residualRouteTallies n++[residualRouteEnd]

/-- The demand's target and source precede the original signed flow table. -/
def encodeSteinerUnaryResidualRoute {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) : List ResidualRouteSymbol :=
  residualRouteKey target.val++residualRouteKey source.val++encodeSteinerUnaryResidualGraph rows

/-- The shortest path uses the first residual occurrence at every tied step. -/
def steinerUnaryResidualRouteAnswer {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n) :
    List ResidualRouteSymbol :=
  steinerUnaryGraphShortestPathAnswer (steinerResidualArcRows rows) source target

/-- With a complete decoded table, the answer describes an exact
shortest path in the reference residual arc set. -/
theorem steinerUnaryResidualRouteAnswer_spec {n : ℕ} (capacity flow : ArcFlow (Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source target : Fin n)
    (complete : ∀ arc, arc ∈ rows.map BinaryCapacityFlowRow.arc)
    (decoded : ∀ row ∈ rows, (binaryWordValue row.capacity : ℤ) = capacity row.arc ∧ row.flow.value = flow row.arc) :
    let graph := residualArcs capacity flow
    let answer := steinerUnaryResidualRouteAnswer rows source target
    (answer = [] ∧ ¬ Reach graph source target) ∨
      ∃ path, answer = encodeSteinerUnaryScoredPathAnswer (some (path.map steinerUnaryArcValues)) ∧
        SimpleWalk graph source target path ∧ path.length = hops graph source target ∧
          ∀ earlier < path.length, source ∉ reachIn graph target earlier := by
  simpa only [steinerUnaryResidualRouteAnswer,steinerResidualArcRows_toFinset capacity flow rows complete decoded] using
    steinerUnaryGraphShortestPathAnswer_spec (steinerResidualArcRows rows) source target

/-- Preserve the complete route choice of the bit-metered residual scan and search. -/
theorem steinerUnaryResidualRouteAnswer_eq_binary {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) (code : Fin n → List Bool) (decode : List Bool → ℕ)
    (roundtrip : ∀ v, decode (code v) = v.val) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    steinerUnaryResidualRouteAnswer rows source target =
      encodeSteinerUnaryScoredPathAnswer
        ((binaryShortestPathWithWork (binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rows)).1
          (code source) (code target) n).1.map (List.map fun arc => (decode arc.1,decode arc.2))) := by
  rw [← steinerResidualArcRows_binary code rows]
  exact steinerUnaryGraphShortestPathAnswer_eq_binary (steinerResidualArcRows rows) source target code decode roundtrip width bounded

private inductive ResidualRouteLabel where
  | scanKey (source : Bool) | feedKey (target : Bool)
  | scan (label : ResidualRouteScan.Λ) | path (label : ResidualRoutePath.Λ) | finish
  deriving Fintype

private abbrev ResidualRouteRegister := Option ResidualRouteSymbol × ResidualRouteScan.σ × ResidualRoutePath.σ
private abbrev ResidualRouteCode := StackMachineTag.Program (Fin 34) ResidualRouteSymbol ResidualRouteLabel ResidualRouteRegister

private def residualRouteInitial : ResidualRouteRegister :=
  (none,ResidualRouteScan.initialState,ResidualRoutePath.initialState)
private def residualRouteNext (label : ResidualRouteLabel) : ResidualRouteCode :=
  load (fun _ => residualRouteInitial) (goto fun _ => label)
private def residualRouteStop : ResidualRouteCode := load (fun _ => residualRouteInitial) halt
private def residualRoutePop (slot : Fin 34) (rest : ResidualRouteCode) : ResidualRouteCode :=
  pop slot (fun _ symbol => (symbol,ResidualRouteScan.initialState,ResidualRoutePath.initialState)) rest
private def residualRouteKeep (slot : Fin 34) (rest : ResidualRouteCode) : ResidualRouteCode :=
  push slot (fun r => r.1.getD residualRouteEnd) rest

private def residualRouteScanTag :
    StackMachineTag ResidualRouteSymbol ResidualRouteSymbol ResidualRouteScan.Λ ResidualRouteLabel
      ResidualRouteScan.σ ResidualRouteRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ResidualRoutePath.initialState)
  readRegister r := r.2.1
  writeLabel := .scan
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def residualRoutePathTag :
    StackMachineTag ResidualRouteSymbol ResidualRouteSymbol ResidualRoutePath.Λ ResidualRouteLabel
      ResidualRoutePath.σ ResidualRouteRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ResidualRouteScan.initialState,r)
  readRegister r := r.2.2
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def residualRouteSlots {k : ℕ} (upper : k ≤ 34) : Fin k ↪ Fin 34 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 34 → ℕ) equal)

private def residualRouteScanSlots : Fin 6 ↪ Fin 34 := residualRouteSlots (by decide)
private def residualRoutePathSlots : Fin 32 ↪ Fin 34 :=
  (Equiv.swap (0 : Fin 32) 5).toEmbedding.trans (residualRouteSlots (by decide))

private def residualRouteScanStart : ResidualRouteLabel := .scan ResidualRouteScan.main
private def residualRoutePathStart : ResidualRouteLabel := .path ResidualRoutePath.main

private def residualRouteKeyAfter (source : Bool) : ResidualRouteLabel :=
  if source then residualRouteScanStart else .scanKey true

private def residualRouteFeedAfter (target : Bool) : ResidualRouteLabel :=
  if target then residualRoutePathStart else .feedKey true

private def residualRouteKeySlot (source : Bool) : Fin 34 := if source then 33 else 32

private def residualRouteScanCode : ResidualRouteLabel →
    StackMachineTag.Program (Fin 6) ResidualRouteSymbol ResidualRouteLabel ResidualRouteRegister
  | .scan label => residualRouteScanTag.returningStatement (.feedKey false) (ResidualRouteScan.m label)
  | _ => halt

private def residualRoutePathCode : ResidualRouteLabel →
    StackMachineTag.Program (Fin 32) ResidualRouteSymbol ResidualRouteLabel ResidualRouteRegister
  | .path label => residualRoutePathTag.returningStatement .finish (ResidualRoutePath.m label)
  | _ => halt

private def residualRouteProgram : ResidualRouteLabel → ResidualRouteCode
  | .scanKey source => residualRoutePop 3 <| residualRouteKeep (residualRouteKeySlot source) <|
      branch (fun r => decide (r.1 = some residualRouteEnd))
        (residualRouteNext (residualRouteKeyAfter source)) (residualRouteNext (.scanKey source))
  | .feedKey target => residualRoutePop (residualRouteKeySlot (!target)) <|
      branch (fun r => r.1.isSome)
        (residualRouteKeep 0 (residualRouteNext (.feedKey target))) (residualRouteNext (residualRouteFeedAfter target))
  | .scan label => StackIndexEmbedding.statement residualRouteScanSlots (residualRouteScanCode (.scan label))
  | .path label => StackIndexEmbedding.statement residualRoutePathSlots (residualRoutePathCode (.path label))
  | .finish => residualRouteStop

/-- The residual graph stays on its output stack, which is also the
native shortest-path input stack after prepending the two demand fields. -/
abbrev steinerUnaryResidualRouteMachine : FinTM2 where
  K := Fin 34
  k₀ := 3
  k₁ := 5
  Γ _ := ResidualRouteSymbol
  Λ := ResidualRouteLabel
  main := .scanKey false
  σ := ResidualRouteRegister
  initialState := residualRouteInitial
  m := residualRouteProgram

@[ext]
private structure ResidualRouteWords where
  input : List ResidualRouteSymbol := []
  graph : List ResidualRouteSymbol := []
  answer : List ResidualRouteSymbol := []
  target : List ResidualRouteSymbol := []
  source : List ResidualRouteSymbol := []

private def residualRouteTapes (words : ResidualRouteWords) (i : Fin 34) : List ResidualRouteSymbol :=
  if i = 3 then words.input else if i = 0 then words.graph else if i = 5 then words.answer
  else if i = 32 then words.target else if i = 33 then words.source else []

private def residualRouteCfg (label : Option ResidualRouteLabel) (words : ResidualRouteWords) :
    steinerUnaryResidualRouteMachine.Cfg :=
  ⟨label,residualRouteInitial,residualRouteTapes words⟩

private abbrev ResidualRouteRun (a b : steinerUnaryResidualRouteMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryResidualRouteMachine.step a (some b) time

private def residualRouteOne {a b : steinerUnaryResidualRouteMachine.Cfg}
    (move : steinerUnaryResidualRouteMachine.step a = some b) : ResidualRouteRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def residualRouteThen {a b c : steinerUnaryResidualRouteMachine.Cfg} {x y : ℕ}
    (first : ResidualRouteRun a b x) (second : ResidualRouteRun b c y) : ResidualRouteRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def residualRouteWithin {a b : steinerUnaryResidualRouteMachine.Cfg} {x y : ℕ}
    (run : ResidualRouteRun a b x) (fits : x ≤ y) : ResidualRouteRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem residualRouteWriteInput (words : ResidualRouteWords) (data : List ResidualRouteSymbol) :
    Function.update (residualRouteTapes words) 3 data = residualRouteTapes {words with input := data} := by
  funext i
  fin_cases i <;> rfl

private theorem residualRouteWriteGraph (words : ResidualRouteWords) (data : List ResidualRouteSymbol) :
    Function.update (residualRouteTapes words) 0 data = residualRouteTapes {words with graph := data} := by
  funext i
  fin_cases i <;> rfl

private theorem residualRouteWriteAnswer (words : ResidualRouteWords) (data : List ResidualRouteSymbol) :
    Function.update (residualRouteTapes words) 5 data = residualRouteTapes {words with answer := data} := by
  funext i
  fin_cases i <;> rfl

private def residualRouteStoredKey (isSource : Bool) (words : ResidualRouteWords) : List ResidualRouteSymbol :=
  if isSource then words.source else words.target

private def residualRoutePutKey (isSource : Bool) (words : ResidualRouteWords) (data : List ResidualRouteSymbol) :
    ResidualRouteWords :=
  if isSource then {words with source := data} else {words with target := data}

private theorem residualRouteWriteKey (isSource : Bool) (words : ResidualRouteWords) (data : List ResidualRouteSymbol) :
    Function.update (residualRouteTapes words) (residualRouteKeySlot isSource) data =
      residualRouteTapes (residualRoutePutKey isSource words data) := by
  cases isSource <;> funext i <;> fin_cases i <;> rfl

private theorem residualRouteReadKey (isSource : Bool) (words : ResidualRouteWords) :
    residualRouteTapes words (residualRouteKeySlot isSource) = residualRouteStoredKey isSource words := by
  cases isSource <;> rfl

private theorem residualRouteInit (input : List ResidualRouteSymbol) :
    initList steinerUnaryResidualRouteMachine input = residualRouteCfg (some (.scanKey false)) {input := input} := by
  apply congrArg (fun stk : Fin 34 → List ResidualRouteSymbol =>
    (⟨some (.scanKey false),residualRouteInitial,stk⟩ : steinerUnaryResidualRouteMachine.Cfg))
  funext i
  simp [steinerUnaryResidualRouteMachine,residualRouteTapes]

private theorem residualRouteHalt (output : List ResidualRouteSymbol) :
    haltList steinerUnaryResidualRouteMachine output = residualRouteCfg none {answer := output} := by
  apply congrArg (fun stk : Fin 34 → List ResidualRouteSymbol =>
    (⟨none,residualRouteInitial,stk⟩ : steinerUnaryResidualRouteMachine.Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryResidualRouteMachine,residualRouteTapes,same]

private theorem residualRouteScanOne (isSource last : Bool) (tail : List ResidualRouteSymbol)
    (words : ResidualRouteWords) :
    let symbol := if last then residualRouteEnd else residualRouteTally
    steinerUnaryResidualRouteMachine.step (residualRouteCfg (some (.scanKey isSource)) {words with input := symbol::tail}) =
      some (residualRouteCfg (some (if last then residualRouteKeyAfter isSource else .scanKey isSource))
        (residualRoutePutKey isSource {words with input := tail} (symbol::residualRouteStoredKey isSource words))) := by
  cases last with
  | false =>
    change some (⟨some (.scanKey isSource),residualRouteInitial,Function.update (Function.update
      (residualRouteTapes {words with input := residualRouteTally::tail}) 3 tail) (residualRouteKeySlot isSource)
        (residualRouteTally::(Function.update (residualRouteTapes {words with input := residualRouteTally::tail}) 3 tail)
          (residualRouteKeySlot isSource))⟩ : steinerUnaryResidualRouteMachine.Cfg) = _
    rw [residualRouteWriteInput,residualRouteReadKey,residualRouteWriteKey]
    cases isSource <;> rfl
  | true =>
    change some (⟨some (residualRouteKeyAfter isSource),residualRouteInitial,Function.update (Function.update
      (residualRouteTapes {words with input := residualRouteEnd::tail}) 3 tail) (residualRouteKeySlot isSource)
        (residualRouteEnd::(Function.update (residualRouteTapes {words with input := residualRouteEnd::tail}) 3 tail)
          (residualRouteKeySlot isSource))⟩ : steinerUnaryResidualRouteMachine.Cfg) = _
    rw [residualRouteWriteInput,residualRouteReadKey,residualRouteWriteKey]
    cases isSource <;> rfl

private theorem residualRouteKeySucc (value : ℕ) : residualRouteKey (value+1) = residualRouteTally::residualRouteKey value := by
  simp only [residualRouteKey,residualRouteTallies,List.replicate_succ,List.cons_append]

private theorem residualRouteKeyLength (value : ℕ) : (residualRouteKey value).length = value+1 := by
  simp only [residualRouteKey,residualRouteTallies,List.length_append,List.length_replicate,List.length_singleton]

private def residualRouteScanKey (isSource : Bool) (value : ℕ) (tail : List ResidualRouteSymbol) (words : ResidualRouteWords) :
    ResidualRouteRun (residualRouteCfg (some (.scanKey isSource)) {words with input := residualRouteKey value++tail})
      (residualRouteCfg (some (residualRouteKeyAfter isSource))
        (residualRoutePutKey isSource {words with input := tail} ((residualRouteKey value).reverse++residualRouteStoredKey isSource words)))
      (value+1) := by
  induction value generalizing words with
  | zero => exact residualRouteOne (residualRouteScanOne isSource true tail words)
  | succ value ih =>
    have step := residualRouteOne (residualRouteScanOne isSource false (residualRouteKey value++tail) words)
    have rest := ih (residualRoutePutKey isSource words (residualRouteTally::residualRouteStoredKey isSource words))
    cases isSource <;>
      simp only [residualRoutePutKey,residualRouteStoredKey,Bool.false_eq_true,ite_false,ite_true] at step rest ⊢ <;>
      simpa only [residualRouteKeySucc,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.nil_append,Nat.add_comm] using residualRouteThen step rest

private theorem residualRouteFeedMore (target : Bool) (first : ResidualRouteSymbol) (tail : List ResidualRouteSymbol)
    (words : ResidualRouteWords) :
    steinerUnaryResidualRouteMachine.step (residualRouteCfg (some (.feedKey target))
      (residualRoutePutKey (!target) words (first::tail))) =
      some (residualRouteCfg (some (.feedKey target)) (residualRoutePutKey (!target) {words with graph := first::words.graph} tail)) := by
  let key := residualRouteKeySlot (!target)
  let tapes := residualRouteTapes (residualRoutePutKey (!target) words (first::tail))
  have read : tapes key = first::tail := by cases target <;> rfl
  change some (TM2.stepAux (residualRouteProgram (.feedKey target)) residualRouteInitial tapes) = _
  simp only [residualRouteProgram,residualRoutePop,TM2.stepAux,← show key = residualRouteKeySlot (!target) from rfl,
    read,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  change some (⟨some (.feedKey target),residualRouteInitial,Function.update (Function.update tapes key tail) 0
    (first::(Function.update tapes key tail) 0)⟩ : steinerUnaryResidualRouteMachine.Cfg) = _
  dsimp only [tapes,key]
  rw [residualRouteWriteKey]
  cases target <;> simp only [residualRoutePutKey,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
    residualRouteWriteGraph] <;> rfl

private theorem residualRouteFeedLast (target : Bool) (words : ResidualRouteWords) :
    steinerUnaryResidualRouteMachine.step (residualRouteCfg (some (.feedKey target)) (residualRoutePutKey (!target) words [])) =
      some (residualRouteCfg (some (residualRouteFeedAfter target)) (residualRoutePutKey (!target) words [])) := by
  cases target with
  | false =>
    change some (⟨some (.feedKey true),residualRouteInitial,Function.update
      (residualRouteTapes {words with source := []}) (residualRouteKeySlot true) []⟩ : steinerUnaryResidualRouteMachine.Cfg) = _
    rw [residualRouteWriteKey]
    rfl
  | true =>
    change some (⟨some residualRoutePathStart,residualRouteInitial,Function.update
      (residualRouteTapes {words with target := []}) (residualRouteKeySlot false) []⟩ : steinerUnaryResidualRouteMachine.Cfg) = _
    rw [residualRouteWriteKey]
    rfl

private def residualRouteFeed (target : Bool) (key : List ResidualRouteSymbol) (words : ResidualRouteWords) :
    ResidualRouteRun (residualRouteCfg (some (.feedKey target)) (residualRoutePutKey (!target) words key))
      (residualRouteCfg (some (residualRouteFeedAfter target)) (residualRoutePutKey (!target)
        {words with graph := key.reverse++words.graph} [])) (key.length+1) := by
  induction key generalizing words with
  | nil => exact residualRouteOne (residualRouteFeedLast target words)
  | cons first key ih =>
    have step := residualRouteOne (residualRouteFeedMore target first key words)
    have rest := ih {words with graph := first::words.graph}
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using
      residualRouteThen step rest

private def residualRouteExtras (target source : List ResidualRouteSymbol) : ResidualRouteWords :=
  {target := target,source := source}

private theorem residualRouteExtraBelow (target source : List ResidualRouteSymbol) (i : Fin 34) (below : i.val < 32) :
    residualRouteTapes (residualRouteExtras target source) i = [] := by
  have apart (j : Fin 34) (above : 32 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [residualRouteTapes,residualRouteExtras,apart 32 (by decide),apart 33 (by decide),ite_false,ite_self]

private noncomputable def residualRouteMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 34)
    (tag : StackMachineTag ResidualRouteSymbol ResidualRouteSymbol L ResidualRouteLabel R ResidualRouteRegister)
    (returnTo : ResidualRouteLabel) (target source : List ResidualRouteSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => ResidualRouteSymbol) L R) : steinerUnaryResidualRouteMachine.Cfg :=
  StackIndexEmbedding.configuration slot (residualRouteTapes (residualRouteExtras target source))
    (tag.returningConfiguration returnTo c)

private noncomputable def residualRouteMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 34)
    (tag : StackMachineTag ResidualRouteSymbol ResidualRouteSymbol L ResidualRouteLabel R ResidualRouteRegister)
    (returnTo : ResidualRouteLabel) (target source : List ResidualRouteSymbol)
    (base : L → StackMachineTag.Program (Fin k) ResidualRouteSymbol L R)
    (code : ResidualRouteLabel → StackMachineTag.Program (Fin k) ResidualRouteSymbol ResidualRouteLabel ResidualRouteRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, residualRouteProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => ResidualRouteSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ResidualRouteRun (residualRouteMounted slot tag returnTo target source a)
      (residualRouteMounted slot tag returnTo target source b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => ResidualRouteSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryResidualRouteMachine.step (residualRouteMounted slot tag returnTo target source c) =
        some (residualRouteMounted slot tag returnTo target source d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (residualRouteTapes (residualRouteExtras target source))
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (residualRouteMounted slot tag returnTo target source) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem residualRouteMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 34) (below : ∀ i, (slot i).val < 32)
    (port : Fin k) (word target source : List ResidualRouteSymbol)
    (active : Fin k → List ResidualRouteSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (residualRouteTapes (residualRouteExtras target source)) =
      Function.update (residualRouteTapes (residualRouteExtras target source)) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,residualRouteExtraBelow _ _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem residualRouteBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 34) (below : ∀ i, (slot i).val < 32)
    (tag : StackMachineTag ResidualRouteSymbol ResidualRouteSymbol L ResidualRouteLabel R ResidualRouteRegister)
    (returnTo label : ResidualRouteLabel) (target source : List ResidualRouteSymbol)
    (words : ResidualRouteWords) (port : Fin k) (word : List ResidualRouteSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => ResidualRouteSymbol) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label)
    (registerEq : tag.writeRegister c.var = residualRouteInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (residualRouteTapes (residualRouteExtras target source)) (slot port) word = residualRouteTapes words) :
    residualRouteMounted slot tag returnTo target source c = residualRouteCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (residualRouteTapes (residualRouteExtras target source))⟩ :
    steinerUnaryResidualRouteMachine.Cfg) = _
  rw [labelEq,registerEq,residualRouteMountedTapes slot below port word target source _ tapesEq,wordAt]
  rfl

private noncomputable def residualRouteScanRun (target source : List ResidualRouteSymbol)
    {input graph : List ResidualRouteSymbol} {time : ℕ} (run : TM2OutputsInTime ResidualRouteScan input (some graph) time) :
    ResidualRouteRun (residualRouteCfg (some residualRouteScanStart) {input := input,target := target,source := source})
      (residualRouteCfg (some (.feedKey false)) {graph := graph,target := target,source := source}) time := by
  let returnTo : ResidualRouteLabel := .feedKey false
  have below (i : Fin 6) : (residualRouteScanSlots i).val < 32 := i.isLt.trans_le (by decide)
  have beginScan := residualRouteBoundary residualRouteScanSlots below residualRouteScanTag returnTo residualRouteScanStart
    target source {input := input,target := target,source := source} 3 input (initList ResidualRouteScan input) rfl rfl (by
      intro i
      change ((initList ResidualRouteScan input).stk i).map id = _
      rw [List.map_id]
      rfl) (residualRouteWriteInput (residualRouteExtras target source) input)
  have done := residualRouteBoundary residualRouteScanSlots below residualRouteScanTag returnTo returnTo
    target source {graph := graph,target := target,source := source} 0 graph (haltList ResidualRouteScan graph) rfl rfl (by
      intro i
      change ((haltList ResidualRouteScan graph).stk i).map id = _
      rw [List.map_id]
      rfl) (residualRouteWriteGraph (residualRouteExtras target source) graph)
  have lifted := residualRouteMountRun residualRouteScanSlots residualRouteScanTag returnTo target source ResidualRouteScan.m
    residualRouteScanCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginScan,done] at lifted
  exact lifted

private noncomputable def residualRoutePathRun {input output : List ResidualRouteSymbol} {time : ℕ}
    (run : TM2OutputsInTime ResidualRoutePath input (some output) time) :
    ResidualRouteRun (residualRouteCfg (some residualRoutePathStart) {graph := input})
      (haltList steinerUnaryResidualRouteMachine output) (time+1) := by
  have below (i : Fin 32) : (residualRoutePathSlots i).val < 32 := (Equiv.swap (0 : Fin 32) 5 i).isLt
  have beginPath := residualRouteBoundary residualRoutePathSlots below residualRoutePathTag .finish residualRoutePathStart
    [] [] {graph := input} 5 input (initList ResidualRoutePath input) rfl rfl (by
      intro i
      change ((initList ResidualRoutePath input).stk i).map id = _
      rw [List.map_id]
      rfl) (residualRouteWriteGraph {} input)
  have done := residualRouteBoundary residualRoutePathSlots below residualRoutePathTag .finish .finish
    [] [] {answer := output} 0 output (haltList ResidualRoutePath output) rfl rfl (by
      intro i
      change ((haltList ResidualRoutePath output).stk i).map id = _
      rw [List.map_id]
      rfl) (residualRouteWriteAnswer {} output)
  have lifted := residualRouteMountRun residualRoutePathSlots residualRoutePathTag .finish [] [] ResidualRoutePath.m
    residualRoutePathCode (fun _ => rfl) (fun _ => rfl) run
  rw [beginPath,done] at lifted
  rw [residualRouteHalt]
  exact residualRouteThen lifted (residualRouteOne rfl)

private theorem residualRouteKeys (target source : ℕ) :
    (encodeSteinerUnaryRoundPriorVector [target,source]).map (Sum.inr ∘ Sum.inr) =
      residualRouteKey target++residualRouteKey source := by
  simp only [encodeSteinerUnaryRoundPriorVector,residualRouteKey,residualRouteTallies,residualRouteTally,residualRouteEnd,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private def residualRoutePrepare (target source : ℕ) (table : List ResidualRouteSymbol) :
    ResidualRouteRun (initList steinerUnaryResidualRouteMachine
        (residualRouteKey target++(residualRouteKey source++table)))
      (residualRouteCfg (some residualRouteScanStart)
        {input := table,target := (residualRouteKey target).reverse,source := (residualRouteKey source).reverse})
      ((residualRouteKey target).length+(residualRouteKey source).length) := by
  have first := residualRouteScanKey false target (residualRouteKey source++table) {}
  have second := residualRouteScanKey true source table {target := (residualRouteKey target).reverse}
  simp only [residualRouteStoredKey,residualRoutePutKey,residualRouteKeyAfter,Bool.false_eq_true,ite_false,ite_true,
    List.append_nil] at first second
  rw [residualRouteInit]
  simpa only [residualRouteKeyLength] using residualRouteThen first second

private def residualRoutePrependKeys (target source graph : List ResidualRouteSymbol) :
    ResidualRouteRun (residualRouteCfg (some (.feedKey false)) {graph := graph,target := target.reverse,source := source.reverse})
      (residualRouteCfg (some residualRoutePathStart) {graph := target++(source++graph)})
      (source.length+target.length+2) := by
  have first := residualRouteFeed false source.reverse {graph := graph,target := target.reverse}
  have second := residualRouteFeed true target.reverse {graph := source++graph}
  simp only [residualRoutePutKey,residualRouteFeedAfter,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,
    List.reverse_reverse,List.length_reverse] at first second
  apply residualRouteWithin (residualRouteThen first second)
  omega

private theorem residualRouteEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- In addition to the native route bound, charge one residual scan and both key copies. -/
noncomputable def steinerUnaryResidualRouteTime (size : ℕ) : ℕ :=
  steinerUnaryGraphShortestPathMachine_polytime.time.eval size+6*size+5

/-- The ordered residual path is computed directly from the original signed flow frame. -/
noncomputable def steinerUnaryResidualRouteMachine_run {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    let input := encodeSteinerUnaryResidualRoute rows source target
    TM2OutputsInTime steinerUnaryResidualRouteMachine input (some (steinerUnaryResidualRouteAnswer rows source target))
      (steinerUnaryResidualRouteTime input.length) := by
  let T := residualRouteKey target.val
  let S := residualRouteKey source.val
  let F := encodeSteinerUnaryResidualGraph rows
  let G := steinerUnaryResidualGraphAnswer rows
  let X := (encodeSteinerUnaryResidualRoute rows source target).length
  let input := encodeSteinerUnaryGraphShortestPath (steinerResidualArcRows rows) source target
  let answer := steinerUnaryResidualRouteAnswer rows source target
  let p := steinerUnaryGraphShortestPathMachine_polytime.time
  have initial := residualRoutePrepare target.val source.val F
  have scan := residualRouteScanRun T.reverse S.reverse (steinerUnaryResidualGraphMachine_run rows)
  have keys := residualRoutePrependKeys T S G
  have shape : input = T++S++G := by
    exact (steinerUnaryResidualGraphAnswer_route rows source target).trans
      (congrArg (fun word => word++G) (residualRouteKeys target.val source.val))
  have prepared : input = T++(S++G) := shape.trans (List.append_assoc _ _ _)
  rw [← prepared] at keys
  have route := steinerUnaryGraphShortestPathMachine_polytime.outputsFun ⟨n,steinerResidualArcRows rows,source,target⟩
  change TM2OutputsInTime ResidualRoutePath (input.map id) (some (answer.map id)) (p.eval input.length) at route
  simp only [List.map_id] at route
  have all := residualRouteThen (residualRouteThen (residualRouteThen initial scan) keys) (residualRoutePathRun route)
  have inputSize : X = T.length+S.length+F.length := by
    change (T++S++F).length = _
    simp only [List.length_append]
  have graphFits : G.length ≤ F.length := steinerUnaryResidualGraphAnswer_length_le rows
  have frameFits : input.length ≤ X := by
    rw [shape,inputSize]
    simp only [List.length_append]
    omega
  have routeFits := residualRouteEvalMono p frameFits
  change p.eval input.length ≤ p.eval X at routeFits
  have rawShape : encodeSteinerUnaryResidualRoute rows source target = T++(S++F) := List.append_assoc _ _ _
  change TM2OutputsInTime steinerUnaryResidualRouteMachine (encodeSteinerUnaryResidualRoute rows source target) (some answer)
    (steinerUnaryResidualRouteTime X)
  rw [rawShape]
  apply residualRouteWithin all
  change T.length+S.length+(6*F.length+2)+(S.length+T.length+2)+(p.eval input.length+1) ≤ p.eval X+6*X+5
  omega

/-- The signed flow table and demand have a uniform native polynomial transition bound. -/
noncomputable def steinerUnaryResidualRouteMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n × Fin n =>
        encodeSteinerUnaryResidualRoute input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryResidualRouteAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryResidualRouteMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphShortestPathMachine_polytime.time+Polynomial.C 6*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryResidualRouteTime] using steinerUnaryResidualRouteMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
