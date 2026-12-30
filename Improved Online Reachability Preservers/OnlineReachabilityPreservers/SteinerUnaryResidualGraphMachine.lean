import OnlineReachabilityPreservers.SteinerBinaryResidualTestMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphShortestPathMachine

/-! Filter directed flow cells by strict residual capacity and emit the raw graph frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ResidualGraphSymbol := SteinerGraphSeedStartSymbol
private abbrev ResidualGraphChild := steinerBinaryResidualTestMachine
private instance : Fintype ResidualGraphChild.Λ := ResidualGraphChild.ΛFin
private instance : Fintype ResidualGraphChild.σ := ResidualGraphChild.σFin

/-- Keep each arc occurrence whose flow is strictly below capacity. -/
def steinerResidualArcRows {V : Type*} (rows : List (BinaryCapacityFlowRow (V × V))) : List (V × V) :=
  rows.filterMap fun row =>
    if (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 then some row.arc else none

private theorem steinerResidualArcRows_cons {V : Type*} (row : BinaryCapacityFlowRow (V × V))
    (rows : List (BinaryCapacityFlowRow (V × V))) :
    steinerResidualArcRows (row::rows) = if (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 then
      row.arc::steinerResidualArcRows rows else steinerResidualArcRows rows := by
  unfold steinerResidualArcRows
  rw [List.filterMap_cons]
  cases (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 <;>
    simp only [Bool.false_eq_true,ite_false,ite_true]

/-- The same tests and original row order determine the bit-metered residual graph. -/
theorem steinerResidualArcRows_binary {V : Type*} (code : V → List Bool)
    (rows : List (BinaryCapacityFlowRow (V × V))) :
    binaryEncodeArcs code (steinerResidualArcRows rows) =
      (binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rows)).1 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [steinerResidualArcRows_cons]
    change binaryEncodeArcs code (if (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 then
      row.arc::steinerResidualArcRows rest else steinerResidualArcRows rest) =
      if (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 then
        (code row.arc.1,code row.arc.2)::(binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rest)).1
      else (binaryResidualRowsWithWork (binaryEncodeCapacityFlowRows code rest)).1
    cases (binaryFlowBelowCapacityWithWork row.flow row.capacity).1
    · exact ih
    · change (code row.arc.1,code row.arc.2)::binaryEncodeArcs code (steinerResidualArcRows rest) = _
      rw [ih]
      rfl

/-- With decoded table entries, exactly the original residual keys are retained in order. -/
theorem steinerResidualArcRows_filter {V : Type*} (capacity flow : ArcFlow V)
    (rows : List (BinaryCapacityFlowRow (V × V)))
    (decoded : ∀ row ∈ rows, (binaryWordValue row.capacity : ℤ) = capacity row.arc ∧ row.flow.value = flow row.arc) :
    steinerResidualArcRows rows = (rows.map BinaryCapacityFlowRow.arc).filter (fun arc => decide (flow arc < capacity arc)) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨capValue,flowValue⟩ := decoded row List.mem_cons_self
    have comparison := (binaryFlowBelowCapacityWithWork_spec row.flow row.capacity).1
    change (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 =
      decide (row.flow.value < (binaryWordValue row.capacity : ℤ)) at comparison
    rw [capValue,flowValue] at comparison
    rw [steinerResidualArcRows_cons,List.map_cons,List.filter_cons,comparison,
      ih (fun other member => decoded other (List.mem_cons_of_mem _ member))]

/-- A complete flow table emits the exact finite residual arc set. -/
theorem steinerResidualArcRows_toFinset {n : ℕ} (capacity flow : ArcFlow (Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (complete : ∀ arc, arc ∈ rows.map BinaryCapacityFlowRow.arc)
    (decoded : ∀ row ∈ rows, (binaryWordValue row.capacity : ℤ) = capacity row.arc ∧ row.flow.value = flow row.arc) :
    (steinerResidualArcRows rows).toFinset = residualArcs capacity flow := by
  rw [steinerResidualArcRows_filter capacity flow rows decoded]
  ext arc
  simp [residualArcs,complete arc]

private def residualGraphTally : ResidualGraphSymbol := steinerGraphSeedWordSymbol (some true)
private def residualGraphEnd : ResidualGraphSymbol := steinerGraphSeedWordSymbol none
private def residualGraphTestEnd : ResidualGraphSymbol := Sum.inl ()
private abbrev residualGraphTallies (n : ℕ) := List.replicate n residualGraphTally
private def residualGraphField (n : ℕ) : List ResidualGraphSymbol := residualGraphTallies n++[residualGraphEnd]

private def residualGraphReadBit : ResidualGraphSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr bit)) => some bit
  | _ => none

private def residualGraphFlag (symbol : Option ResidualGraphSymbol) : Bool :=
  (((symbol.bind residualGraphReadBit).join).getD false)

private def residualGraphTestWord {Key : Type*} (row : BinaryCapacityFlowRow Key) : List ResidualGraphSymbol :=
  (encodeSteinerBinaryResidualTest row.flow row.capacity).map steinerGraphSeedWordSymbol

private def residualGraphRowWord {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) : List ResidualGraphSymbol :=
  residualGraphTestWord row++residualGraphTestEnd::(residualGraphField row.arc.1.val++residualGraphField row.arc.2.val)

private def residualGraphInputRows {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    List ResidualGraphSymbol :=
  rows.flatMap residualGraphRowWord

/-- Frame the vertex count and the ordered cells, with one signed test
followed by two unary endpoints in each cell. -/
def encodeSteinerUnaryResidualGraph {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    List ResidualGraphSymbol :=
  residualGraphField n++residualGraphInputRows rows

/-- The result is an ordinary raw graph with the original vertex count
and all residual arcs in the supplied order. -/
def steinerUnaryResidualGraphAnswer {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    List ResidualGraphSymbol :=
  (encodeSteinerUnaryGraphHopCodes (steinerResidualArcRows rows)).map (Sum.inr ∘ Sum.inr)

/-- Prepend the typed query keys to feed the native shortest-path routine. -/
theorem steinerUnaryResidualGraphAnswer_route {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (source target : Fin n) :
    encodeSteinerUnaryGraphShortestPath (steinerResidualArcRows rows) source target =
      (encodeSteinerUnaryRoundPriorVector [target.val,source.val]).map (Sum.inr ∘ Sum.inr)++
        steinerUnaryResidualGraphAnswer rows := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,steinerUnaryResidualGraphAnswer,List.map_append]
  rfl

private inductive ResidualGraphField where
  | header | source | destination
  deriving DecidableEq

private instance : Fintype ResidualGraphField where
  elems := {.header,.source,.destination}
  complete := by intro field; cases field <;> simp

private inductive ResidualGraphLabel where
  | scan (field : ResidualGraphField) (keep : Bool) | choose | archiveTest | move (finish : Bool)
  | test (label : ResidualGraphChild.Λ) | inspect
  deriving Fintype

private abbrev ResidualGraphRegister := Option ResidualGraphSymbol × ResidualGraphChild.σ
private abbrev ResidualGraphCode := StackMachineTag.Program (Fin 6) ResidualGraphSymbol ResidualGraphLabel ResidualGraphRegister

private def residualGraphInitial : ResidualGraphRegister := (none,ResidualGraphChild.initialState)
private def residualGraphNext (label : ResidualGraphLabel) : ResidualGraphCode :=
  load (fun _ => residualGraphInitial) (goto fun _ => label)
private def residualGraphHaltCode : ResidualGraphCode := load (fun _ => residualGraphInitial) halt
private def residualGraphPop (port : Fin 6) (rest : ResidualGraphCode) : ResidualGraphCode :=
  pop port (fun _ symbol => (symbol,ResidualGraphChild.initialState)) rest
private def residualGraphKeep (port : Fin 6) (rest : ResidualGraphCode) : ResidualGraphCode :=
  push port (fun r => r.1.getD residualGraphTestEnd) rest

private def residualGraphScanNext (field : ResidualGraphField) (keep : Bool) : ResidualGraphLabel :=
  match field with
  | .header | .destination => .choose
  | .source => .scan .destination keep

private def residualGraphStartTest : ResidualGraphLabel := .test ResidualGraphChild.main

private def residualGraphTestTag :
    StackMachineTag (Option Bool) ResidualGraphSymbol ResidualGraphChild.Λ ResidualGraphLabel
      ResidualGraphChild.σ ResidualGraphRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := residualGraphReadBit
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .test
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def residualGraphTestSlots : Fin 3 ↪ Fin 6 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) same)

private def residualGraphTestCode : ResidualGraphLabel → StackMachineTag.Program (Fin 3)
    ResidualGraphSymbol ResidualGraphLabel ResidualGraphRegister
  | .test label => residualGraphTestTag.returningStatement .inspect (ResidualGraphChild.m label)
  | _ => halt

private def residualGraphProgram : ResidualGraphLabel → ResidualGraphCode
  | .scan field keep =>
    let advance := branch (fun r => decide (r.1 = some residualGraphEnd))
      (residualGraphNext (residualGraphScanNext field keep)) (residualGraphNext (.scan field keep))
    residualGraphPop 3 (if keep then residualGraphKeep 5 advance else advance)
  | .choose => peek 3 (fun _ symbol => (symbol,ResidualGraphChild.initialState)) <|
      branch (fun r => r.1.isSome) (residualGraphNext .archiveTest) (residualGraphNext (.move true))
  | .archiveTest => residualGraphPop 3 <| branch (fun r => decide (r.1 = some residualGraphTestEnd))
      (residualGraphNext (.move false)) (residualGraphKeep 4 (residualGraphNext .archiveTest))
  | .move finish => residualGraphPop (if finish then 5 else 4) <| branch (fun r => r.1.isSome)
      (residualGraphKeep 0 (residualGraphNext (.move finish)))
      (if finish then residualGraphHaltCode else residualGraphNext residualGraphStartTest)
  | .inspect => residualGraphPop 0 <|
      branch (fun r => residualGraphFlag r.1) (residualGraphNext (.scan .source true)) (residualGraphNext (.scan .source false))
  | .test label => StackIndexEmbedding.statement residualGraphTestSlots (residualGraphTestCode (.test label))

/-- Scan the raw flow cells once, running the signed residual test on
each cell and copying both endpoints only for residual arcs. -/
abbrev steinerUnaryResidualGraphMachine : FinTM2 where
  K := Fin 6
  k₀ := 3
  k₁ := 0
  Γ _ := ResidualGraphSymbol
  Λ := ResidualGraphLabel
  main := .scan .header true
  σ := ResidualGraphRegister
  initialState := residualGraphInitial
  m := residualGraphProgram

private def residualGraphTapes (live cursor comparison output : List ResidualGraphSymbol) :
    Fin 6 → List ResidualGraphSymbol :=
  ![live,[],[],cursor,comparison,output]

private def residualGraphCfg (label : Option ResidualGraphLabel) (live cursor comparison output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.Cfg :=
  ⟨label,residualGraphInitial,residualGraphTapes live cursor comparison output⟩

private abbrev ResidualGraphRun (a b : steinerUnaryResidualGraphMachine.Cfg) (x : ℕ) :=
  EvalsToInTime steinerUnaryResidualGraphMachine.step a (some b) x

private def residualGraphOne {a b : steinerUnaryResidualGraphMachine.Cfg}
    (move : steinerUnaryResidualGraphMachine.step a = some b) : ResidualGraphRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def residualGraphThen {a b c : steinerUnaryResidualGraphMachine.Cfg} {x y : ℕ}
    (first : ResidualGraphRun a b x) (second : ResidualGraphRun b c y) : ResidualGraphRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def residualGraphWithin {a b : steinerUnaryResidualGraphMachine.Cfg} {x y : ℕ}
    (run : ResidualGraphRun a b x) (fits : x ≤ y) : ResidualGraphRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem residualGraphWrite0 (live cursor comparison output next : List ResidualGraphSymbol) :
    Function.update (residualGraphTapes live cursor comparison output) 0 next =
      residualGraphTapes next cursor comparison output := by
  funext i
  fin_cases i <;> rfl

private theorem residualGraphWrite3 (live cursor comparison output next : List ResidualGraphSymbol) :
    Function.update (residualGraphTapes live cursor comparison output) 3 next =
      residualGraphTapes live next comparison output := by
  funext i
  fin_cases i <;> rfl

private theorem residualGraphWrite4 (live cursor comparison output next : List ResidualGraphSymbol) :
    Function.update (residualGraphTapes live cursor comparison output) 4 next =
      residualGraphTapes live cursor next output := by
  funext i
  fin_cases i <;> rfl

private theorem residualGraphWrite5 (live cursor comparison output next : List ResidualGraphSymbol) :
    Function.update (residualGraphTapes live cursor comparison output) 5 next =
      residualGraphTapes live cursor comparison next := by
  funext i
  fin_cases i <;> rfl

private theorem residualGraphInit (word : List ResidualGraphSymbol) :
    initList steinerUnaryResidualGraphMachine word = residualGraphCfg (some (.scan .header true)) [] word [] [] := by
  apply congrArg (fun stk : Fin 6 → List ResidualGraphSymbol =>
    (⟨some (.scan .header true),residualGraphInitial,stk⟩ : steinerUnaryResidualGraphMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem residualGraphHalt (word : List ResidualGraphSymbol) :
    haltList steinerUnaryResidualGraphMachine word = residualGraphCfg none word [] [] [] := by
  apply congrArg (fun stk : Fin 6 → List ResidualGraphSymbol =>
    (⟨none,residualGraphInitial,stk⟩ : steinerUnaryResidualGraphMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem residualGraphChoose (cursor output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step (residualGraphCfg (some .choose) [] cursor [] output) =
      some (residualGraphCfg (some (if cursor.isEmpty then .move true else .archiveTest)) [] cursor [] output) := by
  cases cursor <;> rfl

private theorem residualGraphInspect (flag : Bool) (cursor output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step
      (residualGraphCfg (some .inspect) [steinerGraphSeedWordSymbol (some flag)] cursor [] output) =
        some (residualGraphCfg (some (.scan .source flag)) [] cursor [] output) := by
  cases flag <;>
    change some (⟨some (.scan .source _),residualGraphInitial,Function.update (residualGraphTapes _ cursor [] output) 0 []⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _ <;>
    rw [residualGraphWrite0] <;> rfl

private theorem residualGraphArchiveMore (bit : Option Bool) (cursor comparison output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step
      (residualGraphCfg (some .archiveTest) [] (steinerGraphSeedWordSymbol bit::cursor) comparison output) =
      some (residualGraphCfg (some .archiveTest) [] cursor (steinerGraphSeedWordSymbol bit::comparison) output) := by
  change some (⟨some .archiveTest,residualGraphInitial,Function.update (Function.update
    (residualGraphTapes [] (steinerGraphSeedWordSymbol bit::cursor) comparison output) 3 cursor)
      4 (steinerGraphSeedWordSymbol bit::comparison)⟩ : steinerUnaryResidualGraphMachine.Cfg) = _
  rw [residualGraphWrite3,residualGraphWrite4]
  rfl

private theorem residualGraphArchiveLast (cursor comparison output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step
      (residualGraphCfg (some .archiveTest) [] (residualGraphTestEnd::cursor) comparison output) =
      some (residualGraphCfg (some (.move false)) [] cursor comparison output) := by
  change some (⟨some (.move false),residualGraphInitial,Function.update
    (residualGraphTapes [] (residualGraphTestEnd::cursor) comparison output) 3 cursor⟩ :
    steinerUnaryResidualGraphMachine.Cfg) = _
  rw [residualGraphWrite3]
  rfl

private def residualGraphArchive (bits : List (Option Bool)) (cursor comparison output : List ResidualGraphSymbol) :
    ResidualGraphRun
      (residualGraphCfg (some .archiveTest) [] (bits.map steinerGraphSeedWordSymbol++residualGraphTestEnd::cursor) comparison output)
      (residualGraphCfg (some (.move false)) [] cursor ((bits.map steinerGraphSeedWordSymbol).reverse++comparison) output)
      (bits.length+1) := by
  induction bits generalizing comparison with
  | nil => exact residualGraphOne (residualGraphArchiveLast cursor comparison output)
  | cons first bits ih =>
    have step := residualGraphOne (residualGraphArchiveMore first
      (bits.map steinerGraphSeedWordSymbol++residualGraphTestEnd::cursor) comparison output)
    have rest := ih (steinerGraphSeedWordSymbol first::comparison)
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons,Nat.add_comm] using residualGraphThen step rest

private def residualGraphMoveCfg (finish : Bool) (live cursor reverse output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.Cfg :=
  if finish then residualGraphCfg (some (.move true)) live cursor [] reverse
  else residualGraphCfg (some (.move false)) live cursor reverse output

private def residualGraphMoveEnd (finish : Bool) (live cursor output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.Cfg :=
  if finish then residualGraphCfg none live cursor [] [] else residualGraphCfg (some residualGraphStartTest) live cursor [] output

private theorem residualGraphMoveMore (finish : Bool) (first : ResidualGraphSymbol)
    (live cursor reverse output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step (residualGraphMoveCfg finish live cursor (first::reverse) output) =
      some (residualGraphMoveCfg finish (first::live) cursor reverse output) := by
  cases finish with
  | false =>
    change some (⟨some (.move false),residualGraphInitial,Function.update (Function.update
      (residualGraphTapes live cursor (first::reverse) output) 4 reverse) 0 (first::live)⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite4,residualGraphWrite0]
    rfl
  | true =>
    change some (⟨some (.move true),residualGraphInitial,Function.update (Function.update
      (residualGraphTapes live cursor [] (first::reverse)) 5 reverse) 0 (first::live)⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite5,residualGraphWrite0]
    rfl

private theorem residualGraphMoveLast (finish : Bool) (live cursor output : List ResidualGraphSymbol) :
    steinerUnaryResidualGraphMachine.step (residualGraphMoveCfg finish live cursor [] output) =
      some (residualGraphMoveEnd finish live cursor output) := by
  cases finish with
  | false =>
    change some (⟨some residualGraphStartTest,residualGraphInitial,Function.update
      (residualGraphTapes live cursor [] output) 4 []⟩ : steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite4]
    rfl
  | true =>
    change some (⟨none,residualGraphInitial,Function.update (residualGraphTapes live cursor [] []) 5 []⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite5]
    rfl

private def residualGraphMove (finish : Bool) (live cursor reverse output : List ResidualGraphSymbol) :
    ResidualGraphRun (residualGraphMoveCfg finish live cursor reverse output)
      (residualGraphMoveEnd finish (reverse.reverse++live) cursor output) (reverse.length+1) := by
  induction reverse generalizing live with
  | nil => exact residualGraphOne (residualGraphMoveLast finish live cursor output)
  | cons head reverse ih =>
    have step := residualGraphOne (residualGraphMoveMore finish head live cursor reverse output)
    have tail := ih (head::live)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      residualGraphThen step tail

private theorem residualGraphFieldSucc (value : ℕ) :
    residualGraphField (value+1) = residualGraphTally::residualGraphField value := by
  simp only [residualGraphField,residualGraphTallies,List.replicate_succ,List.cons_append]

private theorem residualGraphFieldLength (value : ℕ) : (residualGraphField value).length = value+1 := by
  simp only [residualGraphField,residualGraphTallies,List.length_append,List.length_replicate,List.length_singleton]

private theorem residualGraphScanOne (field : ResidualGraphField) (keep last : Bool)
    (cursor output : List ResidualGraphSymbol) :
    let symbol := if last then residualGraphEnd else residualGraphTally
    steinerUnaryResidualGraphMachine.step (residualGraphCfg (some (.scan field keep)) [] (symbol::cursor) [] output) =
      some (residualGraphCfg (some (if last then residualGraphScanNext field keep else .scan field keep))
        [] cursor [] (if keep then symbol::output else output)) := by
  cases keep <;> cases last
  · change some (⟨some (.scan field false),residualGraphInitial,Function.update
      (residualGraphTapes [] (residualGraphTally::cursor) [] output) 3 cursor⟩ : steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite3]
    rfl
  · change some (⟨some (residualGraphScanNext field false),residualGraphInitial,Function.update
      (residualGraphTapes [] (residualGraphEnd::cursor) [] output) 3 cursor⟩ : steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite3]
    rfl
  · change some (⟨some (.scan field true),residualGraphInitial,Function.update (Function.update
      (residualGraphTapes [] (residualGraphTally::cursor) [] output) 3 cursor) 5 (residualGraphTally::output)⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite3,residualGraphWrite5]
    rfl
  · change some (⟨some (residualGraphScanNext field true),residualGraphInitial,Function.update (Function.update
      (residualGraphTapes [] (residualGraphEnd::cursor) [] output) 3 cursor) 5 (residualGraphEnd::output)⟩ :
      steinerUnaryResidualGraphMachine.Cfg) = _
    rw [residualGraphWrite3,residualGraphWrite5]
    rfl

private def residualGraphScan (field : ResidualGraphField) (keep : Bool) (value : ℕ)
    (cursor output : List ResidualGraphSymbol) :
    ResidualGraphRun (residualGraphCfg (some (.scan field keep)) [] (residualGraphField value++cursor) [] output)
      (residualGraphCfg (some (residualGraphScanNext field keep)) [] cursor []
        (if keep then (residualGraphField value).reverse++output else output)) (value+1) := by
  induction value generalizing output with
  | zero => exact residualGraphOne (residualGraphScanOne field keep true cursor output)
  | succ value ih =>
    have step := residualGraphOne (residualGraphScanOne field keep false (residualGraphField value++cursor) output)
    have tail := ih (if keep then residualGraphTally::output else output)
    have all := residualGraphThen step tail
    cases keep <;> simpa only [residualGraphFieldSucc,Bool.false_eq_true,ite_false,ite_true,List.cons_append,
      List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,Nat.add_comm] using all

private noncomputable def residualGraphMounted (cursor output : List ResidualGraphSymbol) (c : ResidualGraphChild.Cfg) :
    steinerUnaryResidualGraphMachine.Cfg :=
  StackIndexEmbedding.configuration residualGraphTestSlots (residualGraphTapes [] cursor [] output)
    (residualGraphTestTag.returningConfiguration .inspect c)

private theorem residualGraphMountedStep (cursor output : List ResidualGraphSymbol) {a b : ResidualGraphChild.Cfg}
    (move : ResidualGraphChild.step a = some b) :
    steinerUnaryResidualGraphMachine.step (residualGraphMounted cursor output a) =
      some (residualGraphMounted cursor output b) := by
  have tagged := residualGraphTestTag.step_embedded_return .inspect (base := ResidualGraphChild.m)
    (host := residualGraphTestCode) (fun _ => rfl) move
  have lifted := StackIndexEmbedding.step_on residualGraphTestSlots (base := residualGraphTestCode)
    (residualGraphTapes [] cursor [] output) (residualGraphTestTag.returningConfiguration .inspect a)
  rw [tagged] at lifted
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact lifted

private theorem residualGraphMountedTapes (word cursor output : List ResidualGraphSymbol)
    (active : Fin 3 → List ResidualGraphSymbol) (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt residualGraphTestSlots active (residualGraphTapes [] cursor [] output) =
      residualGraphTapes word cursor [] output := by
  funext i
  by_cases mounted : ∃ j, residualGraphTestSlots j = i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    fin_cases j <;> rfl
  · have outside (j : Fin 3) : residualGraphTestSlots j ≠ i := fun eq => mounted ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases i
    · exact (outside 0 rfl).elim
    all_goals rfl

private theorem residualGraphMountedInit (word : List (Option Bool)) (cursor output : List ResidualGraphSymbol) :
    residualGraphMounted cursor output (initList ResidualGraphChild word) =
      residualGraphCfg (some residualGraphStartTest) (word.map steinerGraphSeedWordSymbol) cursor [] output := by
  apply congrArg (fun stk : Fin 6 → List ResidualGraphSymbol =>
    (⟨some residualGraphStartTest,residualGraphInitial,stk⟩ : steinerUnaryResidualGraphMachine.Cfg))
  apply residualGraphMountedTapes
  intro i
  change ((initList ResidualGraphChild word).stk i).map steinerGraphSeedWordSymbol = _
  fin_cases i <;> rfl

private theorem residualGraphMountedHalt (word : List (Option Bool)) (cursor output : List ResidualGraphSymbol) :
    residualGraphMounted cursor output (haltList ResidualGraphChild word) =
      residualGraphCfg (some .inspect) (word.map steinerGraphSeedWordSymbol) cursor [] output := by
  apply congrArg (fun stk : Fin 6 → List ResidualGraphSymbol =>
    (⟨some .inspect,residualGraphInitial,stk⟩ : steinerUnaryResidualGraphMachine.Cfg))
  apply residualGraphMountedTapes
  intro i
  change ((haltList ResidualGraphChild word).stk i).map steinerGraphSeedWordSymbol = _
  fin_cases i <;> rfl

private noncomputable def residualGraphTestRun (cursor output : List ResidualGraphSymbol)
    {input result : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime ResidualGraphChild input (some result) time) :
    ResidualGraphRun (residualGraphCfg (some residualGraphStartTest) (input.map steinerGraphSeedWordSymbol) cursor [] output)
      (residualGraphCfg (some .inspect) (result.map steinerGraphSeedWordSymbol) cursor [] output) time := by
  have lifted := iterate_map_some (base := ResidualGraphChild.step) (residualGraphMounted cursor output)
    (fun move => residualGraphMountedStep cursor output move) run.steps run.evals_in_steps
  change _ = some (residualGraphMounted cursor output (haltList ResidualGraphChild result)) at lifted
  rw [residualGraphMountedInit,residualGraphMountedHalt] at lifted
  exact ⟨⟨run.steps,lifted⟩,run.steps_le_m⟩

private def residualGraphReadEndpoints (keep : Bool) (source destination : ℕ)
    (cursor output : List ResidualGraphSymbol) :
    ResidualGraphRun (residualGraphCfg (some (.scan .source keep)) []
        (residualGraphField source++(residualGraphField destination++cursor)) [] output)
      (residualGraphCfg (some .choose) [] cursor []
        (if keep then (residualGraphField source++residualGraphField destination).reverse++output else output))
      (source+1+(destination+1)) := by
  have first := residualGraphScan .source keep source (residualGraphField destination++cursor) output
  have second := residualGraphScan .destination keep destination cursor
    (if keep then (residualGraphField source).reverse++output else output)
  have all := residualGraphThen first second
  cases keep <;> simpa only [residualGraphScanNext,Bool.false_eq_true,ite_false,ite_true,List.reverse_append,
    List.append_assoc] using all

private noncomputable def residualGraphRowRun {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n))
    (cursor output : List ResidualGraphSymbol) :
    let flag := (binaryFlowBelowCapacityWithWork row.flow row.capacity).1
    ResidualGraphRun (residualGraphCfg (some .choose) [] (residualGraphRowWord row++cursor) [] output)
      (residualGraphCfg (some .choose) [] cursor []
        (if flag then (residualGraphField row.arc.1.val++residualGraphField row.arc.2.val).reverse++output else output))
      (5*(residualGraphRowWord row).length) := by
  let input := encodeSteinerBinaryResidualTest row.flow row.capacity
  let Q := residualGraphTestWord row
  let S := residualGraphField row.arc.1.val
  let D := residualGraphField row.arc.2.val
  let left := S++(D++cursor)
  let flag := (binaryFlowBelowCapacityWithWork row.flow row.capacity).1
  have choose := residualGraphOne (residualGraphChoose (Q++residualGraphTestEnd::left) output)
  have occupied : (Q++residualGraphTestEnd::left).isEmpty = false := by cases Q <;> rfl
  rw [occupied] at choose
  simp only [Bool.false_eq_true,ite_false] at choose
  have archive := residualGraphArchive input left [] output
  rw [List.append_nil] at archive
  have copy := residualGraphMove false [] left Q.reverse output
  simp only [residualGraphMoveCfg,residualGraphMoveEnd,Bool.false_eq_true,ite_false,List.reverse_reverse,
    List.length_reverse,List.append_nil] at copy
  have tested := residualGraphTestRun left output (steinerBinaryResidualTestMachine_run row.flow row.capacity)
  have inspect := residualGraphOne (residualGraphInspect flag left output)
  have save := residualGraphReadEndpoints flag row.arc.1.val row.arc.2.val cursor output
  have all := residualGraphThen (residualGraphThen (residualGraphThen (residualGraphThen (residualGraphThen choose archive) copy) tested)
    inspect) save
  simp only [residualGraphRowWord,List.cons_append,List.append_assoc]
  apply residualGraphWithin all
  change 1+(input.length+1)+(Q.length+1)+3*input.length+1+(row.arc.1.val+1+(row.arc.2.val+1)) ≤
    5*(Q++residualGraphTestEnd::(S++D)).length
  have tests : Q.length = input.length := by simp only [Q,residualGraphTestWord,input,List.length_map]
  simp only [List.length_append,List.length_cons,S,D,residualGraphFieldLength]
  omega

private def residualGraphArcsWord {n : ℕ} (arcs : List (Fin n × Fin n)) : List ResidualGraphSymbol :=
  (encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

private theorem residualGraphArcs_cons {n : ℕ} (arc : Fin n × Fin n) (arcs : List (Fin n × Fin n)) :
    residualGraphArcsWord (arc::arcs) =
      residualGraphField arc.1.val++residualGraphField arc.2.val++residualGraphArcsWord arcs := by
  simp only [residualGraphArcsWord,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_append,
    List.map_replicate,residualGraphField,residualGraphTallies,residualGraphTally,residualGraphEnd,List.append_assoc,
    List.cons_append]
  rfl

private theorem residualGraphOutputFits {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (residualGraphArcsWord (steinerResidualArcRows rows)).length ≤ (residualGraphInputRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    rw [steinerResidualArcRows_cons]
    simp only [residualGraphInputRows,List.flatMap_cons,residualGraphRowWord,List.length_append,List.length_cons]
    cases test : (binaryFlowBelowCapacityWithWork row.flow row.capacity).1 <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,residualGraphArcs_cons,List.length_append] <;>
      change (residualGraphArcsWord (steinerResidualArcRows rows)).length ≤ (rows.flatMap residualGraphRowWord).length at ih <;>
      omega

private theorem residualGraphAnswerFields {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    steinerUnaryResidualGraphAnswer rows = residualGraphField n++residualGraphArcsWord (steinerResidualArcRows rows) := by
  simp only [steinerUnaryResidualGraphAnswer,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.map_append,List.map_map,List.map_replicate,residualGraphArcsWord,
    residualGraphField,residualGraphTallies,List.map_cons,List.append_assoc,List.singleton_append]
  rfl

/-- The raw residual graph is no longer than the original flow frame. -/
theorem steinerUnaryResidualGraphAnswer_length_le {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (steinerUnaryResidualGraphAnswer rows).length ≤ (encodeSteinerUnaryResidualGraph rows).length := by
  rw [residualGraphAnswerFields,encodeSteinerUnaryResidualGraph,List.length_append,List.length_append]
  exact Nat.add_le_add_left (residualGraphOutputFits rows) _

private noncomputable def residualGraphLoop {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (output : List ResidualGraphSymbol) :
    ResidualGraphRun (residualGraphCfg (some .choose) [] (residualGraphInputRows rows) [] output)
      (residualGraphCfg (some (.move true)) [] [] [] ((residualGraphArcsWord (steinerResidualArcRows rows)).reverse++output))
      (5*(residualGraphInputRows rows).length+1) := by
  induction rows generalizing output with
  | nil => exact residualGraphOne (residualGraphChoose [] output)
  | cons row rows ih =>
    let Q := residualGraphInputRows rows
    let front := residualGraphField row.arc.1.val++residualGraphField row.arc.2.val
    let flag := (binaryFlowBelowCapacityWithWork row.flow row.capacity).1
    let next := if flag then front.reverse++output else output
    have first := residualGraphRowRun row Q output
    have all := residualGraphThen first (ih next)
    have ordered : (residualGraphArcsWord (steinerResidualArcRows (row::rows))).reverse++output =
        (residualGraphArcsWord (steinerResidualArcRows rows)).reverse++next := by
      rw [steinerResidualArcRows_cons]
      change (residualGraphArcsWord (if flag then row.arc::steinerResidualArcRows rows else steinerResidualArcRows rows)).reverse++output =
        (residualGraphArcsWord (steinerResidualArcRows rows)).reverse++(if flag then front.reverse++output else output)
      cases flag <;> simp only [Bool.false_eq_true,ite_false,ite_true,residualGraphArcs_cons,List.reverse_append,
        List.append_assoc,front]
    rw [ordered]
    simp only [residualGraphInputRows,List.flatMap_cons]
    apply residualGraphWithin all
    change 5*(residualGraphRowWord row).length+(5*Q.length+1) ≤ 5*(residualGraphRowWord row++Q).length+1
    rw [List.length_append]
    omega

/-- Native residual generation retains exactly the ordered residual arc
list with its original vertex count, using linear time in the flow frame. -/
noncomputable def steinerUnaryResidualGraphMachine_run {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    let input := encodeSteinerUnaryResidualGraph rows
    TM2OutputsInTime steinerUnaryResidualGraphMachine input (some (steinerUnaryResidualGraphAnswer rows)) (6*input.length+2) := by
  let Q := residualGraphInputRows rows
  let H := residualGraphField n
  let R := residualGraphArcsWord (steinerResidualArcRows rows)
  have initial := residualGraphScan .header true n Q []
  simp only [residualGraphScanNext,ite_true,List.append_nil] at initial
  have loop := residualGraphLoop rows H.reverse
  have result := residualGraphMove true [] [] (R.reverse++H.reverse) []
  simp only [residualGraphMoveCfg,residualGraphMoveEnd,ite_true,List.reverse_append,List.reverse_reverse,List.append_nil] at result
  have all := residualGraphThen (residualGraphThen initial loop) result
  change ResidualGraphRun (initList steinerUnaryResidualGraphMachine (encodeSteinerUnaryResidualGraph rows))
    (haltList steinerUnaryResidualGraphMachine (steinerUnaryResidualGraphAnswer rows)) _
  rw [residualGraphInit,residualGraphHalt,residualGraphAnswerFields]
  apply residualGraphWithin all
  change n+1+(5*Q.length+1)+((R.reverse++H.reverse).length+1) ≤ 6*(H++Q).length+2
  have outputFits : R.length ≤ Q.length := residualGraphOutputFits rows
  simp only [List.length_append,List.length_reverse,H,residualGraphFieldLength]
  omega

/-- The original signed flow table is the input to one native linear transition polynomial. -/
noncomputable def steinerUnaryResidualGraphMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryCapacityFlowRow (Fin n × Fin n)) => encodeSteinerUnaryResidualGraph input.2)
      id (fun input => steinerUnaryResidualGraphAnswer input.2) where
  tm := steinerUnaryResidualGraphMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 6*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryResidualGraphMachine_run input.2

end OnlineReachabilityPreservers
