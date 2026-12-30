import OnlineReachabilityPreservers.SteinerBinarySignedShiftMachine
import OnlineReachabilityPreservers.SteinerUnaryArcQueryMachine
import OnlineReachabilityPreservers.SteinerStackFrame

/-! Apply the two directed path membership tests to a single signed flow cell. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Use membership in the path and in its reverse at this key.
Two equal directions leave the exact stored word unchanged. -/
def steinerSignedFlowOnRoute (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) : BinarySignedWord :=
  let forward := decide (arc ∈ path)
  let backward := decide (arc.swap ∈ path)
  if forward = backward then flow else (shiftBinaryFlowWithWork flow forward).1

/-- A native row update has the same signed word as the corresponding
row of the bit-metered augmentation. -/
theorem steinerSignedFlowOnRoute_source {n : ℕ} (cell : BinaryCapacityFlowRow (Fin n × Fin n))
    (path : List (Fin n × Fin n)) (code : Fin n → List Bool) (injective : Function.Injective code)
    (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    let changed := steinerSignedFlowOnRoute (steinerUnaryArcValues cell.arc) (path.map steinerUnaryArcValues) cell.flow
    (augmentBinaryFlowRowsWithWork (binaryEncodeArcs code path) (binaryEncodeCapacityFlowRows code [cell])).1 =
      binaryEncodeCapacityFlowRows code [{cell with flow := changed}] := by
  have forwards := (binaryArcMemWithWork_spec code injective width bounded cell.arc path).1
  have backwards := (binaryArcMemWithWork_spec code injective width bounded cell.arc.swap path).1
  have members (e : Fin n × Fin n) : e ∈ path ↔ steinerUnaryArcValues e ∈ path.map steinerUnaryArcValues := by
    rw [steinerUnaryArcValues_mem_finset,List.mem_toFinset]
  have sameTest (e : Fin n × Fin n) : decide (e ∈ path) = decide (steinerUnaryArcValues e ∈ path.map steinerUnaryArcValues) := by
    rw [decide_eq_decide]
    exact members e
  rw [sameTest cell.arc] at forwards
  rw [sameTest cell.arc.swap] at backwards
  have backwardEncoded : (binaryArcMemWithWork ((code cell.arc.1,code cell.arc.2).swap) (binaryEncodeArcs code path)).1 =
      decide (steinerUnaryArcValues cell.arc.swap ∈ path.map steinerUnaryArcValues) := backwards
  simp only [binaryEncodeCapacityFlowRows,List.map_cons,List.map_nil,augmentBinaryFlowRowsWithWork]
  rw [forwards,backwardEncoded]
  rw [show steinerUnaryArcValues cell.arc.swap = (steinerUnaryArcValues cell.arc).swap from rfl]
  unfold steinerSignedFlowOnRoute
  cases decide (steinerUnaryArcValues cell.arc ∈ path.map steinerUnaryArcValues) <;>
    cases decide ((steinerUnaryArcValues cell.arc).swap ∈ path.map steinerUnaryArcValues) <;> rfl

private abbrev FlowCellMember := steinerUnaryArcQueryMachine
private abbrev FlowCellShift := steinerBinarySignedShiftMachine
private instance : Fintype FlowCellMember.Λ := FlowCellMember.ΛFin
private instance : Fintype FlowCellMember.σ := FlowCellMember.σFin
private instance : Fintype FlowCellShift.Λ := FlowCellShift.ΛFin
private instance : Fintype FlowCellShift.σ := FlowCellShift.σFin

private def flowCellPathEnd : Option Bool := some false
private abbrev flowCellTallies (n : ℕ) := List.replicate n (some true)
private def flowCellEndpoint (n : ℕ) : List (Option Bool) := flowCellTallies n++[none]

/-- Supply a query arc, the unary path rows, and then a signed flow word.
The path is separated before the sign and magnitude bits. -/
def encodeSteinerUnaryRouteFlowCell (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) : List (Option Bool) :=
  encodeSteinerUnaryArcQuery (arc,path)++flowCellPathEnd::encodeSteinerBinarySignedShiftWord flow

def steinerUnaryRouteFlowCellAnswer (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) :
    List (Option Bool) :=
  encodeSteinerBinarySignedShiftWord (steinerSignedFlowOnRoute arc path flow)

/-- At most one high digit is added to the stored flow word. -/
theorem steinerUnaryRouteFlowCellAnswer_length_le (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) :
    (steinerUnaryRouteFlowCellAnswer arc path flow).length ≤ (encodeSteinerBinarySignedShiftWord flow).length+1 := by
  unfold steinerUnaryRouteFlowCellAnswer steinerSignedFlowOnRoute
  dsimp only
  split
  · exact Nat.le_succ _
  · next request =>
    exact steinerBinarySignedShiftAnswer_length_le flow (decide (arc ∈ path))

private theorem flowCellPathEnd_absent (path : List (ℕ × ℕ)) :
    flowCellPathEnd ∉ encodeSteinerUnaryArcRows path := by
  induction path with
  | nil => simp [flowCellPathEnd,encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  | cons arc path ih =>
    rcases arc with ⟨a,b⟩
    simp [encodeSteinerUnaryArcRows_cons,flowCellPathEnd] at ih ⊢
    exact ih

private theorem flowCellQueryFields (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) :
    encodeSteinerUnaryArcQuery (arc,path) = flowCellEndpoint arc.1++flowCellEndpoint arc.2++encodeSteinerUnaryArcRows path := by
  rcases arc with ⟨a,b⟩
  simp only [encodeSteinerUnaryArcQuery,encodeSteinerUnaryArcRows_cons,flowCellEndpoint,flowCellTallies,List.append_assoc,
    List.cons_append,List.nil_append]

private inductive FlowCellField where
  | source | destination | path
  deriving DecidableEq

private instance : Fintype FlowCellField where
  elems := {.source,.destination,.path}
  complete := by intro field; cases field <;> simp

private inductive FlowCellMove where
  | saveFlow | feedPath (prior : Option Bool) | feedSecond (prior : Option Bool) | feedFirst (prior : Option Bool)
  | restoreFlow (direction : Option Bool)
  deriving Fintype

private inductive FlowCellLabel where
  | read (field : FlowCellField) | move (part : FlowCellMove) | flag (prior : Option Bool)
  | query (prior : Option Bool) (label : FlowCellMember.Λ) | shift (label : FlowCellShift.Λ) | finish
  deriving Fintype

private inductive FlowCellPort where
  | live | forwardSource | forwardDestination | forwardPath | backwardSource | backwardDestination | backwardPath | flow
  deriving DecidableEq

private def flowCellSlot : FlowCellPort → Fin 11
  | .live => 0
  | .forwardSource => 4
  | .forwardDestination => 5
  | .forwardPath => 6
  | .backwardSource => 7
  | .backwardDestination => 8
  | .backwardPath => 9
  | .flow => 10

private abbrev FlowCellRegister := Option (Option Bool) × FlowCellMember.σ × FlowCellShift.σ
private abbrev FlowCellCode := StackMachineTag.Program (Fin 11) (Option Bool) FlowCellLabel FlowCellRegister

private def flowCellInitial : FlowCellRegister := (none,FlowCellMember.initialState,FlowCellShift.initialState)
private def flowCellNext (label : FlowCellLabel) : FlowCellCode := load (fun _ => flowCellInitial) (goto fun _ => label)
private def flowCellStop : FlowCellCode := load (fun _ => flowCellInitial) halt
private def flowCellPop (port : FlowCellPort) (rest : FlowCellCode) : FlowCellCode :=
  pop (flowCellSlot port) (fun _ symbol => (symbol,FlowCellMember.initialState,FlowCellShift.initialState)) rest

private def flowCellKeep (ports : List FlowCellPort) (rest : FlowCellCode) : FlowCellCode :=
  ports.foldr (fun port code => push (flowCellSlot port) (fun r => r.1.getD none) code) rest

private def flowCellFieldMark : FlowCellField → Option Bool
  | .path => flowCellPathEnd
  | _ => none

private def flowCellFieldKeepEnd : FlowCellField → Bool
  | .path => false
  | _ => true

private def flowCellFieldPorts : FlowCellField → List FlowCellPort
  | .source => [.forwardSource,.backwardSource]
  | .destination => [.forwardDestination,.backwardDestination]
  | .path => [.forwardPath,.backwardPath]

private def flowCellNextField : FlowCellField → FlowCellLabel
  | .source => .read .destination
  | .destination => .read .path
  | .path => .move .saveFlow

private def flowCellMoveFrom : FlowCellMove → FlowCellPort
  | .saveFlow => .live
  | .feedPath prior => if prior.isSome then .backwardPath else .forwardPath
  | .feedSecond prior => if prior.isSome then .backwardSource else .forwardDestination
  | .feedFirst prior => if prior.isSome then .backwardDestination else .forwardSource
  | .restoreFlow _ => .flow

private def flowCellMoveTo : FlowCellMove → List FlowCellPort
  | .saveFlow => [.flow]
  | _ => [.live]

private def flowCellQueryStart (prior : Option Bool) : FlowCellLabel := .query prior FlowCellMember.main
private def flowCellShiftStart : FlowCellLabel := .shift FlowCellShift.main

private def flowCellMoveNext : FlowCellMove → Option FlowCellLabel
  | .saveFlow => some (.move (.feedPath none))
  | .feedPath prior => some (.move (.feedSecond prior))
  | .feedSecond prior => some (.move (.feedFirst prior))
  | .feedFirst prior => some (flowCellQueryStart prior)
  | .restoreFlow direction => direction.map fun _ => flowCellShiftStart

private def flowCellMovePrefix : FlowCellMove → Option (Option Bool)
  | .restoreFlow direction => direction.map some
  | _ => none

private def flowCellMoveEnd (part : FlowCellMove) : FlowCellCode :=
  let next := (flowCellMoveNext part).elim flowCellStop flowCellNext
  (flowCellMovePrefix part).elim next (fun symbol => push (flowCellSlot .live) (fun _ => symbol) next)

private def flowCellFlagNext (prior : Option Bool) (flag : Bool) : FlowCellLabel :=
  match prior with
  | none => .move (.feedPath (some flag))
  | some forward => .move (.restoreFlow (if forward = flag then none else some forward))

private def flowCellMemberTag (prior : Option Bool) :
    StackMachineTag (Option Bool) (Option Bool) FlowCellMember.Λ FlowCellLabel FlowCellMember.σ FlowCellRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,FlowCellShift.initialState)
  readRegister r := r.2.1
  writeLabel := .query prior
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def flowCellShiftTag :
    StackMachineTag (Option Bool) (Option Bool) FlowCellShift.Λ FlowCellLabel FlowCellShift.σ FlowCellRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,FlowCellMember.initialState,r)
  readRegister r := r.2.2
  writeLabel := .shift
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def flowCellSlots {k : ℕ} (upper : k ≤ 11) : Fin k ↪ Fin 11 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def flowCellMemberSlots : Fin 4 ↪ Fin 11 := flowCellSlots (by decide)
private def flowCellShiftSlots : Fin 2 ↪ Fin 11 := flowCellSlots (by decide)

private def flowCellMemberCode (prior : Option Bool) : FlowCellLabel →
    StackMachineTag.Program (Fin 4) (Option Bool) FlowCellLabel FlowCellRegister
  | .query _ label => (flowCellMemberTag prior).returningStatement (.flag prior) (FlowCellMember.m label)
  | _ => halt

private def flowCellShiftCode : FlowCellLabel → StackMachineTag.Program (Fin 2) (Option Bool) FlowCellLabel FlowCellRegister
  | .shift label => flowCellShiftTag.returningStatement .finish (FlowCellShift.m label)
  | _ => halt

private def flowCellProgram : FlowCellLabel → FlowCellCode
  | .read field =>
    let next := flowCellNext (flowCellNextField field)
    flowCellPop .live <| branch (fun r => decide (r.1 = some (flowCellFieldMark field)))
      (if flowCellFieldKeepEnd field then flowCellKeep (flowCellFieldPorts field) next else next)
      (flowCellKeep (flowCellFieldPorts field) (flowCellNext (.read field)))
  | .move part => flowCellPop (flowCellMoveFrom part) <| branch (fun r => r.1.isSome)
      (flowCellKeep (flowCellMoveTo part) (flowCellNext (.move part))) (flowCellMoveEnd part)
  | .flag prior => flowCellPop .live <| branch (fun r => r.1.join.getD false)
      (flowCellNext (flowCellFlagNext prior true)) (flowCellNext (flowCellFlagNext prior false))
  | .query prior label => StackIndexEmbedding.statement flowCellMemberSlots (flowCellMemberCode prior (.query prior label))
  | .shift label => StackIndexEmbedding.statement flowCellShiftSlots (flowCellShiftCode (.shift label))
  | .finish => flowCellStop

/-- Test both directed uses of a cell and perform the corresponding signed update. -/
abbrev steinerUnaryRouteFlowCellMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 0
  Γ _ := Option Bool
  Λ := FlowCellLabel
  main := .read .source
  σ := FlowCellRegister
  initialState := flowCellInitial
  m := flowCellProgram

@[ext]
private structure FlowCellWords where
  live : List (Option Bool) := []
  forwardSource : List (Option Bool) := []
  forwardDestination : List (Option Bool) := []
  forwardPath : List (Option Bool) := []
  backwardSource : List (Option Bool) := []
  backwardDestination : List (Option Bool) := []
  backwardPath : List (Option Bool) := []
  flow : List (Option Bool) := []

private def flowCellGet (words : FlowCellWords) : FlowCellPort → List (Option Bool)
  | .live => words.live
  | .forwardSource => words.forwardSource
  | .forwardDestination => words.forwardDestination
  | .forwardPath => words.forwardPath
  | .backwardSource => words.backwardSource
  | .backwardDestination => words.backwardDestination
  | .backwardPath => words.backwardPath
  | .flow => words.flow

private def flowCellPut (words : FlowCellWords) (port : FlowCellPort) (data : List (Option Bool)) : FlowCellWords :=
  match port with
  | .live => {words with live := data}
  | .forwardSource => {words with forwardSource := data}
  | .forwardDestination => {words with forwardDestination := data}
  | .forwardPath => {words with forwardPath := data}
  | .backwardSource => {words with backwardSource := data}
  | .backwardDestination => {words with backwardDestination := data}
  | .backwardPath => {words with backwardPath := data}
  | .flow => {words with flow := data}

private def flowCellTapes (words : FlowCellWords) : Fin 11 → List (Option Bool) :=
  ![words.live,[],[],[],words.forwardSource,words.forwardDestination,words.forwardPath,
    words.backwardSource,words.backwardDestination,words.backwardPath,words.flow]

private def flowCellCfg (label : Option FlowCellLabel) (words : FlowCellWords) : steinerUnaryRouteFlowCellMachine.Cfg :=
  ⟨label,flowCellInitial,flowCellTapes words⟩

private abbrev FlowCellRun (a b : steinerUnaryRouteFlowCellMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryRouteFlowCellMachine.step a (some b) time

private def flowCellOne {a b : steinerUnaryRouteFlowCellMachine.Cfg}
    (step : steinerUnaryRouteFlowCellMachine.step a = some b) : FlowCellRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def flowCellThen {a b c : steinerUnaryRouteFlowCellMachine.Cfg} {x y : ℕ}
    (first : FlowCellRun a b x) (second : FlowCellRun b c y) : FlowCellRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def flowCellWithin {a b : steinerUnaryRouteFlowCellMachine.Cfg} {x y : ℕ}
    (run : FlowCellRun a b x) (fits : x ≤ y) : FlowCellRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem flowCellRead (words : FlowCellWords) (port : FlowCellPort) :
    flowCellTapes words (flowCellSlot port) = flowCellGet words port := by
  cases port <;> rfl

private theorem flowCellWrite (words : FlowCellWords) (port : FlowCellPort) (data : List (Option Bool)) :
    Function.update (flowCellTapes words) (flowCellSlot port) data =
      flowCellTapes (flowCellPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem flowCellGetPut (words : FlowCellWords) (port read : FlowCellPort) (data : List (Option Bool)) :
    flowCellGet (flowCellPut words port data) read = if read = port then data else flowCellGet words read := by
  cases port <;> cases read <;> rfl

private theorem flowCellPutPut (words : FlowCellWords) (port : FlowCellPort)
    (first second : List (Option Bool)) :
    flowCellPut (flowCellPut words port first) port second = flowCellPut words port second := by
  cases port <;> rfl

private theorem flowCellWordsEq {a b : FlowCellWords} (equal : ∀ port, flowCellGet a port = flowCellGet b port) :
    a = b :=
  FlowCellWords.ext (equal .live) (equal .forwardSource) (equal .forwardDestination) (equal .forwardPath)
    (equal .backwardSource) (equal .backwardDestination) (equal .backwardPath) (equal .flow)

private def flowCellPrepend (ports : List FlowCellPort) (data : List (Option Bool))
    (words : FlowCellWords) : FlowCellWords :=
  ports.foldl (fun ws port => flowCellPut ws port (data++flowCellGet ws port)) words

private theorem flowCellPrependRead (ports : List FlowCellPort) (unique : ports.Nodup)
    (data : List (Option Bool)) (words : FlowCellWords) (port : FlowCellPort) :
    flowCellGet (flowCellPrepend ports data words) port =
      if port ∈ ports then data++flowCellGet words port else flowCellGet words port := by
  induction ports generalizing words with
  | nil => simp [flowCellPrepend]
  | cons first rest ih =>
    let next := flowCellPut words first (data++flowCellGet words first)
    have separate := List.nodup_cons.mp unique
    change flowCellGet (flowCellPrepend rest data next) port =
      if port ∈ first::rest then data++flowCellGet words port else flowCellGet words port
    rw [ih separate.2,flowCellGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem flowCellPrependEmpty (ports : List FlowCellPort) (unique : ports.Nodup) (words : FlowCellWords) :
    flowCellPrepend ports [] words = words := by
  apply flowCellWordsEq
  intro port
  simp only [flowCellPrependRead ports unique,List.nil_append,ite_self]

private theorem flowCellPrependAppend (ports : List FlowCellPort) (unique : ports.Nodup)
    (first second : List (Option Bool)) (words : FlowCellWords) :
    flowCellPrepend ports first (flowCellPrepend ports second words) = flowCellPrepend ports (first++second) words := by
  apply flowCellWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [flowCellPrependRead ports unique,present,List.append_assoc]

private theorem flowCellPrependWrite (ports : List FlowCellPort) (unique : ports.Nodup)
    (part : FlowCellPort) (apart : part ∉ ports) (prefixWord data : List (Option Bool)) (words : FlowCellWords) :
    flowCellPrepend ports prefixWord (flowCellPut words part data) =
      flowCellPut (flowCellPrepend ports prefixWord words) part data := by
  apply flowCellWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [flowCellPrependRead ports unique,flowCellGetPut,apart]
  · simp [flowCellPrependRead ports unique,flowCellGetPut,same]

private theorem flowCellKeepStepAux (ports : List FlowCellPort) (symbol : (Option Bool))
    (rest : FlowCellCode) (words : FlowCellWords) :
    TM2.stepAux (flowCellKeep ports rest)
        (some symbol,FlowCellMember.initialState,FlowCellShift.initialState)
        (flowCellTapes words) =
      TM2.stepAux rest
        (some symbol,FlowCellMember.initialState,FlowCellShift.initialState)
        (flowCellTapes (flowCellPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (flowCellKeep ports rest) _ (Function.update (flowCellTapes words) (flowCellSlot port)
        (symbol::flowCellTapes words (flowCellSlot port))) = _
    rw [flowCellRead,flowCellWrite]
    exact ih _

private theorem flowCellMoveUnique (part : FlowCellMove) : (flowCellMoveTo part).Nodup := by
  cases part <;> simp [flowCellMoveTo]

private theorem flowCellMoveApart (part : FlowCellMove) : flowCellMoveFrom part ∉ flowCellMoveTo part := by
  cases part <;> simp [flowCellMoveFrom,flowCellMoveTo] <;> split <;> decide

private def flowCellFinalWords (part : FlowCellMove) (words : FlowCellWords) : FlowCellWords :=
  (flowCellMovePrefix part).elim words (fun symbol => {words with live := symbol::words.live})

private theorem flowCellMoveOne (part : FlowCellMove) (symbol : (Option Bool)) (tail : List (Option Bool))
    (words : FlowCellWords) :
    steinerUnaryRouteFlowCellMachine.step
      (flowCellCfg (some (.move part)) (flowCellPut words (flowCellMoveFrom part) (symbol::tail))) =
      some (flowCellCfg (some (.move part))
        (flowCellPut (flowCellPrepend (flowCellMoveTo part) [symbol] words) (flowCellMoveFrom part) tail)) := by
  change some (TM2.stepAux (flowCellProgram (.move part)) flowCellInitial
    (flowCellTapes (flowCellPut words (flowCellMoveFrom part) (symbol::tail)))) = _
  simp only [flowCellProgram,flowCellPop,TM2.stepAux,flowCellRead,flowCellGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,flowCellWrite,flowCellPutPut]
  rw [flowCellKeepStepAux,flowCellPrependWrite _ (flowCellMoveUnique part) _ (flowCellMoveApart part)]
  rfl

private theorem flowCellMoveLast (part : FlowCellMove) (words : FlowCellWords) :
    steinerUnaryRouteFlowCellMachine.step
      (flowCellCfg (some (.move part)) (flowCellPut words (flowCellMoveFrom part) [])) =
      some (flowCellCfg (flowCellMoveNext part) (flowCellFinalWords part (flowCellPut words (flowCellMoveFrom part) []))) := by
  change some (TM2.stepAux (flowCellProgram (.move part)) flowCellInitial
    (flowCellTapes (flowCellPut words (flowCellMoveFrom part) []))) = _
  simp only [flowCellProgram,flowCellPop,TM2.stepAux,flowCellRead,flowCellGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,flowCellWrite,flowCellPutPut]
  unfold flowCellMoveEnd flowCellFinalWords
  cases output : flowCellMovePrefix part with
  | none => cases flowCellMoveNext part <;> rfl
  | some symbol =>
    change some (TM2.stepAux ((flowCellMoveNext part).elim flowCellStop flowCellNext) _ (Function.update _ _ _)) = _
    rw [flowCellWrite]
    cases flowCellMoveNext part <;> rfl

private def flowCellMove (part : FlowCellMove) (source : List (Option Bool)) (words : FlowCellWords) :
    FlowCellRun (flowCellCfg (some (.move part)) (flowCellPut words (flowCellMoveFrom part) source))
      (flowCellCfg (flowCellMoveNext part) (flowCellFinalWords part (flowCellPut
        (flowCellPrepend (flowCellMoveTo part) source.reverse words) (flowCellMoveFrom part) []))) (source.length+1) := by
  induction source generalizing words with
  | nil =>
    rw [List.reverse_nil,flowCellPrependEmpty _ (flowCellMoveUnique part)]
    exact flowCellOne (flowCellMoveLast part words)
  | cons symbol source ih =>
    have first := flowCellOne (flowCellMoveOne part symbol source words)
    have all := flowCellThen first (ih (flowCellPrepend (flowCellMoveTo part) [symbol] words))
    rw [flowCellPrependAppend _ (flowCellMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem flowCellFieldUnique (field : FlowCellField) : (flowCellFieldPorts field).Nodup := by
  cases field <;> decide

private theorem flowCellFieldApart (field : FlowCellField) : FlowCellPort.live ∉ flowCellFieldPorts field := by
  cases field <;> decide

private theorem flowCellReadMore (field : FlowCellField) (symbol : Option Bool) (word : List (Option Bool))
    (words : FlowCellWords) (ordinary : symbol ≠ flowCellFieldMark field) :
    steinerUnaryRouteFlowCellMachine.step (flowCellCfg (some (.read field)) {words with live := symbol::word}) =
      some (flowCellCfg (some (.read field)) (flowCellPut (flowCellPrepend (flowCellFieldPorts field) [symbol] words) .live word)) := by
  change some (TM2.stepAux (flowCellProgram (.read field)) flowCellInitial
    (flowCellTapes (flowCellPut words .live (symbol::word)))) = _
  simp only [flowCellProgram,flowCellPop,TM2.stepAux,flowCellRead,flowCellGetPut,ite_true,List.head?_cons,
    List.tail_cons,Option.some.injEq,decide_eq_false ordinary,Bool.cond_false,flowCellWrite,flowCellPutPut]
  rw [flowCellKeepStepAux,flowCellPrependWrite _ (flowCellFieldUnique field) _ (flowCellFieldApart field)]
  rfl

private theorem flowCellReadLast (field : FlowCellField) (word : List (Option Bool)) (words : FlowCellWords) :
    let mark := flowCellFieldMark field
    steinerUnaryRouteFlowCellMachine.step (flowCellCfg (some (.read field)) {words with live := mark::word}) =
      some (flowCellCfg (some (flowCellNextField field)) (flowCellPut (flowCellPrepend (flowCellFieldPorts field)
        (if flowCellFieldKeepEnd field then [mark] else []) words) .live word)) := by
  change some (TM2.stepAux (flowCellProgram (.read field)) flowCellInitial
    (flowCellTapes (flowCellPut words .live (flowCellFieldMark field::word)))) = _
  simp only [flowCellProgram,flowCellPop,TM2.stepAux,flowCellRead,flowCellGetPut,ite_true,List.head?_cons,List.tail_cons,
    decide_true,Bool.cond_true,flowCellWrite,flowCellPutPut]
  by_cases keep : flowCellFieldKeepEnd field = true
  · simp only [keep,ite_true]
    rw [flowCellKeepStepAux,flowCellPrependWrite _ (flowCellFieldUnique field) _ (flowCellFieldApart field)]
    rfl
  · simp only [keep,Bool.false_eq_true,ite_false,flowCellPrependEmpty _ (flowCellFieldUnique field)]
    rfl

private def flowCellStoredField (field : FlowCellField) (word : List (Option Bool)) : List (Option Bool) :=
  if flowCellFieldKeepEnd field then word++[flowCellFieldMark field] else word

private def flowCellReadField (field : FlowCellField) (items : List (Option Bool)) (gap : flowCellFieldMark field ∉ items)
    (word : List (Option Bool)) (words : FlowCellWords) :
    FlowCellRun (flowCellCfg (some (.read field)) {words with live := items++flowCellFieldMark field::word})
      (flowCellCfg (some (flowCellNextField field)) (flowCellPut
        (flowCellPrepend (flowCellFieldPorts field) (flowCellStoredField field items).reverse words) .live word))
      (items.length+1) := by
  induction items generalizing words with
  | nil =>
    have finish := flowCellOne (flowCellReadLast field word words)
    by_cases keep : flowCellFieldKeepEnd field = true <;>
      simpa only [flowCellStoredField,keep,Bool.false_eq_true,ite_true,ite_false,List.nil_append,List.reverse_singleton,List.reverse_nil,
        List.length_nil,Nat.zero_add] using finish
  | cons first items ih =>
    have different : first ≠ flowCellFieldMark field := fun same => gap (same ▸ List.mem_cons_self)
    have remainder : flowCellFieldMark field ∉ items := fun inside => gap (List.mem_cons_of_mem _ inside)
    have start := flowCellOne (flowCellReadMore field first (items++flowCellFieldMark field::word) words different)
    have tail := ih remainder (flowCellPrepend (flowCellFieldPorts field) [first] words)
    have all := flowCellThen start tail
    rw [flowCellPrependAppend _ (flowCellFieldUnique field)] at all
    by_cases keep : flowCellFieldKeepEnd field = true <;>
      simpa only [flowCellStoredField,keep,Bool.false_eq_true,ite_true,ite_false,List.cons_append,List.reverse_cons,List.length_cons,
        Nat.add_comm] using all

private theorem flowCellFlag (prior : Option Bool) (flag : Bool) (words : FlowCellWords) :
    steinerUnaryRouteFlowCellMachine.step (flowCellCfg (some (.flag prior)) {words with live := [some flag]}) =
      some (flowCellCfg (some (flowCellFlagNext prior flag)) {words with live := []}) := by
  cases flag <;>
    change some (⟨some (flowCellFlagNext prior _),flowCellInitial,Function.update (flowCellTapes {words with live := _}) 0 []⟩ :
      steinerUnaryRouteFlowCellMachine.Cfg) = _ <;>
    rw [show (0 : Fin 11) = flowCellSlot .live from rfl,flowCellWrite] <;> rfl

private theorem flowCellInit (word : List (Option Bool)) :
    initList steinerUnaryRouteFlowCellMachine word = flowCellCfg (some (.read .source)) {live := word} := by
  apply congrArg (fun stk : Fin 11 → List (Option Bool) =>
    (⟨some (.read .source),flowCellInitial,stk⟩ : steinerUnaryRouteFlowCellMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem flowCellHalt (word : List (Option Bool)) :
    haltList steinerUnaryRouteFlowCellMachine word = flowCellCfg none {live := word} := by
  apply congrArg (fun stk : Fin 11 → List (Option Bool) =>
    (⟨none,flowCellInitial,stk⟩ : steinerUnaryRouteFlowCellMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def flowCellPassive (words : FlowCellWords) : FlowCellWords := {words with live := []}

private theorem flowCellPassiveInside (words : FlowCellWords) (i : Fin 11) (inside : i.val < 4) :
    flowCellTapes (flowCellPassive words) i = [] := by
  fin_cases i <;> first | rfl | (dsimp only at inside; omega)

private noncomputable def flowCellMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 11)
    (tag : StackMachineTag (Option Bool) (Option Bool) L FlowCellLabel R FlowCellRegister)
    (returnTo : FlowCellLabel) (words : FlowCellWords)
    (c : Turing.TM2.Cfg (fun _ : Fin k => (Option Bool)) L R) : steinerUnaryRouteFlowCellMachine.Cfg :=
  StackIndexEmbedding.configuration slot (flowCellTapes (flowCellPassive words))
    (tag.returningConfiguration returnTo c)

private noncomputable def flowCellMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 11)
    (tag : StackMachineTag (Option Bool) (Option Bool) L FlowCellLabel R FlowCellRegister)
    (returnTo : FlowCellLabel) (words : FlowCellWords)
    (base : L → StackMachineTag.Program (Fin k) (Option Bool) L R)
    (code : FlowCellLabel → StackMachineTag.Program (Fin k) (Option Bool) FlowCellLabel FlowCellRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, flowCellProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => (Option Bool)) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    FlowCellRun (flowCellMounted slot tag returnTo words a)
      (flowCellMounted slot tag returnTo words b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => (Option Bool)) L R} (step : TM2.step base c = some d) :
      steinerUnaryRouteFlowCellMachine.step (flowCellMounted slot tag returnTo words c) =
        some (flowCellMounted slot tag returnTo words d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (flowCellTapes (flowCellPassive words))
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (flowCellMounted slot tag returnTo words) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem flowCellMountedTapes {k : ℕ} [NeZero k] (slot : Fin k ↪ Fin 11)
    (inside : ∀ i, (slot i).val < 4) (zeroSlot : slot 0 = flowCellSlot .live)
    (word : List (Option Bool)) (words : FlowCellWords) (active : Fin k → List (Option Bool))
    (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt slot active (flowCellTapes (flowCellPassive words)) = flowCellTapes {words with live := word} := by
  change _ = flowCellTapes (flowCellPut (flowCellPassive words) .live word)
  rw [← flowCellWrite,← zeroSlot]
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = 0
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,flowCellPassiveInside _ _ (inside j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside 0).symm]

private theorem flowCellBoundary {k : ℕ} [NeZero k] {L R : Type} (slot : Fin k ↪ Fin 11)
    (inside : ∀ i, (slot i).val < 4) (zeroSlot : slot 0 = flowCellSlot .live)
    (tag : StackMachineTag (Option Bool) (Option Bool) L FlowCellLabel R FlowCellRegister)
    (returnTo label : FlowCellLabel) (words : FlowCellWords) (word : List (Option Bool))
    (c : Turing.TM2.Cfg (fun _ : Fin k => Option Bool) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label)
    (registerEq : tag.writeRegister c.var = flowCellInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = 0 then word else []) :
    flowCellMounted slot tag returnTo words c = flowCellCfg (some label) {words with live := word} := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (flowCellTapes (flowCellPassive words))⟩ :
    steinerUnaryRouteFlowCellMachine.Cfg) = _
  rw [labelEq,registerEq,flowCellMountedTapes slot inside zeroSlot word words _ tapesEq]
  rfl

private noncomputable def flowCellMembershipRun (prior : Option Bool) (words : FlowCellWords)
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime FlowCellMember input (some output) time) :
    FlowCellRun (flowCellCfg (some (flowCellQueryStart prior)) {words with live := input})
      (flowCellCfg (some (.flag prior)) {words with live := output}) time := by
  have below (i : Fin 4) : (flowCellMemberSlots i).val < 4 := i.isLt
  have beginTest := flowCellBoundary flowCellMemberSlots below rfl (flowCellMemberTag prior) (.flag prior)
    (flowCellQueryStart prior) words input (initList FlowCellMember input) rfl rfl (by
      intro i
      change ((initList FlowCellMember input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have done := flowCellBoundary flowCellMemberSlots below rfl (flowCellMemberTag prior) (.flag prior)
    (.flag prior) words output (haltList FlowCellMember output) rfl rfl (by
      intro i
      change ((haltList FlowCellMember output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := flowCellMountRun flowCellMemberSlots (flowCellMemberTag prior) (.flag prior) words
    FlowCellMember.m (flowCellMemberCode prior) (fun _ => rfl) (fun _ => rfl) run
  rw [beginTest,done] at lifted
  exact lifted

private noncomputable def flowCellShiftRun {input output : List (Option Bool)} {time : ℕ}
    (run : TM2OutputsInTime FlowCellShift input (some output) time) :
    FlowCellRun (flowCellCfg (some flowCellShiftStart) {live := input})
      (flowCellCfg none {live := output}) (time+1) := by
  have below (i : Fin 2) : (flowCellShiftSlots i).val < 4 := i.isLt.trans_le (by decide)
  have beginShift := flowCellBoundary flowCellShiftSlots below rfl flowCellShiftTag .finish flowCellShiftStart
    {} input (initList FlowCellShift input) rfl rfl (by
      intro i
      change ((initList FlowCellShift input).stk i).map id = _
      rw [List.map_id]
      rfl)
  have done := flowCellBoundary flowCellShiftSlots below rfl flowCellShiftTag .finish .finish
    {} output (haltList FlowCellShift output) rfl rfl (by
      intro i
      change ((haltList FlowCellShift output).stk i).map id = _
      rw [List.map_id]
      rfl)
  have lifted := flowCellMountRun flowCellShiftSlots flowCellShiftTag .finish {} FlowCellShift.m flowCellShiftCode
    (fun _ => rfl) (fun _ => rfl) run
  rw [beginShift,done] at lifted
  exact flowCellThen lifted (flowCellOne rfl)

private def flowCellBackward (source destination path flow : List (Option Bool)) : FlowCellWords :=
  {backwardSource := source.reverse,backwardDestination := destination.reverse,backwardPath := path.reverse,flow := flow.reverse}

private def flowCellBoth (source destination path flow : List (Option Bool)) : FlowCellWords :=
  {flowCellBackward source destination path flow with forwardSource := source.reverse,forwardDestination := destination.reverse,forwardPath := path.reverse}

private theorem flowCellEndpointLength (vertex : ℕ) : (flowCellEndpoint vertex).length = vertex+1 := by
  simp only [flowCellEndpoint,flowCellTallies,List.length_append,List.length_replicate,List.length_singleton]

private theorem flowCellEndpointAppend (vertex : ℕ) (word : List (Option Bool)) :
    flowCellTallies vertex++none::word = flowCellEndpoint vertex++word := by
  simp only [flowCellEndpoint,List.append_assoc,List.singleton_append]

private def flowCellPrepare (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) :
    let E := encodeSteinerUnaryRouteFlowCell arc path flow
    FlowCellRun (initList steinerUnaryRouteFlowCellMachine E)
      (flowCellCfg (some (.move (.feedPath none)))
        (flowCellBoth (flowCellEndpoint arc.1) (flowCellEndpoint arc.2) (encodeSteinerUnaryArcRows path)
          (encodeSteinerBinarySignedShiftWord flow))) (E.length+1) := by
  let U := flowCellEndpoint arc.1
  let V := flowCellEndpoint arc.2
  let P := encodeSteinerUnaryArcRows path
  let F := encodeSteinerBinarySignedShiftWord flow
  have uGap : flowCellFieldMark .source ∉ flowCellTallies arc.1 := by simp [flowCellFieldMark,flowCellTallies]
  have vGap : flowCellFieldMark .destination ∉ flowCellTallies arc.2 := by simp [flowCellFieldMark,flowCellTallies]
  have source := flowCellReadField .source (flowCellTallies arc.1) uGap (V++(P++flowCellPathEnd::F)) {}
  have destination := flowCellReadField .destination (flowCellTallies arc.2) vGap (P++flowCellPathEnd::F)
    {forwardSource := U.reverse,backwardSource := U.reverse}
  have archive := flowCellReadField .path P (flowCellPathEnd_absent path) F
    {forwardSource := U.reverse,forwardDestination := V.reverse,backwardSource := U.reverse,backwardDestination := V.reverse}
  have save := flowCellMove .saveFlow F {flowCellBoth U V P [] with flow := []}
  simp only [flowCellFieldMark,flowCellFieldKeepEnd,flowCellFieldPorts,flowCellNextField,flowCellStoredField,flowCellPut,
    flowCellGet,flowCellPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,ite_true,Bool.false_eq_true,ite_false,
    flowCellEndpointAppend,flowCellMoveFrom,flowCellMoveTo,flowCellMoveNext,flowCellMovePrefix,flowCellFinalWords,
    Option.elim_none,flowCellBoth,flowCellBackward,List.reverse_nil,List.length_replicate] at source destination archive save
  have all := flowCellThen (flowCellThen (flowCellThen source destination) archive) save
  change FlowCellRun (initList steinerUnaryRouteFlowCellMachine (encodeSteinerUnaryRouteFlowCell arc path flow))
    (flowCellCfg (some (.move (.feedPath none))) (flowCellBoth U V P F)) _
  rw [flowCellInit,encodeSteinerUnaryRouteFlowCell,flowCellQueryFields]
  simp only [List.append_assoc]
  apply flowCellWithin all
  change arc.1+1+(arc.2+1)+(P.length+1)+(F.length+1) ≤ (U++(V++(P++flowCellPathEnd::F))).length+1
  simp only [List.length_append,List.length_cons,U,V,flowCellEndpointLength]
  omega

private def flowCellFeedForward (source destination path flow : List (Option Bool)) :
    FlowCellRun (flowCellCfg (some (.move (.feedPath none))) (flowCellBoth source destination path flow))
      (flowCellCfg (some (flowCellQueryStart none))
        {flowCellBackward source destination path flow with live := source++(destination++path)})
      (source.length+destination.length+path.length+3) := by
  let W := flowCellBackward source destination path flow
  have rows := flowCellMove (.feedPath none) path.reverse
    {W with forwardSource := source.reverse,forwardDestination := destination.reverse}
  have second := flowCellMove (.feedSecond none) destination.reverse {W with live := path,forwardSource := source.reverse}
  have first := flowCellMove (.feedFirst none) source.reverse {W with live := destination++path}
  simp only [flowCellMoveFrom,flowCellMoveTo,flowCellMoveNext,flowCellMovePrefix,flowCellFinalWords,Option.isSome_none,
    Bool.false_eq_true,ite_false,Option.elim_none,flowCellPut,flowCellGet,flowCellPrepend,List.foldl_cons,List.foldl_nil,
    W,flowCellBackward,List.reverse_reverse,List.append_nil,List.length_reverse] at rows second first
  apply flowCellWithin (flowCellThen (flowCellThen rows second) first)
  omega

private def flowCellFeedBackward (flag : Bool) (source destination path flow : List (Option Bool)) :
    FlowCellRun (flowCellCfg (some (.move (.feedPath (some flag)))) (flowCellBackward source destination path flow))
      (flowCellCfg (some (flowCellQueryStart (some flag))) {live := destination++(source++path),flow := flow.reverse})
      (source.length+destination.length+path.length+3) := by
  have rows := flowCellMove (.feedPath (some flag)) path.reverse
    {backwardSource := source.reverse,backwardDestination := destination.reverse,flow := flow.reverse}
  have second := flowCellMove (.feedSecond (some flag)) source.reverse
    {live := path,backwardDestination := destination.reverse,flow := flow.reverse}
  have first := flowCellMove (.feedFirst (some flag)) destination.reverse {live := source++path,flow := flow.reverse}
  simp only [flowCellMoveFrom,flowCellMoveTo,flowCellMoveNext,flowCellMovePrefix,flowCellFinalWords,Option.isSome_some,
    ite_true,Option.elim_none,flowCellPut,flowCellGet,flowCellPrepend,List.foldl_cons,List.foldl_nil,List.reverse_reverse,
    List.append_nil,List.length_reverse] at rows second first
  apply flowCellWithin (flowCellThen (flowCellThen rows second) first)
  omega

private noncomputable def flowCellFinishFlow (flow : BinarySignedWord) (direction : Option Bool) :
    let encoded := encodeSteinerBinarySignedShiftWord flow
    let result := direction.elim flow (fun increase => (shiftBinaryFlowWithWork flow increase).1)
    FlowCellRun (flowCellCfg (some (.move (.restoreFlow direction))) {flow := encoded.reverse})
      (flowCellCfg none {live := encodeSteinerBinarySignedShiftWord result}) (3*encoded.length+5) := by
  let F := encodeSteinerBinarySignedShiftWord flow
  have restore := flowCellMove (.restoreFlow direction) F.reverse {}
  cases direction with
  | none =>
    simp only [flowCellMoveFrom,flowCellMoveTo,flowCellMoveNext,flowCellMovePrefix,flowCellFinalWords,Option.map_none,
      Option.elim_none,flowCellPut,flowCellGet,flowCellPrepend,List.foldl_cons,List.foldl_nil,List.reverse_reverse,
      List.append_nil,List.length_reverse] at restore
    apply flowCellWithin restore
    change F.length+1 ≤ 3*F.length+5
    omega
  | some increase =>
    simp only [flowCellMoveFrom,flowCellMoveTo,flowCellMoveNext,flowCellMovePrefix,flowCellFinalWords,Option.map_some,
      Option.elim_some,flowCellPut,flowCellGet,flowCellPrepend,List.foldl_cons,List.foldl_nil,List.reverse_reverse,
      List.append_nil,List.length_reverse] at restore
    have shift := flowCellShiftRun (steinerBinarySignedShiftMachine_run flow increase)
    have all := flowCellThen restore shift
    apply flowCellWithin all
    change F.length+1+(2*(some increase::F).length+1+1) ≤ 3*F.length+5
    simp only [List.length_cons]
    omega

/-- Both directed tests and the signed update run directly from the supplied unary path and flow word. -/
noncomputable def steinerUnaryRouteFlowCellMachine_run (arc : ℕ × ℕ) (path : List (ℕ × ℕ)) (flow : BinarySignedWord) :
    let input := encodeSteinerUnaryRouteFlowCell arc path flow
    TM2OutputsInTime steinerUnaryRouteFlowCellMachine input (some (steinerUnaryRouteFlowCellAnswer arc path flow))
      (9*input.length+12) := by
  let U := flowCellEndpoint arc.1
  let V := flowCellEndpoint arc.2
  let P := encodeSteinerUnaryArcRows path
  let F := encodeSteinerBinarySignedShiftWord flow
  let W := flowCellBackward U V P F
  let forward := decide (arc ∈ path)
  let backward := decide (arc.swap ∈ path)
  let direction := if forward = backward then none else some forward
  let X := (encodeSteinerUnaryRouteFlowCell arc path flow).length
  have firstShape : encodeSteinerUnaryArcQuery (arc,path) = U++(V++P) :=
    (flowCellQueryFields arc path).trans (List.append_assoc _ _ _)
  have secondShape : encodeSteinerUnaryArcQuery (arc.swap,path) = V++(U++P) :=
    (flowCellQueryFields arc.swap path).trans (List.append_assoc _ _ _)
  have prep := flowCellPrepare arc path flow
  have feedForward := flowCellFeedForward U V P F
  have testForward := flowCellMembershipRun none W (steinerUnaryArcQueryMachine_run (arc,path))
  rw [firstShape] at testForward
  have seenForward := flowCellOne (flowCellFlag none forward W)
  have feedBackward := flowCellFeedBackward forward U V P F
  have testBackward := flowCellMembershipRun (some forward) {flow := F.reverse}
    (steinerUnaryArcQueryMachine_run (arc.swap,path))
  rw [secondShape] at testBackward
  have seenBackward := flowCellOne (flowCellFlag (some forward) backward {flow := F.reverse})
  have restore := flowCellFinishFlow flow direction
  have all := flowCellThen (flowCellThen (flowCellThen (flowCellThen (flowCellThen (flowCellThen
    (flowCellThen prep feedForward) testForward) seenForward) feedBackward) testBackward) seenBackward) restore
  have result : direction.elim flow (fun increase => (shiftBinaryFlowWithWork flow increase).1) =
      steinerSignedFlowOnRoute arc path flow := by
    by_cases equal : forward = backward <;> simp only [direction,steinerSignedFlowOnRoute,← show forward = decide (arc ∈ path) from rfl,
      ← show backward = decide (arc.swap ∈ path) from rfl,equal,ite_true,ite_false,Option.elim_none,Option.elim_some]
  rw [result,← flowCellHalt] at all
  have frameLength : X = U.length+V.length+P.length+F.length+1 := by
    simp only [X,encodeSteinerUnaryRouteFlowCell,firstShape,List.length_append,List.length_cons,F]
    omega
  apply flowCellWithin all
  change X+1+(U.length+V.length+P.length+3)+(3*(U++(V++P)).length+1)+1+
    (U.length+V.length+P.length+3)+(3*(V++(U++P)).length+1)+1+(3*F.length+5) ≤ 9*X+12
  simp only [List.length_append]
  omega

/-- The row update has one linear transition polynomial, including both path copies. -/
noncomputable def steinerUnaryRouteFlowCellMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : SteinerUnaryArcQuery × BinarySignedWord => encodeSteinerUnaryRouteFlowCell input.1.1 input.1.2 input.2)
      id (fun input => steinerUnaryRouteFlowCellAnswer input.1.1 input.1.2 input.2) where
  tm := steinerUnaryRouteFlowCellMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 9*Polynomial.X+Polynomial.C 12
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryRouteFlowCellMachine_run input.1.1 input.1.2 input.2

end OnlineReachabilityPreservers
