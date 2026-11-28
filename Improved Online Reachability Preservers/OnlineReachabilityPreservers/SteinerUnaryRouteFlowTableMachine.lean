import OnlineReachabilityPreservers.SteinerUnaryRouteFlowCellMachine
import OnlineReachabilityPreservers.SteinerUnaryResidualGraphMachine

/-! Update every signed flow cell on a supplied route, preserving the original table order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def routeFlowTableUpdateCell {n : ℕ} (path : List (Fin n × Fin n))
    (row : BinaryCapacityFlowRow (Fin n × Fin n)) : BinaryCapacityFlowRow (Fin n × Fin n) :=
  {row with flow := steinerSignedFlowOnRoute (steinerUnaryArcValues row.arc) (path.map steinerUnaryArcValues) row.flow}

/-- Each cell retains its key and capacity and receives the exact signed update. -/
def steinerSignedFlowTableOnRoute {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) : List (BinaryCapacityFlowRow (Fin n × Fin n)) :=
  rows.map (routeFlowTableUpdateCell path)

/-- The raw key order and all capacity words persist across the table update. -/
theorem steinerSignedFlowTableOnRoute_keys {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (steinerSignedFlowTableOnRoute path rows).map (fun row => (row.arc,row.capacity)) =
      rows.map (fun row => (row.arc,row.capacity)) := by
  simp only [steinerSignedFlowTableOnRoute,List.map_map,Function.comp_def,routeFlowTableUpdateCell]

private theorem binaryAugmentRows_append (path : List (List Bool × List Bool))
    (first second : List (BinaryCapacityFlowRow (List Bool × List Bool))) :
    (augmentBinaryFlowRowsWithWork path (first++second)).1 =
      (augmentBinaryFlowRowsWithWork path first).1++(augmentBinaryFlowRowsWithWork path second).1 := by
  induction first with
  | nil => rfl
  | cons row first ih =>
    simp only [List.cons_append,augmentBinaryFlowRowsWithWork,ih]

/-- At every supplied row, the result preserves the exact words of the metered augmentation. -/
theorem steinerSignedFlowTableOnRoute_binary {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (code : Fin n → List Bool)
    (injective : Function.Injective code) (width : ℕ) (bounded : ∀ v, (code v).length ≤ width) :
    (augmentBinaryFlowRowsWithWork (binaryEncodeArcs code path) (binaryEncodeCapacityFlowRows code rows)).1 =
      binaryEncodeCapacityFlowRows code (steinerSignedFlowTableOnRoute path rows) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have splitWord : binaryEncodeCapacityFlowRows code (row::rows) =
        binaryEncodeCapacityFlowRows code [row]++binaryEncodeCapacityFlowRows code rows := rfl
    rw [splitWord,binaryAugmentRows_append,steinerSignedFlowOnRoute_source row path code injective width bounded,ih]
    rfl

private abbrev RouteFlowTableSymbol := SteinerGraphSeedStartSymbol

private def routeFlowTableTally : RouteFlowTableSymbol := steinerGraphSeedWordSymbol (some true)
private def routeFlowTableFieldEnd : RouteFlowTableSymbol := steinerGraphSeedWordSymbol none
private def routeFlowTableCellEnd : RouteFlowTableSymbol := Sum.inl ()
private def routeFlowTablePathEnd : RouteFlowTableSymbol := steinerSeedIndexFieldEnd true
private def routeFlowTableField (value : ℕ) : List RouteFlowTableSymbol :=
  List.replicate value routeFlowTableTally++[routeFlowTableFieldEnd]
private def routeFlowTableCapacity (bits : List Bool) : List RouteFlowTableSymbol :=
  (bits.map some).map steinerGraphSeedWordSymbol
private def routeFlowTableSigned (flow : BinarySignedWord) : List RouteFlowTableSymbol :=
  (encodeSteinerBinarySignedShiftWord flow).map steinerGraphSeedWordSymbol

private def routeFlowTableCell {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) : List RouteFlowTableSymbol :=
  routeFlowTableSigned row.flow++routeFlowTableFieldEnd::
    (routeFlowTableCapacity row.capacity++routeFlowTableCellEnd::
      (routeFlowTableField row.arc.1.val++routeFlowTableField row.arc.2.val))

private theorem routeFlowTableFields {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    encodeSteinerUnaryResidualGraph rows = routeFlowTableField n++rows.flatMap routeFlowTableCell := by
  change routeFlowTableField n++rows.flatMap (fun row =>
    (encodeSteinerBinaryResidualTest row.flow row.capacity).map steinerGraphSeedWordSymbol++routeFlowTableCellEnd::
      (routeFlowTableField row.arc.1.val++routeFlowTableField row.arc.2.val)) = _
  have format (row : BinaryCapacityFlowRow (Fin n × Fin n)) :
      (encodeSteinerBinaryResidualTest row.flow row.capacity).map steinerGraphSeedWordSymbol++routeFlowTableCellEnd::
        (routeFlowTableField row.arc.1.val++routeFlowTableField row.arc.2.val) = routeFlowTableCell row := by
    simp only [encodeSteinerBinaryResidualTest,encodeSteinerBinaryComparison,routeFlowTableSigned,routeFlowTableCapacity,
      encodeSteinerBinarySignedShiftWord,routeFlowTableCell,List.map_cons,List.map_append,List.cons_append,List.append_assoc]
    rfl
  rw [show (fun row : BinaryCapacityFlowRow (Fin n × Fin n) =>
    (encodeSteinerBinaryResidualTest row.flow row.capacity).map steinerGraphSeedWordSymbol++routeFlowTableCellEnd::
      (routeFlowTableField row.arc.1.val++routeFlowTableField row.arc.2.val)) = routeFlowTableCell from funext format]

private def routeFlowTablePathWord {n : ℕ} (path : List (Fin n × Fin n)) : List RouteFlowTableSymbol :=
  (encodeSteinerUnaryArcRows (path.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

/-- One selected route precedes the unchanged raw flow-table format. -/
def encodeSteinerUnaryRouteFlowTable {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) : List RouteFlowTableSymbol :=
  routeFlowTablePathWord path++routeFlowTablePathEnd::encodeSteinerUnaryResidualGraph rows

def steinerUnaryRouteFlowTableAnswer {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) : List RouteFlowTableSymbol :=
  encodeSteinerUnaryResidualGraph (steinerSignedFlowTableOnRoute path rows)

private abbrev FlowTableChild := steinerUnaryRouteFlowCellMachine
private instance : Fintype FlowTableChild.Λ := FlowTableChild.ΛFin
private instance : Fintype FlowTableChild.σ := FlowTableChild.σFin

private inductive FlowTableField where
  | path | header | flow | capacity | source | destination
  deriving DecidableEq

private instance : Fintype FlowTableField where
  elems := {.path,.header,.flow,.capacity,.source,.destination}
  complete := by intro field; cases field <;> simp

private inductive FlowTableMove where
  | feedFlow | copyPath | restorePath | feedDestination | feedSource
  | collectFlow | restoreMetadata | collectMetadata | collectKeys | clearPath | finish
  deriving DecidableEq

private instance : Fintype FlowTableMove where
  elems := {.feedFlow,.copyPath,.restorePath,.feedDestination,.feedSource,.collectFlow,
    .restoreMetadata,.collectMetadata,.collectKeys,.clearPath,.finish}
  complete := by intro part; cases part <;> simp

private inductive FlowTableLabel where
  | read (field : FlowTableField) | choose | move (part : FlowTableMove) | update (label : FlowTableChild.Λ)
  deriving Fintype

private inductive FlowTablePort where
  | live | cursor | path | spare | flow | metadata | source | destination | keys | output
  deriving DecidableEq

private def flowTableSlot : FlowTablePort → Fin 20
  | .live => 0
  | .cursor => 11
  | .path => 12
  | .spare => 13
  | .flow => 14
  | .metadata => 15
  | .source => 16
  | .destination => 17
  | .keys => 18
  | .output => 19

private abbrev FlowTableRegister := Option RouteFlowTableSymbol × FlowTableChild.σ
private abbrev FlowTableCode := StackMachineTag.Program (Fin 20) RouteFlowTableSymbol FlowTableLabel FlowTableRegister

private def flowTableInitial : FlowTableRegister := (none,FlowTableChild.initialState)
private def flowTableNext (label : FlowTableLabel) : FlowTableCode := load (fun _ => flowTableInitial) (goto fun _ => label)
private def flowTableStop : FlowTableCode := load (fun _ => flowTableInitial) halt
private def flowTablePop (port : FlowTablePort) (rest : FlowTableCode) : FlowTableCode :=
  pop (flowTableSlot port) (fun _ symbol => (symbol,FlowTableChild.initialState)) rest

private def flowTableKeep (ports : List FlowTablePort) (rest : FlowTableCode) : FlowTableCode :=
  ports.foldr (fun port code => push (flowTableSlot port) (fun r => r.1.getD routeFlowTableFieldEnd) code) rest

private def flowTableFieldMark : FlowTableField → RouteFlowTableSymbol
  | .path => routeFlowTablePathEnd
  | .capacity => routeFlowTableCellEnd
  | _ => routeFlowTableFieldEnd

private def flowTableFieldPorts : FlowTableField → List FlowTablePort
  | .path => [.path]
  | .header => [.output]
  | .flow => [.flow]
  | .capacity => [.metadata]
  | .source => [.source]
  | .destination => [.destination]

private def flowTableEndPorts : FlowTableField → List FlowTablePort
  | .path => []
  | .flow => [.metadata]
  | field => flowTableFieldPorts field

private def flowTableNextField : FlowTableField → FlowTableLabel
  | .path => .read .header
  | .header => .choose
  | .flow => .read .capacity
  | .capacity => .read .source
  | .source => .read .destination
  | .destination => .move .feedFlow

private def flowTableMoveFrom : FlowTableMove → FlowTablePort
  | .feedFlow => .flow
  | .copyPath | .clearPath => .path
  | .restorePath | .collectMetadata => .spare
  | .feedDestination => .destination
  | .feedSource => .source
  | .collectFlow => .live
  | .restoreMetadata => .metadata
  | .collectKeys => .keys
  | .finish => .output

private def flowTableMoveTo : FlowTableMove → List FlowTablePort
  | .feedFlow | .finish => [.live]
  | .copyPath => [.live,.spare]
  | .restorePath => [.path]
  | .feedDestination | .feedSource => [.live,.keys]
  | .collectFlow | .collectMetadata | .collectKeys => [.output]
  | .restoreMetadata => [.spare]
  | .clearPath => []

private def flowTableUpdateStart : FlowTableLabel := .update FlowTableChild.main

private def flowTableMoveNext : FlowTableMove → Option FlowTableLabel
  | .feedFlow => some (.move .copyPath)
  | .copyPath => some (.move .restorePath)
  | .restorePath => some (.move .feedDestination)
  | .feedDestination => some (.move .feedSource)
  | .feedSource => some flowTableUpdateStart
  | .collectFlow => some (.move .restoreMetadata)
  | .restoreMetadata => some (.move .collectMetadata)
  | .collectMetadata => some (.move .collectKeys)
  | .collectKeys => some .choose
  | .clearPath => some (.move .finish)
  | .finish => none

private def flowTableMovePrefix : FlowTableMove → Option RouteFlowTableSymbol
  | .feedFlow => some (steinerGraphSeedWordSymbol (some false))
  | _ => none

private def flowTableMoveEnd (part : FlowTableMove) : FlowTableCode :=
  let next := (flowTableMoveNext part).elim flowTableStop flowTableNext
  (flowTableMovePrefix part).elim next (fun symbol => push (flowTableSlot .live) (fun _ => symbol) next)

private def flowTableReadWordSymbol : RouteFlowTableSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr symbol)) => some symbol
  | _ => none

private def flowTableTag :
    StackMachineTag (Option Bool) RouteFlowTableSymbol FlowTableChild.Λ FlowTableLabel FlowTableChild.σ FlowTableRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := flowTableReadWordSymbol
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def flowTableSlots : Fin 11 ↪ Fin 20 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) equal)

private def flowTableChildCode : FlowTableLabel → StackMachineTag.Program (Fin 11)
    RouteFlowTableSymbol FlowTableLabel FlowTableRegister
  | .update label => flowTableTag.returningStatement (.move .collectFlow) (FlowTableChild.m label)
  | _ => halt

private def flowTableProgram : FlowTableLabel → FlowTableCode
  | .read field => flowTablePop .cursor <| branch (fun r => decide (r.1 = some (flowTableFieldMark field)))
      (flowTableKeep (flowTableEndPorts field) (flowTableNext (flowTableNextField field)))
      (flowTableKeep (flowTableFieldPorts field) (flowTableNext (.read field)))
  | .choose => peek (flowTableSlot .cursor) (fun _ word => (word,FlowTableChild.initialState)) <|
      branch (fun r => r.1.isSome) (flowTableNext (.read .flow)) (flowTableNext (.move .clearPath))
  | .move part => flowTablePop (flowTableMoveFrom part) <| branch (fun r => r.1.isSome)
      (flowTableKeep (flowTableMoveTo part) (flowTableNext (.move part))) (flowTableMoveEnd part)
  | .update label => StackIndexEmbedding.statement flowTableSlots (flowTableChildCode (.update label))

/-- Keep one copy of the supplied path and update each cell's original
flow word while copying its capacity and both endpoints exactly. -/
abbrev steinerUnaryRouteFlowTableMachine : FinTM2 where
  K := Fin 20
  k₀ := 11
  k₁ := 0
  Γ _ := RouteFlowTableSymbol
  Λ := FlowTableLabel
  main := .read .path
  σ := FlowTableRegister
  initialState := flowTableInitial
  m := flowTableProgram

@[ext]
private structure FlowTableWords where
  live : List RouteFlowTableSymbol := []
  cursor : List RouteFlowTableSymbol := []
  path : List RouteFlowTableSymbol := []
  spare : List RouteFlowTableSymbol := []
  flow : List RouteFlowTableSymbol := []
  metadata : List RouteFlowTableSymbol := []
  source : List RouteFlowTableSymbol := []
  destination : List RouteFlowTableSymbol := []
  keys : List RouteFlowTableSymbol := []
  output : List RouteFlowTableSymbol := []

private def flowTableGet (words : FlowTableWords) : FlowTablePort → List RouteFlowTableSymbol
  | .live => words.live
  | .cursor => words.cursor
  | .path => words.path
  | .spare => words.spare
  | .flow => words.flow
  | .metadata => words.metadata
  | .source => words.source
  | .destination => words.destination
  | .keys => words.keys
  | .output => words.output

private def flowTablePut (words : FlowTableWords) (port : FlowTablePort) (data : List RouteFlowTableSymbol) : FlowTableWords :=
  match port with
  | .live => {words with live := data}
  | .cursor => {words with cursor := data}
  | .path => {words with path := data}
  | .spare => {words with spare := data}
  | .flow => {words with flow := data}
  | .metadata => {words with metadata := data}
  | .source => {words with source := data}
  | .destination => {words with destination := data}
  | .keys => {words with keys := data}
  | .output => {words with output := data}

private def flowTableTapes (w : FlowTableWords) : Fin 20 → List RouteFlowTableSymbol :=
  ![w.live,[],[],[],[],[],[],[],[],[],[],w.cursor,w.path,w.spare,w.flow,w.metadata,w.source,w.destination,w.keys,w.output]

private def flowTableCfg (label : Option FlowTableLabel) (words : FlowTableWords) : steinerUnaryRouteFlowTableMachine.Cfg :=
  ⟨label,flowTableInitial,flowTableTapes words⟩

private abbrev FlowTableRun (a b : steinerUnaryRouteFlowTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryRouteFlowTableMachine.step a (some b) time

private def flowTableOne {a b : steinerUnaryRouteFlowTableMachine.Cfg}
    (step : steinerUnaryRouteFlowTableMachine.step a = some b) : FlowTableRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def flowTableThen {a b c : steinerUnaryRouteFlowTableMachine.Cfg} {x y : ℕ}
    (first : FlowTableRun a b x) (second : FlowTableRun b c y) : FlowTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def flowTableWithin {a b : steinerUnaryRouteFlowTableMachine.Cfg} {x y : ℕ}
    (run : FlowTableRun a b x) (fits : x ≤ y) : FlowTableRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem flowTableRead (words : FlowTableWords) (port : FlowTablePort) :
    flowTableTapes words (flowTableSlot port) = flowTableGet words port := by
  cases port <;> rfl

private theorem flowTableWrite (words : FlowTableWords) (port : FlowTablePort) (data : List RouteFlowTableSymbol) :
    Function.update (flowTableTapes words) (flowTableSlot port) data =
      flowTableTapes (flowTablePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem flowTableGetPut (words : FlowTableWords) (port read : FlowTablePort) (data : List RouteFlowTableSymbol) :
    flowTableGet (flowTablePut words port data) read = if read = port then data else flowTableGet words read := by
  cases port <;> cases read <;> rfl

private theorem flowTablePutPut (words : FlowTableWords) (port : FlowTablePort)
    (first second : List RouteFlowTableSymbol) :
    flowTablePut (flowTablePut words port first) port second = flowTablePut words port second := by
  cases port <;> rfl

private theorem flowTableWordsEq {a b : FlowTableWords} (equal : ∀ port, flowTableGet a port = flowTableGet b port) :
    a = b :=
  FlowTableWords.ext (equal .live) (equal .cursor) (equal .path) (equal .spare) (equal .flow) (equal .metadata)
    (equal .source) (equal .destination) (equal .keys) (equal .output)

private def flowTablePrepend (ports : List FlowTablePort) (data : List RouteFlowTableSymbol)
    (words : FlowTableWords) : FlowTableWords :=
  ports.foldl (fun ws port => flowTablePut ws port (data++flowTableGet ws port)) words

private theorem flowTablePrependRead (ports : List FlowTablePort) (unique : ports.Nodup)
    (data : List RouteFlowTableSymbol) (words : FlowTableWords) (port : FlowTablePort) :
    flowTableGet (flowTablePrepend ports data words) port =
      if port ∈ ports then data++flowTableGet words port else flowTableGet words port := by
  induction ports generalizing words with
  | nil => simp [flowTablePrepend]
  | cons first rest ih =>
    let next := flowTablePut words first (data++flowTableGet words first)
    have separate := List.nodup_cons.mp unique
    change flowTableGet (flowTablePrepend rest data next) port =
      if port ∈ first::rest then data++flowTableGet words port else flowTableGet words port
    rw [ih separate.2,flowTableGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem flowTablePrependEmpty (ports : List FlowTablePort) (unique : ports.Nodup) (words : FlowTableWords) :
    flowTablePrepend ports [] words = words := by
  apply flowTableWordsEq
  intro port
  simp only [flowTablePrependRead ports unique,List.nil_append,ite_self]

private theorem flowTablePrependAppend (ports : List FlowTablePort) (unique : ports.Nodup)
    (first second : List RouteFlowTableSymbol) (words : FlowTableWords) :
    flowTablePrepend ports first (flowTablePrepend ports second words) = flowTablePrepend ports (first++second) words := by
  apply flowTableWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [flowTablePrependRead ports unique,present,List.append_assoc]

private theorem flowTablePrependWrite (ports : List FlowTablePort) (unique : ports.Nodup)
    (part : FlowTablePort) (apart : part ∉ ports) (prefixWord data : List RouteFlowTableSymbol) (words : FlowTableWords) :
    flowTablePrepend ports prefixWord (flowTablePut words part data) =
      flowTablePut (flowTablePrepend ports prefixWord words) part data := by
  apply flowTableWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [flowTablePrependRead ports unique,flowTableGetPut,apart]
  · simp [flowTablePrependRead ports unique,flowTableGetPut,same]

private theorem flowTableKeepStepAux (ports : List FlowTablePort) (symbol : RouteFlowTableSymbol)
    (rest : FlowTableCode) (words : FlowTableWords) :
    TM2.stepAux (flowTableKeep ports rest)
        (some symbol,FlowTableChild.initialState)
        (flowTableTapes words) =
      TM2.stepAux rest
        (some symbol,FlowTableChild.initialState)
        (flowTableTapes (flowTablePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (flowTableKeep ports rest) _ (Function.update (flowTableTapes words) (flowTableSlot port)
        (symbol::flowTableTapes words (flowTableSlot port))) = _
    rw [flowTableRead,flowTableWrite]
    exact ih _

private theorem flowTableMoveUnique (part : FlowTableMove) : (flowTableMoveTo part).Nodup := by
  cases part <;> decide

private theorem flowTableMoveApart (part : FlowTableMove) : flowTableMoveFrom part ∉ flowTableMoveTo part := by
  cases part <;> decide

private def flowTableFinalWords (part : FlowTableMove) (words : FlowTableWords) : FlowTableWords :=
  (flowTableMovePrefix part).elim words (fun symbol => {words with live := symbol::words.live})

private theorem flowTableMoveOne (part : FlowTableMove) (symbol : RouteFlowTableSymbol) (tail : List RouteFlowTableSymbol)
    (words : FlowTableWords) :
    steinerUnaryRouteFlowTableMachine.step
      (flowTableCfg (some (.move part)) (flowTablePut words (flowTableMoveFrom part) (symbol::tail))) =
      some (flowTableCfg (some (.move part))
        (flowTablePut (flowTablePrepend (flowTableMoveTo part) [symbol] words) (flowTableMoveFrom part) tail)) := by
  change some (TM2.stepAux (flowTableProgram (.move part)) flowTableInitial
    (flowTableTapes (flowTablePut words (flowTableMoveFrom part) (symbol::tail)))) = _
  simp only [flowTableProgram,flowTablePop,TM2.stepAux,flowTableRead,flowTableGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,flowTableWrite,flowTablePutPut]
  rw [flowTableKeepStepAux,flowTablePrependWrite _ (flowTableMoveUnique part) _ (flowTableMoveApart part)]
  rfl

private theorem flowTableMoveLast (part : FlowTableMove) (words : FlowTableWords) :
    steinerUnaryRouteFlowTableMachine.step
      (flowTableCfg (some (.move part)) (flowTablePut words (flowTableMoveFrom part) [])) =
      some (flowTableCfg (flowTableMoveNext part) (flowTableFinalWords part (flowTablePut words (flowTableMoveFrom part) []))) := by
  change some (TM2.stepAux (flowTableProgram (.move part)) flowTableInitial
    (flowTableTapes (flowTablePut words (flowTableMoveFrom part) []))) = _
  simp only [flowTableProgram,flowTablePop,TM2.stepAux,flowTableRead,flowTableGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,flowTableWrite,flowTablePutPut]
  unfold flowTableMoveEnd flowTableFinalWords
  cases output : flowTableMovePrefix part with
  | none => cases flowTableMoveNext part <;> rfl
  | some symbol =>
    change some (TM2.stepAux ((flowTableMoveNext part).elim flowTableStop flowTableNext) _ (Function.update _ _ _)) = _
    rw [flowTableWrite]
    cases flowTableMoveNext part <;> rfl

private def flowTableMove (part : FlowTableMove) (source : List RouteFlowTableSymbol) (words : FlowTableWords) :
    FlowTableRun (flowTableCfg (some (.move part)) (flowTablePut words (flowTableMoveFrom part) source))
      (flowTableCfg (flowTableMoveNext part) (flowTableFinalWords part (flowTablePut
        (flowTablePrepend (flowTableMoveTo part) source.reverse words) (flowTableMoveFrom part) []))) (source.length+1) := by
  induction source generalizing words with
  | nil =>
    rw [List.reverse_nil,flowTablePrependEmpty _ (flowTableMoveUnique part)]
    exact flowTableOne (flowTableMoveLast part words)
  | cons symbol source ih =>
    have first := flowTableOne (flowTableMoveOne part symbol source words)
    have all := flowTableThen first (ih (flowTablePrepend (flowTableMoveTo part) [symbol] words))
    rw [flowTablePrependAppend _ (flowTableMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem flowTableFieldUnique (field : FlowTableField) : (flowTableFieldPorts field).Nodup := by
  cases field <;> decide

private theorem flowTableFieldApart (field : FlowTableField) : FlowTablePort.cursor ∉ flowTableFieldPorts field := by
  cases field <;> decide

private theorem flowTableEndUnique (field : FlowTableField) : (flowTableEndPorts field).Nodup := by
  cases field <;> decide

private theorem flowTableEndApart (field : FlowTableField) : FlowTablePort.cursor ∉ flowTableEndPorts field := by
  cases field <;> decide

private theorem flowTableReadMore (field : FlowTableField) (symbol : RouteFlowTableSymbol) (word : List RouteFlowTableSymbol)
    (words : FlowTableWords) (ordinary : symbol ≠ flowTableFieldMark field) :
    steinerUnaryRouteFlowTableMachine.step (flowTableCfg (some (.read field)) {words with cursor := symbol::word}) =
      some (flowTableCfg (some (.read field))
        (flowTablePut (flowTablePrepend (flowTableFieldPorts field) [symbol] words) .cursor word)) := by
  change some (TM2.stepAux (flowTableProgram (.read field)) flowTableInitial
    (flowTableTapes (flowTablePut words .cursor (symbol::word)))) = _
  simp only [flowTableProgram,flowTablePop,TM2.stepAux,flowTableRead,flowTableGetPut,ite_true,List.head?_cons,
    List.tail_cons,Option.some.injEq,decide_eq_false ordinary,Bool.cond_false,flowTableWrite,flowTablePutPut]
  rw [flowTableKeepStepAux,flowTablePrependWrite _ (flowTableFieldUnique field) _ (flowTableFieldApart field)]
  rfl

private theorem flowTableReadLast (field : FlowTableField) (word : List RouteFlowTableSymbol) (words : FlowTableWords) :
    let mark := flowTableFieldMark field
    steinerUnaryRouteFlowTableMachine.step (flowTableCfg (some (.read field)) {words with cursor := mark::word}) =
      some (flowTableCfg (some (flowTableNextField field))
        (flowTablePut (flowTablePrepend (flowTableEndPorts field) [mark] words) .cursor word)) := by
  change some (TM2.stepAux (flowTableProgram (.read field)) flowTableInitial
    (flowTableTapes (flowTablePut words .cursor (flowTableFieldMark field::word)))) = _
  simp only [flowTableProgram,flowTablePop,TM2.stepAux,flowTableRead,flowTableGetPut,ite_true,List.head?_cons,List.tail_cons,
    decide_true,Bool.cond_true,flowTableWrite,flowTablePutPut]
  rw [flowTableKeepStepAux,flowTablePrependWrite _ (flowTableEndUnique field) _ (flowTableEndApart field)]
  rfl

private def flowTableReadField (field : FlowTableField) (items : List RouteFlowTableSymbol)
    (gap : flowTableFieldMark field ∉ items) (word : List RouteFlowTableSymbol) (words : FlowTableWords) :
    FlowTableRun (flowTableCfg (some (.read field)) {words with cursor := items++flowTableFieldMark field::word})
      (flowTableCfg (some (flowTableNextField field)) (flowTablePut
        (flowTablePrepend (flowTableEndPorts field) [flowTableFieldMark field]
          (flowTablePrepend (flowTableFieldPorts field) items.reverse words)) .cursor word)) (items.length+1) := by
  induction items generalizing words with
  | nil =>
    simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,flowTablePrependEmpty _ (flowTableFieldUnique field)] using
      flowTableOne (flowTableReadLast field word words)
  | cons first items ih =>
    have different : first ≠ flowTableFieldMark field := fun same => gap (same ▸ List.mem_cons_self)
    have remainder : flowTableFieldMark field ∉ items := fun inside => gap (List.mem_cons_of_mem _ inside)
    have start := flowTableOne (flowTableReadMore field first (items++flowTableFieldMark field::word) words different)
    have tail := ih remainder (flowTablePrepend (flowTableFieldPorts field) [first] words)
    have all := flowTableThen start tail
    rw [flowTablePrependAppend _ (flowTableFieldUnique field)] at all
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem flowTableChoose (words : FlowTableWords) :
    steinerUnaryRouteFlowTableMachine.step (flowTableCfg (some .choose) words) =
      some (flowTableCfg (some (if words.cursor.isEmpty then .move .clearPath else .read .flow)) words) := by
  change some (TM2.stepAux (flowTableProgram .choose) flowTableInitial (flowTableTapes words)) = _
  simp only [flowTableProgram,TM2.stepAux,flowTableRead,flowTableGet]
  cases words.cursor <;> rfl

private theorem flowTableInit (word : List RouteFlowTableSymbol) :
    initList steinerUnaryRouteFlowTableMachine word = flowTableCfg (some (.read .path)) {cursor := word} := by
  apply congrArg (fun stk : Fin 20 → List RouteFlowTableSymbol =>
    (⟨some (.read .path),flowTableInitial,stk⟩ : steinerUnaryRouteFlowTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem flowTableHalt (word : List RouteFlowTableSymbol) :
    haltList steinerUnaryRouteFlowTableMachine word = flowTableCfg none {live := word} := by
  apply congrArg (fun stk : Fin 20 → List RouteFlowTableSymbol =>
    (⟨none,flowTableInitial,stk⟩ : steinerUnaryRouteFlowTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def flowTablePassive (words : FlowTableWords) : FlowTableWords := {words with live := []}

private noncomputable def flowTableMounted (words : FlowTableWords) (c : FlowTableChild.Cfg) :
    steinerUnaryRouteFlowTableMachine.Cfg :=
  StackIndexEmbedding.configuration flowTableSlots (flowTableTapes (flowTablePassive words))
    (flowTableTag.returningConfiguration (.move .collectFlow) c)

private theorem flowTableMountedStep (words : FlowTableWords) {a b : FlowTableChild.Cfg}
    (step : FlowTableChild.step a = some b) :
    steinerUnaryRouteFlowTableMachine.step (flowTableMounted words a) = some (flowTableMounted words b) := by
  have tagged := flowTableTag.step_embedded_return (.move .collectFlow) (base := FlowTableChild.m)
    (host := flowTableChildCode) (fun _ => rfl) step
  have lifted := StackIndexEmbedding.step_on flowTableSlots (base := flowTableChildCode)
    (flowTableTapes (flowTablePassive words)) (flowTableTag.returningConfiguration (.move .collectFlow) a)
  rw [tagged] at lifted
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact lifted

private theorem flowTableMountedTapes (word : List RouteFlowTableSymbol) (words : FlowTableWords)
    (active : Fin 11 → List RouteFlowTableSymbol) (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt flowTableSlots active (flowTableTapes (flowTablePassive words)) =
      flowTableTapes {words with live := word} := by
  change _ = flowTableTapes (flowTablePut (flowTablePassive words) .live word)
  rw [← flowTableWrite,← show flowTableSlots 0 = flowTableSlot .live from rfl]
  funext i
  by_cases used : ∃ j, flowTableSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases zero : j = 0
    · subst j; simp
    · rw [Function.update_of_ne (flowTableSlots.injective.ne zero),ite_eq_right zero]
      fin_cases j <;> rfl
  · have outside : ∀ j, flowTableSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside 0).symm]

private theorem flowTableMountedInit (word : List (Option Bool)) (words : FlowTableWords) :
    flowTableMounted words (initList FlowTableChild word) =
      flowTableCfg (some flowTableUpdateStart) {words with live := word.map steinerGraphSeedWordSymbol} := by
  apply congrArg (fun stk : Fin 20 → List RouteFlowTableSymbol =>
    (⟨some flowTableUpdateStart,flowTableInitial,stk⟩ : steinerUnaryRouteFlowTableMachine.Cfg))
  apply flowTableMountedTapes
  intro i
  change ((initList FlowTableChild word).stk i).map steinerGraphSeedWordSymbol = _
  fin_cases i <;> rfl

private theorem flowTableMountedHalt (word : List (Option Bool)) (words : FlowTableWords) :
    flowTableMounted words (haltList FlowTableChild word) =
      flowTableCfg (some (.move .collectFlow)) {words with live := word.map steinerGraphSeedWordSymbol} := by
  apply congrArg (fun stk : Fin 20 → List RouteFlowTableSymbol =>
    (⟨some (.move .collectFlow),flowTableInitial,stk⟩ : steinerUnaryRouteFlowTableMachine.Cfg))
  apply flowTableMountedTapes
  intro i
  change ((haltList FlowTableChild word).stk i).map steinerGraphSeedWordSymbol = _
  fin_cases i <;> rfl

private noncomputable def flowTableChildRun (words : FlowTableWords)
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime FlowTableChild input (some output) time) :
    FlowTableRun (flowTableCfg (some flowTableUpdateStart) {words with live := input.map steinerGraphSeedWordSymbol})
      (flowTableCfg (some (.move .collectFlow)) {words with live := output.map steinerGraphSeedWordSymbol}) time := by
  have trace := iterate_map_some (base := FlowTableChild.step) (flowTableMounted words)
    (fun step => flowTableMountedStep words step) run.steps run.evals_in_steps
  change _ = some (flowTableMounted words (haltList FlowTableChild output)) at trace
  rw [flowTableMountedInit,flowTableMountedHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private def flowTableReady (path cursor output : List RouteFlowTableSymbol) : FlowTableWords :=
  {cursor := cursor,path := path.reverse,output := output}

private def flowTableMetadata (capacity : List Bool) : List RouteFlowTableSymbol :=
  routeFlowTableFieldEnd::(routeFlowTableCapacity capacity++[routeFlowTableCellEnd])

private theorem flowTableCell_split {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) :
    routeFlowTableCell row = routeFlowTableSigned row.flow++flowTableMetadata row.capacity++
      (routeFlowTableField row.arc.1.val++routeFlowTableField row.arc.2.val) := by
  simp only [routeFlowTableCell,flowTableMetadata,List.append_assoc,List.cons_append,List.nil_append]

private theorem flowTableSignedGap (flow : BinarySignedWord) :
    routeFlowTableFieldEnd ∉ routeFlowTableSigned flow := by
  simp [routeFlowTableSigned,encodeSteinerBinarySignedShiftWord,routeFlowTableFieldEnd,steinerGraphSeedWordSymbol]

private theorem flowTableCapacityGap (bits : List Bool) : routeFlowTableCellEnd ∉ routeFlowTableCapacity bits := by
  simp [routeFlowTableCapacity,routeFlowTableCellEnd,steinerGraphSeedWordSymbol]

private theorem flowTablePathGap {n : ℕ} (path : List (Fin n × Fin n)) :
    routeFlowTablePathEnd ∉ routeFlowTablePathWord path := by
  simp [routeFlowTablePathWord,routeFlowTablePathEnd,steinerSeedIndexFieldEnd,steinerGraphSeedWordSymbol]

private theorem flowTableVertexGap (vertex : ℕ) :
    routeFlowTableFieldEnd ∉ List.replicate vertex routeFlowTableTally := by
  simp [routeFlowTableFieldEnd,routeFlowTableTally,steinerGraphSeedWordSymbol]

private theorem flowTableFieldPrepend (vertex : ℕ) (word : List RouteFlowTableSymbol) :
    List.replicate vertex routeFlowTableTally++routeFlowTableFieldEnd::word = routeFlowTableField vertex++word := by
  simp only [routeFlowTableField,List.append_assoc,List.singleton_append]

private theorem flowTableFieldReverse (vertex : ℕ) :
    (routeFlowTableField vertex).reverse = [routeFlowTableFieldEnd]++(List.replicate vertex routeFlowTableTally).reverse := by
  simp only [routeFlowTableField,List.reverse_append,List.reverse_singleton]

private theorem flowTableFieldLength (vertex : ℕ) : (routeFlowTableField vertex).length = vertex+1 := by
  simp only [routeFlowTableField,List.length_append,List.length_replicate,List.length_singleton]

private def flowTableParseRow {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n))
    (path cursor output : List RouteFlowTableSymbol) :
    FlowTableRun (flowTableCfg (some (.read .flow)) (flowTableReady path (routeFlowTableCell row++cursor) output))
      (flowTableCfg (some (.move .feedFlow))
        {flowTableReady path cursor output with
          flow := (routeFlowTableSigned row.flow).reverse
          metadata := (flowTableMetadata row.capacity).reverse
          source := (routeFlowTableField row.arc.1.val).reverse
          destination := (routeFlowTableField row.arc.2.val).reverse})
      (routeFlowTableCell row).length := by
  let W := flowTableReady path cursor output
  let F := routeFlowTableSigned row.flow
  let C := routeFlowTableCapacity row.capacity
  let U := routeFlowTableField row.arc.1.val
  let V := routeFlowTableField row.arc.2.val
  let M := flowTableMetadata row.capacity
  have sign := flowTableReadField .flow F (flowTableSignedGap row.flow) (C++routeFlowTableCellEnd::(U++(V++cursor))) W
  have capacity := flowTableReadField .capacity C (flowTableCapacityGap row.capacity) (U++(V++cursor))
    {W with flow := F.reverse,metadata := [routeFlowTableFieldEnd]}
  have source := flowTableReadField .source (List.replicate row.arc.1.val routeFlowTableTally) (flowTableVertexGap row.arc.1.val)
    (V++cursor) {W with flow := F.reverse,metadata := M.reverse}
  have destination := flowTableReadField .destination (List.replicate row.arc.2.val routeFlowTableTally)
    (flowTableVertexGap row.arc.2.val) cursor {W with flow := F.reverse,metadata := M.reverse,source := U.reverse}
  simp only [W,flowTableReady,flowTableFieldMark,flowTableFieldPorts,flowTableEndPorts,flowTableNextField,
    flowTablePut,flowTableGet,flowTablePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,flowTableFieldPrepend,
    ← flowTableFieldReverse,List.length_replicate] at sign capacity source destination
  have metadataShape : [routeFlowTableCellEnd]++(C.reverse++[routeFlowTableFieldEnd]) = M.reverse := by
    change [routeFlowTableCellEnd]++(C.reverse++[routeFlowTableFieldEnd]) =
      (routeFlowTableFieldEnd::(C++[routeFlowTableCellEnd])).reverse
    simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.nil_append,List.append_assoc]
  rw [metadataShape] at capacity
  have all := flowTableThen (flowTableThen (flowTableThen sign capacity) source) destination
  simp only [routeFlowTableCell,List.cons_append,List.append_assoc]
  apply flowTableWithin all
  change F.length+1+(C.length+1)+(row.arc.1.val+1)+(row.arc.2.val+1) ≤
    (F++routeFlowTableFieldEnd::(C++routeFlowTableCellEnd::(U++V))).length
  simp only [List.length_append,List.length_cons,U,V,flowTableFieldLength]
  omega

private def flowTableFeedRow (path flow metadata source destination cursor output : List RouteFlowTableSymbol) :
    FlowTableRun (flowTableCfg (some (.move .feedFlow)) {flowTableReady path cursor output with
        flow := flow.reverse,metadata := metadata.reverse,source := source.reverse,destination := destination.reverse})
      (flowTableCfg (some flowTableUpdateStart) {flowTableReady path cursor output with
        live := source++(destination++(path++steinerGraphSeedWordSymbol (some false)::flow))
        metadata := metadata.reverse,keys := source++destination})
      (flow.length+2*path.length+source.length+destination.length+5) := by
  let W := flowTableReady path cursor output
  let mark := steinerGraphSeedWordSymbol (some false)
  let A : FlowTableWords := {W with metadata := metadata.reverse,source := source.reverse,destination := destination.reverse}
  have flowStep := flowTableMove .feedFlow flow.reverse A
  have copy := flowTableMove .copyPath path.reverse {A with live := mark::flow}
  have restore := flowTableMove .restorePath path {A with live := path++mark::flow,path := []}
  have dest := flowTableMove .feedDestination destination.reverse {A with live := path++mark::flow,source := source.reverse}
  have src := flowTableMove .feedSource source.reverse
    {W with live := destination++(path++mark::flow),metadata := metadata.reverse,keys := destination}
  simp only [W,A,mark,flowTableReady,flowTableMoveFrom,flowTableMoveTo,flowTableMoveNext,flowTableMovePrefix,
    flowTableFinalWords,Option.elim_none,Option.elim_some,flowTablePut,flowTableGet,flowTablePrepend,List.foldl_cons,
    List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at flowStep copy restore dest src
  apply flowTableWithin (flowTableThen (flowTableThen (flowTableThen (flowTableThen flowStep copy) restore) dest) src)
  omega

private def flowTableReturnRow (path newFlow metadata keys cursor output : List RouteFlowTableSymbol) :
    FlowTableRun (flowTableCfg (some (.move .collectFlow)) {flowTableReady path cursor output with
        live := newFlow,metadata := metadata.reverse,keys := keys})
      (flowTableCfg (some .choose) (flowTableReady path cursor ((newFlow++metadata++keys).reverse++output)))
      (newFlow.length+2*metadata.length+keys.length+4) := by
  let W := flowTableReady path cursor output
  have flow := flowTableMove .collectFlow newFlow {W with metadata := metadata.reverse,keys := keys}
  have restore := flowTableMove .restoreMetadata metadata.reverse {W with keys := keys,output := newFlow.reverse++output}
  have keep := flowTableMove .collectMetadata metadata {W with keys := keys,output := newFlow.reverse++output}
  have replay := flowTableMove .collectKeys keys {W with output := metadata.reverse++(newFlow.reverse++output)}
  simp only [W,flowTableReady,flowTableMoveFrom,flowTableMoveTo,flowTableMoveNext,flowTableMovePrefix,flowTableFinalWords,
    Option.elim_none,flowTablePut,flowTableGet,flowTablePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse] at flow restore keep replay
  simp only [flowTableReady,List.reverse_append,List.append_assoc]
  apply flowTableWithin (flowTableThen (flowTableThen (flowTableThen flow restore) keep) replay)
  omega

private theorem flowTableChildFrame {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) (path : List (Fin n × Fin n)) :
    (encodeSteinerUnaryRouteFlowCell (steinerUnaryArcValues row.arc) (path.map steinerUnaryArcValues) row.flow).map
      steinerGraphSeedWordSymbol =
    routeFlowTableField row.arc.1.val++(routeFlowTableField row.arc.2.val++
      (routeFlowTablePathWord path++steinerGraphSeedWordSymbol (some false)::routeFlowTableSigned row.flow)) := by
  change (encodeSteinerUnaryArcQuery ((row.arc.1.val,row.arc.2.val),path.map steinerUnaryArcValues)++
    some false::encodeSteinerBinarySignedShiftWord row.flow).map steinerGraphSeedWordSymbol = _
  simp only [encodeSteinerUnaryArcQuery,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
    routeFlowTableField,routeFlowTablePathWord,routeFlowTableSigned,routeFlowTableTally,routeFlowTableFieldEnd,
    List.append_assoc,List.cons_append,List.nil_append]

private theorem flowTableNewWordFits {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) (path : List (Fin n × Fin n)) :
    (routeFlowTableSigned (routeFlowTableUpdateCell path row).flow).length ≤ (routeFlowTableSigned row.flow).length+1 := by
  simpa only [routeFlowTableUpdateCell,routeFlowTableSigned,List.length_map,steinerUnaryRouteFlowCellAnswer] using
    steinerUnaryRouteFlowCellAnswer_length_le (steinerUnaryArcValues row.arc) (path.map steinerUnaryArcValues) row.flow

private theorem flowTableUpdatedCellFits {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n))
    (path : List (Fin n × Fin n)) :
    (routeFlowTableCell (routeFlowTableUpdateCell path row)).length ≤ (routeFlowTableCell row).length+1 := by
  have fits := flowTableNewWordFits row path
  rw [flowTableCell_split,flowTableCell_split]
  simp only [List.length_append]
  change (routeFlowTableSigned (routeFlowTableUpdateCell path row).flow).length+(flowTableMetadata row.capacity).length+
    ((routeFlowTableField row.arc.1.val).length+(routeFlowTableField row.arc.2.val).length) ≤
    (routeFlowTableSigned row.flow).length+(flowTableMetadata row.capacity).length+
      ((routeFlowTableField row.arc.1.val).length+(routeFlowTableField row.arc.2.val).length)+1
  omega

private noncomputable def flowTableRowRun {n : ℕ} (row : BinaryCapacityFlowRow (Fin n × Fin n)) (path : List (Fin n × Fin n))
    (cursor output : List RouteFlowTableSymbol) (X : ℕ)
    (fits : (routeFlowTableCell row).length+(routeFlowTablePathWord path).length ≤ X) :
    FlowTableRun (flowTableCfg (some .choose) (flowTableReady (routeFlowTablePathWord path) (routeFlowTableCell row++cursor) output))
      (flowTableCfg (some .choose) (flowTableReady (routeFlowTablePathWord path) cursor
        ((routeFlowTableCell (routeFlowTableUpdateCell path row)).reverse++output))) (12*X+32) := by
  let P := routeFlowTablePathWord path
  let F := routeFlowTableSigned row.flow
  let M := flowTableMetadata row.capacity
  let U := routeFlowTableField row.arc.1.val
  let V := routeFlowTableField row.arc.2.val
  let W := flowTableReady P cursor output
  let changed := routeFlowTableUpdateCell path row
  let R := routeFlowTableSigned changed.flow
  have start := flowTableOne (flowTableChoose (flowTableReady P (routeFlowTableCell row++cursor) output))
  have occupied : (routeFlowTableCell row++cursor).isEmpty = false := by
    change ((F++routeFlowTableFieldEnd::(routeFlowTableCapacity row.capacity++routeFlowTableCellEnd::(U++V)))++cursor).isEmpty = false
    cases F <;> rfl
  change FlowTableRun _ (flowTableCfg (some (if (routeFlowTableCell row++cursor).isEmpty then .move .clearPath else .read .flow))
    (flowTableReady P (routeFlowTableCell row++cursor) output)) 1 at start
  rw [occupied] at start
  simp only [Bool.false_eq_true,ite_false] at start
  have parse := flowTableParseRow row P cursor output
  have feed := flowTableFeedRow P F M U V cursor output
  have child := flowTableChildRun {W with metadata := M.reverse,keys := U++V}
    (steinerUnaryRouteFlowCellMachine_run (steinerUnaryArcValues row.arc) (path.map steinerUnaryArcValues) row.flow)
  rw [flowTableChildFrame] at child
  have result := flowTableReturnRow P R M (U++V) cursor output
  have sameCell : R++M++(U++V) = routeFlowTableCell changed := (flowTableCell_split changed).symm
  rw [sameCell] at result
  have all := flowTableThen (flowTableThen (flowTableThen (flowTableThen start parse) feed) child) result
  have inputLength := congrArg List.length (flowTableChildFrame row path)
  simp only [List.length_map,List.length_append,List.length_cons] at inputLength
  change (encodeSteinerUnaryRouteFlowCell (steinerUnaryArcValues row.arc) (path.map steinerUnaryArcValues) row.flow).length =
    U.length+(V.length+(P.length+(F.length+1))) at inputLength
  have rowLength : (routeFlowTableCell row).length = F.length+M.length+(U.length+V.length) := by
    simp only [flowTableCell_split,List.length_append,F,M,U,V]
  have wordFits : R.length ≤ F.length+1 := flowTableNewWordFits row path
  apply flowTableWithin all
  change (routeFlowTableCell row).length+P.length ≤ X at fits
  rw [inputLength,rowLength,List.length_append]
  omega

private def flowTablePrepare {n : ℕ} (path : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    FlowTableRun (initList steinerUnaryRouteFlowTableMachine (encodeSteinerUnaryRouteFlowTable path rows))
      (flowTableCfg (some .choose) (flowTableReady (routeFlowTablePathWord path) (rows.flatMap routeFlowTableCell)
        (routeFlowTableField n).reverse)) ((routeFlowTablePathWord path).length+(routeFlowTableField n).length+1) := by
  let P := routeFlowTablePathWord path
  let H := routeFlowTableField n
  let F := rows.flatMap routeFlowTableCell
  have keys := flowTableReadField .path P (flowTablePathGap path) (H++F) {}
  have header := flowTableReadField .header (List.replicate n routeFlowTableTally) (flowTableVertexGap n) F {path := P.reverse}
  simp only [flowTableNextField,flowTableFieldMark,flowTableEndPorts,flowTableFieldPorts,flowTablePut,flowTableGet,
    flowTablePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,flowTableFieldPrepend,List.length_replicate] at keys header
  have written : [routeFlowTableFieldEnd]++(List.replicate n routeFlowTableTally).reverse = H.reverse :=
    (flowTableFieldReverse n).symm
  rw [written] at header
  have all := flowTableThen keys header
  have input : encodeSteinerUnaryRouteFlowTable path rows = P++routeFlowTablePathEnd::(H++F) := by
    rw [encodeSteinerUnaryRouteFlowTable,routeFlowTableFields]
  change FlowTableRun (initList steinerUnaryRouteFlowTableMachine (encodeSteinerUnaryRouteFlowTable path rows))
    (flowTableCfg (some .choose) (flowTableReady P F H.reverse)) (P.length+H.length+1)
  rw [input,flowTableInit]
  apply flowTableWithin all
  rw [show H.length = n+1 from flowTableFieldLength n]
  omega

private noncomputable def flowTableLoop {n : ℕ} (path : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n)))
    (output : List RouteFlowTableSymbol) (X : ℕ)
    (fits : ∀ row ∈ rows, (routeFlowTableCell row).length+(routeFlowTablePathWord path).length ≤ X) :
    FlowTableRun (flowTableCfg (some .choose) (flowTableReady (routeFlowTablePathWord path) (rows.flatMap routeFlowTableCell) output))
      (flowTableCfg (some (.move .clearPath)) (flowTableReady (routeFlowTablePathWord path) []
        (((steinerSignedFlowTableOnRoute path rows).flatMap routeFlowTableCell).reverse++output)))
      (rows.length*(12*X+32)+1) := by
  induction rows generalizing output with
  | nil =>
    have choice := flowTableChoose (flowTableReady (routeFlowTablePathWord path) [] output)
    simp only [flowTableReady,List.isEmpty_nil,ite_true] at choice
    simpa only [steinerSignedFlowTableOnRoute,List.map_nil,List.flatMap_nil,List.reverse_nil,List.nil_append,
      List.length_nil,Nat.zero_mul,Nat.zero_add,flowTableReady] using flowTableOne choice
  | cons row rows ih =>
    let current := routeFlowTableCell (routeFlowTableUpdateCell path row)
    have first := flowTableRowRun row path (rows.flatMap routeFlowTableCell) output X (fits row List.mem_cons_self)
    have rest := ih (current.reverse++output) (fun later inside => fits later (List.mem_cons_of_mem _ inside))
    have all := flowTableThen first rest
    simp only [steinerSignedFlowTableOnRoute,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc]
    apply flowTableWithin all
    simp only [List.length_cons,Nat.succ_mul]
    omega

private theorem flowTableCellInRows {n : ℕ} {row : BinaryCapacityFlowRow (Fin n × Fin n)}
    {rows : List (BinaryCapacityFlowRow (Fin n × Fin n))} (inside : row ∈ rows) :
    (routeFlowTableCell row).length ≤ (rows.flatMap routeFlowTableCell).length := by
  induction rows with
  | nil => contradiction
  | cons first rows ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp inside with rfl | later
    · omega
    · have limit := ih later
      omega

private theorem flowTableRowCount {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    rows.length ≤ (rows.flatMap routeFlowTableCell).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have positive : 0 < (routeFlowTableCell row).length := by
      simp only [routeFlowTableCell,List.length_append,List.length_cons]
      omega
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem flowTableUpdatedRowsFits {n : ℕ} (path : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    ((steinerSignedFlowTableOnRoute path rows).flatMap routeFlowTableCell).length ≤
      (rows.flatMap routeFlowTableCell).length+rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have one := flowTableUpdatedCellFits row path
    simp only [steinerSignedFlowTableOnRoute,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

/-- Each flow cell can grow by one high bit and the other fields have their original lengths. -/
theorem steinerUnaryRouteFlowTableAnswer_length_le {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    (steinerUnaryRouteFlowTableAnswer path rows).length ≤ (encodeSteinerUnaryResidualGraph rows).length+rows.length := by
  have fits := flowTableUpdatedRowsFits path rows
  simp only [steinerUnaryRouteFlowTableAnswer,routeFlowTableFields,List.length_append]
  omega

private def flowTableComplete (path word : List RouteFlowTableSymbol) :
    FlowTableRun (flowTableCfg (some (.move .clearPath)) (flowTableReady path [] word.reverse))
      (haltList steinerUnaryRouteFlowTableMachine word) (path.length+word.length+2) := by
  have clear := flowTableMove .clearPath path.reverse {output := word.reverse}
  have replay := flowTableMove .finish word.reverse {}
  simp only [flowTableMoveFrom,flowTableMoveTo,flowTableMoveNext,flowTableMovePrefix,flowTableFinalWords,Option.elim_none,
    flowTablePut,flowTableGet,flowTablePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,
    List.length_reverse] at clear replay
  rw [flowTableHalt]
  apply flowTableWithin (flowTableThen clear replay)
  omega

/-- The scan charges each raw cell, both route copies through the updater,
and the final output, at the original flow-and-route length. -/
def steinerUnaryRouteFlowTableTime (size : ℕ) : ℕ := size*(12*size+32)+4*size+4

/-- Update every original cell, preserving the table's raw grammar and row order. -/
noncomputable def steinerUnaryRouteFlowTableMachine_run {n : ℕ} (path : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    let input := encodeSteinerUnaryRouteFlowTable path rows
    TM2OutputsInTime steinerUnaryRouteFlowTableMachine input (some (steinerUnaryRouteFlowTableAnswer path rows))
      (steinerUnaryRouteFlowTableTime input.length) := by
  let input := encodeSteinerUnaryRouteFlowTable path rows
  let X := input.length
  let P := routeFlowTablePathWord path
  let H := routeFlowTableField n
  let F := rows.flatMap routeFlowTableCell
  let result := steinerUnaryRouteFlowTableAnswer path rows
  have total : X = P.length+1+(H.length+F.length) := by
    simp only [X,input,encodeSteinerUnaryRouteFlowTable,routeFlowTableFields,List.length_append,List.length_cons,P,H,F]
    omega
  have perRow (row : BinaryCapacityFlowRow (Fin n × Fin n)) (present : row ∈ rows) :
      (routeFlowTableCell row).length+P.length ≤ X := by
    have cell := flowTableCellInRows present
    change (routeFlowTableCell row).length ≤ F.length at cell
    omega
  have initial := flowTablePrepare path rows
  have loop := flowTableLoop path rows H.reverse X perRow
  have finish := flowTableComplete P result
  have outShape : result = H++(steinerSignedFlowTableOnRoute path rows).flatMap routeFlowTableCell :=
    routeFlowTableFields (steinerSignedFlowTableOnRoute path rows)
  have outOrder : result.reverse = ((steinerSignedFlowTableOnRoute path rows).flatMap routeFlowTableCell).reverse++H.reverse := by
    rw [outShape,List.reverse_append]
  have done := flowTableThen initial loop
  rw [← outOrder] at done
  have all := flowTableThen done finish
  have counts := flowTableRowCount rows
  change rows.length ≤ F.length at counts
  have countFits : rows.length ≤ X := by omega
  have length := steinerUnaryRouteFlowTableAnswer_length_le path rows
  rw [routeFlowTableFields,List.length_append] at length
  change result.length ≤ H.length+F.length+rows.length at length
  have cycleWork := Nat.mul_le_mul_right (12*X+32) countFits
  change TM2OutputsInTime steinerUnaryRouteFlowTableMachine input (some result) (steinerUnaryRouteFlowTableTime X)
  apply flowTableWithin all
  change P.length+H.length+1+(rows.length*(12*X+32)+1)+(P.length+result.length+2) ≤ X*(12*X+32)+4*X+4
  omega

/-- One native polynomial bounds the complete signed table update in its original frame. -/
noncomputable def steinerUnaryRouteFlowTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (BinaryCapacityFlowRow (Fin n × Fin n)) =>
        encodeSteinerUnaryRouteFlowTable input.2.1 input.2.2)
      id (fun input => steinerUnaryRouteFlowTableAnswer input.2.1 input.2.2) where
  tm := steinerUnaryRouteFlowTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(Polynomial.C 12*Polynomial.X+Polynomial.C 32)+Polynomial.C 4*Polynomial.X+Polynomial.C 4
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryRouteFlowTableTime] using steinerUnaryRouteFlowTableMachine_run input.2.1 input.2.2

/-- The raw flow frame contains at least one symbol for every row occurrence. -/
theorem encodeSteinerUnaryResidualGraph_rows_le {n : ℕ} (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) :
    rows.length ≤ (encodeSteinerUnaryResidualGraph rows).length := by
  rw [routeFlowTableFields,List.length_append]
  exact (flowTableRowCount rows).trans (Nat.le_add_left _ _)

end OnlineReachabilityPreservers
