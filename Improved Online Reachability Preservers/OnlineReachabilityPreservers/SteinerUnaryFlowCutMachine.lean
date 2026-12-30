import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine

/-! Compute the ordered outgoing cut directly from a raw signed flow table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A complete consistently decoded table gives the exact outgoing cut of its residual reachable side. -/
theorem steinerFlowCutArcRows_exact {n : ℕ} (capacity flow : ArcFlow (Fin n))
    (arcs : List (Fin n × Fin n)) (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n)
    (complete : ∀ arc, arc ∈ rows.map BinaryCapacityFlowRow.arc)
    (decoded : ∀ row ∈ rows, (binaryWordValue row.capacity : ℤ) = capacity row.arc ∧ row.flow.value = flow row.arc) :
    (steinerResidualCutArcRows arcs (steinerResidualArcRows rows) source).toFinset =
      outgoingCut arcs.toFinset (residualReach capacity flow source) := by
  rw [steinerResidualCutArcRows_toFinset,steinerResidualArcRows_toFinset capacity flow rows complete decoded]
  rfl

private abbrev FlowCutSymbol := SteinerGraphSeedStartSymbol
private abbrev FlowCutResidual := steinerUnaryResidualGraphMachine
private abbrev FlowCutRows := steinerUnaryCutRowsMachine
private instance : Fintype FlowCutResidual.Λ := FlowCutResidual.ΛFin
private instance : Fintype FlowCutResidual.σ := FlowCutResidual.σFin
private instance : Fintype FlowCutRows.Λ := FlowCutRows.ΛFin
private instance : Fintype FlowCutRows.σ := FlowCutRows.σFin

private def flowCutTally : FlowCutSymbol := steinerGraphSeedWordSymbol (some true)
private def flowCutEnd : FlowCutSymbol := steinerGraphSeedWordSymbol none
private def flowCutDelimiter : FlowCutSymbol := Sum.inl ()
private def flowCutKey (value : ℕ) : List FlowCutSymbol := List.replicate value flowCutTally++[flowCutEnd]

/-- Supply the source key, the separated original arc stream, and the raw signed flow table. -/
def encodeSteinerUnaryFlowCut {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n) : List FlowCutSymbol :=
  flowCutKey source.val++(encodeSteinerUnaryCutRowStream arcs++flowCutDelimiter::encodeSteinerUnaryResidualGraph rows)

def steinerUnaryFlowCutAnswer {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n) : List FlowCutSymbol :=
  steinerUnaryCutRowsAnswer arcs (steinerResidualArcRows rows) source

private inductive FlowCutMove where
  | feedArcs | archiveGraph | feedGraph | feedSource
  deriving DecidableEq

private instance : Fintype FlowCutMove where
  elems := {.feedArcs,.archiveGraph,.feedGraph,.feedSource}
  complete := by intro part; cases part <;> simp

private inductive FlowCutLabel where
  | key | original | move (part : FlowCutMove) | finish
  | residual (label : FlowCutResidual.Λ) | cut (label : FlowCutRows.Λ)
  deriving Fintype

private inductive FlowCutPort where
  | input | answer | cutFrame | source | original | graph
  deriving DecidableEq

private def flowCutSlot : FlowCutPort → Fin 43
  | .input => 3
  | .answer => 0
  | .cutFrame => 34
  | .source => 40
  | .original => 41
  | .graph => 42

private abbrev FlowCutRegister := Option FlowCutSymbol × FlowCutResidual.σ × FlowCutRows.σ
private abbrev FlowCutCode := StackMachineTag.Program (Fin 43) FlowCutSymbol FlowCutLabel FlowCutRegister

private def flowCutInitial : FlowCutRegister := (none,FlowCutResidual.initialState,FlowCutRows.initialState)
private def flowCutNext (label : FlowCutLabel) : FlowCutCode := load (fun _ => flowCutInitial) (goto fun _ => label)
private def flowCutStop : FlowCutCode := load (fun _ => flowCutInitial) halt
private def flowCutPop (port : FlowCutPort) (rest : FlowCutCode) : FlowCutCode :=
  pop (flowCutSlot port) (fun _ word => (word,FlowCutResidual.initialState,FlowCutRows.initialState)) rest

private def flowCutKeep (ports : List FlowCutPort) (rest : FlowCutCode) : FlowCutCode :=
  ports.foldr (fun port code => push (flowCutSlot port) (fun r => r.1.getD flowCutEnd) code) rest

private def flowCutResidualStart : FlowCutLabel := .residual FlowCutResidual.main
private def flowCutRowsStart : FlowCutLabel := .cut FlowCutRows.main

private def flowCutMoveFrom : FlowCutMove → FlowCutPort
  | .feedArcs => .original
  | .archiveGraph => .answer
  | .feedGraph => .graph
  | .feedSource => .source

private def flowCutMoveTo : FlowCutMove → List FlowCutPort
  | .archiveGraph => [.graph]
  | _ => [.cutFrame]

private def flowCutMoveNext : FlowCutMove → Option FlowCutLabel
  | .feedArcs => some (.move .archiveGraph)
  | .archiveGraph => some (.move .feedGraph)
  | .feedGraph => some (.move .feedSource)
  | .feedSource => some flowCutRowsStart

private def flowCutMovePrefix : FlowCutMove → Option (FlowCutPort × FlowCutSymbol)
  | .feedArcs => some (.cutFrame,flowCutDelimiter)
  | _ => none

private def flowCutMoveEnd (part : FlowCutMove) : FlowCutCode :=
  let next := (flowCutMoveNext part).elim flowCutStop flowCutNext
  (flowCutMovePrefix part).elim next (fun (port,symbol) => push (flowCutSlot port) (fun _ => symbol) next)

private def flowCutResidualTag :
    StackMachineTag FlowCutSymbol FlowCutSymbol FlowCutResidual.Λ FlowCutLabel FlowCutResidual.σ FlowCutRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,FlowCutRows.initialState)
  readRegister r := r.2.1
  writeLabel := .residual
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def flowCutRowsTag :
    StackMachineTag FlowCutSymbol FlowCutSymbol FlowCutRows.Λ FlowCutLabel FlowCutRows.σ FlowCutRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,FlowCutResidual.initialState,r)
  readRegister r := r.2.2
  writeLabel := .cut
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def flowCutSlots {k : ℕ} (upper : k ≤ 43) : Fin k ↪ Fin 43 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 43 → ℕ) same)

private def flowCutResidualSlots : Fin 6 ↪ Fin 43 := flowCutSlots (by decide)
private def flowCutRowsSlots : Fin 40 ↪ Fin 43 := flowCutSlots (by decide)

private def flowCutResidualCode : FlowCutLabel →
    StackMachineTag.Program (Fin 6) FlowCutSymbol FlowCutLabel FlowCutRegister
  | .residual label => flowCutResidualTag.returningStatement (.move .feedArcs) (FlowCutResidual.m label)
  | _ => halt

private def flowCutRowsCode : FlowCutLabel →
    StackMachineTag.Program (Fin 40) FlowCutSymbol FlowCutLabel FlowCutRegister
  | .cut label => flowCutRowsTag.returningStatement .finish (FlowCutRows.m label)
  | _ => halt

private def flowCutProgram : FlowCutLabel → FlowCutCode
  | .key => flowCutPop .input <| flowCutKeep [.source] <|
      branch (fun r => decide (r.1 = some flowCutEnd)) (flowCutNext .original) (flowCutNext .key)
  | .original => flowCutPop .input <|
      branch (fun r => decide (r.1 = some flowCutDelimiter)) (flowCutNext flowCutResidualStart)
        (flowCutKeep [.original] (flowCutNext .original))
  | .move part => flowCutPop (flowCutMoveFrom part) <|
      branch (fun r => r.1.isSome) (flowCutKeep (flowCutMoveTo part) (flowCutNext (.move part))) (flowCutMoveEnd part)
  | .residual label => StackIndexEmbedding.statement flowCutResidualSlots (flowCutResidualCode (.residual label))
  | .cut label => StackIndexEmbedding.statement flowCutRowsSlots (flowCutRowsCode (.cut label))
  | .finish => flowCutStop

/-- Derive the residual graph from the signed flow words and scan the original arcs. -/
abbrev steinerUnaryFlowCutMachine : FinTM2 where
  K := Fin 43
  k₀ := 3
  k₁ := 0
  Γ _ := FlowCutSymbol
  Λ := FlowCutLabel
  main := .key
  σ := FlowCutRegister
  initialState := flowCutInitial
  m := flowCutProgram

@[ext]
private structure FlowCutWords where
  input : List FlowCutSymbol := []
  answer : List FlowCutSymbol := []
  cutFrame : List FlowCutSymbol := []
  source : List FlowCutSymbol := []
  original : List FlowCutSymbol := []
  graph : List FlowCutSymbol := []

private def flowCutGet (words : FlowCutWords) : FlowCutPort → List FlowCutSymbol
  | .input => words.input
  | .answer => words.answer
  | .cutFrame => words.cutFrame
  | .source => words.source
  | .original => words.original
  | .graph => words.graph

private def flowCutPut (words : FlowCutWords) (port : FlowCutPort) (word : List FlowCutSymbol) : FlowCutWords :=
  match port with
  | .input => {words with input := word}
  | .answer => {words with answer := word}
  | .cutFrame => {words with cutFrame := word}
  | .source => {words with source := word}
  | .original => {words with original := word}
  | .graph => {words with graph := word}

private def flowCutTapes (words : FlowCutWords) (i : Fin 43) : List FlowCutSymbol :=
  if i = 3 then words.input else if i = 0 then words.answer else if i = 34 then words.cutFrame
  else if i = 40 then words.source else if i = 41 then words.original else if i = 42 then words.graph else []

private def flowCutCfg (label : Option FlowCutLabel) (words : FlowCutWords) : steinerUnaryFlowCutMachine.Cfg :=
  ⟨label,flowCutInitial,flowCutTapes words⟩

private abbrev FlowCutRun (a b : steinerUnaryFlowCutMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryFlowCutMachine.step a (some b) time

private def flowCutOne {a b : steinerUnaryFlowCutMachine.Cfg}
    (step : steinerUnaryFlowCutMachine.step a = some b) : FlowCutRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def flowCutThen {a b c : steinerUnaryFlowCutMachine.Cfg} {x y : ℕ}
    (first : FlowCutRun a b x) (second : FlowCutRun b c y) : FlowCutRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def flowCutWithin {a b : steinerUnaryFlowCutMachine.Cfg} {x y : ℕ}
    (run : FlowCutRun a b x) (fits : x ≤ y) : FlowCutRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem flowCutRead (words : FlowCutWords) (port : FlowCutPort) :
    flowCutTapes words (flowCutSlot port) = flowCutGet words port := by
  cases port <;> rfl

private theorem flowCutWrite (words : FlowCutWords) (port : FlowCutPort) (data : List FlowCutSymbol) :
    Function.update (flowCutTapes words) (flowCutSlot port) data =
      flowCutTapes (flowCutPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem flowCutGetPut (words : FlowCutWords) (port read : FlowCutPort) (data : List FlowCutSymbol) :
    flowCutGet (flowCutPut words port data) read = if read = port then data else flowCutGet words read := by
  cases port <;> cases read <;> rfl

private theorem flowCutPutPut (words : FlowCutWords) (port : FlowCutPort)
    (first second : List FlowCutSymbol) :
    flowCutPut (flowCutPut words port first) port second = flowCutPut words port second := by
  cases port <;> rfl

private theorem flowCutWordsEq {a b : FlowCutWords} (equal : ∀ port, flowCutGet a port = flowCutGet b port) :
    a = b :=
  FlowCutWords.ext (equal .input) (equal .answer) (equal .cutFrame) (equal .source) (equal .original) (equal .graph)

private def flowCutPrepend (ports : List FlowCutPort) (data : List FlowCutSymbol)
    (words : FlowCutWords) : FlowCutWords :=
  ports.foldl (fun ws port => flowCutPut ws port (data++flowCutGet ws port)) words

private theorem flowCutPrependRead (ports : List FlowCutPort) (unique : ports.Nodup)
    (data : List FlowCutSymbol) (words : FlowCutWords) (port : FlowCutPort) :
    flowCutGet (flowCutPrepend ports data words) port =
      if port ∈ ports then data++flowCutGet words port else flowCutGet words port := by
  induction ports generalizing words with
  | nil => simp [flowCutPrepend]
  | cons first rest ih =>
    let next := flowCutPut words first (data++flowCutGet words first)
    have separate := List.nodup_cons.mp unique
    change flowCutGet (flowCutPrepend rest data next) port =
      if port ∈ first::rest then data++flowCutGet words port else flowCutGet words port
    rw [ih separate.2,flowCutGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem flowCutPrependEmpty (ports : List FlowCutPort) (unique : ports.Nodup) (words : FlowCutWords) :
    flowCutPrepend ports [] words = words := by
  apply flowCutWordsEq
  intro port
  simp only [flowCutPrependRead ports unique,List.nil_append,ite_self]

private theorem flowCutPrependAppend (ports : List FlowCutPort) (unique : ports.Nodup)
    (first second : List FlowCutSymbol) (words : FlowCutWords) :
    flowCutPrepend ports first (flowCutPrepend ports second words) = flowCutPrepend ports (first++second) words := by
  apply flowCutWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [flowCutPrependRead ports unique,present,List.append_assoc]

private theorem flowCutPrependWrite (ports : List FlowCutPort) (unique : ports.Nodup)
    (part : FlowCutPort) (apart : part ∉ ports) (prefixWord data : List FlowCutSymbol) (words : FlowCutWords) :
    flowCutPrepend ports prefixWord (flowCutPut words part data) =
      flowCutPut (flowCutPrepend ports prefixWord words) part data := by
  apply flowCutWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [flowCutPrependRead ports unique,flowCutGetPut,apart]
  · simp [flowCutPrependRead ports unique,flowCutGetPut,same]

private theorem flowCutKeepStepAux (ports : List FlowCutPort) (symbol : FlowCutSymbol)
    (rest : FlowCutCode) (words : FlowCutWords) :
    TM2.stepAux (flowCutKeep ports rest)
        (some symbol,FlowCutResidual.initialState,FlowCutRows.initialState)
        (flowCutTapes words) =
      TM2.stepAux rest
        (some symbol,FlowCutResidual.initialState,FlowCutRows.initialState)
        (flowCutTapes (flowCutPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (flowCutKeep ports rest) _ (Function.update (flowCutTapes words) (flowCutSlot port)
        (symbol::flowCutTapes words (flowCutSlot port))) = _
    rw [flowCutRead,flowCutWrite]
    exact ih _

private theorem flowCutMoveUnique (part : FlowCutMove) : (flowCutMoveTo part).Nodup := by
  cases part <;> decide

private theorem flowCutMoveApart (part : FlowCutMove) : flowCutMoveFrom part ∉ flowCutMoveTo part := by
  cases part <;> decide

private def flowCutFinalWords (part : FlowCutMove) (words : FlowCutWords) : FlowCutWords :=
  (flowCutMovePrefix part).elim words fun (port,symbol) => flowCutPut words port (symbol::flowCutGet words port)

private theorem flowCutMoveOne (part : FlowCutMove) (symbol : FlowCutSymbol) (tail : List FlowCutSymbol)
    (words : FlowCutWords) :
    steinerUnaryFlowCutMachine.step
      (flowCutCfg (some (.move part)) (flowCutPut words (flowCutMoveFrom part) (symbol::tail))) =
      some (flowCutCfg (some (.move part))
        (flowCutPut (flowCutPrepend (flowCutMoveTo part) [symbol] words) (flowCutMoveFrom part) tail)) := by
  change some (TM2.stepAux (flowCutProgram (.move part)) flowCutInitial
    (flowCutTapes (flowCutPut words (flowCutMoveFrom part) (symbol::tail)))) = _
  simp only [flowCutProgram,flowCutPop,TM2.stepAux,flowCutRead,flowCutGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,flowCutWrite,flowCutPutPut]
  rw [flowCutKeepStepAux,flowCutPrependWrite _ (flowCutMoveUnique part) _ (flowCutMoveApart part)]
  rfl

private theorem flowCutMoveLast (part : FlowCutMove) (words : FlowCutWords) :
    steinerUnaryFlowCutMachine.step
      (flowCutCfg (some (.move part)) (flowCutPut words (flowCutMoveFrom part) [])) =
      some (flowCutCfg (flowCutMoveNext part) (flowCutFinalWords part (flowCutPut words (flowCutMoveFrom part) []))) := by
  change some (TM2.stepAux (flowCutProgram (.move part)) flowCutInitial
    (flowCutTapes (flowCutPut words (flowCutMoveFrom part) []))) = _
  simp only [flowCutProgram,flowCutPop,TM2.stepAux,flowCutRead,flowCutGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,flowCutWrite,flowCutPutPut]
  unfold flowCutMoveEnd flowCutFinalWords
  cases chosen : flowCutMovePrefix part with
  | none => cases flowCutMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((flowCutMoveNext part).elim flowCutStop flowCutNext) flowCutInitial
      (Function.update _ _ _)) = _
    rw [flowCutWrite]
    simp only [flowCutRead]
    cases flowCutMoveNext part <;> rfl

private def flowCutMove (part : FlowCutMove) (word : List FlowCutSymbol) (words : FlowCutWords) :
    FlowCutRun (flowCutCfg (some (.move part)) (flowCutPut words (flowCutMoveFrom part) word))
      (flowCutCfg (flowCutMoveNext part) (flowCutFinalWords part (flowCutPut
        (flowCutPrepend (flowCutMoveTo part) word.reverse words) (flowCutMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,flowCutPrependEmpty _ (flowCutMoveUnique part)]
    exact flowCutOne (flowCutMoveLast part words)
  | cons symbol word ih =>
    have first := flowCutOne (flowCutMoveOne part symbol word words)
    have all := flowCutThen first (ih (flowCutPrepend (flowCutMoveTo part) [symbol] words))
    rw [flowCutPrependAppend _ (flowCutMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem flowCutKeySucc (value : ℕ) : flowCutKey (value+1) = flowCutTally::flowCutKey value := by
  simp only [flowCutKey,List.replicate_succ,List.cons_append]

private theorem flowCutKeyLength (value : ℕ) : (flowCutKey value).length = value+1 := by
  simp only [flowCutKey,List.length_append,List.length_replicate,List.length_singleton]

private theorem flowCutInit (word : List FlowCutSymbol) :
    initList steinerUnaryFlowCutMachine word = flowCutCfg (some .key) {input := word} := by
  apply congrArg (fun stk : Fin 43 → List FlowCutSymbol =>
    (⟨some .key,flowCutInitial,stk⟩ : steinerUnaryFlowCutMachine.Cfg))
  funext i
  simp [steinerUnaryFlowCutMachine,flowCutTapes]

private theorem flowCutHalt (word : List FlowCutSymbol) :
    haltList steinerUnaryFlowCutMachine word = flowCutCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 43 → List FlowCutSymbol =>
    (⟨none,flowCutInitial,stk⟩ : steinerUnaryFlowCutMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryFlowCutMachine,flowCutTapes,out]

private theorem flowCutKeyStep (last : Bool) (rest : List FlowCutSymbol) (words : FlowCutWords) :
    let symbol := if last then flowCutEnd else flowCutTally
    steinerUnaryFlowCutMachine.step (flowCutCfg (some .key) {words with input := symbol::rest}) =
      some (flowCutCfg (some (if last then .original else .key)) {words with input := rest,source := symbol::words.source}) := by
  cases last <;>
    change some (⟨some _,flowCutInitial,Function.update (Function.update (flowCutTapes {words with input := _::_})
      (flowCutSlot .input) rest) (flowCutSlot .source) _⟩ : steinerUnaryFlowCutMachine.Cfg) = _ <;>
    rw [flowCutWrite,flowCutWrite] <;> rfl

private def flowCutReadKey (value : ℕ) (rest : List FlowCutSymbol) (words : FlowCutWords) :
    FlowCutRun (flowCutCfg (some .key) {words with input := flowCutKey value++rest})
      (flowCutCfg (some .original) {words with input := rest,source := (flowCutKey value).reverse++words.source}) (value+1) := by
  induction value generalizing words with
  | zero => exact flowCutOne (flowCutKeyStep true rest words)
  | succ value ih =>
    have step := flowCutOne (flowCutKeyStep false (flowCutKey value++rest) words)
    have tail := ih {words with source := flowCutTally::words.source}
    simpa only [flowCutKeySucc,Bool.false_eq_true,ite_false,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_comm] using flowCutThen step tail

private theorem flowCutOriginalMore (symbol : FlowCutSymbol) (ordinary : symbol ≠ flowCutDelimiter)
    (rest : List FlowCutSymbol) (words : FlowCutWords) :
    steinerUnaryFlowCutMachine.step (flowCutCfg (some .original) {words with input := symbol::rest}) =
      some (flowCutCfg (some .original) {words with input := rest,original := symbol::words.original}) := by
  change some (TM2.stepAux (flowCutProgram .original) flowCutInitial (flowCutTapes {words with input := symbol::rest})) = _
  simp only [flowCutProgram,flowCutPop,TM2.stepAux,flowCutRead,flowCutGet,List.head?_cons,List.tail_cons,
    Option.some.injEq,ordinary,decide_false,Bool.cond_false,flowCutWrite,flowCutKeep,List.foldr_cons,List.foldr_nil,
    Option.getD_some]
  rfl

private theorem flowCutOriginalEnd (rest : List FlowCutSymbol) (words : FlowCutWords) :
    steinerUnaryFlowCutMachine.step (flowCutCfg (some .original) {words with input := flowCutDelimiter::rest}) =
      some (flowCutCfg (some flowCutResidualStart) {words with input := rest}) := by
  change some (⟨some flowCutResidualStart,flowCutInitial,Function.update
    (flowCutTapes {words with input := flowCutDelimiter::rest}) (flowCutSlot .input) rest⟩ : steinerUnaryFlowCutMachine.Cfg) = _
  rw [flowCutWrite]
  rfl

private def flowCutReadOriginal (arcs rest : List FlowCutSymbol) (safe : flowCutDelimiter ∉ arcs) (words : FlowCutWords) :
    FlowCutRun (flowCutCfg (some .original) {words with input := arcs++flowCutDelimiter::rest})
      (flowCutCfg (some flowCutResidualStart) {words with input := rest,original := arcs.reverse++words.original}) (arcs.length+1) := by
  induction arcs generalizing words with
  | nil => exact flowCutOne (flowCutOriginalEnd rest words)
  | cons symbol arcs ih =>
    have ordinary : symbol ≠ flowCutDelimiter := fun eq => safe (eq ▸ List.mem_cons_self)
    have remaining : flowCutDelimiter ∉ arcs := fun inside => safe (List.mem_cons_of_mem _ inside)
    have step := flowCutOne (flowCutOriginalMore symbol ordinary (arcs++flowCutDelimiter::rest) words)
    have tail := ih remaining {words with original := symbol::words.original}
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm] using flowCutThen step tail

private theorem flowCutArcsSafe {n : ℕ} (arcs : List (Fin n × Fin n)) :
    flowCutDelimiter ∉ encodeSteinerUnaryCutRowStream arcs := by
  intro present
  obtain ⟨_,_,different⟩ := List.mem_map.mp present
  cases different

private def flowCutPrepare (source : ℕ) (arcs table : List FlowCutSymbol) (safe : flowCutDelimiter ∉ arcs) :
    FlowCutRun (initList steinerUnaryFlowCutMachine (flowCutKey source++(arcs++flowCutDelimiter::table)))
      (flowCutCfg (some flowCutResidualStart) {input := table,source := (flowCutKey source).reverse,original := arcs.reverse})
      ((flowCutKey source).length+arcs.length+1) := by
  have readSource := flowCutReadKey source (arcs++flowCutDelimiter::table) {}
  have readArcs := flowCutReadOriginal arcs table safe {source := (flowCutKey source).reverse}
  simp only [List.append_nil] at readSource readArcs
  rw [flowCutInit]
  apply flowCutWithin (flowCutThen readSource readArcs)
  rw [flowCutKeyLength]
  omega

private def flowCutFeed (source arcs graph : List FlowCutSymbol) :
    FlowCutRun (flowCutCfg (some (.move .feedArcs)) {answer := graph,source := source.reverse,original := arcs.reverse})
      (flowCutCfg (some flowCutRowsStart) {cutFrame := source++(graph++flowCutDelimiter::arcs)})
      (source.length+arcs.length+2*graph.length+4) := by
  have feedArcs := flowCutMove .feedArcs arcs.reverse {answer := graph,source := source.reverse}
  have archive := flowCutMove .archiveGraph graph {cutFrame := flowCutDelimiter::arcs,source := source.reverse}
  have feedGraph := flowCutMove .feedGraph graph.reverse {cutFrame := flowCutDelimiter::arcs,source := source.reverse}
  have feedSource := flowCutMove .feedSource source.reverse {cutFrame := graph++flowCutDelimiter::arcs}
  simp only [flowCutMoveFrom,flowCutMoveTo,flowCutMoveNext,flowCutMovePrefix,flowCutFinalWords,Option.elim_none,
    Option.elim_some,flowCutPut,flowCutGet,flowCutPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,
    List.reverse_reverse,List.length_reverse] at feedArcs archive feedGraph feedSource
  apply flowCutWithin (flowCutThen (flowCutThen (flowCutThen feedArcs archive) feedGraph) feedSource)
  omega

private def flowCutExtras (source arcs : List FlowCutSymbol) : FlowCutWords := {source := source,original := arcs}

private theorem flowCutExtraBelow (source arcs : List FlowCutSymbol) (i : Fin 43) (below : i.val < 40) :
    flowCutTapes (flowCutExtras source arcs) i = [] := by
  have apart (j : Fin 43) (above : 40 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [flowCutTapes,flowCutExtras,apart 40 (by decide),apart 41 (by decide),apart 42 (by decide),ite_false,ite_self]

private noncomputable def flowCutMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 43)
    (tag : StackMachineTag FlowCutSymbol FlowCutSymbol L FlowCutLabel R FlowCutRegister)
    (returnTo : FlowCutLabel) (source arcs : List FlowCutSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => FlowCutSymbol) L R) :
    steinerUnaryFlowCutMachine.Cfg :=
  StackIndexEmbedding.configuration slot (flowCutTapes (flowCutExtras source arcs)) (tag.returningConfiguration returnTo c)

private noncomputable def flowCutMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 43)
    (tag : StackMachineTag FlowCutSymbol FlowCutSymbol L FlowCutLabel R FlowCutRegister)
    (returnTo : FlowCutLabel) (source arcs : List FlowCutSymbol)
    (base : L → StackMachineTag.Program (Fin k) FlowCutSymbol L R)
    (code : FlowCutLabel → StackMachineTag.Program (Fin k) FlowCutSymbol FlowCutLabel FlowCutRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, flowCutProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => FlowCutSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    FlowCutRun (flowCutMounted slot tag returnTo source arcs a) (flowCutMounted slot tag returnTo source arcs b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => FlowCutSymbol) L R} (step : TM2.step base c = some d) :
      steinerUnaryFlowCutMachine.step (flowCutMounted slot tag returnTo source arcs c) =
        some (flowCutMounted slot tag returnTo source arcs d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (flowCutTapes (flowCutExtras source arcs))
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (flowCutMounted slot tag returnTo source arcs) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem flowCutMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 43) (below : ∀ i, (slot i).val < 40)
    (port : Fin k) (word source arcs : List FlowCutSymbol) (active : Fin k → List FlowCutSymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (flowCutTapes (flowCutExtras source arcs)) =
      Function.update (flowCutTapes (flowCutExtras source arcs)) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,flowCutExtraBelow _ _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem flowCutBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 43) (below : ∀ i, (slot i).val < 40)
    (tag : StackMachineTag FlowCutSymbol FlowCutSymbol L FlowCutLabel R FlowCutRegister) (returnTo label : FlowCutLabel)
    (source arcs : List FlowCutSymbol) (words : FlowCutWords) (port : Fin k) (word : List FlowCutSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => FlowCutSymbol) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = flowCutInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (flowCutTapes (flowCutExtras source arcs)) (slot port) word = flowCutTapes words) :
    flowCutMounted slot tag returnTo source arcs c = flowCutCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (flowCutTapes (flowCutExtras source arcs))⟩ :
    steinerUnaryFlowCutMachine.Cfg) = _
  rw [labelEq,registerEq,flowCutMountedTapes slot below port word source arcs _ tapesEq,wordAt]
  rfl

private noncomputable def flowCutResidualRun (source arcs : List FlowCutSymbol)
    {input output : List FlowCutSymbol} {time : ℕ} (run : TM2OutputsInTime FlowCutResidual input (some output) time) :
    FlowCutRun (flowCutCfg (some flowCutResidualStart) {input := input,source := source,original := arcs})
      (flowCutCfg (some (.move .feedArcs)) {answer := output,source := source,original := arcs}) time := by
  let returnTo : FlowCutLabel := .move .feedArcs
  let saved := flowCutExtras source arcs
  have below (i : Fin 6) : (flowCutResidualSlots i).val < 40 := i.isLt.trans_le (by decide)
  have first := flowCutBoundary flowCutResidualSlots below flowCutResidualTag returnTo flowCutResidualStart
    source arcs {saved with input := input} 3 input (initList FlowCutResidual input) rfl rfl (by
      intro i
      change ((initList FlowCutResidual input).stk i).map id = _
      rw [List.map_id]
      rfl) (flowCutWrite saved .input input)
  have last := flowCutBoundary flowCutResidualSlots below flowCutResidualTag returnTo returnTo
    source arcs {saved with answer := output} 0 output (haltList FlowCutResidual output) rfl rfl (by
      intro i
      change ((haltList FlowCutResidual output).stk i).map id = _
      rw [List.map_id]
      rfl) (flowCutWrite saved .answer output)
  have lifted := flowCutMountRun flowCutResidualSlots flowCutResidualTag returnTo source arcs FlowCutResidual.m
    flowCutResidualCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def flowCutRowsRun {input output : List FlowCutSymbol} {time : ℕ}
    (run : TM2OutputsInTime FlowCutRows input (some output) time) :
    FlowCutRun (flowCutCfg (some flowCutRowsStart) {cutFrame := input})
      (haltList steinerUnaryFlowCutMachine output) (time+1) := by
  have below (i : Fin 40) : (flowCutRowsSlots i).val < 40 := i.isLt
  have first := flowCutBoundary flowCutRowsSlots below flowCutRowsTag .finish flowCutRowsStart
    [] [] {cutFrame := input} 34 input (initList FlowCutRows input) rfl rfl (by
      intro i
      change ((initList FlowCutRows input).stk i).map id = _
      rw [List.map_id]
      rfl) (flowCutWrite {} .cutFrame input)
  have last := flowCutBoundary flowCutRowsSlots below flowCutRowsTag .finish .finish
    [] [] {answer := output} 0 output (haltList FlowCutRows output) rfl rfl (by
      intro i
      change ((haltList FlowCutRows output).stk i).map id = _
      rw [List.map_id]
      rfl) (flowCutWrite {} .answer output)
  have lifted := flowCutMountRun flowCutRowsSlots flowCutRowsTag .finish [] [] FlowCutRows.m
    flowCutRowsCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [flowCutHalt]
  exact flowCutThen lifted (flowCutOne rfl)

private theorem flowCutEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The graph scan and all copies add a linear charge to the cut scan's bound. -/
noncomputable def steinerUnaryFlowCutTime (size : ℕ) : ℕ := steinerUnaryCutRowsMachine_polytime.time.eval size+8*size

/-- A single native run takes the original arc list and signed table and returns their exact flow cut. -/
noncomputable def steinerUnaryFlowCutMachine_run {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n) :
    let input := encodeSteinerUnaryFlowCut arcs rows source
    TM2OutputsInTime steinerUnaryFlowCutMachine input (some (steinerUnaryFlowCutAnswer arcs rows source))
      (steinerUnaryFlowCutTime input.length) := by
  let I := encodeSteinerUnaryFlowCut arcs rows source
  let X := I.length
  let S := flowCutKey source.val
  let A := encodeSteinerUnaryCutRowStream arcs
  let F := encodeSteinerUnaryResidualGraph rows
  let G := steinerUnaryResidualGraphAnswer rows
  let Q := encodeSteinerUnaryCutRows arcs (steinerResidualArcRows rows) source
  let p := steinerUnaryCutRowsMachine_polytime.time
  have inputSize : X = S.length+A.length+F.length+1 := by
    change (S++(A++flowCutDelimiter::F)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have preparedShape : Q = S++(G++flowCutDelimiter::A) := by
    dsimp only [Q]
    rw [encodeSteinerUnaryCutRows_flowInput]
    simp only [S,flowCutKey,flowCutTally,flowCutEnd,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_append,List.map_replicate,List.map_singleton]
    rfl
  have graphFits : G.length ≤ F.length := steinerUnaryResidualGraphAnswer_length_le rows
  have queryFits : Q.length ≤ X := by
    rw [preparedShape,List.length_append,List.length_append,List.length_cons]
    omega
  have timeFits := flowCutEvalMono p queryFits
  change p.eval Q.length ≤ p.eval X at timeFits
  have prepare := flowCutPrepare source.val A F (flowCutArcsSafe arcs)
  have scan := flowCutResidualRun S.reverse A.reverse (steinerUnaryResidualGraphMachine_run rows)
  have feed := flowCutFeed S A G
  rw [← preparedShape] at feed
  have filter := steinerUnaryCutRowsMachine_polytime.outputsFun ⟨n,arcs,steinerResidualArcRows rows,source⟩
  change TM2OutputsInTime FlowCutRows (Q.map id) (some ((steinerUnaryFlowCutAnswer arcs rows source).map id)) (p.eval Q.length) at filter
  simp only [List.map_id] at filter
  have all := flowCutThen (flowCutThen (flowCutThen prepare scan) feed) (flowCutRowsRun filter)
  change TM2OutputsInTime steinerUnaryFlowCutMachine I (some (steinerUnaryFlowCutAnswer arcs rows source)) (steinerUnaryFlowCutTime X)
  apply flowCutWithin all
  change S.length+A.length+1+(6*F.length+2)+(S.length+A.length+2*G.length+4)+(p.eval Q.length+1) ≤ p.eval X+8*X
  omega

/-- The complete flow cut has a uniform transition polynomial in the original raw frame. -/
noncomputable def steinerUnaryFlowCutMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (BinaryCapacityFlowRow (Fin n × Fin n)) × Fin n =>
        encodeSteinerUnaryFlowCut input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryFlowCutAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryFlowCutMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryCutRowsMachine_polytime.time+Polynomial.C 8*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryFlowCutTime] using steinerUnaryFlowCutMachine_run input.2.1 input.2.2.1 input.2.2.2

/-- The exact cut stream fits within the original arc stream. -/
theorem steinerUnaryFlowCutAnswer_length_le {n : ℕ} (arcs : List (Fin n × Fin n))
    (rows : List (BinaryCapacityFlowRow (Fin n × Fin n))) (source : Fin n) :
    (steinerUnaryFlowCutAnswer arcs rows source).length ≤ (encodeSteinerUnaryCutRowStream arcs).length :=
  steinerUnaryCutRowsAnswer_length_le arcs (steinerResidualArcRows rows) source

end OnlineReachabilityPreservers
