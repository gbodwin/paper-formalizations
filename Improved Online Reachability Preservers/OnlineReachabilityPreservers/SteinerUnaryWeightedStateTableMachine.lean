import OnlineReachabilityPreservers.SteinerUnaryWeightedStateRowMachine

/-! Charge one cut against a complete stored table without duplicating the cut in the input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Apply one cut to every supplied weighted row in order. -/
def steinerChargeWeightedStateRows {n : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) : List (BinaryWeightedPairRow (Fin n)) :=
  rows.map (steinerChargeWeightedStateRow cut)

/-- The ordered state scan is exactly the metered weighted cut charge. -/
theorem steinerChargeWeightedStateRows_binary {n labels : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels) (matching : ∀ row ∈ rows, row.labels = (code row.arc.1,code row.arc.2)) :
    (chargeBinaryWeightedPairRowsWithWork (binaryEncodeArcs code cut) rows).1 = steinerChargeWeightedStateRows cut rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (chargeBinaryWeightedPairRowWithWork (binaryEncodeArcs code cut) row).1::
      (chargeBinaryWeightedPairRowsWithWork (binaryEncodeArcs code cut) rows).1 =
      steinerChargeWeightedStateRow cut row::steinerChargeWeightedStateRows cut rows
    rw [steinerChargeWeightedStateRow_binary cut row code injective bounded (matching row List.mem_cons_self),
      ih (fun r member => matching r (List.mem_cons_of_mem _ member))]

/-- The state scan keeps the pair keys and labels and advances the exact reference charge vector. -/
theorem steinerChargeWeightedStateRows_refines {n labels costWidth remainderWidth powerWidth amountWidth : ℕ}
    (edges : Arcs (Fin n)) (weight charges : (Fin n × Fin n) → ℕ) (positive : ∀ e ∈ edges, 0 < weight e)
    (cut : List (Fin n × Fin n)) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels) (rows : List (BinaryWeightedPairRow (Fin n)))
    (encoded : ∀ row ∈ rows, row.Encodes edges weight charges code costWidth amountWidth)
    (widths : ∀ row ∈ rows, row.ChargeWidths remainderWidth powerWidth) :
    let next := steinerChargeWeightedStateRows cut rows
    next.map BinaryWeightedPairRow.arc = rows.map BinaryWeightedPairRow.arc ∧
    next.map BinaryWeightedPairRow.labels = rows.map BinaryWeightedPairRow.labels ∧
    (∀ row ∈ next, row.Encodes edges weight (chargeWeightedCut cut.toFinset charges) code costWidth (amountWidth+powerWidth+1)) ∧
    (∀ row ∈ next, row.ChargeWidths (remainderWidth+1) (powerWidth+1)) := by
  obtain ⟨keys,names,states,limits,_⟩ := chargeBinaryWeightedPairRowsWithWork_spec edges weight charges
    positive cut code injective labels costWidth remainderWidth powerWidth amountWidth bounded rows encoded widths
  have same := steinerChargeWeightedStateRows_binary cut rows code injective bounded (fun row present => (encoded row present).1)
  rw [same] at keys names states limits
  exact ⟨keys,names,states,limits⟩

private abbrev StateTableSymbol := SteinerAlignmentSymbol
private def stateTableMark : StateTableSymbol := Sum.inr (true,true)
private def stateTableUpdateMark : StateTableSymbol := Sum.inr (false,false)
private def stateTablePaid : StateTableSymbol := Sum.inr (true,false)
private def stateTableAbsent : StateTableSymbol := Sum.inr (false,true)
private def stateTableKeys {n : ℕ} (arcs : List (Fin n × Fin n)) : List StateTableSymbol :=
  (encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).map Sum.inl

/-- A stable table is an ordered stream of stored weighted rows, each with a distinct outer marker. -/
def encodeSteinerUnaryWeightedStateTable {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) : List StateTableSymbol :=
  rows.flatMap fun row => encodeSteinerUnaryWeightedStateRow row++[stateTableMark]

/-- Supply one copy of the cut and the stable current table. -/
def encodeSteinerUnaryWeightedStateTableUpdate {n : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) : List StateTableSymbol :=
  stateTableKeys cut++stateTableMark::encodeSteinerUnaryWeightedStateTable rows

/-- The native update returns the exact ordered state table in its original format. -/
def steinerUnaryWeightedStateTableAnswer {n : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) : List StateTableSymbol :=
  encodeSteinerUnaryWeightedStateTable (steinerChargeWeightedStateRows cut rows)

private theorem stateTableAnswerShape {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    steinerUnaryWeightedStateTableAnswer cut rows =
      rows.flatMap fun row => steinerUnaryWeightedStateRowAnswer cut row++[stateTableMark] := by
  simp only [steinerUnaryWeightedStateTableAnswer,encodeSteinerUnaryWeightedStateTable,steinerChargeWeightedStateRows,
    List.flatMap_map,steinerUnaryWeightedStateRowAnswer]

private def stateTableRowTag (paid : Option (List Bool × BinaryWeightedLoad)) : StateTableSymbol :=
  if paid.isSome then stateTablePaid else stateTableAbsent

private def stateTableRowPayload (paid : Option (List Bool × BinaryWeightedLoad)) : List StateTableSymbol :=
  match paid with
  | none => []
  | some (cost,state) => encodeSteinerBinaryWeightedCharge cost state

private theorem stateTableRowShape {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) :
    encodeSteinerUnaryWeightedStateRow row =
      stateTableKeys [row.arc]++stateTableRowTag row.paid::stateTableRowPayload row.paid := by
  cases paid : row.paid with
  | none => simp only [encodeSteinerUnaryWeightedStateRow,stateTableRowTag,stateTableRowPayload,paid]; rfl
  | some pair => obtain ⟨cost,state⟩ := pair; simp only [encodeSteinerUnaryWeightedStateRow,stateTableRowTag,stateTableRowPayload,paid]; rfl

private theorem stateTableRequestShape {n : ℕ} (cut : List (Fin n × Fin n)) (row : BinaryWeightedPairRow (Fin n)) :
    encodeSteinerUnaryWeightedStateUpdate cut row = stateTableKeys [row.arc]++stateTableUpdateMark::
      (stateTableKeys cut++stateTableUpdateMark::(stateTableRowTag row.paid::stateTableRowPayload row.paid)) := by
  cases paid : row.paid with
  | none => simp only [encodeSteinerUnaryWeightedStateUpdate,stateTableRowTag,stateTableRowPayload,paid]; rfl
  | some pair => obtain ⟨cost,state⟩ := pair; simp only [encodeSteinerUnaryWeightedStateUpdate,stateTableRowTag,stateTableRowPayload,paid]; rfl

private abbrev StateTableChild := steinerUnaryWeightedStateRowMachine
private instance : Fintype StateTableChild.Λ := StateTableChild.ΛFin
private instance : Fintype StateTableChild.σ := StateTableChild.σFin

private inductive StateTableField where
  | cut | key | payload
  deriving DecidableEq

private instance : Fintype StateTableField where
  elems := {.cut,.key,.payload}
  complete := by intro field; cases field <;> simp

private inductive StateTableMove where
  | restorePayload | feedCut | restoreCut | feedKey | collect | finish | clearCut
  deriving DecidableEq

private instance : Fintype StateTableMove where
  elems := {.restorePayload,.feedCut,.restoreCut,.feedKey,.collect,.finish,.clearCut}
  complete := by intro part; cases part <;> simp

private inductive StateTableWrite where
  | tailMark | frontMark | rowMark
  deriving DecidableEq

private instance : Fintype StateTableWrite where
  elems := {.tailMark,.frontMark,.rowMark}
  complete := by intro part; cases part <;> simp

private inductive StateTableLabel where
  | read (field : StateTableField) | move (part : StateTableMove) | write (part : StateTableWrite)
  | child (label : StateTableChild.Λ)
  deriving Fintype

private inductive StateTablePort where
  | request | reply | input | answer | archive | cut | replay | key | payload
  deriving DecidableEq

private def stateTableSlot : StateTablePort → Fin 20
  | .request => 9
  | .reply => 10
  | .input => 13
  | .answer => 14
  | .archive => 15
  | .cut => 16
  | .replay => 17
  | .key => 18
  | .payload => 19

private abbrev StateTableRegister := Option StateTableSymbol × StateTableChild.σ
private abbrev StateTableCode := StackMachineTag.Program (Fin 20) StateTableSymbol StateTableLabel StateTableRegister

private def stateTableInitial : StateTableRegister := (none,StateTableChild.initialState)
private def stateTableNext (label : StateTableLabel) : StateTableCode := load (fun _ => stateTableInitial) (goto fun _ => label)
private def stateTableStop : StateTableCode := load (fun _ => stateTableInitial) halt
private def stateTablePop (port : StateTablePort) (rest : StateTableCode) : StateTableCode :=
  pop (stateTableSlot port) (fun _ s => (s,StateTableChild.initialState)) rest
private def stateTableKeep (ports : List StateTablePort) (rest : StateTableCode) : StateTableCode :=
  ports.foldr (fun port code => push (stateTableSlot port) (fun r => r.1.getD stateTableMark) code) rest

private def stateTableChildStart : StateTableLabel := .child StateTableChild.main

private def stateTableBoundary : StateTableField → StateTableSymbol → Bool
  | .key, .inl _ => false
  | .key, .inr _ => true
  | .cut, s | .payload, s => decide (s = stateTableMark)

private def stateTableReadRest : StateTableField → List StateTablePort
  | .cut => [.cut]
  | .key => [.key]
  | .payload => [.payload]

private def stateTableReadEnd : StateTableField → List StateTablePort
  | .key => [.payload]
  | .cut | .payload => []

private def stateTableReadNext : StateTableField → StateTableLabel
  | .cut => .read .key
  | .key => .read .payload
  | .payload => .move .restorePayload

private def stateTableWritePort : StateTableWrite → StateTablePort
  | .tailMark | .frontMark => .request
  | .rowMark => .archive

private def stateTableWriteValue : StateTableWrite → StateTableSymbol
  | .tailMark | .frontMark => stateTableUpdateMark
  | .rowMark => stateTableMark

private def stateTableWriteNext : StateTableWrite → StateTableLabel
  | .tailMark => .move .feedCut
  | .frontMark => .move .feedKey
  | .rowMark => .read .key

private def stateTableSource : StateTableMove → StateTablePort
  | .restorePayload => .payload
  | .feedCut | .clearCut => .cut
  | .restoreCut => .replay
  | .feedKey => .key
  | .collect => .reply
  | .finish => .archive

private def stateTableDestination : StateTableMove → List StateTablePort
  | .restorePayload | .feedKey => [.request]
  | .feedCut => [.request,.replay]
  | .restoreCut => [.cut]
  | .collect => [.archive]
  | .finish => [.answer]
  | .clearCut => []

private def stateTableAfter : StateTableMove → Option StateTableLabel
  | .restorePayload => some (.write .tailMark)
  | .feedCut => some (.move .restoreCut)
  | .restoreCut => some (.write .frontMark)
  | .feedKey => some stateTableChildStart
  | .collect => some (.write .rowMark)
  | .finish => some (.move .clearCut)
  | .clearCut => none

private def stateTableTag :
    StackMachineTag StateTableSymbol StateTableSymbol StateTableChild.Λ StateTableLabel StateTableChild.σ StateTableRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def stateTableSlots : Fin 13 ↪ Fin 20 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) same)

private def stateTableProgram : StateTableLabel → StateTableCode
  | .read field => stateTablePop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => stateTableBoundary field (r.1.getD stateTableMark))
          (stateTableKeep (stateTableReadEnd field) (stateTableNext (stateTableReadNext field)))
          (stateTableKeep (stateTableReadRest field) (stateTableNext (.read field))))
        (if field = .key then stateTableNext (.move .finish) else stateTableStop)
  | .move part => stateTablePop (stateTableSource part) <|
      branch (fun r => r.1.isSome) (stateTableKeep (stateTableDestination part) (stateTableNext (.move part)))
        ((stateTableAfter part).elim stateTableStop stateTableNext)
  | .write part => push (stateTableSlot (stateTableWritePort part)) (fun _ => stateTableWriteValue part)
      (stateTableNext (stateTableWriteNext part))
  | .child label => StackIndexEmbedding.statement stateTableSlots
      (stateTableTag.returningStatement (.move .collect) (StateTableChild.m label))

/-- Reuse a single cut stream while calling the native row update in order. -/
abbrev steinerUnaryWeightedStateTableMachine : FinTM2 where
  K := Fin 20
  k₀ := 13
  k₁ := 14
  Γ _ := StateTableSymbol
  Λ := StateTableLabel
  main := .read .cut
  σ := StateTableRegister
  initialState := stateTableInitial
  m := stateTableProgram

@[ext]
private structure StateTableWords where
  request : List StateTableSymbol := []
  reply : List StateTableSymbol := []
  input : List StateTableSymbol := []
  answer : List StateTableSymbol := []
  archive : List StateTableSymbol := []
  cut : List StateTableSymbol := []
  replay : List StateTableSymbol := []
  key : List StateTableSymbol := []
  payload : List StateTableSymbol := []

private def stateTableGet (words : StateTableWords) : StateTablePort → List StateTableSymbol
  | .request => words.request
  | .reply => words.reply
  | .input => words.input
  | .answer => words.answer
  | .archive => words.archive
  | .cut => words.cut
  | .replay => words.replay
  | .key => words.key
  | .payload => words.payload

private def stateTablePut (words : StateTableWords) (port : StateTablePort) (data : List StateTableSymbol) : StateTableWords :=
  match port with
  | .request => {words with request := data}
  | .reply => {words with reply := data}
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .archive => {words with archive := data}
  | .cut => {words with cut := data}
  | .replay => {words with replay := data}
  | .key => {words with key := data}
  | .payload => {words with payload := data}

private def stateTableTapes (words : StateTableWords) (i : Fin 20) : List StateTableSymbol :=
  if i = 9 then words.request else if i = 10 then words.reply else if i = 13 then words.input else
  if i = 14 then words.answer else if i = 15 then words.archive else if i = 16 then words.cut else
  if i = 17 then words.replay else if i = 18 then words.key else if i = 19 then words.payload else []

private def stateTableCfg (label : Option StateTableLabel) (words : StateTableWords) : steinerUnaryWeightedStateTableMachine.Cfg :=
  ⟨label,stateTableInitial,stateTableTapes words⟩
private abbrev StateTableRun (a b : steinerUnaryWeightedStateTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStateTableMachine.step a (some b) time

private def stateTableOne {a b : steinerUnaryWeightedStateTableMachine.Cfg}
    (step : steinerUnaryWeightedStateTableMachine.step a = some b) : StateTableRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def stateTableThen {a b c : steinerUnaryWeightedStateTableMachine.Cfg} {x y : ℕ}
    (first : StateTableRun a b x) (second : StateTableRun b c y) : StateTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def stateTableWithin {a b : steinerUnaryWeightedStateTableMachine.Cfg} {x y : ℕ}
    (run : StateTableRun a b x) (fits : x ≤ y) : StateTableRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem stateTableTapeRead (words : StateTableWords) (port : StateTablePort) :
    stateTableTapes words (stateTableSlot port) = stateTableGet words port := by
  cases port <;> rfl

private theorem stateTableTapeWrite (words : StateTableWords) (port : StateTablePort) (data : List StateTableSymbol) :
    Function.update (stateTableTapes words) (stateTableSlot port) data =
      stateTableTapes (stateTablePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem stateTableGetPut (words : StateTableWords) (port read : StateTablePort) (data : List StateTableSymbol) :
    stateTableGet (stateTablePut words port data) read = if read = port then data else stateTableGet words read := by
  cases port <;> cases read <;> rfl

private theorem stateTablePutPut (words : StateTableWords) (port : StateTablePort)
    (first second : List StateTableSymbol) :
    stateTablePut (stateTablePut words port first) port second = stateTablePut words port second := by
  cases port <;> rfl

private theorem stateTableWordsEq {a b : StateTableWords} (equal : ∀ port, stateTableGet a port = stateTableGet b port) :
    a = b :=
  StateTableWords.ext
    (equal .request) (equal .reply) (equal .input) (equal .answer) (equal .archive) (equal .cut) (equal .replay) (equal .key) (equal .payload)

private def stateTablePrepend (ports : List StateTablePort) (data : List StateTableSymbol)
    (words : StateTableWords) : StateTableWords :=
  ports.foldl (fun ws port => stateTablePut ws port (data++stateTableGet ws port)) words

private theorem stateTablePrependRead (ports : List StateTablePort) (unique : ports.Nodup)
    (data : List StateTableSymbol) (words : StateTableWords) (port : StateTablePort) :
    stateTableGet (stateTablePrepend ports data words) port =
      if port ∈ ports then data++stateTableGet words port else stateTableGet words port := by
  induction ports generalizing words with
  | nil => simp [stateTablePrepend]
  | cons first rest ih =>
    let next := stateTablePut words first (data++stateTableGet words first)
    have separate := List.nodup_cons.mp unique
    change stateTableGet (stateTablePrepend rest data next) port =
      if port ∈ first::rest then data++stateTableGet words port else stateTableGet words port
    rw [ih separate.2,stateTableGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem stateTablePrependEmpty (ports : List StateTablePort) (unique : ports.Nodup) (words : StateTableWords) :
    stateTablePrepend ports [] words = words := by
  apply stateTableWordsEq
  intro port
  simp only [stateTablePrependRead ports unique,List.nil_append,ite_self]

private theorem stateTablePrependAppend (ports : List StateTablePort) (unique : ports.Nodup)
    (first second : List StateTableSymbol) (words : StateTableWords) :
    stateTablePrepend ports first (stateTablePrepend ports second words) = stateTablePrepend ports (first++second) words := by
  apply stateTableWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [stateTablePrependRead ports unique,present,List.append_assoc]

private theorem stateTablePrependWrite (ports : List StateTablePort) (unique : ports.Nodup)
    (part : StateTablePort) (apart : part ∉ ports) (prefixWord data : List StateTableSymbol) (words : StateTableWords) :
    stateTablePrepend ports prefixWord (stateTablePut words part data) =
      stateTablePut (stateTablePrepend ports prefixWord words) part data := by
  apply stateTableWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [stateTablePrependRead ports unique,stateTableGetPut,apart]
  · simp [stateTablePrependRead ports unique,stateTableGetPut,same]

private theorem stateTableKeepStepAux (ports : List StateTablePort) (symbol : StateTableSymbol)
    (rest : StateTableCode) (words : StateTableWords) :
    TM2.stepAux (stateTableKeep ports rest)
        (some symbol,StateTableChild.initialState)
        (stateTableTapes words) =
      TM2.stepAux rest
        (some symbol,StateTableChild.initialState)
        (stateTableTapes (stateTablePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (stateTableKeep ports rest) _ (Function.update (stateTableTapes words) (stateTableSlot port)
        (symbol::stateTableTapes words (stateTableSlot port))) = _
    rw [stateTableTapeRead,stateTableTapeWrite]
    exact ih _

private theorem stateTableMoveUnique (part : StateTableMove) : (stateTableDestination part).Nodup := by
  cases part <;> decide +revert

private theorem stateTableMoveApart (part : StateTableMove) : stateTableSource part ∉ stateTableDestination part := by
  cases part <;> decide +revert

private theorem stateTableMoveOne (part : StateTableMove) (symbol : StateTableSymbol) (tail : List StateTableSymbol)
    (words : StateTableWords) :
    steinerUnaryWeightedStateTableMachine.step
      (stateTableCfg (some (.move part)) (stateTablePut words (stateTableSource part) (symbol::tail))) =
      some (stateTableCfg (some (.move part))
        (stateTablePut (stateTablePrepend (stateTableDestination part) [symbol] words) (stateTableSource part) tail)) := by
  change some (TM2.stepAux (stateTableProgram (.move part)) stateTableInitial
    (stateTableTapes (stateTablePut words (stateTableSource part) (symbol::tail)))) = _
  simp only [stateTableProgram,stateTablePop,TM2.stepAux,stateTableTapeRead,stateTableGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,stateTableTapeWrite,stateTablePutPut]
  rw [stateTableKeepStepAux,stateTablePrependWrite _ (stateTableMoveUnique part) _ (stateTableMoveApart part)]
  rfl

private theorem stateTableMoveLast (part : StateTableMove) (words : StateTableWords) :
    steinerUnaryWeightedStateTableMachine.step
      (stateTableCfg (some (.move part)) (stateTablePut words (stateTableSource part) [])) =
      some (stateTableCfg (stateTableAfter part) (stateTablePut words (stateTableSource part) [])) := by
  change some (TM2.stepAux (stateTableProgram (.move part)) stateTableInitial
    (stateTableTapes (stateTablePut words (stateTableSource part) []))) = _
  simp only [stateTableProgram,stateTablePop,TM2.stepAux,stateTableTapeRead,stateTableGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,stateTableTapeWrite,stateTablePutPut]
  cases stateTableAfter part <;> rfl

private def stateTableMove (part : StateTableMove) (word : List StateTableSymbol) (words : StateTableWords) :
    StateTableRun (stateTableCfg (some (.move part)) (stateTablePut words (stateTableSource part) word))
      (stateTableCfg (stateTableAfter part) (stateTablePut
        (stateTablePrepend (stateTableDestination part) word.reverse words) (stateTableSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,stateTablePrependEmpty _ (stateTableMoveUnique part)]
    exact stateTableOne (stateTableMoveLast part words)
  | cons symbol word ih =>
    have first := stateTableOne (stateTableMoveOne part symbol word words)
    have all := stateTableThen first (ih (stateTablePrepend (stateTableDestination part) [symbol] words))
    rw [stateTablePrependAppend _ (stateTableMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem stateTableInit (word : List StateTableSymbol) :
    initList steinerUnaryWeightedStateTableMachine word = stateTableCfg (some (.read .cut)) {input := word} := by
  apply congrArg (fun stk : Fin 20 → List StateTableSymbol =>
    (⟨some (.read .cut),stateTableInitial,stk⟩ : steinerUnaryWeightedStateTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem stateTableHalt (word : List StateTableSymbol) :
    haltList steinerUnaryWeightedStateTableMachine word = stateTableCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 20 → List StateTableSymbol =>
    (⟨none,stateTableInitial,stk⟩ : steinerUnaryWeightedStateTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem stateTableReadRestUnique (field : StateTableField) : (stateTableReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem stateTableReadRestApart (field : StateTableField) : .input ∉ stateTableReadRest field := by
  cases field <;> decide +revert

private theorem stateTableReadEndUnique (field : StateTableField) : (stateTableReadEnd field).Nodup := by
  cases field <;> decide +revert

private theorem stateTableReadEndApart (field : StateTableField) : .input ∉ stateTableReadEnd field := by
  cases field <;> decide +revert

private theorem stateTableReadOne (field : StateTableField) (symbol : StateTableSymbol) (tail : List StateTableSymbol)
    (words : StateTableWords) (body : stateTableBoundary field symbol = false) :
    steinerUnaryWeightedStateTableMachine.step (stateTableCfg (some (.read field)) {words with input := symbol::tail}) =
      some (stateTableCfg (some (.read field))
        (stateTablePut (stateTablePrepend (stateTableReadRest field) [symbol] words) .input tail)) := by
  change some (TM2.stepAux (stateTableProgram (.read field)) stateTableInitial
    (stateTableTapes (stateTablePut words .input (symbol::tail)))) = _
  simp only [stateTableProgram,stateTablePop,TM2.stepAux,stateTableTapeRead,stateTableGetPut,ite_true,stateTableTapeWrite,
    stateTablePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,body,Bool.cond_false]
  rw [stateTableKeepStepAux,stateTablePrependWrite _ (stateTableReadRestUnique field) _ (stateTableReadRestApart field)]
  rfl

private theorem stateTableReadLast (field : StateTableField) (symbol : StateTableSymbol) (tail : List StateTableSymbol)
    (words : StateTableWords) (boundary : stateTableBoundary field symbol = true) :
    steinerUnaryWeightedStateTableMachine.step (stateTableCfg (some (.read field)) {words with input := symbol::tail}) =
      some (stateTableCfg (some (stateTableReadNext field))
        (stateTablePut (stateTablePrepend (stateTableReadEnd field) [symbol] words) .input tail)) := by
  change some (TM2.stepAux (stateTableProgram (.read field)) stateTableInitial
    (stateTableTapes (stateTablePut words .input (symbol::tail)))) = _
  simp only [stateTableProgram,stateTablePop,TM2.stepAux,stateTableTapeRead,stateTableGetPut,ite_true,stateTableTapeWrite,
    stateTablePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,boundary]
  rw [stateTableKeepStepAux,stateTablePrependWrite _ (stateTableReadEndUnique field) _ (stateTableReadEndApart field)]
  rfl

private def stateTableScan (field : StateTableField) (word : List StateTableSymbol) (delimiter : StateTableSymbol)
    (tail : List StateTableSymbol) (words : StateTableWords) (body : ∀ s ∈ word, stateTableBoundary field s = false)
    (boundary : stateTableBoundary field delimiter = true) :
    StateTableRun (stateTableCfg (some (.read field)) {words with input := word++delimiter::tail})
      (stateTableCfg (some (stateTableReadNext field)) (stateTablePut
        (stateTablePrepend (stateTableReadEnd field) [delimiter]
          (stateTablePrepend (stateTableReadRest field) word.reverse words)) .input tail)) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,stateTablePrependEmpty _ (stateTableReadRestUnique field)]
    exact stateTableOne (stateTableReadLast field delimiter tail words boundary)
  | cons symbol word ih =>
    have first := stateTableOne (stateTableReadOne field symbol (word++delimiter::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (stateTablePrepend (stateTableReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := stateTableThen first rest
    rw [stateTablePrependAppend _ (stateTableReadRestUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem stateTableWriteOne (part : StateTableWrite) (words : StateTableWords) :
    steinerUnaryWeightedStateTableMachine.step (stateTableCfg (some (.write part)) words) =
      some (stateTableCfg (some (stateTableWriteNext part))
        (stateTablePut words (stateTableWritePort part) (stateTableWriteValue part::stateTableGet words (stateTableWritePort part)))) := by
  change some (TM2.stepAux (stateTableProgram (.write part)) stateTableInitial (stateTableTapes words)) = _
  simp only [stateTableProgram,TM2.stepAux,stateTableTapeRead,stateTableTapeWrite]
  rfl

private theorem stateTableEndRows (cut archive : List StateTableSymbol) :
    steinerUnaryWeightedStateTableMachine.step (stateTableCfg (some (.read .key)) {cut := cut,archive := archive}) =
      some (stateTableCfg (some (.move .finish)) {cut := cut,archive := archive}) := by
  change some (TM2.stepAux (stateTableProgram (.read .key)) stateTableInitial (stateTableTapes {cut := cut,archive := archive})) = _
  simp only [stateTableProgram,stateTablePop,TM2.stepAux,stateTableTapeRead,stateTableGet,stateTableTapeWrite,stateTablePut,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,ite_true]
  rfl

private theorem stateTableInlBody (field : StateTableField) (word : List (Option Bool)) :
    ∀ s ∈ word.map Sum.inl, stateTableBoundary field s = false := by
  intro s member
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  cases field <;> rfl

private theorem stateTablePayloadBody (paid : Option (List Bool × BinaryWeightedLoad)) :
    ∀ s ∈ stateTableRowPayload paid, stateTableBoundary .payload s = false := by
  cases paid with
  | none => intro s member; simp [stateTableRowPayload] at member
  | some entry =>
    obtain ⟨cost,state⟩ := entry
    let raw := cost.map some++none::(state.remainder.map some++none::(state.power.map some++none::(state.amount.map some++[none])))
    have shape : stateTableRowPayload (some (cost,state)) = raw.map Sum.inl := by
      simp only [stateTableRowPayload,encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord,raw,List.map_append,
        List.map_cons,List.map_nil,List.map_map,Function.comp_def]
      rfl
    rw [shape]
    exact stateTableInlBody .payload raw

private theorem stateTablePresence (paid : Option (List Bool × BinaryWeightedLoad)) :
    stateTableBoundary .key (stateTableRowTag paid) = true := by
  cases paid <;> rfl

private theorem stateTablePassive (rest cut archive : List StateTableSymbol) (i : Fin 20) (below : i.val < 13) :
    stateTableTapes {input := rest,cut := cut,archive := archive} i = [] := by
  have notInput : i ≠ (13 : Fin 20) := by intro same; rw [same] at below; omega
  have notCut : i ≠ (16 : Fin 20) := by intro same; rw [same] at below; omega
  have notArchive : i ≠ (15 : Fin 20) := by intro same; rw [same] at below; omega
  simp [stateTableTapes,notInput,notCut,notArchive]

private theorem stateTableMount (rest cut archive : List StateTableSymbol) (port : Fin 13) (hostPort : StateTablePort)
    (same : stateTableSlots port = stateTableSlot hostPort) (word : List StateTableSymbol) (cfg : StateTableChild.Cfg)
    (label : StateTableLabel) (atLabel : (stateTableTag.returningConfiguration (.move .collect) cfg).l = some label)
    (atRegister : stateTableTag.writeRegister cfg.var = stateTableInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn stateTableSlots stateTableTag (.move .collect)
      (stateTableTapes {input := rest,cut := cut,archive := archive}) cfg =
      stateTableCfg (some label) (stateTablePut {input := rest,cut := cut,archive := archive} hostPort word) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton stateTableSlots stateTableTag (.move .collect) _
    (fun i => stateTablePassive rest cut archive _ i.isLt) cfg port word label _ atLabel atRegister atTapes,
    same,stateTableTapeWrite]
  have unchanged : word.map stateTableTag.writeSymbol = word := List.map_id _
  rw [unchanged]
  rfl

private noncomputable def stateTableRunChild (rest cut archive : List StateTableSymbol)
    {input output : List StateTableSymbol} {time : ℕ} (run : TM2OutputsInTime StateTableChild input (some output) time) :
    StateTableRun (stateTableCfg (some stateTableChildStart) {request := input,input := rest,cut := cut,archive := archive})
      (stateTableCfg (some (.move .collect)) {reply := output,input := rest,cut := cut,archive := archive}) time := by
  have first := stateTableMount rest cut archive 9 .request rfl input (initList StateTableChild input) stateTableChildStart rfl rfl (fun _ => rfl)
  have last := stateTableMount rest cut archive 10 .reply rfl output (haltList StateTableChild output) (.move .collect) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run stateTableSlots stateTableTag (.move .collect)
    (stateTableTapes {input := rest,cut := cut,archive := archive})
    (base := StateTableChild.m) (host := stateTableProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private def stateTablePrepare {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let C := stateTableKeys cut
    let R := encodeSteinerUnaryWeightedStateTable rows
    StateTableRun (initList steinerUnaryWeightedStateTableMachine (encodeSteinerUnaryWeightedStateTableUpdate cut rows))
      (stateTableCfg (some (.read .key)) {input := R,cut := C.reverse}) (C.length+1) := by
  dsimp only [encodeSteinerUnaryWeightedStateTableUpdate]
  rw [stateTableInit]
  have load := stateTableScan .cut (stateTableKeys cut) stateTableMark (encodeSteinerUnaryWeightedStateTable rows) {}
    (stateTableInlBody .cut _) rfl
  simpa only [stateTableReadNext,stateTableReadEnd,stateTableReadRest,stateTablePut,stateTableGet,stateTablePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] using load

private def stateTableReadRow {n : ℕ} (cut : List (Fin n × Fin n)) (row : BinaryWeightedPairRow (Fin n))
    (rest archive : List StateTableSymbol) :
    let C := stateTableKeys cut
    let R := encodeSteinerUnaryWeightedStateRow row
    StateTableRun (stateTableCfg (some (.read .key)) {input := R++stateTableMark::rest,cut := C.reverse,archive := archive})
      (stateTableCfg (some stateTableChildStart) {
        input := rest
        cut := C.reverse
        archive := archive
        request := encodeSteinerUnaryWeightedStateUpdate cut row }) (2*R.length+2*C.length+7) := by
  let C := stateTableKeys cut
  let K := stateTableKeys [row.arc]
  let M := stateTableRowTag row.paid
  let P := stateTableRowPayload row.paid
  let D := M::P
  let R := encodeSteinerUnaryWeightedStateRow row
  let U := stateTableUpdateMark
  let setup : StateTableWords := {cut := C.reverse,archive := archive}
  let waiting : StateTableWords := {input := rest,cut := C.reverse,archive := archive}
  have readKey := stateTableScan .key K M (P++stateTableMark::rest) setup
    (stateTableInlBody .key _) (stateTablePresence row.paid)
  have readState := stateTableScan .payload P stateTableMark rest {setup with key := K.reverse,payload := [M]}
    (stateTablePayloadBody row.paid) rfl
  have feedState := stateTableMove .restorePayload D.reverse {waiting with key := K.reverse}
  have tailMark := stateTableOne (stateTableWriteOne .tailMark {waiting with key := K.reverse,request := D})
  have copyCut := stateTableMove .feedCut C.reverse {waiting with key := K.reverse,request := U::D}
  have restoreCut := stateTableMove .restoreCut C {waiting with cut := [],key := K.reverse,request := C++U::D}
  have frontMark := stateTableOne (stateTableWriteOne .frontMark {waiting with key := K.reverse,request := C++U::D})
  have feedKey := stateTableMove .feedKey K.reverse {waiting with request := U::(C++U::D)}
  simp only [stateTableReadNext,stateTableReadEnd,stateTableReadRest,stateTablePut,stateTableGet,stateTablePrepend,
    setup,List.foldl_cons,List.foldl_nil,List.append_nil] at readKey readState
  simp only [stateTableSource,stateTableAfter,stateTableDestination,stateTablePut,stateTableGet,stateTablePrepend,
    waiting,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at feedState copyCut restoreCut feedKey
  simp only [stateTableWritePort,stateTableWriteValue,stateTableWriteNext,stateTablePut,stateTableGet,waiting] at tailMark frontMark
  have rowShape : K++M::(P++stateTableMark::rest) = R++stateTableMark::rest := by
    change _ = encodeSteinerUnaryWeightedStateRow row++stateTableMark::rest
    rw [stateTableRowShape]
    simp only [K,M,P,List.append_assoc,List.cons_append]
  have payloadShape : D.reverse = P.reverse++[M] := List.reverse_cons
  have requestShape : K++U::(C++U::D) = encodeSteinerUnaryWeightedStateUpdate cut row := (stateTableRequestShape cut row).symm
  rw [rowShape] at readKey
  rw [← payloadShape] at readState
  rw [requestShape] at feedKey
  have before := stateTableThen (stateTableThen (stateTableThen readKey readState) feedState) tailMark
  have after := stateTableThen (stateTableThen (stateTableThen copyCut restoreCut) frontMark) feedKey
  have run := stateTableThen before after
  have bytes : R.length = K.length+P.length+1 := by
    change (encodeSteinerUnaryWeightedStateRow row).length = _
    rw [stateTableRowShape]
    simp only [K,P,List.length_append,List.length_cons]
    omega
  dsimp only
  apply stateTableWithin run
  change K.length+1+(P.length+1)+(D.length+1)+1+(C.length+1+(C.length+1)+1+(K.length+1)) ≤ 2*R.length+2*C.length+7
  simp only [D,List.length_cons]
  omega

private def stateTableRecord (word rest cut archive : List StateTableSymbol) :
    StateTableRun (stateTableCfg (some (.move .collect)) {reply := word,input := rest,cut := cut,archive := archive})
      (stateTableCfg (some (.read .key)) {input := rest,cut := cut,archive := (word++[stateTableMark]).reverse++archive})
      (word.length+2) := by
  have move := stateTableMove .collect word {input := rest,cut := cut,archive := archive}
  have mark := stateTableOne (stateTableWriteOne .rowMark {input := rest,cut := cut,archive := word.reverse++archive})
  simp only [stateTableSource,stateTableAfter,stateTableDestination,stateTablePut,stateTableGet,stateTablePrepend,
    List.foldl_cons,List.foldl_nil] at move
  simp only [stateTableWritePort,stateTableWriteValue,stateTableWriteNext,stateTablePut,stateTableGet] at mark
  have run := stateTableThen move mark
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append]
  exact stateTableWithin run (by omega)

private noncomputable def stateTableRunRow {n : ℕ} (cut : List (Fin n × Fin n)) (row : BinaryWeightedPairRow (Fin n))
    (rest archive : List StateTableSymbol) (X : ℕ)
    (fits : (encodeSteinerUnaryWeightedStateUpdate cut row).length ≤ X) :
    let C := stateTableKeys cut
    let R := encodeSteinerUnaryWeightedStateRow row
    let O := steinerUnaryWeightedStateRowAnswer cut row
    StateTableRun (stateTableCfg (some (.read .key)) {input := R++stateTableMark::rest,cut := C.reverse,archive := archive})
      (stateTableCfg (some (.read .key)) {input := rest,cut := C.reverse,archive := (O++[stateTableMark]).reverse++archive})
      (steinerUnaryWeightedStateRowTime X+6*X+12) := by
  let C := stateTableKeys cut
  let R := encodeSteinerUnaryWeightedStateRow row
  let O := steinerUnaryWeightedStateRowAnswer cut row
  have encodeLen := encodeSteinerUnaryWeightedStateUpdate_length cut row
  have frame : (encodeSteinerUnaryWeightedStateUpdate cut row).length = R.length+C.length+2 := by
    simpa only [R,C,stateTableKeys,List.length_map] using encodeLen
  have output : O.length ≤ 2*R.length := steinerUnaryWeightedStateRowAnswer_length_le cut row
  have readRow := stateTableReadRow cut row rest archive
  have call := stateTableRunChild rest C.reverse archive (steinerUnaryWeightedStateRowMachine_run cut row)
  have append := stateTableRecord O rest C.reverse archive
  have run := stateTableThen (stateTableThen readRow call) append
  dsimp only
  apply stateTableWithin run
  change 2*R.length+2*C.length+7+steinerUnaryWeightedStateRowTime (encodeSteinerUnaryWeightedStateUpdate cut row).length+
    (O.length+2) ≤ steinerUnaryWeightedStateRowTime X+6*X+12
  rw [frame] at fits ⊢
  unfold steinerUnaryWeightedStateRowTime
  omega

private def stateTableFinish (cut word : List StateTableSymbol) :
    StateTableRun (stateTableCfg (some (.read .key)) {cut := cut.reverse,archive := word.reverse})
      (haltList steinerUnaryWeightedStateTableMachine word) (cut.length+word.length+3) := by
  have endRows := stateTableOne (stateTableEndRows cut.reverse word.reverse)
  have replay := stateTableMove .finish word.reverse {cut := cut.reverse}
  have clear := stateTableMove .clearCut cut.reverse {answer := word}
  simp only [stateTableSource,stateTableAfter,stateTableDestination,stateTablePut,stateTableGet,stateTablePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at replay clear
  rw [stateTableHalt]
  exact stateTableWithin (stateTableThen (stateTableThen endRows replay) clear) (by omega)

private theorem stateTableStoreCons {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryWeightedStateTable (row::rows) =
      encodeSteinerUnaryWeightedStateRow row++stateTableMark::encodeSteinerUnaryWeightedStateTable rows := by
  simp only [encodeSteinerUnaryWeightedStateTable,List.flatMap_cons,List.append_assoc,List.singleton_append]

private theorem stateTableAnswerCons {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    steinerUnaryWeightedStateTableAnswer cut (row::rows) =
      (steinerUnaryWeightedStateRowAnswer cut row++[stateTableMark])++steinerUnaryWeightedStateTableAnswer cut rows := by
  rw [stateTableAnswerShape,stateTableAnswerShape cut rows,List.flatMap_cons]

private noncomputable def stateTableRunRows {n : ℕ} (cut : List (Fin n × Fin n)) (rows : List (BinaryWeightedPairRow (Fin n)))
    (archive : List StateTableSymbol) (X : ℕ)
    (fits : (stateTableKeys cut).length+(encodeSteinerUnaryWeightedStateTable rows).length+1 ≤ X) :
    let C := (stateTableKeys cut).reverse
    StateTableRun (stateTableCfg (some (.read .key)) {input := encodeSteinerUnaryWeightedStateTable rows,cut := C,archive := archive})
      (stateTableCfg (some (.read .key)) {cut := C,archive := (steinerUnaryWeightedStateTableAnswer cut rows).reverse++archive})
      (rows.length*(steinerUnaryWeightedStateRowTime X+6*X+12)) := by
  induction rows generalizing archive with
  | nil =>
    simp only [encodeSteinerUnaryWeightedStateTable,stateTableAnswerShape,List.flatMap_nil,List.reverse_nil,
      List.nil_append,List.length_nil,Nat.zero_mul]
    change EvalsToInTime steinerUnaryWeightedStateTableMachine.step
      (stateTableCfg (some (.read .key)) {cut := (stateTableKeys cut).reverse,archive := archive})
      (some (stateTableCfg (some (.read .key)) {cut := (stateTableKeys cut).reverse,archive := archive})) 0
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons row rows ih =>
    let C := stateTableKeys cut
    let R := encodeSteinerUnaryWeightedStateRow row
    let O := steinerUnaryWeightedStateRowAnswer cut row
    let I := encodeSteinerUnaryWeightedStateTable rows
    have remaining : C.length+R.length+I.length+2 ≤ X := by
      change C.length+(encodeSteinerUnaryWeightedStateTable (row::rows)).length+1 ≤ X at fits
      rw [stateTableStoreCons] at fits
      simp only [List.length_append,List.length_cons] at fits
      change C.length+(R.length+(I.length+1))+1 ≤ X at fits
      omega
    have frame : (encodeSteinerUnaryWeightedStateUpdate cut row).length = R.length+C.length+2 := by
      simpa only [R,C,stateTableKeys,List.length_map] using encodeSteinerUnaryWeightedStateUpdate_length cut row
    have next := stateTableRunRow cut row I archive X (frame ▸ by omega)
    have rest := ih ((O++[stateTableMark]).reverse++archive) (by change C.length+I.length+1 ≤ X; omega)
    have run := stateTableThen next rest
    let allowance := steinerUnaryWeightedStateRowTime X+6*X+12
    dsimp only
    rw [stateTableStoreCons,stateTableAnswerCons,List.reverse_append,List.append_assoc]
    apply stateTableWithin run
    change allowance+rows.length*allowance ≤ (rows.length+1)*allowance
    rw [Nat.succ_mul]
    omega

private theorem stateTableRowsCount {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) :
    rows.length ≤ (encodeSteinerUnaryWeightedStateTable rows).length := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    simp only [List.length_cons,stateTableStoreCons,List.length_append]
    omega

/-- The updated stable table has at most twice the previous table's encoded length. -/
theorem steinerUnaryWeightedStateTableAnswer_length_le {n : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    (steinerUnaryWeightedStateTableAnswer cut rows).length ≤ 2*(encodeSteinerUnaryWeightedStateTable rows).length := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    have rowFits := steinerUnaryWeightedStateRowAnswer_length_le cut row
    simp only [stateTableStoreCons,stateTableAnswerCons,List.length_append,List.length_cons,List.length_nil]
    omega

/-- The clock includes processing each row, copying the shared cut, and restoring the result. -/
def steinerUnaryWeightedStateTableTime (size : ℕ) : ℕ :=
  size*(steinerUnaryWeightedStateRowTime size+6*size+12)+4*size+4

/-- The native machine applies the cut to the supplied table in order. -/
noncomputable def steinerUnaryWeightedStateTableMachine_run {n : ℕ} (cut : List (Fin n × Fin n))
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedStateTableUpdate cut rows
    TM2OutputsInTime steinerUnaryWeightedStateTableMachine input (some (steinerUnaryWeightedStateTableAnswer cut rows))
      (steinerUnaryWeightedStateTableTime input.length) := by
  let C := stateTableKeys cut
  let R := encodeSteinerUnaryWeightedStateTable rows
  let O := steinerUnaryWeightedStateTableAnswer cut rows
  let X := (encodeSteinerUnaryWeightedStateTableUpdate cut rows).length
  have size : X = C.length+R.length+1 := by
    change (C++stateTableMark::R).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have enter := stateTablePrepare cut rows
  have scan := stateTableRunRows cut rows [] X (by change C.length+R.length+1 ≤ X; omega)
  have finish := stateTableFinish C O
  simp only [List.append_nil] at scan
  have run := stateTableThen (stateTableThen enter scan) finish
  have count : rows.length ≤ X := (stateTableRowsCount rows).trans (by change R.length ≤ X; omega)
  have allCalls := Nat.mul_le_mul_right (steinerUnaryWeightedStateRowTime X+6*X+12) count
  have output : O.length ≤ 2*R.length := steinerUnaryWeightedStateTableAnswer_length_le cut rows
  dsimp only
  apply stateTableWithin run
  change C.length+1+rows.length*(steinerUnaryWeightedStateRowTime X+6*X+12)+(C.length+O.length+3)
    ≤ X*(steinerUnaryWeightedStateRowTime X+6*X+12)+4*X+4
  omega

/-- Reusing the cut across the complete table has a uniform native quadratic bound. -/
noncomputable def steinerUnaryWeightedStateTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List (BinaryWeightedPairRow (Fin n)) =>
        encodeSteinerUnaryWeightedStateTableUpdate request.2.1 request.2.2)
      id (fun request => steinerUnaryWeightedStateTableAnswer request.2.1 request.2.2) where
  tm := steinerUnaryWeightedStateTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(Polynomial.C 30*Polynomial.X+Polynomial.C 12+Polynomial.C 6*Polynomial.X+Polynomial.C 12)+
    Polynomial.C 4*Polynomial.X+Polynomial.C 4
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      steinerUnaryWeightedStateTableTime,steinerUnaryWeightedStateRowTime] using
      steinerUnaryWeightedStateTableMachine_run request.2.1 request.2.2

end OnlineReachabilityPreservers
