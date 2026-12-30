import OnlineReachabilityPreservers.SteinerUnaryWeightedCapacityRowMachine

/-! Assemble the signed weighted capacity table in the supplied key order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The table's outer packet marker is outside the signed network alphabet. -/
abbrev SteinerWeightedCapacityTableSymbol := Unit ⊕ SteinerGraphSeedStartSymbol
private abbrev WeightedTableSymbol := SteinerWeightedCapacityTableSymbol
private def weightedTableMark : WeightedTableSymbol := Sum.inl ()
private def weightedTableWrap (word : List SteinerGraphSeedStartSymbol) : List WeightedTableSymbol := word.map Sum.inr

private def weightedTablePacket {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (row : BinaryWeightedPairRow (Fin n)) : List WeightedTableSymbol :=
  weightedTableWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)++[weightedTableMark]

private def weightedTablePackets {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) : List WeightedTableSymbol :=
  rows.flatMap (weightedTablePacket free ceiling supply)

private def weightedTableHeader (n : ℕ) : List WeightedTableSymbol :=
  weightedTableWrap (encodeSteinerUnaryResidualGraph (n := n) [])

private def weightedTableRecords {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) : List WeightedTableSymbol :=
  rows.flatMap fun row => weightedTableWrap (steinerUnaryWeightedCapacityRowAnswer free ceiling supply row)

/-- A vertex header precedes the ordered weighted capacity requests. -/
def encodeSteinerUnaryWeightedCapacityTable {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) : List WeightedTableSymbol :=
  weightedTableHeader n++weightedTableMark::weightedTablePackets free ceiling supply rows

/-- The output is the exact signed residual frame with the outer alphabet tags. -/
def steinerUnaryWeightedCapacityTableAnswer {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) : List WeightedTableSymbol :=
  weightedTableWrap (encodeSteinerUnaryResidualGraph (steinerWeightedCapacitySignedRows free ceiling supply rows))

private theorem weightedTableAnswerShape {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows =
      weightedTableHeader n++weightedTableRecords free ceiling supply rows := by
  unfold steinerUnaryWeightedCapacityTableAnswer
  rw [steinerUnaryWeightedCapacityRowAnswer_signed]
  simp only [weightedTableHeader,weightedTableRecords,weightedTableWrap,List.map_append,List.map_flatMap]

private abbrev WeightedTableRow := steinerUnaryWeightedCapacityRowMachine
private instance : Fintype WeightedTableRow.Λ := WeightedTableRow.ΛFin
private instance : Fintype WeightedTableRow.σ := WeightedTableRow.σFin

private inductive WeightedTableRead where
  | header | packet
  deriving DecidableEq

private instance : Fintype WeightedTableRead where
  elems := {.header,.packet}
  complete := by intro part; cases part <;> simp

private inductive WeightedTableMove where
  | send | collect | restore
  deriving DecidableEq

private instance : Fintype WeightedTableMove where
  elems := {.send,.collect,.restore}
  complete := by intro part; cases part <;> simp

private inductive WeightedTableLabel where
  | read (part : WeightedTableRead) | move (part : WeightedTableMove) | row (label : WeightedTableRow.Λ)
  deriving Fintype

private inductive WeightedTablePort where
  | input | staged | records | answer | send | receive
  deriving DecidableEq

private def weightedTableSlot : WeightedTablePort → Fin 23
  | .input => 19
  | .staged => 20
  | .records => 21
  | .answer => 22
  | .send => 14
  | .receive => 18

private abbrev WeightedTableRegister := Option WeightedTableSymbol × WeightedTableRow.σ
private abbrev WeightedTableCode := StackMachineTag.Program (Fin 23) WeightedTableSymbol WeightedTableLabel WeightedTableRegister

private def weightedTableInitial : WeightedTableRegister := (none,WeightedTableRow.initialState)
private def weightedTableNext (label : WeightedTableLabel) : WeightedTableCode :=
  load (fun _ => weightedTableInitial) (goto fun _ => label)
private def weightedTableStop : WeightedTableCode := load (fun _ => weightedTableInitial) halt
private def weightedTablePop (port : WeightedTablePort) (rest : WeightedTableCode) : WeightedTableCode :=
  pop (weightedTableSlot port) (fun _ s => (s,WeightedTableRow.initialState)) rest
private def weightedTableKeep (ports : List WeightedTablePort) (rest : WeightedTableCode) : WeightedTableCode :=
  ports.foldr (fun port code => push (weightedTableSlot port) (fun r => r.1.getD weightedTableMark) code) rest

private def weightedTableRowStart : WeightedTableLabel := .row WeightedTableRow.main

private def weightedTableFieldPort : WeightedTableRead → WeightedTablePort
  | .header => .records
  | .packet => .staged

private def weightedTableAfterField : WeightedTableRead → WeightedTableLabel
  | .header => .read .packet
  | .packet => .move .send

private def weightedTableSource : WeightedTableMove → WeightedTablePort
  | .send => .staged
  | .collect => .receive
  | .restore => .records

private def weightedTableDestination : WeightedTableMove → List WeightedTablePort
  | .send => [.send]
  | .collect => [.records]
  | .restore => [.answer]

private def weightedTableAfter : WeightedTableMove → Option WeightedTableLabel
  | .send => some weightedTableRowStart
  | .collect => some (.read .packet)
  | .restore => none

private def weightedTableTag :
    StackMachineTag SteinerGraphSeedStartSymbol WeightedTableSymbol WeightedTableRow.Λ WeightedTableLabel
      WeightedTableRow.σ WeightedTableRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inr word => some word
    | .inl () => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .row
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedTableSlots : Fin 19 ↪ Fin 23 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 23 → ℕ) same)

private def weightedTableProgram : WeightedTableLabel → WeightedTableCode
  | .read field => weightedTablePop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some weightedTableMark)) (weightedTableNext (weightedTableAfterField field))
          (weightedTableKeep [weightedTableFieldPort field] (weightedTableNext (.read field))))
        (if field = .packet then weightedTableNext (.move .restore) else weightedTableStop)
  | .move part => weightedTablePop (weightedTableSource part) <|
      branch (fun r => r.1.isSome) (weightedTableKeep (weightedTableDestination part) (weightedTableNext (.move part)))
        ((weightedTableAfter part).elim weightedTableStop weightedTableNext)
  | .row label => StackIndexEmbedding.statement weightedTableSlots
      (weightedTableTag.returningStatement (.move .collect) (WeightedTableRow.m label))

/-- Return every weighted signed row in the original order after the vertex header. -/
abbrev steinerUnaryWeightedCapacityTableMachine : FinTM2 where
  K := Fin 23
  k₀ := 19
  k₁ := 22
  Γ _ := WeightedTableSymbol
  Λ := WeightedTableLabel
  main := .read .header
  σ := WeightedTableRegister
  initialState := weightedTableInitial
  m := weightedTableProgram

@[ext]
private structure WeightedTableWords where
  input : List WeightedTableSymbol := []
  staged : List WeightedTableSymbol := []
  records : List WeightedTableSymbol := []
  answer : List WeightedTableSymbol := []
  send : List WeightedTableSymbol := []
  receive : List WeightedTableSymbol := []

private def weightedTableGet (words : WeightedTableWords) : WeightedTablePort → List WeightedTableSymbol
  | .input => words.input
  | .staged => words.staged
  | .records => words.records
  | .answer => words.answer
  | .send => words.send
  | .receive => words.receive

private def weightedTablePut (words : WeightedTableWords) (port : WeightedTablePort) (data : List WeightedTableSymbol) : WeightedTableWords :=
  match port with
  | .input => {words with input := data}
  | .staged => {words with staged := data}
  | .records => {words with records := data}
  | .answer => {words with answer := data}
  | .send => {words with send := data}
  | .receive => {words with receive := data}

private def weightedTableTapes (words : WeightedTableWords) (i : Fin 23) : List WeightedTableSymbol :=
  if i = 19 then words.input else if i = 20 then words.staged else if i = 21 then words.records else if i = 22 then words.answer
  else if i = 14 then words.send else if i = 18 then words.receive else []

private def weightedTableCfg (label : Option WeightedTableLabel) (words : WeightedTableWords) : steinerUnaryWeightedCapacityTableMachine.Cfg :=
  ⟨label,weightedTableInitial,weightedTableTapes words⟩

private abbrev WeightedTableRun (a b : steinerUnaryWeightedCapacityTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityTableMachine.step a (some b) time

private def weightedTableOne {a b : steinerUnaryWeightedCapacityTableMachine.Cfg}
    (step : steinerUnaryWeightedCapacityTableMachine.step a = some b) : WeightedTableRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedTableThen {a b c : steinerUnaryWeightedCapacityTableMachine.Cfg} {x y : ℕ}
    (first : WeightedTableRun a b x) (second : WeightedTableRun b c y) : WeightedTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedTableWithin {a b : steinerUnaryWeightedCapacityTableMachine.Cfg} {x y : ℕ}
    (run : WeightedTableRun a b x) (fits : x ≤ y) : WeightedTableRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedTableTapeRead (words : WeightedTableWords) (port : WeightedTablePort) :
    weightedTableTapes words (weightedTableSlot port) = weightedTableGet words port := by
  cases port <;> rfl

private theorem weightedTableTapeWrite (words : WeightedTableWords) (port : WeightedTablePort) (data : List WeightedTableSymbol) :
    Function.update (weightedTableTapes words) (weightedTableSlot port) data =
      weightedTableTapes (weightedTablePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedTableGetPut (words : WeightedTableWords) (port read : WeightedTablePort) (data : List WeightedTableSymbol) :
    weightedTableGet (weightedTablePut words port data) read = if read = port then data else weightedTableGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedTablePutPut (words : WeightedTableWords) (port : WeightedTablePort)
    (first second : List WeightedTableSymbol) :
    weightedTablePut (weightedTablePut words port first) port second = weightedTablePut words port second := by
  cases port <;> rfl

private theorem weightedTableWordsEq {a b : WeightedTableWords} (equal : ∀ port, weightedTableGet a port = weightedTableGet b port) :
    a = b :=
  WeightedTableWords.ext
    (equal .input) (equal .staged) (equal .records) (equal .answer) (equal .send) (equal .receive)

private def weightedTablePrepend (ports : List WeightedTablePort) (data : List WeightedTableSymbol)
    (words : WeightedTableWords) : WeightedTableWords :=
  ports.foldl (fun ws port => weightedTablePut ws port (data++weightedTableGet ws port)) words

private theorem weightedTablePrependRead (ports : List WeightedTablePort) (unique : ports.Nodup)
    (data : List WeightedTableSymbol) (words : WeightedTableWords) (port : WeightedTablePort) :
    weightedTableGet (weightedTablePrepend ports data words) port =
      if port ∈ ports then data++weightedTableGet words port else weightedTableGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedTablePrepend]
  | cons first rest ih =>
    let next := weightedTablePut words first (data++weightedTableGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedTableGet (weightedTablePrepend rest data next) port =
      if port ∈ first::rest then data++weightedTableGet words port else weightedTableGet words port
    rw [ih separate.2,weightedTableGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedTablePrependEmpty (ports : List WeightedTablePort) (unique : ports.Nodup) (words : WeightedTableWords) :
    weightedTablePrepend ports [] words = words := by
  apply weightedTableWordsEq
  intro port
  simp only [weightedTablePrependRead ports unique,List.nil_append,ite_self]

private theorem weightedTablePrependAppend (ports : List WeightedTablePort) (unique : ports.Nodup)
    (first second : List WeightedTableSymbol) (words : WeightedTableWords) :
    weightedTablePrepend ports first (weightedTablePrepend ports second words) = weightedTablePrepend ports (first++second) words := by
  apply weightedTableWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedTablePrependRead ports unique,present,List.append_assoc]

private theorem weightedTablePrependWrite (ports : List WeightedTablePort) (unique : ports.Nodup)
    (part : WeightedTablePort) (apart : part ∉ ports) (prefixWord data : List WeightedTableSymbol) (words : WeightedTableWords) :
    weightedTablePrepend ports prefixWord (weightedTablePut words part data) =
      weightedTablePut (weightedTablePrepend ports prefixWord words) part data := by
  apply weightedTableWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedTablePrependRead ports unique,weightedTableGetPut,apart]
  · simp [weightedTablePrependRead ports unique,weightedTableGetPut,same]

private theorem weightedTableKeepStepAux (ports : List WeightedTablePort) (symbol : WeightedTableSymbol)
    (rest : WeightedTableCode) (words : WeightedTableWords) :
    TM2.stepAux (weightedTableKeep ports rest)
        (some symbol,WeightedTableRow.initialState)
        (weightedTableTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedTableRow.initialState)
        (weightedTableTapes (weightedTablePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedTableKeep ports rest) _ (Function.update (weightedTableTapes words) (weightedTableSlot port)
        (symbol::weightedTableTapes words (weightedTableSlot port))) = _
    rw [weightedTableTapeRead,weightedTableTapeWrite]
    exact ih _

private theorem weightedTableMoveUnique (part : WeightedTableMove) : (weightedTableDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedTableMoveApart (part : WeightedTableMove) : weightedTableSource part ∉ weightedTableDestination part := by
  cases part <;> decide +revert

private theorem weightedTableMoveOne (part : WeightedTableMove) (symbol : WeightedTableSymbol) (tail : List WeightedTableSymbol)
    (words : WeightedTableWords) :
    steinerUnaryWeightedCapacityTableMachine.step
      (weightedTableCfg (some (.move part)) (weightedTablePut words (weightedTableSource part) (symbol::tail))) =
      some (weightedTableCfg (some (.move part))
        (weightedTablePut (weightedTablePrepend (weightedTableDestination part) [symbol] words) (weightedTableSource part) tail)) := by
  change some (TM2.stepAux (weightedTableProgram (.move part)) weightedTableInitial
    (weightedTableTapes (weightedTablePut words (weightedTableSource part) (symbol::tail)))) = _
  simp only [weightedTableProgram,weightedTablePop,TM2.stepAux,weightedTableTapeRead,weightedTableGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedTableTapeWrite,weightedTablePutPut]
  rw [weightedTableKeepStepAux,weightedTablePrependWrite _ (weightedTableMoveUnique part) _ (weightedTableMoveApart part)]
  rfl

private theorem weightedTableMoveLast (part : WeightedTableMove) (words : WeightedTableWords) :
    steinerUnaryWeightedCapacityTableMachine.step
      (weightedTableCfg (some (.move part)) (weightedTablePut words (weightedTableSource part) [])) =
      some (weightedTableCfg (weightedTableAfter part) (weightedTablePut words (weightedTableSource part) [])) := by
  change some (TM2.stepAux (weightedTableProgram (.move part)) weightedTableInitial
    (weightedTableTapes (weightedTablePut words (weightedTableSource part) []))) = _
  simp only [weightedTableProgram,weightedTablePop,TM2.stepAux,weightedTableTapeRead,weightedTableGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedTableTapeWrite,weightedTablePutPut]
  cases weightedTableAfter part <;> rfl

private def weightedTableMove (part : WeightedTableMove) (word : List WeightedTableSymbol) (words : WeightedTableWords) :
    WeightedTableRun (weightedTableCfg (some (.move part)) (weightedTablePut words (weightedTableSource part) word))
      (weightedTableCfg (weightedTableAfter part) (weightedTablePut
        (weightedTablePrepend (weightedTableDestination part) word.reverse words) (weightedTableSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedTablePrependEmpty _ (weightedTableMoveUnique part)]
    exact weightedTableOne (weightedTableMoveLast part words)
  | cons symbol word ih =>
    have first := weightedTableOne (weightedTableMoveOne part symbol word words)
    have all := weightedTableThen first (ih (weightedTablePrepend (weightedTableDestination part) [symbol] words))
    rw [weightedTablePrependAppend _ (weightedTableMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedTableInit (word : List WeightedTableSymbol) :
    initList steinerUnaryWeightedCapacityTableMachine word = weightedTableCfg (some (.read .header)) {input := word} := by
  apply congrArg (fun stk : Fin 23 → List WeightedTableSymbol =>
    (⟨some (.read .header),weightedTableInitial,stk⟩ : steinerUnaryWeightedCapacityTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedTableHalt (word : List WeightedTableSymbol) :
    haltList steinerUnaryWeightedCapacityTableMachine word = weightedTableCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 23 → List WeightedTableSymbol =>
    (⟨none,weightedTableInitial,stk⟩ : steinerUnaryWeightedCapacityTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedTableFieldApart (field : WeightedTableRead) : .input ∉ [weightedTableFieldPort field] := by
  cases field <;> decide +revert

private theorem weightedTableScanOne (field : WeightedTableRead) (symbol : WeightedTableSymbol) (tail : List WeightedTableSymbol)
    (words : WeightedTableWords) (different : symbol ≠ weightedTableMark) :
    steinerUnaryWeightedCapacityTableMachine.step
      (weightedTableCfg (some (.read field)) {words with input := symbol::tail}) =
      some (weightedTableCfg (some (.read field))
        {weightedTablePrepend [weightedTableFieldPort field] [symbol] words with input := tail}) := by
  change some (TM2.stepAux (weightedTableProgram (.read field)) weightedTableInitial
    (weightedTableTapes {words with input := symbol::tail})) = _
  simp only [weightedTableProgram,weightedTablePop,TM2.stepAux,weightedTableTapeRead,weightedTableGet,weightedTableTapeWrite,
    weightedTablePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [weightedTableKeepStepAux]
  change some (TM2.stepAux (weightedTableNext (.read field)) _ (weightedTableTapes
    (weightedTablePrepend [weightedTableFieldPort field] [symbol] (weightedTablePut words .input tail)))) = _
  rw [weightedTablePrependWrite _ (by simp) _ (weightedTableFieldApart field)]
  rfl

private theorem weightedTableScanEnd (field : WeightedTableRead) (tail : List WeightedTableSymbol) (words : WeightedTableWords) :
    steinerUnaryWeightedCapacityTableMachine.step
      (weightedTableCfg (some (.read field)) {words with input := weightedTableMark::tail}) =
      some (weightedTableCfg (some (weightedTableAfterField field)) {words with input := tail}) := by
  change some (⟨some (weightedTableAfterField field),weightedTableInitial,Function.update
    (weightedTableTapes {words with input := weightedTableMark::tail}) (weightedTableSlot .input) tail⟩ :
      steinerUnaryWeightedCapacityTableMachine.Cfg) = _
  rw [weightedTableTapeWrite]
  rfl

private def weightedTableScan (field : WeightedTableRead) (word tail : List WeightedTableSymbol) (words : WeightedTableWords)
    (safe : ∀ s ∈ word, s ≠ weightedTableMark) :
    WeightedTableRun (weightedTableCfg (some (.read field)) {words with input := word++weightedTableMark::tail})
      (weightedTableCfg (some (weightedTableAfterField field))
        {weightedTablePrepend [weightedTableFieldPort field] word.reverse words with input := tail}) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedTablePrependEmpty _ (by simp)]
    exact weightedTableOne (weightedTableScanEnd field tail words)
  | cons symbol word ih =>
    have first := weightedTableOne (weightedTableScanOne field symbol (word++weightedTableMark::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (weightedTablePrepend [weightedTableFieldPort field] [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := weightedTableThen first later
    rw [weightedTablePrependAppend _ (by simp)] at run
    simpa only [List.reverse_cons,List.cons_append,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem weightedTableSafe (word : List SteinerGraphSeedStartSymbol) :
    ∀ symbol ∈ weightedTableWrap word, symbol ≠ weightedTableMark := by
  intro symbol present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private def weightedTablePrepare (header : List SteinerGraphSeedStartSymbol) (rest : List WeightedTableSymbol) :
    let H := weightedTableWrap header
    WeightedTableRun (initList steinerUnaryWeightedCapacityTableMachine (H++weightedTableMark::rest))
      (weightedTableCfg (some (.read .packet)) {input := rest,records := H.reverse}) (H.length+1) := by
  dsimp only
  rw [weightedTableInit]
  simpa only [weightedTableFieldPort,weightedTableAfterField,weightedTablePrepend,weightedTableGet,weightedTablePut,
    List.foldl_cons,List.foldl_nil,List.append_nil] using
    weightedTableScan .header (weightedTableWrap header) rest {} (weightedTableSafe header)

private def weightedTableFeed (word : List SteinerGraphSeedStartSymbol) (rest saved : List WeightedTableSymbol) :
    let I := weightedTableWrap word
    WeightedTableRun (weightedTableCfg (some (.read .packet)) {input := I++weightedTableMark::rest,records := saved})
      (weightedTableCfg (some weightedTableRowStart) {input := rest,records := saved,send := I}) (2*I.length+2) := by
  let I := weightedTableWrap word
  have read := weightedTableScan .packet I rest {records := saved} (weightedTableSafe word)
  have send := weightedTableMove .send I.reverse {input := rest,records := saved}
  simp only [weightedTableFieldPort,weightedTableAfterField,weightedTableSource,weightedTableDestination,weightedTableAfter,
    weightedTablePrepend,weightedTablePut,weightedTableGet,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,
    List.length_reverse] at read send
  apply weightedTableWithin (weightedTableThen read send)
  simp only [I]
  omega

private theorem weightedTablePassive (rest saved : List WeightedTableSymbol) (i : Fin 23) (below : i.val < 19) :
    weightedTableTapes {input := rest,records := saved} i = [] := by
  have apart (j : Fin 23) (above : 19 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [weightedTableTapes,apart 19 (by decide),apart 21 (by decide)]

private theorem weightedTableBoundary (rest saved : List WeightedTableSymbol) (port : Fin 19) (hostPort : WeightedTablePort)
    (agrees : weightedTableSlots port = weightedTableSlot hostPort) (data : List SteinerGraphSeedStartSymbol)
    (cfg : WeightedTableRow.Cfg) (label : WeightedTableLabel)
    (atLabel : (weightedTableTag.returningConfiguration (.move .collect) cfg).l = some label)
    (atRegister : weightedTableTag.writeRegister cfg.var = weightedTableInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn weightedTableSlots weightedTableTag (.move .collect)
        (weightedTableTapes {input := rest,records := saved}) cfg =
      weightedTableCfg (some label) (weightedTablePut {input := rest,records := saved} hostPort (weightedTableWrap data)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton weightedTableSlots weightedTableTag (.move .collect) _
    (fun i => weightedTablePassive rest saved _ i.isLt) cfg port data label _ atLabel atRegister atTapes,agrees,weightedTableTapeWrite]
  rfl

private noncomputable def weightedTableRunChild (rest saved : List WeightedTableSymbol)
    {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (run : TM2OutputsInTime WeightedTableRow input (some output) time) :
    WeightedTableRun (weightedTableCfg (some weightedTableRowStart) {input := rest,records := saved,send := weightedTableWrap input})
      (weightedTableCfg (some (.move .collect)) {input := rest,records := saved,receive := weightedTableWrap output}) time := by
  have first := weightedTableBoundary rest saved 14 .send rfl input (initList WeightedTableRow input)
    weightedTableRowStart rfl rfl (fun _ => rfl)
  have last := weightedTableBoundary rest saved 18 .receive rfl output (haltList WeightedTableRow output)
    (.move .collect) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedTableSlots weightedTableTag (.move .collect)
    (weightedTableTapes {input := rest,records := saved}) (base := WeightedTableRow.m) (host := weightedTableProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def weightedTableRunPacket {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (rest saved : List WeightedTableSymbol) (run : TM2OutputsInTime WeightedTableRow input (some output) time) :
    WeightedTableRun (weightedTableCfg (some (.read .packet)) {input := weightedTableWrap input++weightedTableMark::rest,records := saved})
      (weightedTableCfg (some (.read .packet)) {input := rest,records := (weightedTableWrap output).reverse++saved})
      (time+2*input.length+output.length+3) := by
  have feed := weightedTableFeed input rest saved
  have child := weightedTableRunChild rest saved run
  have take := weightedTableMove .collect (weightedTableWrap output) {input := rest,records := saved}
  simp only [weightedTableSource,weightedTableDestination,weightedTableAfter,weightedTablePrepend,weightedTableGet,
    weightedTablePut,List.foldl_cons,List.foldl_nil] at take
  apply weightedTableWithin (weightedTableThen (weightedTableThen feed child) take)
  simp only [weightedTableWrap,List.length_map]
  omega

private theorem weightedTableNoPacket (saved : List WeightedTableSymbol) :
    steinerUnaryWeightedCapacityTableMachine.step (weightedTableCfg (some (.read .packet)) {records := saved}) =
      some (weightedTableCfg (some (.move .restore)) {records := saved}) := by
  change some (⟨some (.move .restore),weightedTableInitial,Function.update
    (weightedTableTapes {records := saved}) (weightedTableSlot .input) []⟩ : steinerUnaryWeightedCapacityTableMachine.Cfg) = _
  rw [weightedTableTapeWrite]
  rfl

private def weightedTableFinish (data : List WeightedTableSymbol) :
    WeightedTableRun (weightedTableCfg (some (.read .packet)) {records := data.reverse})
      (haltList steinerUnaryWeightedCapacityTableMachine data) (data.length+2) := by
  have done := weightedTableOne (weightedTableNoPacket data.reverse)
  have restore := weightedTableMove .restore data.reverse {}
  simp only [weightedTableSource,weightedTableDestination,weightedTableAfter,weightedTablePrepend,weightedTableGet,
    weightedTablePut,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse,List.append_nil] at restore
  rw [weightedTableHalt]
  apply weightedTableWithin (weightedTableThen done restore)
  omega

private theorem weightedTablePacketsCons {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) (rest : List (BinaryWeightedPairRow (Fin n))) :
    weightedTablePackets free ceiling supply (row::rest) =
      weightedTableWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)++weightedTableMark::
        weightedTablePackets free ceiling supply rest := by
  unfold weightedTablePackets weightedTablePacket
  simp only [List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]

private theorem weightedTablePacketBounds {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    rows.length ≤ (weightedTablePackets free ceiling supply rows).length ∧
      (weightedTableRecords free ceiling supply rows).length ≤ (weightedTablePackets free ceiling supply rows).length+rows.length := by
  induction rows with
  | nil => simp [weightedTablePackets,weightedTableRecords]
  | cons row rest ih =>
    rw [weightedTablePacketsCons]
    change rest.length+1 ≤
      (weightedTableWrap (encodeSteinerUnaryWeightedCapacityRow free ceiling supply row)++weightedTableMark::
        weightedTablePackets free ceiling supply rest).length ∧
      (weightedTableWrap (steinerUnaryWeightedCapacityRowAnswer free ceiling supply row)++
        weightedTableRecords free ceiling supply rest).length ≤ _
    have one := steinerUnaryWeightedCapacityRowAnswer_length_le free ceiling supply row
    simp only [weightedTableWrap,List.length_map,List.length_append,List.length_cons]
    omega

private theorem weightedTableClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private noncomputable def weightedTableRunRows {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) (saved : List WeightedTableSymbol) (limit : ℕ)
    (fits : (weightedTablePackets free ceiling supply rows).length ≤ limit) :
    let T := weightedTablePackets free ceiling supply rows
    let R := weightedTableRecords free ceiling supply rows
    let p := steinerUnaryWeightedCapacityRowMachine_polytime.time
    WeightedTableRun (weightedTableCfg (some (.read .packet)) {input := T,records := saved})
      (weightedTableCfg (some (.read .packet)) {records := R.reverse++saved})
      (rows.length*p.eval limit+2*T.length+R.length+rows.length) := by
  induction rows generalizing saved with
  | nil =>
    have nothing {a : steinerUnaryWeightedCapacityTableMachine.Cfg} : WeightedTableRun a a 0 := ⟨⟨0,rfl⟩,le_rfl⟩
    simpa only [weightedTablePackets,weightedTableRecords,List.flatMap_nil,List.reverse_nil,List.length_nil,List.nil_append,
      Nat.zero_mul,Nat.mul_zero,Nat.zero_add] using (nothing (a := weightedTableCfg (some (.read .packet)) {records := saved}))
  | cons row rest ih =>
    let T := weightedTablePackets free ceiling supply rest
    let R := weightedTableRecords free ceiling supply rest
    let I := encodeSteinerUnaryWeightedCapacityRow free ceiling supply row
    let O := steinerUnaryWeightedCapacityRowAnswer free ceiling supply row
    let p := steinerUnaryWeightedCapacityRowMachine_polytime.time
    have headShape : weightedTablePackets free ceiling supply (row::rest) = weightedTableWrap I++weightedTableMark::T :=
      weightedTablePacketsCons free ceiling supply row rest
    rw [headShape] at fits
    have size : (weightedTableWrap I++weightedTableMark::T).length = I.length+T.length+1 := by
      simp only [weightedTableWrap,List.length_append,List.length_map,List.length_cons]
      omega
    rw [size] at fits
    have time := weightedTableClockMono p (show I.length ≤ limit by omega)
    change p.eval I.length ≤ p.eval limit at time
    have child := steinerUnaryWeightedCapacityRowMachine_polytime.outputsFun ⟨n,free,ceiling,supply,row⟩
    change TM2OutputsInTime WeightedTableRow (I.map id) (some (O.map id)) (p.eval I.length) at child
    simp only [List.map_id] at child
    have first := weightedTableRunPacket T saved child
    have tail := ih ((weightedTableWrap O).reverse++saved) (show T.length ≤ limit by omega)
    have run := weightedTableThen first tail
    change WeightedTableRun (weightedTableCfg (some (.read .packet)) {
        input := weightedTablePackets free ceiling supply (row::rest)
        records := saved })
      (weightedTableCfg (some (.read .packet)) {
        records := (weightedTableWrap O++R).reverse++saved })
      ((rest.length+1)*p.eval limit+2*(weightedTablePackets free ceiling supply (row::rest)).length+
        (weightedTableWrap O++R).length+(rest.length+1))
    rw [headShape,List.reverse_append,List.append_assoc]
    apply weightedTableWithin run
    change p.eval I.length+2*I.length+O.length+3+(rest.length*p.eval limit+2*T.length+R.length+rest.length) ≤
      (rest.length+1)*p.eval limit+2*(weightedTableWrap I++weightedTableMark::T).length+
        (weightedTableWrap O++R).length+(rest.length+1)
    rw [size,Nat.add_mul (rest.length) 1,Nat.one_mul]
    simp only [weightedTableWrap,List.length_append,List.length_map]
    omega

/-- The full signed capacity frame has at most twice the supplied input length. -/
theorem steinerUnaryWeightedCapacityTableAnswer_length_le {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    (steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows).length ≤
      2*(encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows).length := by
  have bounds := weightedTablePacketBounds free ceiling supply rows
  rw [weightedTableAnswerShape]
  simp only [encodeSteinerUnaryWeightedCapacityTable,List.length_append,List.length_cons]
  omega

/-- Each request is processed once, and restoring the full result takes linear extra work. -/
noncomputable def steinerUnaryWeightedCapacityTableTime (size : ℕ) : ℕ :=
  size*steinerUnaryWeightedCapacityRowMachine_polytime.time.eval size+8*size+5

/-- Construct the complete signed residual input on the native machine. -/
noncomputable def steinerUnaryWeightedCapacityTableMachine_run {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows
    TM2OutputsInTime steinerUnaryWeightedCapacityTableMachine input
      (some (steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows))
      (steinerUnaryWeightedCapacityTableTime input.length) := by
  let H := weightedTableHeader n
  let T := weightedTablePackets free ceiling supply rows
  let R := weightedTableRecords free ceiling supply rows
  let X := (encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows).length
  let p := steinerUnaryWeightedCapacityRowMachine_polytime.time
  have xSize : X = H.length+T.length+1 := by
    change (H++weightedTableMark::T).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have bounds : rows.length ≤ T.length ∧ R.length ≤ T.length+rows.length :=
    weightedTablePacketBounds free ceiling supply rows
  have first := weightedTablePrepare (encodeSteinerUnaryResidualGraph (n := n) []) T
  have scan := weightedTableRunRows free ceiling supply rows H.reverse X (by change T.length ≤ X; omega)
  have last := weightedTableFinish (H++R)
  rw [List.reverse_append] at last
  have run := weightedTableThen (weightedTableThen first scan) last
  have countFits : rows.length ≤ X := by omega
  have calls : rows.length*p.eval X ≤ X*p.eval X := Nat.mul_le_mul_right _ countFits
  have shape : steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows = H++R :=
    weightedTableAnswerShape free ceiling supply rows
  dsimp only
  rw [shape]
  apply weightedTableWithin run
  change H.length+1+(rows.length*p.eval X+2*T.length+R.length+rows.length)+((H++R).length+2) ≤ X*p.eval X+8*X+5
  rw [List.length_append]
  omega

/-- The signed weighted table is native polynomial-time in the supplied header and row frames. -/
noncomputable def steinerUnaryWeightedCapacityTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × List (BinaryWeightedPairRow (Fin n)) =>
        match request with
        | ⟨_,free,ceiling,supply,rows⟩ => encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows)
      id (fun request => match request with
        | ⟨_,free,ceiling,supply,rows⟩ => steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows) where
  tm := steinerUnaryWeightedCapacityTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*steinerUnaryWeightedCapacityRowMachine_polytime.time+Polynomial.C 8*Polynomial.X+Polynomial.C 5
  outputsFun request := by
    rcases request with ⟨n,free,ceiling,supply,rows⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      steinerUnaryWeightedCapacityTableTime] using steinerUnaryWeightedCapacityTableMachine_run free ceiling supply rows

end OnlineReachabilityPreservers
