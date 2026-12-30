import OnlineReachabilityPreservers.SteinerUnaryThinDemandMachine

/-! Carry the current fractional table through chronological native thin arrivals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A framing symbol separates inputs outside the mounted demand alphabet. -/
abbrev SteinerThinTraceSymbol := Unit ⊕ SteinerGraphSeedStartSymbol
private def thinTraceMark : SteinerThinTraceSymbol := Sum.inl ()
private def thinTraceWrap (data : List SteinerGraphSeedStartSymbol) : List SteinerThinTraceSymbol :=
  data.map Sum.inr
private def thinTraceTable (cells : List (List Bool)) : List SteinerThinTraceSymbol :=
  thinTraceWrap ((encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol)
private def thinTraceCountWord (count : ℕ) : List SteinerGraphSeedStartSymbol :=
  List.replicate count (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]

private def thinTracePacket {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) : List SteinerThinTraceSymbol :=
  let frame := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply
  thinTraceWrap frame.1++thinTraceMark::(thinTraceWrap frame.2++[thinTraceMark])

private def thinTracePackets {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) : List SteinerThinTraceSymbol :=
  demands.flatMap fun demand => thinTracePacket arcs keys ceiling factor samples demand supply

/-- Supply the starting table once, then the two static fragments of each arrival. -/
def encodeSteinerUnaryThinTrace {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) :
    List SteinerThinTraceSymbol :=
  thinTraceTable cells++thinTraceMark::thinTracePackets arcs keys ceiling factor samples demands supply

private def thinTraceRecord {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (updated : List (List Bool) × ℕ) (demand : Fin n × Fin n) : List SteinerThinTraceSymbol :=
  thinTraceWrap (steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2++
    steinerGraphSeedEarlyDivider::thinTraceCountWord updated.2)

/-- Save each service record and cut count, and feed the new table to the following arrival. -/
def steinerThinNativeTraceFrom {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (supply : ℕ) :
    List (Fin n × Fin n) → List (List Bool) → List SteinerThinTraceSymbol × List (List Bool)
  | [], cells => ([],cells)
  | demand::rest, cells =>
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let later := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply rest updated.1
    (thinTraceRecord samples factor updated demand++later.1,later.2)

/-- Running a prefix gives exactly the same records and state when more demands arrive later. -/
theorem steinerThinNativeTraceFrom_append {n : ℕ} (arcs keys : List (Fin n × Fin n))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (supply : ℕ)
    (earlier later : List (Fin n × Fin n)) (cells : List (List Bool)) :
    let first := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply earlier cells
    let second := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply later first.2
    steinerThinNativeTraceFrom arcs keys ceiling factor samples supply (earlier++later) cells =
      (first.1++second.1,second.2) := by
  induction earlier generalizing cells with
  | nil => rfl
  | cons demand earlier ih =>
    simp only [List.cons_append,steinerThinNativeTraceFrom,ih,List.append_assoc]

/-- The trace ends in the exact fractional state of the ordered reference fold. -/
theorem steinerThinNativeTraceFrom_refines {n labels width : ℕ}
    (arcs keys demands : List (Fin n × Fin n)) (simple : arcs.Nodup) (complete : ∀ e, e ∈ keys)
    (reachable : ∀ demand ∈ demands, Reach arcs.toFinset demand.1 demand.2)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling factor : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = arcs.toFinset.card)
    (widthFits : arcs.toFinset.card.log2+1 < 2^width) (samples : List (BinaryThinThresholdRow n))
    (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width)
    (invariant : ∀ e ∈ arcs.toFinset, table.read e ≤ arcs.toFinset.card.log2+1) :
    let graph := arcs.toFinset
    let out := steinerThinNativeTraceFrom arcs keys ceiling factor samples graph.card demands cells
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending out.2 width ∧
      ending.read = demands.foldl (fun load demand => thinCoverStep graph demand load) table.read ∧
      ∀ e ∈ graph, ending.read e ≤ graph.card.log2+1 := by
  induction demands generalizing table cells with
  | nil => exact ⟨table,encoded,rfl,invariant⟩
  | cons demand rest ih =>
    let graph := arcs.toFinset
    let updated := steinerThinLoadStep arcs keys cells ceiling demand graph.card
    obtain ⟨next,represented,loads,_,_,boundedNext⟩ := steinerThinLoadStep_refines arcs keys demand
      (reachable demand List.mem_cons_self) simple complete code numeric bounded base ceiling size supply widthFits
      table cells encoded invariant
    change EncodesThinLoadTable next updated.1 width at represented
    obtain ⟨ending,finish,exactLoads,keptInvariant⟩ := ih
      (fun d present => reachable d (List.mem_cons_of_mem _ present)) next updated.1 represented boundedNext
    change ending.read = _ at exactLoads
    rw [loads] at exactLoads
    exact ⟨ending,finish,exactLoads,keptInvariant⟩

/-- The chronological service records precede an outer delimiter and the final table. -/
def steinerUnaryThinTraceAnswer {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) :
    List SteinerThinTraceSymbol :=
  let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply demands cells
  result.1++thinTraceMark::thinTraceTable result.2

private abbrev ThinTraceDemand := steinerUnaryThinDemandMachine
private instance : Fintype ThinTraceDemand.Λ := ThinTraceDemand.ΛFin
private instance : Fintype ThinTraceDemand.σ := ThinTraceDemand.σFin

private inductive ThinTraceRead where
  | initial | prefix | suffix | service | count
  deriving DecidableEq

private instance : Fintype ThinTraceRead where
  elems := {.initial,.prefix,.suffix,.service,.count}
  complete := by intro part; cases part <;> simp

private inductive ThinTraceMove where
  | sendSuffix | sendTable | sendPrefix | receiveTable | finalTable | finalRecords
  deriving DecidableEq

private instance : Fintype ThinTraceMove where
  elems := {.sendSuffix,.sendTable,.sendPrefix,.receiveTable,.finalTable,.finalRecords}
  complete := by intro part; cases part <;> simp

private inductive ThinTraceLabel where
  | read (part : ThinTraceRead) | move (part : ThinTraceMove) | separator
  | demand (label : ThinTraceDemand.Λ)
  deriving Fintype

private inductive ThinTracePort where
  | pending | prefix | suffix | table | records | answer | send | receive
  deriving DecidableEq

private def thinTraceSlot : ThinTracePort → Fin 76
  | .pending => 70
  | .prefix => 71
  | .suffix => 72
  | .table => 73
  | .records => 74
  | .answer => 75
  | .send => 65
  | .receive => 69

private abbrev ThinTraceRegister := Option SteinerThinTraceSymbol × ThinTraceDemand.σ
private abbrev ThinTraceCode := StackMachineTag.Program (Fin 76) SteinerThinTraceSymbol ThinTraceLabel ThinTraceRegister
private def thinTraceInitial : ThinTraceRegister := (none,ThinTraceDemand.initialState)
private def thinTraceNext (label : ThinTraceLabel) : ThinTraceCode :=
  load (fun _ => thinTraceInitial) (goto fun _ => label)
private def thinTraceStop : ThinTraceCode := load (fun _ => thinTraceInitial) halt
private def thinTracePop (port : ThinTracePort) (rest : ThinTraceCode) : ThinTraceCode :=
  pop (thinTraceSlot port) (fun _ seen => (seen,ThinTraceDemand.initialState)) rest
private def thinTraceSave (port : ThinTracePort) (rest : ThinTraceCode) : ThinTraceCode :=
  push (thinTraceSlot port) (fun r => r.1.getD thinTraceMark) rest

private def thinTraceDemandStart : ThinTraceLabel := .demand ThinTraceDemand.main

private def thinTraceReadFrom : ThinTraceRead → ThinTracePort
  | .initial | .prefix | .suffix => .pending
  | .service | .count => .receive
private def thinTraceReadInto : ThinTraceRead → ThinTracePort
  | .initial => .table
  | .prefix => .prefix
  | .suffix => .suffix
  | .service | .count => .records
private def thinTraceDelimiter : ThinTraceRead → SteinerThinTraceSymbol
  | .initial | .prefix | .suffix => thinTraceMark
  | .service => Sum.inr steinerGraphSeedEarlyDivider
  | .count => Sum.inr (steinerGraphSeedWordSymbol none)
private def thinTraceReadKeep : ThinTraceRead → Bool
  | .service | .count => true
  | _ => false
private def thinTraceAfterRead : ThinTraceRead → ThinTraceLabel
  | .initial => .read .prefix
  | .prefix => .read .suffix
  | .suffix => .move .sendSuffix
  | .service => .read .count
  | .count => .move .receiveTable

private def thinTraceMoveFrom : ThinTraceMove → ThinTracePort
  | .sendSuffix => .suffix
  | .sendTable | .finalTable => .table
  | .sendPrefix => .prefix
  | .receiveTable => .receive
  | .finalRecords => .records
private def thinTraceMoveInto : ThinTraceMove → ThinTracePort
  | .sendSuffix | .sendTable | .sendPrefix => .send
  | .receiveTable => .table
  | .finalTable | .finalRecords => .answer
private def thinTraceAfterMove : ThinTraceMove → Option ThinTraceLabel
  | .sendSuffix => some (.move .sendTable)
  | .sendTable => some (.move .sendPrefix)
  | .sendPrefix => some thinTraceDemandStart
  | .receiveTable => some (.read .prefix)
  | .finalTable => some .separator
  | .finalRecords => none

private def thinTraceTag : StackMachineTag SteinerGraphSeedStartSymbol SteinerThinTraceSymbol
    ThinTraceDemand.Λ ThinTraceLabel ThinTraceDemand.σ ThinTraceRegister where
  writeSymbol := Sum.inr
  readSymbol
    | Sum.inl _ => none
    | Sum.inr data => some data
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .demand
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinTraceSlots : Fin 70 ↪ Fin 76 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 76 → ℕ) same)

private def thinTraceProgram : ThinTraceLabel → ThinTraceCode
  | .read part => thinTracePop (thinTraceReadFrom part) <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (thinTraceDelimiter part)))
          (if thinTraceReadKeep part then thinTraceSave (thinTraceReadInto part) (thinTraceNext (thinTraceAfterRead part))
            else thinTraceNext (thinTraceAfterRead part))
          (thinTraceSave (thinTraceReadInto part) (thinTraceNext (.read part))))
        (if part = .prefix then thinTraceNext (.move .finalTable) else thinTraceStop)
  | .move part => thinTracePop (thinTraceMoveFrom part) <|
      branch (fun r => r.1.isSome) (thinTraceSave (thinTraceMoveInto part) (thinTraceNext (.move part)))
        ((thinTraceAfterMove part).elim thinTraceStop thinTraceNext)
  | .separator => push (thinTraceSlot .answer) (fun _ => thinTraceMark) (thinTraceNext (.move .finalRecords))
  | .demand label => StackIndexEmbedding.statement thinTraceSlots
      (thinTraceTag.returningStatement (.read .service) (ThinTraceDemand.m label))

/-- One native machine consumes chronological demand frames and carries the updated table. -/
abbrev steinerUnaryThinTraceMachine : FinTM2 where
  K := Fin 76
  k₀ := 70
  k₁ := 75
  Γ _ := SteinerThinTraceSymbol
  Λ := ThinTraceLabel
  main := .read .initial
  σ := ThinTraceRegister
  initialState := thinTraceInitial
  m := thinTraceProgram

private structure ThinTraceWords where
  pending : List SteinerThinTraceSymbol := []
  storedPrefix : List SteinerThinTraceSymbol := []
  suffix : List SteinerThinTraceSymbol := []
  table : List SteinerThinTraceSymbol := []
  records : List SteinerThinTraceSymbol := []
  answer : List SteinerThinTraceSymbol := []
  send : List SteinerThinTraceSymbol := []
  receive : List SteinerThinTraceSymbol := []

private def thinTraceGet (words : ThinTraceWords) : ThinTracePort → List SteinerThinTraceSymbol
  | .pending => words.pending
  | .prefix => words.storedPrefix
  | .suffix => words.suffix
  | .table => words.table
  | .records => words.records
  | .answer => words.answer
  | .send => words.send
  | .receive => words.receive

private def thinTracePut (words : ThinTraceWords) (port : ThinTracePort) (data : List SteinerThinTraceSymbol) : ThinTraceWords :=
  match port with
  | .pending => {words with pending := data}
  | .prefix => {words with storedPrefix := data}
  | .suffix => {words with suffix := data}
  | .table => {words with table := data}
  | .records => {words with records := data}
  | .answer => {words with answer := data}
  | .send => {words with send := data}
  | .receive => {words with receive := data}

private def thinTraceTapes (words : ThinTraceWords) (i : Fin 76) : List SteinerThinTraceSymbol :=
  if i = 70 then words.pending else if i = 71 then words.storedPrefix else if i = 72 then words.suffix
  else if i = 73 then words.table else if i = 74 then words.records else if i = 75 then words.answer
  else if i = 65 then words.send else if i = 69 then words.receive else []

private def thinTraceCfg (label : Option ThinTraceLabel) (words : ThinTraceWords) : steinerUnaryThinTraceMachine.Cfg :=
  ⟨label,thinTraceInitial,thinTraceTapes words⟩

private abbrev ThinTraceRun (first last : steinerUnaryThinTraceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinTraceMachine.step first (some last) time

private def thinTraceOne {first last : steinerUnaryThinTraceMachine.Cfg}
    (step : steinerUnaryThinTraceMachine.step first = some last) : ThinTraceRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinTraceThen {a b c : steinerUnaryThinTraceMachine.Cfg} {x y : ℕ}
    (first : ThinTraceRun a b x) (later : ThinTraceRun b c y) : ThinTraceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first later

private def thinTraceWithin {a b : steinerUnaryThinTraceMachine.Cfg} {x y : ℕ}
    (run : ThinTraceRun a b x) (fits : x ≤ y) : ThinTraceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinTraceTapeRead (words : ThinTraceWords) (port : ThinTracePort) :
    thinTraceTapes words (thinTraceSlot port) = thinTraceGet words port := by
  cases port <;> rfl

private theorem thinTraceTapeWrite (words : ThinTraceWords) (port : ThinTracePort) (data : List SteinerThinTraceSymbol) :
    Function.update (thinTraceTapes words) (thinTraceSlot port) data = thinTraceTapes (thinTracePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinTraceGetPut (words : ThinTraceWords) (port read : ThinTracePort) (data : List SteinerThinTraceSymbol) :
    thinTraceGet (thinTracePut words port data) read = if read = port then data else thinTraceGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinTracePutPut (words : ThinTraceWords) (port : ThinTracePort) (first second : List SteinerThinTraceSymbol) :
    thinTracePut (thinTracePut words port first) port second = thinTracePut words port second := by
  cases port <;> rfl

private theorem thinTracePutComm (words : ThinTraceWords) {first second : ThinTracePort} (apart : first ≠ second)
    (a b : List SteinerThinTraceSymbol) :
    thinTracePut (thinTracePut words first a) second b = thinTracePut (thinTracePut words second b) first a := by
  cases first <;> cases second <;> first | exact False.elim (apart rfl) | rfl

private def thinTracePrepend (port : ThinTracePort) (data : List SteinerThinTraceSymbol) (words : ThinTraceWords) : ThinTraceWords :=
  thinTracePut words port (data++thinTraceGet words port)

private theorem thinTracePrependAppend (port : ThinTracePort) (a b : List SteinerThinTraceSymbol) (words : ThinTraceWords) :
    thinTracePrepend port a (thinTracePrepend port b words) = thinTracePrepend port (a++b) words := by
  simp only [thinTracePrepend,thinTraceGetPut,ite_true,thinTracePutPut,List.append_assoc]

private theorem thinTracePrependPut (words : ThinTraceWords) {src dst : ThinTracePort} (apart : dst ≠ src)
    (data stored : List SteinerThinTraceSymbol) :
    thinTracePrepend dst data (thinTracePut words src stored) = thinTracePut (thinTracePrepend dst data words) src stored := by
  unfold thinTracePrepend
  rw [thinTraceGetPut,ite_eq_right apart,thinTracePutComm words apart.symm]

private theorem thinTracePrependNil (port : ThinTracePort) (words : ThinTraceWords) : thinTracePrepend port [] words = words := by
  cases port <;> cases words <;> rfl

private theorem thinTraceSaveAux (port : ThinTracePort) (symbol : SteinerThinTraceSymbol) (rest : ThinTraceCode) (words : ThinTraceWords) :
    TM2.stepAux (thinTraceSave port rest) (some symbol,ThinTraceDemand.initialState) (thinTraceTapes words) =
      TM2.stepAux rest (some symbol,ThinTraceDemand.initialState) (thinTraceTapes (thinTracePrepend port [symbol] words)) := by
  change TM2.stepAux rest _ (Function.update (thinTraceTapes words) (thinTraceSlot port)
    (symbol::thinTraceTapes words (thinTraceSlot port))) = _
  rw [thinTraceTapeRead,thinTraceTapeWrite]
  rfl

private theorem thinTraceReadApart (part : ThinTraceRead) : thinTraceReadInto part ≠ thinTraceReadFrom part := by
  cases part <;> decide +revert

private theorem thinTraceMoveApart (part : ThinTraceMove) : thinTraceMoveInto part ≠ thinTraceMoveFrom part := by
  cases part <;> decide +revert

private theorem thinTraceReadElement (part : ThinTraceRead) (symbol : SteinerThinTraceSymbol)
    (tail : List SteinerThinTraceSymbol) (words : ThinTraceWords) (different : symbol ≠ thinTraceDelimiter part) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some (.read part))
      (thinTracePut words (thinTraceReadFrom part) (symbol::tail))) =
        some (thinTraceCfg (some (.read part))
          (thinTracePut (thinTracePrepend (thinTraceReadInto part) [symbol] words) (thinTraceReadFrom part) tail)) := by
  change some (TM2.stepAux (thinTraceProgram (.read part)) thinTraceInitial
    (thinTraceTapes (thinTracePut words (thinTraceReadFrom part) (symbol::tail)))) = _
  simp only [thinTraceProgram,thinTracePop,TM2.stepAux,thinTraceTapeRead,thinTraceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,decide_false,
    Bool.cond_false,thinTraceTapeWrite,thinTracePutPut]
  rw [thinTraceSaveAux,thinTracePrependPut _ (thinTraceReadApart part)]
  rfl

private def thinTraceReadMarker (part : ThinTraceRead) : List SteinerThinTraceSymbol :=
  if thinTraceReadKeep part then [thinTraceDelimiter part] else []

private theorem thinTraceReadEnd (part : ThinTraceRead) (tail : List SteinerThinTraceSymbol) (words : ThinTraceWords) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some (.read part))
      (thinTracePut words (thinTraceReadFrom part) (thinTraceDelimiter part::tail))) =
        some (thinTraceCfg (some (thinTraceAfterRead part))
          (thinTracePut (thinTracePrepend (thinTraceReadInto part) (thinTraceReadMarker part) words)
            (thinTraceReadFrom part) tail)) := by
  change some (TM2.stepAux (thinTraceProgram (.read part)) thinTraceInitial
    (thinTraceTapes (thinTracePut words (thinTraceReadFrom part) (thinTraceDelimiter part::tail)))) = _
  simp only [thinTraceProgram,thinTracePop,TM2.stepAux,thinTraceTapeRead,thinTraceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,decide_true,thinTraceTapeWrite,thinTracePutPut,
    thinTraceReadMarker]
  cases thinTraceReadKeep part with
  | false =>
    simp only [Bool.false_eq_true,ite_false,thinTracePrependNil]
    rfl
  | true =>
    simp only [ite_true]
    rw [thinTraceSaveAux,thinTracePrependPut _ (thinTraceReadApart part)]
    rfl

private def thinTraceReadWord (part : ThinTraceRead) (word tail : List SteinerThinTraceSymbol) (words : ThinTraceWords)
    (safe : ∀ s ∈ word, s ≠ thinTraceDelimiter part) :
    ThinTraceRun (thinTraceCfg (some (.read part))
      (thinTracePut words (thinTraceReadFrom part) (word++thinTraceDelimiter part::tail)))
      (thinTraceCfg (some (thinTraceAfterRead part)) (thinTracePut
        (thinTracePrepend (thinTraceReadInto part) (thinTraceReadMarker part++word.reverse) words)
          (thinTraceReadFrom part) tail)) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,List.append_nil]
    exact thinTraceOne (thinTraceReadEnd part tail words)
  | cons symbol word ih =>
    have first := thinTraceOne (thinTraceReadElement part symbol (word++thinTraceDelimiter part::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (thinTracePrepend (thinTraceReadInto part) [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := thinTraceThen first later
    rw [thinTracePrependAppend] at run
    simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem thinTraceMoveElement (part : ThinTraceMove) (symbol : SteinerThinTraceSymbol)
    (tail : List SteinerThinTraceSymbol) (words : ThinTraceWords) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some (.move part))
      (thinTracePut words (thinTraceMoveFrom part) (symbol::tail))) =
        some (thinTraceCfg (some (.move part))
          (thinTracePut (thinTracePrepend (thinTraceMoveInto part) [symbol] words) (thinTraceMoveFrom part) tail)) := by
  change some (TM2.stepAux (thinTraceProgram (.move part)) thinTraceInitial
    (thinTraceTapes (thinTracePut words (thinTraceMoveFrom part) (symbol::tail)))) = _
  simp only [thinTraceProgram,thinTracePop,TM2.stepAux,thinTraceTapeRead,thinTraceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinTraceTapeWrite,thinTracePutPut]
  rw [thinTraceSaveAux,thinTracePrependPut _ (thinTraceMoveApart part)]
  rfl

private theorem thinTraceMoveEnd (part : ThinTraceMove) (words : ThinTraceWords) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some (.move part)) (thinTracePut words (thinTraceMoveFrom part) [])) =
      some (thinTraceCfg (thinTraceAfterMove part) (thinTracePut words (thinTraceMoveFrom part) [])) := by
  change some (TM2.stepAux (thinTraceProgram (.move part)) thinTraceInitial
    (thinTraceTapes (thinTracePut words (thinTraceMoveFrom part) []))) = _
  simp only [thinTraceProgram,thinTracePop,TM2.stepAux,thinTraceTapeRead,thinTraceGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinTraceTapeWrite,thinTracePutPut]
  cases thinTraceAfterMove part <;> rfl

private def thinTraceMoveWord (part : ThinTraceMove) (word : List SteinerThinTraceSymbol) (words : ThinTraceWords) :
    ThinTraceRun (thinTraceCfg (some (.move part)) (thinTracePut words (thinTraceMoveFrom part) word))
      (thinTraceCfg (thinTraceAfterMove part) (thinTracePut
        (thinTracePrepend (thinTraceMoveInto part) word.reverse words) (thinTraceMoveFrom part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinTracePrependNil]
    exact thinTraceOne (thinTraceMoveEnd part words)
  | cons symbol word ih =>
    have first := thinTraceOne (thinTraceMoveElement part symbol word words)
    have run := thinTraceThen first (ih (thinTracePrepend (thinTraceMoveInto part) [symbol] words))
    rw [thinTracePrependAppend] at run
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem thinTraceInit (word : List SteinerThinTraceSymbol) :
    initList steinerUnaryThinTraceMachine word = thinTraceCfg (some (.read .initial)) {pending := word} := by
  apply congrArg (fun stk : Fin 76 → List SteinerThinTraceSymbol =>
    (⟨some (.read .initial),thinTraceInitial,stk⟩ : steinerUnaryThinTraceMachine.Cfg))
  funext i
  simp [steinerUnaryThinTraceMachine,thinTraceTapes]

private theorem thinTraceHalt (word : List SteinerThinTraceSymbol) :
    haltList steinerUnaryThinTraceMachine word = thinTraceCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 76 → List SteinerThinTraceSymbol => (⟨none,thinTraceInitial,stk⟩ : steinerUnaryThinTraceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinTraceWrapSafe (word : List SteinerGraphSeedStartSymbol) :
    ∀ s ∈ thinTraceWrap word, s ≠ thinTraceMark := by
  intro s occurs
  obtain ⟨item,_,rfl⟩ := List.mem_map.mp occurs
  intro equal
  cases equal

private def thinTracePrepare (cells : List (List Bool)) (later : List SteinerThinTraceSymbol) :
    ThinTraceRun (initList steinerUnaryThinTraceMachine (thinTraceTable cells++thinTraceMark::later))
      (thinTraceCfg (some (.read .prefix)) {pending := later,table := (thinTraceTable cells).reverse})
      ((thinTraceTable cells).length+1) := by
  rw [thinTraceInit]
  simpa only [thinTraceReadFrom,thinTraceReadInto,thinTraceDelimiter,thinTraceReadMarker,thinTraceReadKeep,thinTraceAfterRead,
    Bool.false_eq_true,ite_false,thinTracePrepend,thinTraceGet,thinTracePut,List.nil_append,List.append_nil] using
    thinTraceReadWord .initial (thinTraceTable cells) later {} (thinTraceWrapSafe _)

private theorem thinTraceNoArrival (table records : List SteinerThinTraceSymbol) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some (.read .prefix)) {table := table,records := records}) =
      some (thinTraceCfg (some (.move .finalTable)) {table := table,records := records}) := by
  change some (⟨some (.move .finalTable),thinTraceInitial,Function.update
    (thinTraceTapes {table := table,records := records}) (thinTraceSlot .pending) []⟩ :
      steinerUnaryThinTraceMachine.Cfg) = _
  rw [thinTraceTapeWrite]
  rfl

private theorem thinTraceSeparator (table records : List SteinerThinTraceSymbol) :
    steinerUnaryThinTraceMachine.step (thinTraceCfg (some .separator) {answer := table,records := records}) =
      some (thinTraceCfg (some (.move .finalRecords)) {answer := thinTraceMark::table,records := records}) := by
  change some (⟨some (.move .finalRecords),thinTraceInitial,Function.update
    (thinTraceTapes {answer := table,records := records}) (thinTraceSlot .answer) (thinTraceMark::table)⟩ :
      steinerUnaryThinTraceMachine.Cfg) = _
  rw [thinTraceTapeWrite]
  rfl

private def thinTraceFinish (table records : List SteinerThinTraceSymbol) :
    ThinTraceRun (thinTraceCfg (some (.read .prefix)) {table := table.reverse,records := records.reverse})
      (haltList steinerUnaryThinTraceMachine (records++thinTraceMark::table)) (table.length+records.length+4) := by
  have noneLeft := thinTraceOne (thinTraceNoArrival table.reverse records.reverse)
  have tableRun := thinTraceMoveWord .finalTable table.reverse {records := records.reverse}
  have divider := thinTraceOne (thinTraceSeparator table records.reverse)
  have recordRun := thinTraceMoveWord .finalRecords records.reverse {answer := thinTraceMark::table}
  simp only [thinTraceMoveFrom,thinTraceMoveInto,thinTraceAfterMove,thinTracePut,thinTraceGet,thinTracePrepend,
    List.reverse_reverse,List.append_nil,List.length_reverse] at tableRun recordRun
  rw [thinTraceHalt]
  apply thinTraceWithin (thinTraceThen (thinTraceThen (thinTraceThen noneLeft tableRun) divider) recordRun)
  omega

private def thinTraceOpenPacket (left right : List SteinerGraphSeedStartSymbol)
    (table later saved : List SteinerThinTraceSymbol) :
    let before := thinTraceWrap left
    let after := thinTraceWrap right
    ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
        pending := before++thinTraceMark::(after++thinTraceMark::later)
        table := table.reverse
        records := saved })
      (thinTraceCfg (some thinTraceDemandStart) {pending := later,records := saved,send := before++table++after})
      (2*before.length+2*after.length+table.length+5) := by
  let L := thinTraceWrap left
  let R := thinTraceWrap right
  have prefixRun := thinTraceReadWord .prefix L (R++thinTraceMark::later) {table := table.reverse,records := saved}
    (thinTraceWrapSafe left)
  have suffixRun := thinTraceReadWord .suffix R later
    {storedPrefix := L.reverse,table := table.reverse,records := saved} (thinTraceWrapSafe right)
  have sendSuffix := thinTraceMoveWord .sendSuffix R.reverse {
    pending := later
    storedPrefix := L.reverse
    table := table.reverse
    records := saved }
  have sendTable := thinTraceMoveWord .sendTable table.reverse {
    pending := later
    storedPrefix := L.reverse
    records := saved
    send := R }
  have sendPrefix := thinTraceMoveWord .sendPrefix L.reverse {pending := later,records := saved,send := table++R}
  simp only [thinTraceReadFrom,thinTraceReadInto,thinTraceDelimiter,thinTraceReadMarker,thinTraceReadKeep,thinTraceAfterRead,
    Bool.false_eq_true,ite_false,thinTracePrepend,thinTraceGet,thinTracePut,List.nil_append,List.append_nil] at prefixRun suffixRun
  simp only [thinTraceMoveFrom,thinTraceMoveInto,thinTraceAfterMove,thinTracePut,thinTraceGet,thinTracePrepend,
    List.reverse_reverse,List.append_nil,List.length_reverse] at sendSuffix sendTable sendPrefix
  have run := thinTraceThen (thinTraceThen (thinTraceThen (thinTraceThen prefixRun suffixRun) sendSuffix) sendTable) sendPrefix
  change ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
      pending := L++thinTraceMark::(R++thinTraceMark::later)
      table := table.reverse
      records := saved })
    (thinTraceCfg (some thinTraceDemandStart) {pending := later,records := saved,send := L++table++R})
    (2*L.length+2*R.length+table.length+5)
  rw [List.append_assoc]
  apply thinTraceWithin run
  omega

private theorem thinTracePassive (pending records : List SteinerThinTraceSymbol) (i : Fin 76) (below : i.val < 70) :
    thinTraceTapes {pending := pending,records := records} i = [] := by
  have apart (j : Fin 76) (above : 70 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinTraceTapes,apart 70 (by decide),apart 74 (by decide)]

private theorem thinTraceBoundary (pending records : List SteinerThinTraceSymbol)
    (port : Fin 70) (hostPort : ThinTracePort) (portEq : thinTraceSlots port = thinTraceSlot hostPort)
    (data : List SteinerGraphSeedStartSymbol) (cfg : ThinTraceDemand.Cfg) (label : ThinTraceLabel)
    (atLabel : (thinTraceTag.returningConfiguration (.read .service) cfg).l = some label)
    (atRegister : thinTraceTag.writeRegister cfg.var = thinTraceInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn thinTraceSlots thinTraceTag (.read .service)
      (thinTraceTapes {pending := pending,records := records}) cfg =
        thinTraceCfg (some label) (thinTracePut {pending := pending,records := records} hostPort (thinTraceWrap data)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton thinTraceSlots thinTraceTag (.read .service) _
    (fun i => thinTracePassive pending records _ i.isLt) cfg port data label _ atLabel atRegister atTapes,
    portEq,thinTraceTapeWrite]
  rfl

private noncomputable def thinTraceRunDemand (later saved : List SteinerThinTraceSymbol)
    {input output : List SteinerGraphSeedStartSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinTraceDemand input (some output) time) :
    ThinTraceRun (thinTraceCfg (some thinTraceDemandStart) {pending := later,records := saved,send := thinTraceWrap input})
      (thinTraceCfg (some (.read .service)) {pending := later,records := saved,receive := thinTraceWrap output}) time := by
  have first := thinTraceBoundary later saved 65 .send rfl input (initList ThinTraceDemand input)
    thinTraceDemandStart rfl rfl (fun _ => rfl)
  have last := thinTraceBoundary later saved 69 .receive rfl output (haltList ThinTraceDemand output)
    (.read .service) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run thinTraceSlots thinTraceTag (.read .service)
    (thinTraceTapes {pending := later,records := saved}) (base := ThinTraceDemand.m) (host := thinTraceProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem thinTraceServiceSafe {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (cells : List (List Bool)) (demand : Fin n × Fin n) :
    ∀ s ∈ thinTraceWrap (steinerUnaryThinRoundedServiceAnswer samples factor cells demand.1 demand.2),
      s ≠ thinTraceDelimiter .service := by
  rw [steinerUnaryThinRoundedServiceAnswer_arcs]
  intro s present
  obtain ⟨item,mem,rfl⟩ := List.mem_map.mp present
  rcases List.mem_cons.mp mem with rfl | arc
  · intro eq
    cases eq
  · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp arc
    intro eq
    cases eq

private def thinTraceRecordFrame (service : List SteinerThinTraceSymbol) (count : ℕ) : List SteinerThinTraceSymbol :=
  service++thinTraceDelimiter .service::
    (List.replicate count (Sum.inr (steinerGraphSeedWordSymbol (some true)))++[thinTraceDelimiter .count])

private theorem thinTraceRecord_eq {n : ℕ} (samples : List (BinaryThinThresholdRow n)) (factor : List Bool)
    (updated : List (List Bool) × ℕ) (demand : Fin n × Fin n) :
    thinTraceRecord samples factor updated demand =
      thinTraceRecordFrame (thinTraceWrap (steinerUnaryThinRoundedServiceAnswer samples factor updated.1 demand.1 demand.2))
        updated.2 := by
  simp only [thinTraceRecord,thinTraceRecordFrame,thinTraceWrap,thinTraceCountWord,thinTraceDelimiter,
    List.map_append,List.map_cons,List.map_replicate,List.map_nil]

private def thinTraceCollect (service table later saved : List SteinerThinTraceSymbol) (count : ℕ)
    (safe : ∀ s ∈ service, s ≠ thinTraceDelimiter .service) :
    let record := thinTraceRecordFrame service count
    ThinTraceRun (thinTraceCfg (some (.read .service)) {pending := later,records := saved,receive := record++table})
      (thinTraceCfg (some (.read .prefix)) {pending := later,table := table.reverse,records := record.reverse++saved})
      ((record++table).length+3) := by
  let tally : List SteinerThinTraceSymbol := List.replicate count (Sum.inr (steinerGraphSeedWordSymbol (some true)))
  let M := thinTraceDelimiter .service
  let E := thinTraceDelimiter .count
  have tallySafe : ∀ s ∈ tally, s ≠ E := by
    intro s present
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp present
    change (Sum.inr (steinerGraphSeedWordSymbol (some true)) : SteinerThinTraceSymbol) ≠
      Sum.inr (steinerGraphSeedWordSymbol none)
    decide
  have serviceRun := thinTraceReadWord .service service (tally++E::table) {pending := later,records := saved} safe
  have countRun := thinTraceReadWord .count tally table {pending := later,records := M::(service.reverse++saved)} tallySafe
  have tableRun := thinTraceMoveWord .receiveTable table
    {pending := later,records := E::(tally.reverse++M::(service.reverse++saved))}
  simp only [thinTraceReadFrom,thinTraceReadInto,thinTraceReadMarker,thinTraceReadKeep,thinTraceAfterRead,
    ite_true,thinTracePrepend,thinTraceGet,thinTracePut,List.cons_append,List.nil_append] at serviceRun countRun
  simp only [thinTraceMoveFrom,thinTraceMoveInto,thinTraceAfterMove,thinTracePut,thinTraceGet,thinTracePrepend,List.append_nil]
    at tableRun
  change ThinTraceRun (thinTraceCfg (some (.read .service)) {
      pending := later
      records := saved
      receive := (service++M::(tally++[E]))++table })
    (thinTraceCfg (some (.read .prefix)) {
      pending := later
      table := table.reverse
      records := (service++M::(tally++[E])).reverse++saved })
    (((service++M::(tally++[E]))++table).length+3)
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,
    List.nil_append,List.length_append,List.length_cons]
  apply thinTraceWithin (thinTraceThen (thinTraceThen serviceRun countRun) tableRun)
  omega

private theorem thinTraceChildReturn {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    thinTraceWrap (steinerUnaryThinDemandAnswer arcs keys cells ceiling factor samples demand supply) =
      thinTraceRecord samples factor updated demand++thinTraceTable updated.1 := by
  rw [steinerUnaryThinDemandAnswer_payload]
  dsimp only
  rw [thinTraceRecord_eq]
  simp only [thinTraceRecordFrame,thinTraceWrap,thinTraceTable,thinTraceDelimiter,List.map_append,List.map_cons,
    List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]

private theorem thinTraceEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private noncomputable def thinTraceReturnLimit (size : ℕ) : ℕ :=
  size+steinerFinTM2PushBound ThinTraceDemand*steinerUnaryThinDemandMachine_polytime.time.eval size

private noncomputable def thinTraceArrivalTime (size : ℕ) : ℕ :=
  steinerUnaryThinDemandMachine_polytime.time.eval size+2*size+thinTraceReturnLimit size+8

private noncomputable def thinTraceArrival {n : ℕ} (arcs keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n))
    (demand : Fin n × Fin n) (supply : ℕ) (later saved : List SteinerThinTraceSymbol) (limit : ℕ)
    (fits : (thinTraceTable cells).length+(thinTracePacket arcs keys ceiling factor samples demand supply++later).length ≤ limit) :
    let updated := steinerThinLoadStep arcs keys cells ceiling demand supply
    let record := thinTraceRecord samples factor updated demand
    PProd
      (ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
          pending := thinTracePacket arcs keys ceiling factor samples demand supply++later
          table := (thinTraceTable cells).reverse
          records := saved })
        (thinTraceCfg (some (.read .prefix)) {
          pending := later
          table := (thinTraceTable updated.1).reverse
          records := record.reverse++saved })
        (thinTraceArrivalTime limit))
      (record.length ≤ thinTraceReturnLimit limit) := by
  let frame := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply
  let L := thinTraceWrap frame.1
  let R := thinTraceWrap frame.2
  let C := thinTraceTable cells
  let I := encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply
  let O := steinerUnaryThinDemandAnswer arcs keys cells ceiling factor samples demand supply
  let U := steinerThinLoadStep arcs keys cells ceiling demand supply
  let T := thinTraceTable U.1
  let G := thinTraceWrap (steinerUnaryThinRoundedServiceAnswer samples factor U.1 demand.1 demand.2)
  let D := thinTraceRecord samples factor U demand
  let p := steinerUnaryThinDemandMachine_polytime.time
  let c := steinerFinTM2PushBound ThinTraceDemand
  let Z := thinTraceReturnLimit limit
  have openShape : thinTracePacket arcs keys ceiling factor samples demand supply++later =
      L++thinTraceMark::(R++thinTraceMark::later) := by
    change (L++thinTraceMark::(R++[thinTraceMark]))++later = _
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have inputShape : thinTraceWrap I = L++C++R := by
    change thinTraceWrap (encodeSteinerUnaryThinDemand arcs keys cells ceiling factor samples demand supply) = _
    rw [encodeSteinerUnaryThinDemand_cells]
    simp only [L,R,C,thinTraceTable,thinTraceWrap,List.map_append]
    rfl
  have sizeI : I.length = L.length+C.length+R.length := by
    have len := congrArg List.length inputShape
    simpa only [thinTraceWrap,List.length_map,List.length_append] using len
  have packetSize : (L++thinTraceMark::(R++thinTraceMark::later)).length =
      L.length+R.length+later.length+2 := by
    simp only [List.length_append,List.length_cons]
    omega
  change C.length+(thinTracePacket arcs keys ceiling factor samples demand supply++later).length ≤ limit at fits
  rw [openShape,packetSize] at fits
  have timeBound := thinTraceEvalMono p (show I.length ≤ limit by omega)
  change p.eval I.length ≤ p.eval limit at timeBound
  have tested := steinerUnaryThinDemandMachine_polytime.outputsFun ⟨n,arcs,keys,cells,ceiling,factor,samples,demand,supply⟩
  change TM2OutputsInTime ThinTraceDemand (I.map id) (some (O.map id)) (p.eval I.length) at tested
  simp only [List.map_id] at tested
  have outBound := steinerFinTM2OutputLength_le ThinTraceDemand tested
  change O.length ≤ I.length+c*p.eval I.length at outBound
  have spendBound := Nat.mul_le_mul_left c timeBound
  have outputFits : O.length ≤ Z := by
    change O.length ≤ limit+c*p.eval limit
    omega
  have outShape : thinTraceWrap O = D++T := thinTraceChildReturn arcs keys cells ceiling factor samples demand supply
  have outSize : O.length = D.length+T.length := by
    have len := congrArg List.length outShape
    simpa only [thinTraceWrap,List.length_map,List.length_append] using len
  have recordFits : D.length ≤ Z := by omega
  have prepared := thinTraceOpenPacket frame.1 frame.2 C later saved
  change ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
      pending := L++thinTraceMark::(R++thinTraceMark::later)
      table := C.reverse
      records := saved })
    (thinTraceCfg (some thinTraceDemandStart) {pending := later,records := saved,send := L++C++R})
    (2*L.length+2*R.length+C.length+5) at prepared
  rw [← openShape,← inputShape] at prepared
  have child := thinTraceRunDemand later saved tested
  have collection := thinTraceCollect G T later saved U.2 (thinTraceServiceSafe samples factor U.1 demand)
  have recordShape : D = thinTraceRecordFrame G U.2 := thinTraceRecord_eq samples factor U demand
  change ThinTraceRun (thinTraceCfg (some (.read .service)) {
      pending := later
      records := saved
      receive := thinTraceRecordFrame G U.2++T })
    (thinTraceCfg (some (.read .prefix)) {
      pending := later
      table := T.reverse
      records := (thinTraceRecordFrame G U.2).reverse++saved })
    ((thinTraceRecordFrame G U.2++T).length+3) at collection
  rw [← recordShape,← outShape] at collection
  have run := thinTraceThen (thinTraceThen prepared child) collection
  refine ⟨thinTraceWithin run ?_,recordFits⟩
  change 2*L.length+2*R.length+C.length+5+p.eval I.length+((thinTraceWrap O).length+3) ≤
    p.eval limit+2*limit+Z+8
  simp only [thinTraceWrap,List.length_map]
  omega

private theorem thinTraceTableLength {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    (thinTraceTable (steinerThinLoadStep arcs keys cells ceiling demand supply).1).length = (thinTraceTable cells).length := by
  simpa only [thinTraceTable,thinTraceWrap,List.length_map] using
    steinerThinLoadStep_tableLength arcs keys cells ceiling demand supply

private theorem thinTraceFinalTableLength {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) (cells : List (List Bool)) :
    (thinTraceTable (steinerThinNativeTraceFrom arcs keys ceiling factor samples supply demands cells).2).length =
      (thinTraceTable cells).length := by
  induction demands generalizing cells with
  | nil => rfl
  | cons demand rest ih =>
    rw [steinerThinNativeTraceFrom]
    exact (ih (steinerThinLoadStep arcs keys cells ceiling demand supply).1).trans
      (thinTraceTableLength arcs keys cells ceiling demand supply)

private noncomputable def thinTraceArrivals {n : ℕ} (arcs keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n))
    (demands : List (Fin n × Fin n)) (supply : ℕ) (saved : List SteinerThinTraceSymbol) (limit : ℕ)
    (fits : (thinTraceTable cells).length+(thinTracePackets arcs keys ceiling factor samples demands supply).length ≤ limit) :
    let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply demands cells
    PProd
      (ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
          pending := thinTracePackets arcs keys ceiling factor samples demands supply
          table := (thinTraceTable cells).reverse
          records := saved })
        (thinTraceCfg (some (.read .prefix)) {
          table := (thinTraceTable result.2).reverse
          records := result.1.reverse++saved })
        (demands.length*thinTraceArrivalTime limit))
      (result.1.length ≤ demands.length*thinTraceReturnLimit limit) := by
  induction demands generalizing saved cells with
  | nil =>
    have nothing {a : steinerUnaryThinTraceMachine.Cfg} : ThinTraceRun a a 0 := ⟨⟨0,rfl⟩,le_rfl⟩
    exact ⟨by simpa only [thinTracePackets,steinerThinNativeTraceFrom,List.flatMap_nil,List.length_nil,List.reverse_nil,
      List.nil_append,Nat.zero_mul] using (nothing (a := thinTraceCfg (some (.read .prefix))
        {table := (thinTraceTable cells).reverse,records := saved})),by simp [steinerThinNativeTraceFrom]⟩
  | cons demand rest ih =>
    let later := thinTracePackets arcs keys ceiling factor samples rest supply
    let packet := thinTracePacket arcs keys ceiling factor samples demand supply
    let U := steinerThinLoadStep arcs keys cells ceiling demand supply
    let recording := thinTraceRecord samples factor U demand
    let result := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply rest U.1
    change (thinTraceTable cells).length+(packet++later).length ≤ limit at fits
    have first := thinTraceArrival arcs keys cells ceiling factor samples demand supply later saved limit fits
    have cellsSize : (thinTraceTable U.1).length = (thinTraceTable cells).length :=
      thinTraceTableLength arcs keys cells ceiling demand supply
    have nextFits : (thinTraceTable U.1).length+later.length ≤ limit := by
      rw [cellsSize]
      rw [List.length_append] at fits
      omega
    have tail := ih U.1 (recording.reverse++saved) nextFits
    have run := thinTraceThen first.1 tail.1
    change PProd
      (ThinTraceRun (thinTraceCfg (some (.read .prefix)) {
          pending := packet++later
          table := (thinTraceTable cells).reverse
          records := saved })
        (thinTraceCfg (some (.read .prefix)) {
          table := (thinTraceTable result.2).reverse
          records := (recording++result.1).reverse++saved })
        ((rest.length+1)*thinTraceArrivalTime limit))
      ((recording++result.1).length ≤ (rest.length+1)*thinTraceReturnLimit limit)
    constructor
    · rw [List.reverse_append,List.append_assoc,Nat.add_mul,Nat.one_mul,Nat.add_comm (rest.length*thinTraceArrivalTime limit)]
      exact run
    · rw [List.length_append,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add first.2 tail.2).trans_eq (Nat.add_comm ..)

private theorem thinTracePackets_count_le {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) :
    demands.length ≤ (thinTracePackets arcs keys ceiling factor samples demands supply).length := by
  induction demands with
  | nil => simp
  | cons demand rest ih =>
    change rest.length+1 ≤ (thinTracePacket arcs keys ceiling factor samples demand supply++
      thinTracePackets arcs keys ceiling factor samples rest supply).length
    rw [List.length_append]
    unfold thinTracePacket
    simp only [List.length_append,List.length_cons]
    omega

/-- The archived table size stays fixed, so the number of arrivals multiplies a single per-frame bound. -/
noncomputable def steinerUnaryThinTraceTime (size : ℕ) : ℕ :=
  size*(thinTraceArrivalTime size+thinTraceReturnLimit size)+2*size+5

/-- The native trace returns one service record per demand and the final table. -/
noncomputable def steinerUnaryThinTraceMachine_run {n : ℕ} (arcs keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (demands : List (Fin n × Fin n)) (supply : ℕ) :
    let input := encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples demands supply
    TM2OutputsInTime steinerUnaryThinTraceMachine input
      (some (steinerUnaryThinTraceAnswer arcs keys cells ceiling factor samples demands supply))
      (steinerUnaryThinTraceTime input.length) := by
  let T := thinTraceTable cells
  let D := thinTracePackets arcs keys ceiling factor samples demands supply
  let X := (encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples demands supply).length
  let F := steinerThinNativeTraceFrom arcs keys ceiling factor samples supply demands cells
  let a := thinTraceArrivalTime X
  let b := thinTraceReturnLimit X
  have size : X = T.length+D.length+1 := by
    change (T++thinTraceMark::D).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have opening := thinTracePrepare cells D
  have work := thinTraceArrivals arcs keys cells ceiling factor samples demands supply [] X (by change T.length+D.length ≤ X; omega)
  have tableSize : (thinTraceTable F.2).length = T.length :=
    thinTraceFinalTableLength arcs keys ceiling factor samples demands supply cells
  have ending := thinTraceFinish (thinTraceTable F.2) F.1
  have all := work.1
  change ThinTraceRun (thinTraceCfg (some (.read .prefix)) {pending := D,table := T.reverse})
    (thinTraceCfg (some (.read .prefix)) {table := (thinTraceTable F.2).reverse,records := F.1.reverse++[]})
    (demands.length*a) at all
  rw [List.append_nil] at all
  have resultBound : F.1.length ≤ demands.length*b := work.2
  have countFits := (thinTracePackets_count_le arcs keys ceiling factor samples demands supply).trans
    (show D.length ≤ X by omega)
  have cost := Nat.mul_le_mul_right (a+b) countFits
  rw [Nat.mul_add] at cost
  change ThinTraceRun (initList steinerUnaryThinTraceMachine (T++thinTraceMark::D))
    (haltList steinerUnaryThinTraceMachine (F.1++thinTraceMark::thinTraceTable F.2)) (X*(a+b)+2*X+5)
  apply thinTraceWithin (thinTraceThen (thinTraceThen opening all) ending)
  change T.length+1+demands.length*a+((thinTraceTable F.2).length+F.1.length+4) ≤ X*(a+b)+2*X+5
  omega

/-- The chronological trace has a uniform native polynomial in its supplied frame length. -/
noncomputable def steinerUnaryThinTraceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) ×
        List Bool × List Bool × List (BinaryThinThresholdRow n) × List (Fin n × Fin n) × ℕ =>
        match input with
        | ⟨_,arcs,keys,cells,ceiling,factor,samples,demands,supply⟩ =>
          encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples demands supply)
      id (fun input => match input with
        | ⟨_,arcs,keys,cells,ceiling,factor,samples,demands,supply⟩ =>
          steinerUnaryThinTraceAnswer arcs keys cells ceiling factor samples demands supply) where
  tm := steinerUnaryThinTraceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let p := steinerUnaryThinDemandMachine_polytime.time
    let z := Polynomial.X+Polynomial.C (steinerFinTM2PushBound ThinTraceDemand)*p
    Polynomial.X*(p+Polynomial.C 2*Polynomial.X+z+Polynomial.C 8+z)+Polynomial.C 2*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    rcases input with ⟨n,arcs,keys,cells,ceiling,factor,samples,demands,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryThinTraceTime,thinTraceArrivalTime,thinTraceReturnLimit] using
      steinerUnaryThinTraceMachine_run arcs keys cells ceiling factor samples demands supply


/-- The stated execution allowance is exactly the native polynomial evaluated at the frame length. -/
theorem steinerUnaryThinTraceTime_eval (size : ℕ) :
    steinerUnaryThinTraceMachine_polytime.time.eval size = steinerUnaryThinTraceTime size := by
  simp only [steinerUnaryThinTraceMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinTraceTime,thinTraceArrivalTime,thinTraceReturnLimit]

/-- The same clock also applies when a larger bound for the frame length is used. -/
theorem steinerUnaryThinTraceTime_mono : Monotone steinerUnaryThinTraceTime := by
  intro first last order
  rw [← steinerUnaryThinTraceTime_eval,← steinerUnaryThinTraceTime_eval,
    Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

end OnlineReachabilityPreservers
