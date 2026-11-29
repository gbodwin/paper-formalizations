import OnlineReachabilityPreservers.SteinerUnaryWeightedStoredTrace

/-! Run the weighted request sequence with one current native table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Separate the initial table and each request from the next request in an outer alphabet. -/
abbrev SteinerWeightedStoredTraceSymbol := Unit ⊕ SteinerWeightedStoredLoopSymbol
private abbrev StoredTraceSymbol := SteinerWeightedStoredTraceSymbol
private def storedTraceMark : StoredTraceSymbol := Sum.inl ()
private def storedTraceLoopMark : StoredTraceSymbol := Sum.inr (Sum.inl ())
private def storedTraceWrap (word : List SteinerWeightedStoredLoopSymbol) : List StoredTraceSymbol := word.map Sum.inr
private def storedTraceTable {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) : List StoredTraceSymbol :=
  storedTraceWrap ((steinerUnaryWeightedStoredStepTable rows).map Sum.inr)

private def storedTraceRequest {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) : List StoredTraceSymbol :=
  storedTraceWrap (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling [] request.source request.target supply fuel)

private def storedTracePackets {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) : List StoredTraceSymbol :=
  requests.flatMap fun request => storedTraceRequest arcs ceiling supply fuel request++[storedTraceMark]

/-- The initial table is followed by fixed frames for the requests in arrival order. -/
def encodeSteinerUnaryWeightedStoredTrace {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) : List StoredTraceSymbol :=
  storedTraceTable rows++storedTraceMark::storedTracePackets arcs ceiling supply fuel requests

private def storedTraceCutWord {n : ℕ} (cut : List (Fin n × Fin n)) : List StoredTraceSymbol :=
  storedTraceWrap ((steinerUnaryWeightedStoredStepReport cut).map Sum.inr)

private def storedTraceRecord {n : ℕ} (cut : List (Fin n × Fin n)) : List StoredTraceSymbol :=
  storedTraceCutWord cut++[storedTraceLoopMark]

/-- The output contains the flattened chronological cut reports and the final table. -/
def steinerUnaryWeightedStoredTraceAnswer {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) : List StoredTraceSymbol :=
  let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests rows
  out.2.flatMap storedTraceRecord++storedTraceMark::storedTraceTable out.1

private theorem storedTraceChildInput {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    storedTraceWrap (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling rows request.source request.target supply fuel) =
      storedTraceRequest arcs ceiling supply fuel request++storedTraceTable rows := by
  rw [encodeSteinerUnaryWeightedStoredLoop_append]
  simp only [storedTraceWrap,storedTraceRequest,storedTraceTable,List.map_append]

private theorem storedTraceChildOutput {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let out := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel rows
    storedTraceWrap (steinerUnaryWeightedStoredLoopAnswer arcs request.free ceiling rows request.source request.target supply fuel) =
      out.2.flatMap storedTraceRecord++storedTraceLoopMark::storedTraceTable out.1 := by
  let out := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel rows
  let record (cut : List (Fin n × Fin n)) : List SteinerWeightedStoredLoopSymbol :=
    (steinerUnaryWeightedStoredStepReport cut).map Sum.inr++[Sum.inl ()]
  have history (cuts : List (List (Fin n × Fin n))) : (cuts.flatMap record).map Sum.inr = cuts.flatMap storedTraceRecord := by
    induction cuts with
    | nil => rfl
    | cons cut cuts ih =>
      have one : (record cut).map Sum.inr = storedTraceRecord cut := by
        simp only [record,storedTraceRecord,storedTraceCutWord,storedTraceWrap,storedTraceLoopMark,List.map_append,List.map_singleton]
      simp only [List.flatMap_cons,List.map_append,one,ih]
  change ((out.2.flatMap record)++Sum.inl ()::(steinerUnaryWeightedStoredStepTable out.1).map Sum.inr).map Sum.inr = _
  simp only [List.map_append,List.map_cons,history,storedTraceLoopMark,storedTraceTable,storedTraceWrap]
  rfl

private abbrev StoredTraceChild := steinerUnaryWeightedStoredLoopMachine
private instance : Fintype StoredTraceChild.Λ := StoredTraceChild.ΛFin
private instance : Fintype StoredTraceChild.σ := StoredTraceChild.σFin

private inductive StoredTraceField where
  | initial | request
  deriving DecidableEq

private instance : Fintype StoredTraceField where
  elems := {.initial,.request}
  complete := by intro field; cases field <;> simp

private inductive StoredTraceMove where
  | installInitial | parkTable | sendTable | feedRequest | parkReply | installReply | parkFinal | returnFinal | returnHistory
  deriving DecidableEq

private instance : Fintype StoredTraceMove where
  elems := {.installInitial,.parkTable,.sendTable,.feedRequest,.parkReply,.installReply,.parkFinal,.returnFinal,.returnHistory}
  complete := by intro part; cases part <;> simp

private inductive StoredTraceLabel where
  | read (field : StoredTraceField) | inspect | report | seal | move (part : StoredTraceMove) | child (label : StoredTraceChild.Λ)
  deriving Fintype

private inductive StoredTracePort where
  | request | reply | input | answer | table | staged | fixed | history
  deriving DecidableEq

private def storedTraceSlot : StoredTracePort → Fin 72
  | .request => 59
  | .reply => 60
  | .input => 66
  | .answer => 67
  | .table => 68
  | .staged => 69
  | .fixed => 70
  | .history => 71

private abbrev StoredTraceRegister := Option StoredTraceSymbol × StoredTraceChild.σ
private abbrev StoredTraceCode := StackMachineTag.Program (Fin 72) StoredTraceSymbol StoredTraceLabel StoredTraceRegister

private def storedTraceInitial : StoredTraceRegister := (none,StoredTraceChild.initialState)
private def storedTraceNext (label : StoredTraceLabel) : StoredTraceCode := load (fun _ => storedTraceInitial) (goto fun _ => label)
private def storedTraceStop : StoredTraceCode := load (fun _ => storedTraceInitial) halt
private def storedTracePop (port : StoredTracePort) (rest : StoredTraceCode) : StoredTraceCode :=
  pop (storedTraceSlot port) (fun _ s => (s,StoredTraceChild.initialState)) rest
private def storedTraceKeep (ports : List StoredTracePort) (rest : StoredTraceCode) : StoredTraceCode :=
  ports.foldr (fun port code => push (storedTraceSlot port) (fun r => r.1.getD storedTraceMark) code) rest

private def storedTraceChildStart : StoredTraceLabel := .child StoredTraceChild.main

private def storedTraceReadRest : StoredTraceField → List StoredTracePort
  | .initial => [.staged]
  | .request => [.fixed]

private def storedTraceReadNext : StoredTraceField → StoredTraceLabel
  | .initial => .move .installInitial
  | .request => .move .parkTable

private def storedTraceSource : StoredTraceMove → StoredTracePort
  | .installInitial | .sendTable | .installReply | .returnFinal => .staged
  | .parkTable | .parkFinal => .table
  | .feedRequest => .fixed
  | .parkReply => .reply
  | .returnHistory => .history

private def storedTraceDestination : StoredTraceMove → List StoredTracePort
  | .installInitial | .installReply => [.table]
  | .parkTable | .parkReply | .parkFinal => [.staged]
  | .sendTable | .feedRequest => [.request]
  | .returnFinal | .returnHistory => [.answer]

private def storedTraceAfter : StoredTraceMove → Option StoredTraceLabel
  | .installInitial | .installReply => some (.read .request)
  | .parkTable => some (.move .sendTable)
  | .sendTable => some (.move .feedRequest)
  | .feedRequest => some storedTraceChildStart
  | .parkReply => some (.move .installReply)
  | .parkFinal => some (.move .returnFinal)
  | .returnFinal => some .seal
  | .returnHistory => none

private def storedTraceTag :
    StackMachineTag SteinerWeightedStoredLoopSymbol StoredTraceSymbol StoredTraceChild.Λ StoredTraceLabel StoredTraceChild.σ
      StoredTraceRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inl () => none
    | .inr raw => some raw
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedTraceSlots : Fin 66 ↪ Fin 72 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 72 → ℕ) same)

private def storedTraceIsMark : Option StoredTraceSymbol → Bool
  | some (.inl ()) => true
  | _ => false

private def storedTraceIsLoopMark : Option StoredTraceSymbol → Bool
  | some (.inr (.inl ())) => true
  | _ => false

private def storedTraceProgram : StoredTraceLabel → StoredTraceCode
  | .read field => storedTracePop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedTraceIsMark r.1) (storedTraceNext (storedTraceReadNext field))
          (storedTraceKeep (storedTraceReadRest field) (storedTraceNext (.read field))))
        (if field = .request then storedTraceNext (.move .parkFinal) else storedTraceStop)
  | .inspect => storedTracePop .reply <|
      branch (fun r => r.1.isSome)
        (branch (fun r => storedTraceIsLoopMark r.1) (storedTraceNext (.move .parkReply))
          (storedTraceKeep [.history] (storedTraceNext .report)))
        storedTraceStop
  | .report => storedTracePop .reply <|
      branch (fun r => r.1.isSome)
        (storedTraceKeep [.history] (branch (fun r => storedTraceIsLoopMark r.1) (storedTraceNext .inspect) (storedTraceNext .report)))
        storedTraceStop
  | .seal => push (storedTraceSlot .answer) (fun _ => storedTraceMark) (storedTraceNext (.move .returnHistory))
  | .move part => storedTracePop (storedTraceSource part) <|
      branch (fun r => r.1.isSome) (storedTraceKeep (storedTraceDestination part) (storedTraceNext (.move part)))
        ((storedTraceAfter part).elim storedTraceStop storedTraceNext)
  | .child label => StackIndexEmbedding.statement storedTraceSlots
      (storedTraceTag.returningStatement .inspect (StoredTraceChild.m label))

/-- Process every prepared weighted request natively with the preceding request's final table. -/
abbrev steinerUnaryWeightedStoredTraceMachine : FinTM2 where
  K := Fin 72
  k₀ := 66
  k₁ := 67
  Γ _ := StoredTraceSymbol
  Λ := StoredTraceLabel
  main := .read .initial
  σ := StoredTraceRegister
  initialState := storedTraceInitial
  m := storedTraceProgram

@[ext]
private structure StoredTraceWords where
  request : List StoredTraceSymbol := []
  reply : List StoredTraceSymbol := []
  input : List StoredTraceSymbol := []
  answer : List StoredTraceSymbol := []
  table : List StoredTraceSymbol := []
  staged : List StoredTraceSymbol := []
  fixed : List StoredTraceSymbol := []
  history : List StoredTraceSymbol := []

private def storedTraceGet (words : StoredTraceWords) : StoredTracePort → List StoredTraceSymbol
  | .request => words.request
  | .reply => words.reply
  | .input => words.input
  | .answer => words.answer
  | .table => words.table
  | .staged => words.staged
  | .fixed => words.fixed
  | .history => words.history

private def storedTracePut (words : StoredTraceWords) (port : StoredTracePort) (data : List StoredTraceSymbol) : StoredTraceWords :=
  match port with
  | .request => {words with request := data}
  | .reply => {words with reply := data}
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .table => {words with table := data}
  | .staged => {words with staged := data}
  | .fixed => {words with fixed := data}
  | .history => {words with history := data}

private def storedTraceTapes (words : StoredTraceWords) (i : Fin 72) : List StoredTraceSymbol :=
  if i = 59 then words.request else if i = 60 then words.reply else if i = 66 then words.input else
  if i = 67 then words.answer else if i = 68 then words.table else if i = 69 then words.staged else
  if i = 70 then words.fixed else if i = 71 then words.history else []

private def storedTraceCfg (label : Option StoredTraceLabel) (words : StoredTraceWords) : steinerUnaryWeightedStoredTraceMachine.Cfg :=
  ⟨label,storedTraceInitial,storedTraceTapes words⟩
private abbrev StoredTraceRun (a b : steinerUnaryWeightedStoredTraceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStoredTraceMachine.step a (some b) time

private def storedTraceOne {a b : steinerUnaryWeightedStoredTraceMachine.Cfg}
    (step : steinerUnaryWeightedStoredTraceMachine.step a = some b) : StoredTraceRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def storedTraceThen {a b c : steinerUnaryWeightedStoredTraceMachine.Cfg} {x y : ℕ}
    (first : StoredTraceRun a b x) (second : StoredTraceRun b c y) : StoredTraceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def storedTraceWithin {a b : steinerUnaryWeightedStoredTraceMachine.Cfg} {x y : ℕ}
    (run : StoredTraceRun a b x) (fits : x ≤ y) : StoredTraceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem storedTraceTapeRead (words : StoredTraceWords) (port : StoredTracePort) :
    storedTraceTapes words (storedTraceSlot port) = storedTraceGet words port := by
  cases port <;> rfl

private theorem storedTraceTapeWrite (words : StoredTraceWords) (port : StoredTracePort) (data : List StoredTraceSymbol) :
    Function.update (storedTraceTapes words) (storedTraceSlot port) data =
      storedTraceTapes (storedTracePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem storedTraceGetPut (words : StoredTraceWords) (port read : StoredTracePort) (data : List StoredTraceSymbol) :
    storedTraceGet (storedTracePut words port data) read = if read = port then data else storedTraceGet words read := by
  cases port <;> cases read <;> rfl

private theorem storedTracePutPut (words : StoredTraceWords) (port : StoredTracePort)
    (first second : List StoredTraceSymbol) :
    storedTracePut (storedTracePut words port first) port second = storedTracePut words port second := by
  cases port <;> rfl

private theorem storedTraceWordsEq {a b : StoredTraceWords} (equal : ∀ port, storedTraceGet a port = storedTraceGet b port) :
    a = b :=
  StoredTraceWords.ext
    (equal .request) (equal .reply) (equal .input) (equal .answer) (equal .table) (equal .staged) (equal .fixed) (equal .history)

private def storedTracePrepend (ports : List StoredTracePort) (data : List StoredTraceSymbol)
    (words : StoredTraceWords) : StoredTraceWords :=
  ports.foldl (fun ws port => storedTracePut ws port (data++storedTraceGet ws port)) words

private theorem storedTracePrependRead (ports : List StoredTracePort) (unique : ports.Nodup)
    (data : List StoredTraceSymbol) (words : StoredTraceWords) (port : StoredTracePort) :
    storedTraceGet (storedTracePrepend ports data words) port =
      if port ∈ ports then data++storedTraceGet words port else storedTraceGet words port := by
  induction ports generalizing words with
  | nil => simp [storedTracePrepend]
  | cons first rest ih =>
    let next := storedTracePut words first (data++storedTraceGet words first)
    have separate := List.nodup_cons.mp unique
    change storedTraceGet (storedTracePrepend rest data next) port =
      if port ∈ first::rest then data++storedTraceGet words port else storedTraceGet words port
    rw [ih separate.2,storedTraceGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem storedTracePrependEmpty (ports : List StoredTracePort) (unique : ports.Nodup) (words : StoredTraceWords) :
    storedTracePrepend ports [] words = words := by
  apply storedTraceWordsEq
  intro port
  simp only [storedTracePrependRead ports unique,List.nil_append,ite_self]

private theorem storedTracePrependAppend (ports : List StoredTracePort) (unique : ports.Nodup)
    (first second : List StoredTraceSymbol) (words : StoredTraceWords) :
    storedTracePrepend ports first (storedTracePrepend ports second words) = storedTracePrepend ports (first++second) words := by
  apply storedTraceWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [storedTracePrependRead ports unique,present,List.append_assoc]

private theorem storedTracePrependWrite (ports : List StoredTracePort) (unique : ports.Nodup)
    (part : StoredTracePort) (apart : part ∉ ports) (prefixWord data : List StoredTraceSymbol) (words : StoredTraceWords) :
    storedTracePrepend ports prefixWord (storedTracePut words part data) =
      storedTracePut (storedTracePrepend ports prefixWord words) part data := by
  apply storedTraceWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [storedTracePrependRead ports unique,storedTraceGetPut,apart]
  · simp [storedTracePrependRead ports unique,storedTraceGetPut,same]

private theorem storedTraceKeepStepAux (ports : List StoredTracePort) (symbol : StoredTraceSymbol)
    (rest : StoredTraceCode) (words : StoredTraceWords) :
    TM2.stepAux (storedTraceKeep ports rest)
        (some symbol,StoredTraceChild.initialState)
        (storedTraceTapes words) =
      TM2.stepAux rest
        (some symbol,StoredTraceChild.initialState)
        (storedTraceTapes (storedTracePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (storedTraceKeep ports rest) _ (Function.update (storedTraceTapes words) (storedTraceSlot port)
        (symbol::storedTraceTapes words (storedTraceSlot port))) = _
    rw [storedTraceTapeRead,storedTraceTapeWrite]
    exact ih _

private theorem storedTraceMoveUnique (part : StoredTraceMove) : (storedTraceDestination part).Nodup := by
  cases part <;> decide +revert

private theorem storedTraceMoveApart (part : StoredTraceMove) : storedTraceSource part ∉ storedTraceDestination part := by
  cases part <;> decide +revert

private theorem storedTraceMoveOne (part : StoredTraceMove) (symbol : StoredTraceSymbol) (tail : List StoredTraceSymbol)
    (words : StoredTraceWords) :
    steinerUnaryWeightedStoredTraceMachine.step
      (storedTraceCfg (some (.move part)) (storedTracePut words (storedTraceSource part) (symbol::tail))) =
      some (storedTraceCfg (some (.move part))
        (storedTracePut (storedTracePrepend (storedTraceDestination part) [symbol] words) (storedTraceSource part) tail)) := by
  change some (TM2.stepAux (storedTraceProgram (.move part)) storedTraceInitial
    (storedTraceTapes (storedTracePut words (storedTraceSource part) (symbol::tail)))) = _
  simp only [storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedTraceTapeWrite,storedTracePutPut]
  rw [storedTraceKeepStepAux,storedTracePrependWrite _ (storedTraceMoveUnique part) _ (storedTraceMoveApart part)]
  rfl

private theorem storedTraceMoveLast (part : StoredTraceMove) (words : StoredTraceWords) :
    steinerUnaryWeightedStoredTraceMachine.step
      (storedTraceCfg (some (.move part)) (storedTracePut words (storedTraceSource part) [])) =
      some (storedTraceCfg (storedTraceAfter part) (storedTracePut words (storedTraceSource part) [])) := by
  change some (TM2.stepAux (storedTraceProgram (.move part)) storedTraceInitial
    (storedTraceTapes (storedTracePut words (storedTraceSource part) []))) = _
  simp only [storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,storedTraceTapeWrite,storedTracePutPut]
  cases storedTraceAfter part <;> rfl

private def storedTraceMove (part : StoredTraceMove) (word : List StoredTraceSymbol) (words : StoredTraceWords) :
    StoredTraceRun (storedTraceCfg (some (.move part)) (storedTracePut words (storedTraceSource part) word))
      (storedTraceCfg (storedTraceAfter part) (storedTracePut
        (storedTracePrepend (storedTraceDestination part) word.reverse words) (storedTraceSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,storedTracePrependEmpty _ (storedTraceMoveUnique part)]
    exact storedTraceOne (storedTraceMoveLast part words)
  | cons symbol word ih =>
    have first := storedTraceOne (storedTraceMoveOne part symbol word words)
    have all := storedTraceThen first (ih (storedTracePrepend (storedTraceDestination part) [symbol] words))
    rw [storedTracePrependAppend _ (storedTraceMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem storedTraceInit (word : List StoredTraceSymbol) :
    initList steinerUnaryWeightedStoredTraceMachine word = storedTraceCfg (some (.read .initial)) {input := word} := by
  apply congrArg (fun stk : Fin 72 → List StoredTraceSymbol =>
    (⟨some (.read .initial),storedTraceInitial,stk⟩ : steinerUnaryWeightedStoredTraceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedTraceHalt (word : List StoredTraceSymbol) :
    haltList steinerUnaryWeightedStoredTraceMachine word = storedTraceCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 72 → List StoredTraceSymbol =>
    (⟨none,storedTraceInitial,stk⟩ : steinerUnaryWeightedStoredTraceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem storedTraceMarkFalse {symbol : StoredTraceSymbol} (different : symbol ≠ storedTraceMark) :
    storedTraceIsMark (some symbol) = false := by
  cases symbol with
  | inl marker => cases marker; exact (different rfl).elim
  | inr raw => rfl

private theorem storedTraceReadUnique (field : StoredTraceField) : (storedTraceReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem storedTraceReadApart (field : StoredTraceField) : .input ∉ storedTraceReadRest field := by
  cases field <;> decide +revert

private theorem storedTraceReadOne (field : StoredTraceField) (symbol : StoredTraceSymbol) (tail : List StoredTraceSymbol)
    (words : StoredTraceWords) (body : symbol ≠ storedTraceMark) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some (.read field))
        (storedTracePut words (.input) (symbol::tail))) =
      some (storedTraceCfg (some (.read field))
        (storedTracePut (storedTracePrepend (storedTraceReadRest field) [symbol] words) (.input) tail)) := by
  change some (TM2.stepAux (storedTraceProgram (.read field)) storedTraceInitial
    (storedTraceTapes (storedTracePut words (.input) (symbol::tail)))) = _
  simp only [storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGetPut,ite_true,storedTraceTapeWrite,
    storedTracePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedTraceMarkFalse body,Bool.cond_false]
  rw [storedTraceKeepStepAux,storedTracePrependWrite _ (storedTraceReadUnique field) _ (storedTraceReadApart field)]
  rfl

private theorem storedTraceReadLast (field : StoredTraceField) (tail : List StoredTraceSymbol) (words : StoredTraceWords) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some (.read field))
      (storedTracePut words (.input) (storedTraceMark::tail))) =
      some (storedTraceCfg (some (storedTraceReadNext field)) (storedTracePut words (.input) tail)) := by
  change some (TM2.stepAux (storedTraceProgram (.read field)) storedTraceInitial
    (storedTraceTapes (storedTracePut words (.input) (storedTraceMark::tail)))) = _
  simp only [storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGetPut,ite_true,storedTraceTapeWrite,
    storedTracePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedTraceIsMark]
  rfl

private def storedTraceScan (field : StoredTraceField) (word tail : List StoredTraceSymbol) (words : StoredTraceWords)
    (body : ∀ s ∈ word, s ≠ storedTraceMark) :
    StoredTraceRun (storedTraceCfg (some (.read field)) (storedTracePut words (.input)
        (word++storedTraceMark::tail)))
      (storedTraceCfg (some (storedTraceReadNext field))
        (storedTracePut (storedTracePrepend (storedTraceReadRest field) word.reverse words) (.input) tail))
      (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,storedTracePrependEmpty _ (storedTraceReadUnique field)]
    exact storedTraceOne (storedTraceReadLast field tail words)
  | cons symbol word ih =>
    have first := storedTraceOne (storedTraceReadOne field symbol (word++storedTraceMark::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (storedTracePrepend (storedTraceReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := storedTraceThen first rest
    rw [storedTracePrependAppend _ (storedTraceReadUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem storedTraceEndRequests (table history : List StoredTraceSymbol) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some (.read .request)) {table := table,history := history}) =
      some (storedTraceCfg (some (.move .parkFinal)) {table := table,history := history}) := by
  change some (TM2.stepAux (storedTraceProgram (.read .request)) storedTraceInitial (storedTraceTapes {table := table,history := history})) = _
  simp only [storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGet,storedTraceTapeWrite,storedTracePut,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,ite_true]
  rfl

private theorem storedTraceReportSymbol (first : Bool) (symbol : StoredTraceSymbol) (tail : List StoredTraceSymbol)
    (words : StoredTraceWords) (safe : storedTraceIsLoopMark (some symbol) = false) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some (if first then .inspect else .report)) {words with reply := symbol::tail}) =
      some (storedTraceCfg (some .report) {words with reply := tail,history := symbol::words.history}) := by
  change some (TM2.stepAux (storedTraceProgram (if first then .inspect else .report)) storedTraceInitial
    (storedTraceTapes {words with reply := symbol::tail})) = _
  cases first
  · simp only [Bool.false_eq_true,ite_false,storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,
      storedTraceGet,storedTraceTapeWrite,storedTracePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
    rw [storedTraceKeepStepAux]
    simp only [TM2.stepAux,safe,Bool.cond_false]
    rfl
  · simp only [ite_true,storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGet,storedTraceTapeWrite,
      storedTracePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,safe,Bool.cond_false]
    rw [storedTraceKeepStepAux]
    rfl

private theorem storedTraceReportEnd (first : Bool) (tail : List StoredTraceSymbol) (words : StoredTraceWords) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some (if first then .inspect else .report))
      {words with reply := storedTraceLoopMark::tail}) =
      some (storedTraceCfg (some (if first then .move .parkReply else .inspect))
        {words with reply := tail,history := if first then words.history else storedTraceLoopMark::words.history}) := by
  change some (TM2.stepAux (storedTraceProgram (if first then .inspect else .report)) storedTraceInitial
    (storedTraceTapes {words with reply := storedTraceLoopMark::tail})) = _
  cases first
  · simp only [Bool.false_eq_true,ite_false,storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,
      storedTraceGet,storedTraceTapeWrite,storedTracePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
    rw [storedTraceKeepStepAux]
    rfl
  · simp only [ite_true,storedTraceProgram,storedTracePop,TM2.stepAux,storedTraceTapeRead,storedTraceGet,storedTraceTapeWrite,
      storedTracePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,storedTraceLoopMark,storedTraceIsLoopMark]
    rfl

private def storedTraceReportTail (word tail : List StoredTraceSymbol) (words : StoredTraceWords)
    (safe : ∀ s ∈ word, storedTraceIsLoopMark (some s) = false) :
    StoredTraceRun (storedTraceCfg (some .report) {words with reply := word++storedTraceLoopMark::tail})
      (storedTraceCfg (some .inspect) {words with reply := tail,history := storedTraceLoopMark::(word.reverse++words.history)})
      (word.length+1) := by
  induction word generalizing words with
  | nil => exact storedTraceOne (storedTraceReportEnd false tail words)
  | cons symbol word ih =>
    have first := storedTraceOne (storedTraceReportSymbol false symbol (word++storedTraceLoopMark::tail) words
      (safe symbol List.mem_cons_self))
    have rest := ih {words with history := symbol::words.history} (fun s present => safe s (List.mem_cons_of_mem _ present))
    have joined := storedTraceThen first rest
    simp only [List.reverse_cons,List.cons_append,List.append_assoc,List.length_cons]
    exact storedTraceWithin joined (by omega)

private theorem storedTraceCutSafe {n : ℕ} (cut : List (Fin n × Fin n)) :
    ∀ s ∈ storedTraceCutWord cut, storedTraceIsLoopMark (some s) = false := by
  intro s present
  obtain ⟨word,inside,rfl⟩ := List.mem_map.mp present
  obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp inside
  rfl

private theorem storedTraceSeal (words : StoredTraceWords) :
    steinerUnaryWeightedStoredTraceMachine.step (storedTraceCfg (some .seal) words) =
      some (storedTraceCfg (some (.move .returnHistory)) {words with answer := storedTraceMark::words.answer}) := by
  change some (TM2.stepAux (storedTraceProgram .seal) storedTraceInitial (storedTraceTapes words)) = _
  simp only [storedTraceProgram,TM2.stepAux,storedTraceTapeRead,storedTraceGet,storedTraceTapeWrite,storedTracePut]
  rfl

private theorem storedTracePassive (rest history : List StoredTraceSymbol) (i : Fin 72) (below : i.val < 66) :
    storedTraceTapes {input := rest,history := history} i = [] := by
  have notInput : i ≠ (66 : Fin 72) := by intro same; rw [same] at below; omega
  have notHistory : i ≠ (71 : Fin 72) := by intro same; rw [same] at below; omega
  simp [storedTraceTapes,notInput,notHistory]

private theorem storedTraceMount (rest history : List StoredTraceSymbol) (port : Fin 66) (hostPort : StoredTracePort)
    (same : storedTraceSlots port = storedTraceSlot hostPort) (word : List SteinerWeightedStoredLoopSymbol) (cfg : StoredTraceChild.Cfg)
    (label : StoredTraceLabel) (atLabel : (storedTraceTag.returningConfiguration .inspect cfg).l = some label)
    (atRegister : storedTraceTag.writeRegister cfg.var = storedTraceInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn storedTraceSlots storedTraceTag .inspect (storedTraceTapes {input := rest,history := history}) cfg =
      storedTraceCfg (some label) (storedTracePut {input := rest,history := history} hostPort (storedTraceWrap word)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton storedTraceSlots storedTraceTag .inspect _
    (fun i => storedTracePassive rest history _ i.isLt) cfg port word label _ atLabel atRegister atTapes,same,storedTraceTapeWrite]
  rfl

private noncomputable def storedTraceRunChild (rest history : List StoredTraceSymbol)
    {input output : List SteinerWeightedStoredLoopSymbol} {time : ℕ} (run : TM2OutputsInTime StoredTraceChild input (some output) time) :
    StoredTraceRun (storedTraceCfg (some storedTraceChildStart) {request := storedTraceWrap input,input := rest,history := history})
      (storedTraceCfg (some .inspect) {reply := storedTraceWrap output,input := rest,history := history}) time := by
  have first := storedTraceMount rest history 59 .request rfl input (initList StoredTraceChild input) storedTraceChildStart
    rfl rfl (fun _ => rfl)
  have last := storedTraceMount rest history 60 .reply rfl output (haltList StoredTraceChild output) .inspect rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run storedTraceSlots storedTraceTag .inspect
    (storedTraceTapes {input := rest,history := history}) (base := StoredTraceChild.m) (host := storedTraceProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted
private theorem storedTraceWrapSafe (word : List SteinerWeightedStoredLoopSymbol) : ∀ s ∈ storedTraceWrap word, s ≠ storedTraceMark := by
  intro symbol member same
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  cases same

private def storedTracePrepare {n : ℕ} (rows : List (BinaryWeightedPairRow (Fin n))) (packets : List StoredTraceSymbol) :
    let table := storedTraceTable rows
    StoredTraceRun (initList steinerUnaryWeightedStoredTraceMachine (table++storedTraceMark::packets))
      (storedTraceCfg (some (.read .request)) {input := packets,table := table}) (2*table.length+2) := by
  let table := storedTraceTable rows
  have read := storedTraceScan .initial table packets {} (storedTraceWrapSafe _)
  have install := storedTraceMove .installInitial table.reverse {input := packets}
  simp only [storedTraceReadNext,storedTraceReadRest,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at read
  simp only [storedTraceSource,storedTraceDestination,storedTraceAfter,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at install
  dsimp only
  rw [storedTraceInit]
  apply storedTraceWithin (storedTraceThen read install)
  change table.length+1+(table.length+1) ≤ 2*table.length+2
  omega

private def storedTraceStage (request table rest history : List StoredTraceSymbol) (safe : ∀ s ∈ request, s ≠ storedTraceMark) :
    StoredTraceRun (storedTraceCfg (some (.read .request)) {input := request++storedTraceMark::rest,table := table,history := history})
      (storedTraceCfg (some storedTraceChildStart) {request := request++table,input := rest,history := history})
      (2*request.length+2*table.length+4) := by
  have read := storedTraceScan .request request rest {table := table,history := history} safe
  have park := storedTraceMove .parkTable table {input := rest,fixed := request.reverse,history := history}
  have feed := storedTraceMove .sendTable table.reverse {input := rest,fixed := request.reverse,history := history}
  have query := storedTraceMove .feedRequest request.reverse {input := rest,request := table,history := history}
  simp only [storedTraceReadNext,storedTraceReadRest,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at read
  simp only [storedTraceSource,storedTraceDestination,storedTraceAfter,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park feed query
  exact storedTraceWithin (storedTraceThen (storedTraceThen (storedTraceThen read park) feed) query) (by omega)

private def storedTraceReadRecord {n : ℕ} (cut : List (Fin n × Fin n)) (tail rest history : List StoredTraceSymbol) :
    let record := storedTraceRecord cut
    StoredTraceRun (storedTraceCfg (some .inspect) {reply := record++tail,input := rest,history := history})
      (storedTraceCfg (some .inspect) {reply := tail,input := rest,history := record.reverse++history}) (record.length) := by
  let head : SteinerWeightedStoredStepSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
  let first : StoredTraceSymbol := Sum.inr (Sum.inr head)
  let word : List SteinerWeightedStoredStepSymbol := (encodeSteinerUnaryCutRowStream cut).map (Sum.inr ∘ Sum.inr ∘ Sum.inr)
  let body := storedTraceWrap (word.map Sum.inr)
  let R := storedTraceRecord cut
  have shape : storedTraceCutWord cut = first::body := rfl
  have safe := storedTraceCutSafe cut
  rw [shape] at safe
  have inspect := storedTraceOne (storedTraceReportSymbol true first (body++storedTraceLoopMark::tail)
    {input := rest,history := history} (safe first List.mem_cons_self))
  have read := storedTraceReportTail body tail {input := rest,history := first::history}
    (fun s inBody => safe s (List.mem_cons_of_mem _ inBody))
  have frame : R++tail = first::(body++storedTraceLoopMark::tail) := by
    change (storedTraceCutWord cut++[storedTraceLoopMark])++tail = _
    rw [shape]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have archive : R.reverse++history = storedTraceLoopMark::(body.reverse++first::history) := by
    change (storedTraceCutWord cut++[storedTraceLoopMark]).reverse++history = _
    rw [shape]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append,List.append_assoc]
  have size : R.length = body.length+2 := by
    change (storedTraceCutWord cut++[storedTraceLoopMark]).length = _
    rw [shape]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have run := storedTraceThen inspect read
  dsimp only
  change StoredTraceRun (storedTraceCfg (some .inspect) {reply := R++tail,input := rest,history := history})
    (storedTraceCfg (some .inspect) {reply := tail,input := rest,history := R.reverse++history}) R.length
  rw [frame,archive,size]
  exact storedTraceWithin run (by omega)

private def storedTraceReadHistory {n : ℕ} (cuts : List (List (Fin n × Fin n))) (table rest history : List StoredTraceSymbol) :
    let report := cuts.flatMap storedTraceRecord
    StoredTraceRun (storedTraceCfg (some .inspect) {reply := report++storedTraceLoopMark::table,input := rest,history := history})
      (storedTraceCfg (some (.move .parkReply)) {reply := table,input := rest,history := report.reverse++history})
      (report.length+1) := by
  induction cuts generalizing history with
  | nil => exact storedTraceOne (storedTraceReportEnd true table {input := rest,history := history})
  | cons cut cuts ih =>
    let R := storedTraceRecord cut
    let T := cuts.flatMap storedTraceRecord
    have first := storedTraceReadRecord cut (T++storedTraceLoopMark::table) rest history
    have later := ih (R.reverse++history)
    have run := storedTraceThen first later
    dsimp only
    simp only [List.flatMap_cons,List.append_assoc,List.reverse_append,List.length_append]
    apply storedTraceWithin run
    change R.length+(T.length+1) ≤ R.length+T.length+1
    omega

private def storedTraceInstall (table rest history : List StoredTraceSymbol) :
    StoredTraceRun (storedTraceCfg (some (.move .parkReply)) {reply := table,input := rest,history := history})
      (storedTraceCfg (some (.read .request)) {input := rest,table := table,history := history}) (2*table.length+2) := by
  have park := storedTraceMove .parkReply table {input := rest,history := history}
  have restore := storedTraceMove .installReply table.reverse {input := rest,history := history}
  simp only [storedTraceSource,storedTraceDestination,storedTraceAfter,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore
  exact storedTraceWithin (storedTraceThen park restore) (by omega)

private def storedTraceFinish (table history : List StoredTraceSymbol) :
    StoredTraceRun (storedTraceCfg (some (.read .request)) {table := table,history := history.reverse})
      (haltList steinerUnaryWeightedStoredTraceMachine (history++storedTraceMark::table)) (2*table.length+history.length+5) := by
  have done := storedTraceOne (storedTraceEndRequests table history.reverse)
  have park := storedTraceMove .parkFinal table {history := history.reverse}
  have restore := storedTraceMove .returnFinal table.reverse {history := history.reverse}
  have mark := storedTraceOne (storedTraceSeal {answer := table,history := history.reverse})
  have replay := storedTraceMove .returnHistory history.reverse {answer := storedTraceMark::table}
  simp only [storedTraceSource,storedTraceDestination,storedTraceAfter,storedTracePut,storedTraceGet,storedTracePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at park restore replay
  rw [storedTraceHalt]
  exact storedTraceWithin (storedTraceThen (storedTraceThen (storedTraceThen (storedTraceThen done park) restore) mark) replay) (by omega)

private theorem storedTracePacketsCons {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    storedTracePackets arcs ceiling supply fuel (request::requests) =
      storedTraceRequest arcs ceiling supply fuel request++storedTraceMark::storedTracePackets arcs ceiling supply fuel requests := by
  simp only [storedTracePackets,List.flatMap_cons,List.append_assoc,List.singleton_append]

private theorem storedTracePacketBudgets {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    requests.length ≤ (storedTracePackets arcs ceiling supply fuel requests).length ∧
    requests.length*fuel ≤ (storedTracePackets arcs ceiling supply fuel requests).length := by
  induction requests with
  | nil => exact ⟨Nat.zero_le _,by simp⟩
  | cons request rest ih =>
    let R := storedTraceRequest arcs ceiling supply fuel request
    let T := storedTracePackets arcs ceiling supply fuel rest
    have fuelFits : fuel ≤ R.length := by
      simp only [R,storedTraceRequest,storedTraceWrap,encodeSteinerUnaryWeightedStoredLoop,List.length_map,List.length_append,
        List.length_cons,List.length_replicate]
      omega
    obtain ⟨frames,budget⟩ := ih
    change rest.length ≤ T.length at frames
    change rest.length*fuel ≤ T.length at budget
    rw [storedTracePacketsCons]
    simp only [List.length_cons,List.length_append]
    constructor
    · change rest.length+1 ≤ R.length+(T.length+1)
      omega
    · change (rest.length+1)*fuel ≤ R.length+(T.length+1)
      rw [Nat.succ_mul]
      omega

private def storedTraceLoopOutputBudget (size : ℕ) : ℕ := steinerUnaryWeightedStoredTableGrowth size+size*(size+1)+1

private theorem storedTraceOutputBudgetMono : Monotone storedTraceLoopOutputBudget := by
  intro first last ordered
  unfold storedTraceLoopOutputBudget steinerUnaryWeightedStoredTableGrowth
  gcongr

private theorem storedTraceClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private noncomputable def storedTraceCall {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (request : WeightedNetworkRequestRows (Fin n)) (rows : List (BinaryWeightedPairRow (Fin n))) (rest history : List StoredTraceSymbol)
    (Y : ℕ) (fits : (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling rows request.source request.target supply fuel).length ≤ Y) :
    let first := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel rows
    let I := storedTraceRequest arcs ceiling supply fuel request
    let H := first.2.flatMap storedTraceRecord
    PProd
      (StoredTraceRun (storedTraceCfg (some (.read .request)) {input := I++storedTraceMark::rest,table := storedTraceTable rows,history := history})
        (storedTraceCfg (some (.read .request)) {input := rest,table := storedTraceTable first.1,history := H.reverse++history})
        (steinerUnaryWeightedStoredLoopMachine_polytime.time.eval Y+2*Y+2*storedTraceLoopOutputBudget Y+8))
      (H.length ≤ storedTraceLoopOutputBudget Y) := by
  let first := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel rows
  let P := storedTraceRequest arcs ceiling supply fuel request
  let T := storedTraceTable rows
  let U := storedTraceTable first.1
  let H := first.2.flatMap storedTraceRecord
  let input := encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling rows request.source request.target supply fuel
  let output := steinerUnaryWeightedStoredLoopAnswer arcs request.free ceiling rows request.source request.target supply fuel
  let p := steinerUnaryWeightedStoredLoopMachine_polytime.time
  have inputShape : storedTraceWrap input = P++T := storedTraceChildInput arcs ceiling supply fuel request rows
  have replyShape : storedTraceWrap output = H++storedTraceLoopMark::U := storedTraceChildOutput arcs ceiling supply fuel request rows
  have bytes : input.length = P.length+T.length := by
    simpa only [storedTraceWrap,List.length_map,List.length_append] using congrArg List.length inputShape
  have length : (storedTraceWrap output).length ≤ storedTraceLoopOutputBudget Y := by
    have exact := steinerUnaryWeightedStoredLoopAnswer_length_le arcs request.free ceiling rows request.source request.target supply fuel
    change output.length ≤ storedTraceLoopOutputBudget input.length at exact
    simpa only [storedTraceWrap,List.length_map] using exact.trans (storedTraceOutputBudgetMono fits)
  rw [replyShape] at length
  simp only [List.length_append,List.length_cons] at length
  have stage := storedTraceStage P T rest history (storedTraceWrapSafe _)
  have child : TM2OutputsInTime StoredTraceChild input (some output) (p.eval input.length) := by
    have exact := steinerUnaryWeightedStoredLoopMachine_polytime.outputsFun
      ⟨n,arcs,request.free,ceiling,rows,request.source,request.target,supply,fuel⟩
    change TM2OutputsInTime StoredTraceChild (input.map id) (some (output.map id)) (p.eval input.length) at exact
    simpa only [List.map_id] using exact
  have ran := storedTraceRunChild rest history child
  rw [inputShape,replyShape] at ran
  have readBack := storedTraceReadHistory first.2 U rest history
  have install := storedTraceInstall U rest (H.reverse++history)
  have run := storedTraceThen (storedTraceThen (storedTraceThen stage ran) readBack) install
  have clock : p.eval input.length ≤ p.eval Y := storedTraceClockMono p fits
  change input.length ≤ Y at fits
  refine ⟨?_,?_⟩
  · apply storedTraceWithin run
    change 2*P.length+2*T.length+4+p.eval input.length+(H.length+1)+(2*U.length+2) ≤
      p.eval Y+2*Y+2*storedTraceLoopOutputBudget Y+8
    omega
  · change H.length ≤ storedTraceLoopOutputBudget Y
    omega

private theorem storedTraceTableLength {n : ℕ} (cuts : List (List (Fin n × Fin n))) (rows : List (BinaryWeightedPairRow (Fin n)))
    (X : ℕ) (input : (encodeSteinerUnaryWeightedStateTable rows).length ≤ X) (count : cuts.length ≤ X) :
    (storedTraceTable (cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows)).length ≤ steinerUnaryWeightedStoredTableGrowth X := by
  simpa only [storedTraceTable,storedTraceWrap,steinerUnaryWeightedStoredStepTable,List.length_map] using
    steinerUnaryWeightedStateTable_fold_length_le cuts rows X input count

private noncomputable def storedTraceRunFrom {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (initial : List (BinaryWeightedPairRow (Fin n))) (X : ℕ) (initialFits : (encodeSteinerUnaryWeightedStateTable initial).length ≤ X)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (cuts : List (List (Fin n × Fin n))) (history : List StoredTraceSymbol)
    (fuelFits : cuts.length+requests.length*fuel ≤ X) (packetsFit : (storedTracePackets arcs ceiling supply fuel requests).length ≤ X) :
    let current := cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial
    let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests current
    let H := out.2.flatMap storedTraceRecord
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    let allowance := steinerUnaryWeightedStoredLoopMachine_polytime.time.eval Y+2*Y+2*storedTraceLoopOutputBudget Y+8
    PProd
      (StoredTraceRun (storedTraceCfg (some (.read .request)) {
          input := storedTracePackets arcs ceiling supply fuel requests
          table := storedTraceTable current
          history := history })
        (storedTraceCfg (some (.read .request)) {table := storedTraceTable out.1,history := H.reverse++history})
        (requests.length*allowance))
      (H.length ≤ requests.length*storedTraceLoopOutputBudget Y) := by
  induction requests generalizing cuts history with
  | nil =>
    simp only [storedTracePackets,steinerWeightedStoredTraceRows,List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul]
    exact ⟨⟨⟨0,rfl⟩,le_rfl⟩,le_rfl⟩
  | cons request requests ih =>
    let P := storedTraceRequest arcs ceiling supply fuel request
    let R := storedTracePackets arcs ceiling supply fuel requests
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    let L := storedTraceLoopOutputBudget Y
    let allowance := steinerUnaryWeightedStoredLoopMachine_polytime.time.eval Y+2*Y+2*L+8
    let current := cuts.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial
    let first := steinerWeightedStoredLoopRows arcs request.free ceiling request.source request.target supply fuel current
    let H := first.2.flatMap storedTraceRecord
    have packet : P.length+R.length+1 ≤ X := by
      rw [storedTracePacketsCons] at packetsFit
      simp only [List.length_append,List.length_cons] at packetsFit
      change P.length+(R.length+1) ≤ X at packetsFit
      omega
    have stored : (storedTraceTable current).length ≤ steinerUnaryWeightedStoredTableGrowth X :=
      storedTraceTableLength cuts initial X initialFits (by omega)
    have childFits : (encodeSteinerUnaryWeightedStoredLoop arcs request.free ceiling current request.source request.target supply fuel).length ≤ Y := by
      have shape := congrArg List.length (storedTraceChildInput arcs ceiling supply fuel request current)
      simp only [storedTraceWrap,List.length_map,List.length_append] at shape
      rw [shape]
      change P.length+(storedTraceTable current).length ≤ Y
      dsimp only [Y]
      omega
    have one := storedTraceCall arcs ceiling supply fuel request current R history Y childFits
    let past := cuts++first.2
    have exercised : first.2.length ≤ fuel := steinerWeightedStoredLoopRows_count arcs request.free ceiling request.source request.target supply fuel current
    have more : past.length+requests.length*fuel ≤ X := by
      change cuts.length+(requests.length+1)*fuel ≤ X at fuelFits
      rw [Nat.succ_mul] at fuelFits
      simp only [past,List.length_append]
      omega
    have tail := ih past (H.reverse++history) more (by change R.length ≤ X; omega)
    have exact : past.foldl (fun table cut => steinerChargeWeightedStateRows cut table) initial = first.1 := by
      rw [show past = cuts++first.2 from rfl,List.foldl_append]
      exact (steinerWeightedStoredLoopRows_table arcs request.free ceiling request.source request.target supply fuel current).symm
    have started := one.fst
    have continued := tail.fst
    dsimp only at continued
    rw [exact] at continued
    have run := storedTraceThen started continued
    have headFits := one.snd
    have tailFits := tail.snd
    rw [exact] at tailFits
    let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests first.1
    let G := out.2.flatMap storedTraceRecord
    dsimp only
    rw [storedTracePacketsCons]
    simp only [steinerWeightedStoredTraceRows,List.flatMap_append,List.reverse_append,List.append_assoc]
    refine ⟨?_,?_⟩
    · apply storedTraceWithin run
      change allowance+requests.length*allowance ≤ (requests.length+1)*allowance
      rw [Nat.succ_mul]
      omega
    · change (H++G).length ≤ (requests.length+1)*L
      change H.length ≤ L at headFits
      change G.length ≤ requests.length*L at tailFits
      rw [List.length_append,Nat.succ_mul]
      omega

/-- Bound the full request sequence by the received frames and the cubic intermediate table allowance. -/
noncomputable def steinerUnaryWeightedStoredTraceTime (size : ℕ) : ℕ :=
  let stage := size+steinerUnaryWeightedStoredTableGrowth size
  size*(steinerUnaryWeightedStoredLoopMachine_polytime.time.eval stage+2*stage+3*storedTraceLoopOutputBudget stage+8)+4*stage+8

private noncomputable def storedTraceRunWhole {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows
    let output := steinerUnaryWeightedStoredTraceAnswer arcs ceiling supply fuel requests rows
    let X := input.length
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    PProd
      (TM2OutputsInTime steinerUnaryWeightedStoredTraceMachine input (some output) (steinerUnaryWeightedStoredTraceTime X))
      (output.length ≤ X*storedTraceLoopOutputBudget Y+steinerUnaryWeightedStoredTableGrowth X+1) := by
  let X := (encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows).length
  let Y := X+steinerUnaryWeightedStoredTableGrowth X
  let L := storedTraceLoopOutputBudget Y
  let p := steinerUnaryWeightedStoredLoopMachine_polytime.time
  let allowance := p.eval Y+2*Y+2*L+8
  let S := storedTraceTable rows
  let P := storedTracePackets arcs ceiling supply fuel requests
  let out := steinerWeightedStoredTraceRows arcs ceiling supply fuel requests rows
  let T := storedTraceTable out.1
  let H := out.2.flatMap storedTraceRecord
  have size : X = S.length+P.length+1 := by
    change (S++storedTraceMark::P).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have initial : (encodeSteinerUnaryWeightedStateTable rows).length ≤ X := by
    have bytes : S.length = (encodeSteinerUnaryWeightedStateTable rows).length := by
      simp only [S,storedTraceTable,storedTraceWrap,steinerUnaryWeightedStoredStepTable,List.length_map]
    omega
  obtain ⟨requestCount,totalFuel⟩ := storedTracePacketBudgets arcs ceiling supply fuel requests
  have packets : P.length ≤ X := by omega
  have calls : requests.length ≤ X := requestCount.trans packets
  have allFuel : requests.length*fuel ≤ X := totalFuel.trans packets
  have first := storedTracePrepare rows P
  have scan := storedTraceRunFrom arcs ceiling supply fuel rows X initial requests [] []
    (by simpa only [List.length_nil,Nat.zero_add] using allFuel) packets
  have scanned := scan.fst
  have reports := scan.snd
  dsimp only at scanned reports
  simp only [List.foldl_nil,List.append_nil] at scanned
  simp only [List.foldl_nil] at reports
  have history : H.length ≤ X*L := reports.trans (Nat.mul_le_mul_right L calls)
  obtain ⟨fold,cutCount⟩ := steinerWeightedStoredTraceRows_table arcs ceiling supply fuel requests rows
  have final : T.length ≤ steinerUnaryWeightedStoredTableGrowth X := by
    change (storedTraceTable out.1).length ≤ _
    change out.1 = out.2.foldl (fun table cut => steinerChargeWeightedStateRows cut table) rows at fold
    rw [fold]
    exact storedTraceTableLength out.2 rows X initial (cutCount.trans allFuel)
  have finish := storedTraceFinish T H
  have run := storedTraceThen (storedTraceThen first scanned) finish
  have childCalls := Nat.mul_le_mul_right allowance calls
  have combined : X*allowance+X*L = X*(p.eval Y+2*Y+3*L+8) := by
    rw [← Nat.mul_add]
    congr 1
    dsimp only [allowance]
    omega
  refine ⟨?_,?_⟩
  · apply storedTraceWithin run
    change 2*S.length+2+requests.length*allowance+(2*T.length+H.length+5) ≤ X*(p.eval Y+2*Y+3*L+8)+4*Y+8
    have extent : Y = X+steinerUnaryWeightedStoredTableGrowth X := rfl
    omega
  · change (H++storedTraceMark::T).length ≤ X*L+steinerUnaryWeightedStoredTableGrowth X+1
    simp only [List.length_append,List.length_cons]
    omega

/-- The report archive and the final table have a uniform length bound in the compact input. -/
theorem steinerUnaryWeightedStoredTraceAnswer_length_le {n : ℕ} (arcs : List (Fin n × Fin n))
    (ceiling : List Bool) (supply fuel : ℕ) (requests : List (WeightedNetworkRequestRows (Fin n)))
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    let X := (encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows).length
    let Y := X+steinerUnaryWeightedStoredTableGrowth X
    (steinerUnaryWeightedStoredTraceAnswer arcs ceiling supply fuel requests rows).length ≤
      X*(steinerUnaryWeightedStoredTableGrowth Y+Y*(Y+1)+1)+steinerUnaryWeightedStoredTableGrowth X+1 :=
  (storedTraceRunWhole arcs ceiling supply fuel requests rows).snd

/-- The native trace returns the exact chronological reports and final weighted table. -/
noncomputable def steinerUnaryWeightedStoredTraceMachine_run {n : ℕ} (arcs : List (Fin n × Fin n)) (ceiling : List Bool) (supply fuel : ℕ)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows
    TM2OutputsInTime steinerUnaryWeightedStoredTraceMachine input
      (some (steinerUnaryWeightedStoredTraceAnswer arcs ceiling supply fuel requests rows)) (steinerUnaryWeightedStoredTraceTime input.length) :=
  (storedTraceRunWhole arcs ceiling supply fuel requests rows).fst

/-- Native chronological weighted execution is polynomial in the supplied request frames and initial table. -/
noncomputable def steinerUnaryWeightedStoredTraceMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × ℕ × List (WeightedNetworkRequestRows (Fin n)) ×
          List (BinaryWeightedPairRow (Fin n)) =>
        match request with
        | ⟨_,arcs,ceiling,supply,fuel,requests,rows⟩ => encodeSteinerUnaryWeightedStoredTrace arcs ceiling supply fuel requests rows)
      id (fun request => match request with
        | ⟨_,arcs,ceiling,supply,fuel,requests,rows⟩ => steinerUnaryWeightedStoredTraceAnswer arcs ceiling supply fuel requests rows) where
  tm := steinerUnaryWeightedStoredTraceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let growth := fun Y : Polynomial ℕ => Y*(Y*(Polynomial.C 2*Y+Polynomial.C 1)+Polynomial.C 7*Y+Polynomial.C 6)
    let Y := X+growth X
    let L := growth Y+Y*(Y+Polynomial.C 1)+Polynomial.C 1
    X*(steinerUnaryWeightedStoredLoopMachine_polytime.time.comp Y+Polynomial.C 2*Y+Polynomial.C 3*L+Polynomial.C 8)+
      Polynomial.C 4*Y+Polynomial.C 8
  outputsFun request := by
    rcases request with ⟨n,arcs,ceiling,supply,fuel,requests,rows⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryWeightedStoredTraceTime,storedTraceLoopOutputBudget,steinerUnaryWeightedStoredTableGrowth] using
      steinerUnaryWeightedStoredTraceMachine_run arcs ceiling supply fuel requests rows

end OnlineReachabilityPreservers
