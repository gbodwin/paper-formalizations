import OnlineReachabilityPreservers.SteinerUnaryWeightedStateRowMachine
import OnlineReachabilityPreservers.SteinerBinaryCeilingDivisionLoopMachine

/-! Read the fixed cost and current numerator from a compact stored weighted state. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CapacityStateSymbol := SteinerAlignmentSymbol
private def capacityStateMark : CapacityStateSymbol := Sum.inr (true,true)
private def capacityStatePaid : CapacityStateSymbol := Sum.inr (true,false)
private def capacityStateAbsent : CapacityStateSymbol := Sum.inr (false,true)
private def capacityStateEnd : CapacityStateSymbol := Sum.inl none
private def capacityStateTally : CapacityStateSymbol := Sum.inl (some true)
private def capacityStateKey {n : ℕ} (arc : Fin n × Fin n) : List CapacityStateSymbol :=
  (encodeSteinerUnaryArcRows [steinerUnaryArcValues arc]).map Sum.inl

/-- Reframe the current numerator and fixed cost with a zero initial quotient candidate. -/
def steinerWeightedCapacityStateTail (supply : ℕ) (paid : Option (List Bool × BinaryWeightedLoad)) : List SteinerAlignmentSymbol :=
  match paid with
  | none => encodeSteinerBinaryCeilingDivisionLoop [] [] [] [] 0
  | some (cost,state) => encodeSteinerBinaryCeilingDivisionLoop state.amount cost [] [] supply

/-- Supply a unary flow budget and the compact current pair state. -/
def encodeSteinerUnaryWeightedCapacityState {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    List SteinerAlignmentSymbol :=
  List.replicate supply capacityStateTally++capacityStateMark::encodeSteinerUnaryWeightedStateRow row

/-- Return the original ordered key followed by the exact division frame. -/
def steinerUnaryWeightedCapacityStateAnswer {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    List SteinerAlignmentSymbol :=
  capacityStateKey row.arc++capacityStateMark::steinerWeightedCapacityStateTail supply row.paid

private theorem capacityStatePaidShape (supply : ℕ) (cost amount : List Bool) :
    encodeSteinerBinaryCeilingDivisionLoop amount cost [] [] supply =
      List.replicate supply capacityStateTally++capacityStateEnd::(encodeSteinerAlignmentWord amount++capacityStateEnd::
        (encodeSteinerAlignmentWord cost++[capacityStateEnd,capacityStateEnd,capacityStateEnd])) := rfl

private theorem capacityStateInputSome {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) (cost : List Bool) (state : BinaryWeightedLoad)
    (paid : row.paid = some (cost,state)) :
    encodeSteinerUnaryWeightedStateRow row = capacityStateKey row.arc++capacityStatePaid::encodeSteinerBinaryWeightedCharge cost state := by
  simp only [encodeSteinerUnaryWeightedStateRow,paid]
  rfl

private theorem capacityStateInputNone {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) (absent : row.paid = none) :
    encodeSteinerUnaryWeightedStateRow row = capacityStateKey row.arc++[capacityStateAbsent] := by
  simp only [encodeSteinerUnaryWeightedStateRow,absent]
  rfl

private inductive CapacityStateField where
  | supply | key | cost | remainder | power | amount
  deriving DecidableEq

private instance : Fintype CapacityStateField where
  elems := {.supply,.key,.cost,.remainder,.power,.amount}
  complete := by intro field; cases field <;> simp

private inductive CapacityStateMove where
  | cost | amount | supply | key | clearSupply
  deriving DecidableEq

private instance : Fintype CapacityStateMove where
  elems := {.cost,.amount,.supply,.key,.clearSupply}
  complete := by intro part; cases part <;> simp

private inductive CapacityStateWrite where
  | paidSuffix | amountEnd | budgetEnd | keyEnd | absentTail
  deriving DecidableEq

private instance : Fintype CapacityStateWrite where
  elems := {.paidSuffix,.amountEnd,.budgetEnd,.keyEnd,.absentTail}
  complete := by intro part; cases part <;> simp

private inductive CapacityStateLabel where
  | read (field : CapacityStateField) | move (part : CapacityStateMove) | write (part : CapacityStateWrite)
  deriving Fintype

private inductive CapacityStatePort where
  | input | answer | supply | key | cost | amount
  deriving DecidableEq

private def capacityStateSlot : CapacityStatePort → Fin 6
  | .input => 0
  | .answer => 1
  | .supply => 2
  | .key => 3
  | .cost => 4
  | .amount => 5

private abbrev CapacityStateRegister := Option CapacityStateSymbol
private abbrev CapacityStateCode := StackMachineTag.Program (Fin 6) CapacityStateSymbol CapacityStateLabel CapacityStateRegister

private def capacityStateInitial : CapacityStateRegister := none
private def capacityStateNext (label : CapacityStateLabel) : CapacityStateCode :=
  load (fun _ => capacityStateInitial) (goto fun _ => label)
private def capacityStateStop : CapacityStateCode := load (fun _ => capacityStateInitial) halt
private def capacityStatePop (port : CapacityStatePort) (rest : CapacityStateCode) : CapacityStateCode :=
  pop (capacityStateSlot port) (fun _ s => s) rest
private def capacityStateKeep (ports : List CapacityStatePort) (rest : CapacityStateCode) : CapacityStateCode :=
  ports.foldr (fun port code => push (capacityStateSlot port) (fun r => r.getD capacityStateMark) code) rest

private def capacityStateBoundary : CapacityStateField → CapacityStateSymbol → Bool
  | .supply, s => decide (s = capacityStateMark)
  | .key, .inl _ => false
  | .key, .inr _ => true
  | .cost, s | .remainder, s | .power, s | .amount, s => decide (s = capacityStateEnd)

private def capacityStateReadRest : CapacityStateField → List CapacityStatePort
  | .supply => [.supply]
  | .key => [.key]
  | .cost => [.cost]
  | .amount => [.amount]
  | .remainder | .power => []

private def capacityStateReadNext : CapacityStateField → Bool → CapacityStateLabel
  | .supply, _ => .read .key
  | .key, paid => if paid then .read .cost else .write .absentTail
  | .cost, _ => .read .remainder
  | .remainder, _ => .read .power
  | .power, _ => .read .amount
  | .amount, _ => .write .paidSuffix

private def capacityStateSource : CapacityStateMove → CapacityStatePort
  | .cost => .cost
  | .amount => .amount
  | .supply | .clearSupply => .supply
  | .key => .key

private def capacityStateDestination : CapacityStateMove → List CapacityStatePort
  | .clearSupply => []
  | .cost | .amount | .supply | .key => [.answer]

private def capacityStateAfter : CapacityStateMove → Option CapacityStateLabel
  | .cost => some (.write .amountEnd)
  | .amount => some (.write .budgetEnd)
  | .supply => some (.write .keyEnd)
  | .clearSupply => some (.move .key)
  | .key => none

private def capacityStateWriteValue : CapacityStateWrite → List CapacityStateSymbol
  | .paidSuffix => [capacityStateEnd,capacityStateEnd,capacityStateEnd]
  | .amountEnd | .budgetEnd => [capacityStateEnd]
  | .keyEnd => [capacityStateMark]
  | .absentTail => [capacityStateMark,capacityStateEnd,capacityStateEnd,capacityStateEnd,capacityStateEnd,capacityStateEnd]

private def capacityStateWriteNext : CapacityStateWrite → CapacityStateLabel
  | .paidSuffix => .move .cost
  | .amountEnd => .move .amount
  | .budgetEnd => .move .supply
  | .keyEnd => .move .key
  | .absentTail => .move .clearSupply

private def capacityStateWriteList (word : List CapacityStateSymbol) (next : CapacityStateCode) : CapacityStateCode :=
  word.foldr (fun symbol rest => push (capacityStateSlot .answer) (fun _ => symbol) rest) next

private def capacityStateProgram : CapacityStateLabel → CapacityStateCode
  | .read field => capacityStatePop .input <|
      branch (fun r => r.isSome)
        (branch (fun r => capacityStateBoundary field (r.getD capacityStateMark))
          (branch (fun r => decide (r = some capacityStatePaid))
            (capacityStateNext (capacityStateReadNext field true)) (capacityStateNext (capacityStateReadNext field false)))
          (capacityStateKeep (capacityStateReadRest field) (capacityStateNext (.read field))))
        capacityStateStop
  | .move part => capacityStatePop (capacityStateSource part) <|
      branch (fun r => r.isSome) (capacityStateKeep (capacityStateDestination part) (capacityStateNext (.move part)))
        ((capacityStateAfter part).elim capacityStateStop capacityStateNext)
  | .write part => capacityStateWriteList (capacityStateWriteValue part).reverse (capacityStateNext (capacityStateWriteNext part))

/-- Recover the exact paid-capacity payload from the stored state while keeping its ordered key. -/
abbrev steinerUnaryWeightedCapacityStateMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 1
  Γ _ := CapacityStateSymbol
  Λ := CapacityStateLabel
  main := .read .supply
  σ := CapacityStateRegister
  initialState := capacityStateInitial
  m := capacityStateProgram

@[ext]
private structure CapacityStateWords where
  input : List CapacityStateSymbol := []
  answer : List CapacityStateSymbol := []
  supply : List CapacityStateSymbol := []
  key : List CapacityStateSymbol := []
  cost : List CapacityStateSymbol := []
  amount : List CapacityStateSymbol := []

private def capacityStateGet (words : CapacityStateWords) : CapacityStatePort → List CapacityStateSymbol
  | .input => words.input
  | .answer => words.answer
  | .supply => words.supply
  | .key => words.key
  | .cost => words.cost
  | .amount => words.amount

private def capacityStatePut (words : CapacityStateWords) (port : CapacityStatePort) (data : List CapacityStateSymbol) : CapacityStateWords :=
  match port with
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .supply => {words with supply := data}
  | .key => {words with key := data}
  | .cost => {words with cost := data}
  | .amount => {words with amount := data}

private def capacityStateTapes (words : CapacityStateWords) (i : Fin 6) : List CapacityStateSymbol :=
  if i = 0 then words.input else if i = 1 then words.answer else if i = 2 then words.supply else
  if i = 3 then words.key else if i = 4 then words.cost else if i = 5 then words.amount else []

private def capacityStateCfg (label : Option CapacityStateLabel) (words : CapacityStateWords) : steinerUnaryWeightedCapacityStateMachine.Cfg :=
  ⟨label,capacityStateInitial,capacityStateTapes words⟩
private abbrev CapacityStateRun (a b : steinerUnaryWeightedCapacityStateMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedCapacityStateMachine.step a (some b) time

private def capacityStateOne {a b : steinerUnaryWeightedCapacityStateMachine.Cfg}
    (step : steinerUnaryWeightedCapacityStateMachine.step a = some b) : CapacityStateRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def capacityStateThen {a b c : steinerUnaryWeightedCapacityStateMachine.Cfg} {x y : ℕ}
    (first : CapacityStateRun a b x) (second : CapacityStateRun b c y) : CapacityStateRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def capacityStateWithin {a b : steinerUnaryWeightedCapacityStateMachine.Cfg} {x y : ℕ}
    (run : CapacityStateRun a b x) (fits : x ≤ y) : CapacityStateRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem capacityStateTapeRead (words : CapacityStateWords) (port : CapacityStatePort) :
    capacityStateTapes words (capacityStateSlot port) = capacityStateGet words port := by
  cases port <;> rfl

private theorem capacityStateTapeWrite (words : CapacityStateWords) (port : CapacityStatePort) (data : List CapacityStateSymbol) :
    Function.update (capacityStateTapes words) (capacityStateSlot port) data =
      capacityStateTapes (capacityStatePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem capacityStateGetPut (words : CapacityStateWords) (port read : CapacityStatePort) (data : List CapacityStateSymbol) :
    capacityStateGet (capacityStatePut words port data) read = if read = port then data else capacityStateGet words read := by
  cases port <;> cases read <;> rfl

private theorem capacityStatePutPut (words : CapacityStateWords) (port : CapacityStatePort)
    (first second : List CapacityStateSymbol) :
    capacityStatePut (capacityStatePut words port first) port second = capacityStatePut words port second := by
  cases port <;> rfl

private theorem capacityStateWordsEq {a b : CapacityStateWords} (equal : ∀ port, capacityStateGet a port = capacityStateGet b port) :
    a = b :=
  CapacityStateWords.ext
    (equal .input) (equal .answer) (equal .supply) (equal .key) (equal .cost) (equal .amount)

private def capacityStatePrepend (ports : List CapacityStatePort) (data : List CapacityStateSymbol)
    (words : CapacityStateWords) : CapacityStateWords :=
  ports.foldl (fun ws port => capacityStatePut ws port (data++capacityStateGet ws port)) words

private theorem capacityStatePrependRead (ports : List CapacityStatePort) (unique : ports.Nodup)
    (data : List CapacityStateSymbol) (words : CapacityStateWords) (port : CapacityStatePort) :
    capacityStateGet (capacityStatePrepend ports data words) port =
      if port ∈ ports then data++capacityStateGet words port else capacityStateGet words port := by
  induction ports generalizing words with
  | nil => simp [capacityStatePrepend]
  | cons first rest ih =>
    let next := capacityStatePut words first (data++capacityStateGet words first)
    have separate := List.nodup_cons.mp unique
    change capacityStateGet (capacityStatePrepend rest data next) port =
      if port ∈ first::rest then data++capacityStateGet words port else capacityStateGet words port
    rw [ih separate.2,capacityStateGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem capacityStatePrependEmpty (ports : List CapacityStatePort) (unique : ports.Nodup) (words : CapacityStateWords) :
    capacityStatePrepend ports [] words = words := by
  apply capacityStateWordsEq
  intro port
  simp only [capacityStatePrependRead ports unique,List.nil_append,ite_self]

private theorem capacityStatePrependAppend (ports : List CapacityStatePort) (unique : ports.Nodup)
    (first second : List CapacityStateSymbol) (words : CapacityStateWords) :
    capacityStatePrepend ports first (capacityStatePrepend ports second words) = capacityStatePrepend ports (first++second) words := by
  apply capacityStateWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [capacityStatePrependRead ports unique,present,List.append_assoc]

private theorem capacityStatePrependWrite (ports : List CapacityStatePort) (unique : ports.Nodup)
    (part : CapacityStatePort) (apart : part ∉ ports) (prefixWord data : List CapacityStateSymbol) (words : CapacityStateWords) :
    capacityStatePrepend ports prefixWord (capacityStatePut words part data) =
      capacityStatePut (capacityStatePrepend ports prefixWord words) part data := by
  apply capacityStateWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [capacityStatePrependRead ports unique,capacityStateGetPut,apart]
  · simp [capacityStatePrependRead ports unique,capacityStateGetPut,same]

private theorem capacityStateKeepStepAux (ports : List CapacityStatePort) (symbol : CapacityStateSymbol)
    (rest : CapacityStateCode) (words : CapacityStateWords) :
    TM2.stepAux (capacityStateKeep ports rest)
        (some symbol)
        (capacityStateTapes words) =
      TM2.stepAux rest
        (some symbol)
        (capacityStateTapes (capacityStatePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (capacityStateKeep ports rest) _ (Function.update (capacityStateTapes words) (capacityStateSlot port)
        (symbol::capacityStateTapes words (capacityStateSlot port))) = _
    rw [capacityStateTapeRead,capacityStateTapeWrite]
    exact ih _

private theorem capacityStateMoveUnique (part : CapacityStateMove) : (capacityStateDestination part).Nodup := by
  cases part <;> decide +revert

private theorem capacityStateMoveApart (part : CapacityStateMove) : capacityStateSource part ∉ capacityStateDestination part := by
  cases part <;> decide +revert

private theorem capacityStateMoveOne (part : CapacityStateMove) (symbol : CapacityStateSymbol) (tail : List CapacityStateSymbol)
    (words : CapacityStateWords) :
    steinerUnaryWeightedCapacityStateMachine.step
      (capacityStateCfg (some (.move part)) (capacityStatePut words (capacityStateSource part) (symbol::tail))) =
      some (capacityStateCfg (some (.move part))
        (capacityStatePut (capacityStatePrepend (capacityStateDestination part) [symbol] words) (capacityStateSource part) tail)) := by
  change some (TM2.stepAux (capacityStateProgram (.move part)) capacityStateInitial
    (capacityStateTapes (capacityStatePut words (capacityStateSource part) (symbol::tail)))) = _
  simp only [capacityStateProgram,capacityStatePop,TM2.stepAux,capacityStateTapeRead,capacityStateGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,capacityStateTapeWrite,capacityStatePutPut]
  rw [capacityStateKeepStepAux,capacityStatePrependWrite _ (capacityStateMoveUnique part) _ (capacityStateMoveApart part)]
  rfl

private theorem capacityStateMoveLast (part : CapacityStateMove) (words : CapacityStateWords) :
    steinerUnaryWeightedCapacityStateMachine.step
      (capacityStateCfg (some (.move part)) (capacityStatePut words (capacityStateSource part) [])) =
      some (capacityStateCfg (capacityStateAfter part) (capacityStatePut words (capacityStateSource part) [])) := by
  change some (TM2.stepAux (capacityStateProgram (.move part)) capacityStateInitial
    (capacityStateTapes (capacityStatePut words (capacityStateSource part) []))) = _
  simp only [capacityStateProgram,capacityStatePop,TM2.stepAux,capacityStateTapeRead,capacityStateGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,capacityStateTapeWrite,capacityStatePutPut]
  cases capacityStateAfter part <;> rfl

private def capacityStateMove (part : CapacityStateMove) (word : List CapacityStateSymbol) (words : CapacityStateWords) :
    CapacityStateRun (capacityStateCfg (some (.move part)) (capacityStatePut words (capacityStateSource part) word))
      (capacityStateCfg (capacityStateAfter part) (capacityStatePut
        (capacityStatePrepend (capacityStateDestination part) word.reverse words) (capacityStateSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityStatePrependEmpty _ (capacityStateMoveUnique part)]
    exact capacityStateOne (capacityStateMoveLast part words)
  | cons symbol word ih =>
    have first := capacityStateOne (capacityStateMoveOne part symbol word words)
    have all := capacityStateThen first (ih (capacityStatePrepend (capacityStateDestination part) [symbol] words))
    rw [capacityStatePrependAppend _ (capacityStateMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem capacityStateInit (word : List CapacityStateSymbol) :
    initList steinerUnaryWeightedCapacityStateMachine word = capacityStateCfg (some (.read .supply)) {input := word} := by
  apply congrArg (fun stk : Fin 6 → List CapacityStateSymbol =>
    (⟨some (.read .supply),capacityStateInitial,stk⟩ : steinerUnaryWeightedCapacityStateMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityStateHalt (word : List CapacityStateSymbol) :
    haltList steinerUnaryWeightedCapacityStateMachine word = capacityStateCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 6 → List CapacityStateSymbol =>
    (⟨none,capacityStateInitial,stk⟩ : steinerUnaryWeightedCapacityStateMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem capacityStateReadUnique (field : CapacityStateField) : (capacityStateReadRest field).Nodup := by
  cases field <;> decide +revert

private theorem capacityStateReadApart (field : CapacityStateField) : .input ∉ capacityStateReadRest field := by
  cases field <;> decide +revert

private theorem capacityStateReadOne (field : CapacityStateField) (symbol : CapacityStateSymbol) (tail : List CapacityStateSymbol)
    (words : CapacityStateWords) (body : capacityStateBoundary field symbol = false) :
    steinerUnaryWeightedCapacityStateMachine.step (capacityStateCfg (some (.read field)) {words with input := symbol::tail}) =
      some (capacityStateCfg (some (.read field))
        (capacityStatePut (capacityStatePrepend (capacityStateReadRest field) [symbol] words) .input tail)) := by
  change some (TM2.stepAux (capacityStateProgram (.read field)) capacityStateInitial
    (capacityStateTapes (capacityStatePut words .input (symbol::tail)))) = _
  simp only [capacityStateProgram,capacityStatePop,TM2.stepAux,capacityStateTapeRead,capacityStateGetPut,ite_true,capacityStateTapeWrite,
    capacityStatePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,body,Bool.cond_false]
  rw [capacityStateKeepStepAux,capacityStatePrependWrite _ (capacityStateReadUnique field) _ (capacityStateReadApart field)]
  rfl

private theorem capacityStateReadLast (field : CapacityStateField) (symbol : CapacityStateSymbol) (tail : List CapacityStateSymbol)
    (words : CapacityStateWords) (boundary : capacityStateBoundary field symbol = true) :
    steinerUnaryWeightedCapacityStateMachine.step (capacityStateCfg (some (.read field)) {words with input := symbol::tail}) =
      some (capacityStateCfg (some (capacityStateReadNext field (decide (symbol = capacityStatePaid)))) {words with input := tail}) := by
  change some (TM2.stepAux (capacityStateProgram (.read field)) capacityStateInitial
    (capacityStateTapes (capacityStatePut words .input (symbol::tail)))) = _
  simp only [capacityStateProgram,capacityStatePop,TM2.stepAux,capacityStateTapeRead,capacityStateGetPut,ite_true,capacityStateTapeWrite,
    capacityStatePutPut,List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,boundary,Option.some.injEq]
  by_cases paid : symbol = capacityStatePaid
  · simp only [paid,decide_true,Bool.cond_true]
    rfl
  · simp only [paid,decide_false,Bool.cond_false]
    rfl

private def capacityStateScan (field : CapacityStateField) (word : List CapacityStateSymbol) (delimiter : CapacityStateSymbol)
    (tail : List CapacityStateSymbol) (words : CapacityStateWords) (body : ∀ s ∈ word, capacityStateBoundary field s = false)
    (boundary : capacityStateBoundary field delimiter = true) :
    CapacityStateRun (capacityStateCfg (some (.read field)) {words with input := word++delimiter::tail})
      (capacityStateCfg (some (capacityStateReadNext field (decide (delimiter = capacityStatePaid))))
        (capacityStatePut (capacityStatePrepend (capacityStateReadRest field) word.reverse words) .input tail)) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,capacityStatePrependEmpty _ (capacityStateReadUnique field)]
    exact capacityStateOne (capacityStateReadLast field delimiter tail words boundary)
  | cons symbol word ih =>
    have first := capacityStateOne (capacityStateReadOne field symbol (word++delimiter::tail) words
      (body symbol List.mem_cons_self))
    have rest := ih (capacityStatePrepend (capacityStateReadRest field) [symbol] words)
      (fun s present => body s (List.mem_cons_of_mem _ present))
    have run := capacityStateThen first rest
    rw [capacityStatePrependAppend _ (capacityStateReadUnique field)] at run
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using run

private theorem capacityStateWriteStepAux (word : List CapacityStateSymbol) (next : CapacityStateCode)
    (reg : CapacityStateRegister) (words : CapacityStateWords) :
    TM2.stepAux (capacityStateWriteList word next) reg (capacityStateTapes words) =
      TM2.stepAux next reg (capacityStateTapes {words with answer := word.reverse++words.answer}) := by
  induction word generalizing words with
  | nil => rfl
  | cons symbol word ih =>
    change TM2.stepAux (capacityStateWriteList word next) reg
      (Function.update (capacityStateTapes words) (capacityStateSlot .answer)
        (symbol::capacityStateTapes words (capacityStateSlot .answer))) = _
    rw [capacityStateTapeRead,capacityStateTapeWrite,ih]
    simp only [capacityStateGet,capacityStatePut,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem capacityStateWriteOne (part : CapacityStateWrite) (words : CapacityStateWords) :
    steinerUnaryWeightedCapacityStateMachine.step (capacityStateCfg (some (.write part)) words) =
      some (capacityStateCfg (some (capacityStateWriteNext part))
        {words with answer := capacityStateWriteValue part++words.answer}) := by
  change some (TM2.stepAux (capacityStateWriteList (capacityStateWriteValue part).reverse
    (capacityStateNext (capacityStateWriteNext part))) capacityStateInitial (capacityStateTapes words)) = _
  rw [capacityStateWriteStepAux,List.reverse_reverse]
  rfl

private theorem capacityStateSupplyBody (supply : ℕ) :
    ∀ s ∈ List.replicate supply capacityStateTally, capacityStateBoundary .supply s = false := by
  intro s member
  obtain rfl := List.eq_of_mem_replicate member
  rfl

private theorem capacityStateKeyBody {n : ℕ} (arc : Fin n × Fin n) :
    ∀ s ∈ capacityStateKey arc, capacityStateBoundary .key s = false := by
  intro s member
  obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp member
  rfl

private theorem capacityStateWordBody (field : CapacityStateField) (bits : List Bool) :
    ∀ s ∈ encodeSteinerAlignmentWord bits, capacityStateBoundary field s = false := by
  intro s member
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp member
  cases field <;> rfl
private def capacityStateReadKey {n : ℕ} (supply : ℕ) (arc : Fin n × Fin n) (paid : Bool) (tail : List CapacityStateSymbol) :
    let S := List.replicate supply capacityStateTally
    let K := capacityStateKey arc
    let mark := if paid then capacityStatePaid else capacityStateAbsent
    CapacityStateRun (initList steinerUnaryWeightedCapacityStateMachine (S++capacityStateMark::(K++mark::tail)))
      (capacityStateCfg (some (capacityStateReadNext .key paid)) {input := tail,supply := S.reverse,key := K.reverse})
      (supply+K.length+2) := by
  let S := List.replicate supply capacityStateTally
  let K := capacityStateKey arc
  let mark := if paid then capacityStatePaid else capacityStateAbsent
  have atMark : capacityStateBoundary .key mark = true := by cases paid <;> rfl
  have decision : decide (mark = capacityStatePaid) = paid := by cases paid <;> rfl
  have budget := capacityStateScan .supply S capacityStateMark (K++mark::tail) {} (capacityStateSupplyBody supply) rfl
  have key := capacityStateScan .key K mark tail {supply := S.reverse} (capacityStateKeyBody arc) atMark
  simp only [capacityStateReadNext,capacityStateReadRest,capacityStatePut,capacityStateGet,capacityStatePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at budget
  simp only [capacityStateReadRest,capacityStatePut,capacityStateGet,capacityStatePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,decision] at key
  dsimp only
  rw [capacityStateInit]
  have run := capacityStateThen budget key
  apply capacityStateWithin run
  change S.length+1+(K.length+1) ≤ supply+K.length+2
  simp only [S,List.length_replicate]
  omega

private def capacityStateReadPaid (supply key : List CapacityStateSymbol) (cost : List Bool) (state : BinaryWeightedLoad) :
    let C := encodeSteinerAlignmentWord cost
    let A := encodeSteinerAlignmentWord state.amount
    CapacityStateRun (capacityStateCfg (some (.read .cost))
        {input := encodeSteinerBinaryWeightedCharge cost state,supply := supply.reverse,key := key.reverse})
      (capacityStateCfg (some (.write .paidSuffix)) {supply := supply.reverse,key := key.reverse,cost := C.reverse,amount := A.reverse})
      (cost.length+state.remainder.length+state.power.length+state.amount.length+4) := by
  let W := encodeSteinerAlignmentWord
  let C := W cost
  let R := W state.remainder
  let P := W state.power
  let A := W state.amount
  let E := capacityStateEnd
  let stored : CapacityStateWords := {supply := supply.reverse,key := key.reverse}
  let saved : CapacityStateWords := {stored with cost := C.reverse}
  have price := capacityStateScan .cost C E (R++E::(P++E::(A++[E]))) stored (capacityStateWordBody .cost cost) rfl
  have rem := capacityStateScan .remainder R E (P++E::(A++[E])) saved (capacityStateWordBody .remainder state.remainder) rfl
  have power := capacityStateScan .power P E (A++[E]) saved (capacityStateWordBody .power state.power) rfl
  have amount := capacityStateScan .amount A E [] saved (capacityStateWordBody .amount state.amount) rfl
  simp only [capacityStateReadNext,capacityStateReadRest,capacityStatePut,capacityStateGet,capacityStatePrepend,stored,saved,
    List.foldl_cons,List.foldl_nil,List.append_nil] at price rem power amount
  have run := capacityStateThen (capacityStateThen (capacityStateThen price rem) power) amount
  apply capacityStateWithin run
  change C.length+1+(R.length+1)+(P.length+1)+(A.length+1) ≤ _
  simp only [C,R,P,A,W,encodeSteinerAlignmentWord,List.length_map]
  omega

private def capacityStateReturnPaid (supply key cost amount : List CapacityStateSymbol) :
    let tail := supply++capacityStateEnd::(amount++capacityStateEnd::(cost++[capacityStateEnd,capacityStateEnd,capacityStateEnd]))
    CapacityStateRun (capacityStateCfg (some (.write .paidSuffix)) {
        supply := supply.reverse
        key := key.reverse
        cost := cost.reverse
        amount := amount.reverse })
      (haltList steinerUnaryWeightedCapacityStateMachine (key++capacityStateMark::tail))
      (supply.length+key.length+cost.length+amount.length+8) := by
  let D := capacityStateEnd
  let F := [D,D,D]
  let C := cost++F
  let A := amount++D::C
  let S := supply++D::A
  let waiting : CapacityStateWords := {supply := supply.reverse,key := key.reverse}
  have seed := capacityStateOne (capacityStateWriteOne .paidSuffix {waiting with cost := cost.reverse,amount := amount.reverse})
  have price := capacityStateMove .cost cost.reverse {waiting with amount := amount.reverse,answer := F}
  have amountEnd := capacityStateOne (capacityStateWriteOne .amountEnd {waiting with amount := amount.reverse,answer := C})
  have numerator := capacityStateMove .amount amount.reverse {waiting with answer := D::C}
  have budgetEnd := capacityStateOne (capacityStateWriteOne .budgetEnd {waiting with answer := A})
  have budget := capacityStateMove .supply supply.reverse {key := key.reverse,answer := D::A}
  have keyEnd := capacityStateOne (capacityStateWriteOne .keyEnd {key := key.reverse,answer := S})
  have keyRun := capacityStateMove .key key.reverse {answer := capacityStateMark::S}
  simp only [capacityStateWriteValue,capacityStateWriteNext,waiting,List.append_nil,List.singleton_append] at seed amountEnd budgetEnd keyEnd
  simp only [capacityStateSource,capacityStateDestination,capacityStateAfter,capacityStatePrepend,capacityStatePut,capacityStateGet,
    waiting,List.foldl_cons,List.foldl_nil,List.length_reverse,List.reverse_reverse] at price numerator budget keyRun
  have first := capacityStateThen (capacityStateThen (capacityStateThen seed price) amountEnd) numerator
  have last := capacityStateThen (capacityStateThen (capacityStateThen budgetEnd budget) keyEnd) keyRun
  dsimp only
  rw [capacityStateHalt]
  exact capacityStateWithin (capacityStateThen first last) (by omega)

private def capacityStateReturnAbsent (supply key : List CapacityStateSymbol) :
    let tail := [capacityStateMark,capacityStateEnd,capacityStateEnd,capacityStateEnd,capacityStateEnd,capacityStateEnd]
    CapacityStateRun (capacityStateCfg (some (.write .absentTail)) {supply := supply.reverse,key := key.reverse})
      (haltList steinerUnaryWeightedCapacityStateMachine (key++tail)) (supply.length+key.length+3) := by
  let T := capacityStateWriteValue .absentTail
  have first := capacityStateOne (capacityStateWriteOne .absentTail {supply := supply.reverse,key := key.reverse})
  have erase := capacityStateMove .clearSupply supply.reverse {key := key.reverse,answer := T}
  have keyRun := capacityStateMove .key key.reverse {answer := T}
  simp only [capacityStateWriteNext,List.append_nil] at first
  simp only [capacityStateSource,capacityStateDestination,capacityStateAfter,capacityStatePrepend,capacityStatePut,capacityStateGet,
    List.foldl_cons,List.foldl_nil,List.length_reverse,List.reverse_reverse] at erase keyRun
  dsimp only
  rw [capacityStateHalt]
  exact capacityStateWithin (capacityStateThen (capacityStateThen first erase) keyRun) (by omega)

/-- The returned key and division frame have at most four more symbols than the input. -/
theorem steinerUnaryWeightedCapacityStateAnswer_length_le {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedCapacityStateAnswer supply row).length ≤ (encodeSteinerUnaryWeightedCapacityState supply row).length+4 := by
  cases paid : row.paid with
  | none =>
    simp only [steinerUnaryWeightedCapacityStateAnswer,encodeSteinerUnaryWeightedCapacityState,capacityStateInputNone row paid,
      paid,steinerWeightedCapacityStateTail,capacityStatePaidShape,encodeSteinerAlignmentWord,List.map_nil,
      List.length_replicate,List.length_append,List.length_cons,List.length_nil]
    omega
  | some entry =>
    obtain ⟨cost,state⟩ := entry
    simp only [steinerUnaryWeightedCapacityStateAnswer,encodeSteinerUnaryWeightedCapacityState,
      capacityStateInputSome row cost state paid,paid,steinerWeightedCapacityStateTail,capacityStatePaidShape,
      encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord,List.length_replicate,List.length_append,List.length_cons,
      List.length_nil,List.length_map]
    omega

/-- Build the exact paid or absent capacity query within a uniform linear bound. -/
def steinerUnaryWeightedCapacityStateMachine_run {n : ℕ} (supply : ℕ) (row : BinaryWeightedPairRow (Fin n)) :
    let input := encodeSteinerUnaryWeightedCapacityState supply row
    TM2OutputsInTime steinerUnaryWeightedCapacityStateMachine input (some (steinerUnaryWeightedCapacityStateAnswer supply row))
      (2*input.length+8) := by
  let S := List.replicate supply capacityStateTally
  let K := capacityStateKey row.arc
  let X := (encodeSteinerUnaryWeightedCapacityState supply row).length
  dsimp only
  change CapacityStateRun (initList steinerUnaryWeightedCapacityStateMachine (encodeSteinerUnaryWeightedCapacityState supply row))
    (haltList steinerUnaryWeightedCapacityStateMachine (steinerUnaryWeightedCapacityStateAnswer supply row)) (2*X+8)
  cases paid : row.paid with
  | none =>
    have first := capacityStateReadKey supply row.arc false []
    have last := capacityStateReturnAbsent S K
    have run := capacityStateThen first last
    have inputShape : encodeSteinerUnaryWeightedCapacityState supply row = S++capacityStateMark::(K++[capacityStateAbsent]) := by
      simp only [encodeSteinerUnaryWeightedCapacityState,capacityStateInputNone row paid,S,K]
    have answerShape : steinerUnaryWeightedCapacityStateAnswer supply row = K++capacityStateWriteValue .absentTail := by
      simp only [steinerUnaryWeightedCapacityStateAnswer,paid,steinerWeightedCapacityStateTail,K]
      rfl
    rw [inputShape,answerShape]
    have size : X = supply+K.length+2 := by
      change (encodeSteinerUnaryWeightedCapacityState supply row).length = _
      rw [inputShape]
      simp only [S,List.length_replicate,List.length_append,List.length_cons,List.length_nil]
      omega
    apply capacityStateWithin run
    change supply+K.length+2+(S.length+K.length+3) ≤ _
    simp only [S,List.length_replicate]
    omega
  | some entry =>
    obtain ⟨cost,state⟩ := entry
    let C := encodeSteinerAlignmentWord cost
    let A := encodeSteinerAlignmentWord state.amount
    let F := encodeSteinerBinaryWeightedCharge cost state
    have first := capacityStateReadKey supply row.arc true F
    have take := capacityStateReadPaid S K cost state
    have last := capacityStateReturnPaid S K C A
    have run := capacityStateThen (capacityStateThen first take) last
    have inputShape : encodeSteinerUnaryWeightedCapacityState supply row = S++capacityStateMark::(K++capacityStatePaid::F) := by
      simp only [encodeSteinerUnaryWeightedCapacityState,capacityStateInputSome row cost state paid,S,K,F]
    have answerShape : steinerUnaryWeightedCapacityStateAnswer supply row =
        K++capacityStateMark::(S++capacityStateEnd::(A++capacityStateEnd::(C++[capacityStateEnd,capacityStateEnd,capacityStateEnd]))) := by
      rw [steinerUnaryWeightedCapacityStateAnswer,paid]
      exact congrArg (fun tail => K++capacityStateMark::tail) (capacityStatePaidShape supply cost state.amount)
    rw [inputShape,answerShape]
    have size : X = supply+K.length+cost.length+state.remainder.length+state.power.length+state.amount.length+6 := by
      change (encodeSteinerUnaryWeightedCapacityState supply row).length = _
      rw [inputShape]
      simp only [S,F,encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord,List.length_replicate,List.length_append,
        List.length_cons,List.length_nil,List.length_map]
      omega
    apply capacityStateWithin run
    change supply+K.length+2+(cost.length+state.remainder.length+state.power.length+state.amount.length+4)+
      (S.length+K.length+C.length+A.length+8) ≤ _
    simp only [S,C,A,encodeSteinerAlignmentWord,List.length_replicate,List.length_map]
    omega

/-- The compact row adapter costs linear time in the supplied row and unary budget. -/
noncomputable def steinerUnaryWeightedCapacityStateMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, ℕ × BinaryWeightedPairRow (Fin n) => encodeSteinerUnaryWeightedCapacityState input.2.1 input.2.2)
      id (fun input => steinerUnaryWeightedCapacityStateAnswer input.2.1 input.2.2) where
  tm := steinerUnaryWeightedCapacityStateMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 8
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add]
      using steinerUnaryWeightedCapacityStateMachine_run input.2.1 input.2.2

end OnlineReachabilityPreservers
