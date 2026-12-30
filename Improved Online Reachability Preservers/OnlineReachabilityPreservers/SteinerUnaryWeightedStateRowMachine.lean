import OnlineReachabilityPreservers.SteinerBinaryWeightedChargeMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedUpdateWork
import OnlineReachabilityPreservers.SteinerUnaryArcQueryMachine

/-! Update one framed weighted state when its paid key occurs in a supplied cut. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- One charge for a paid member of the cut, with its key, labels and cost retained. -/
def steinerChargeWeightedStateRow {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) : BinaryWeightedPairRow (Fin n) :=
  if row.arc ∈ cut then
    match row.paid with
    | none => row
    | some (cost,state) => {row with paid := some (cost,(chargeBinaryWeightedLoadWithWork cost state).1)}
  else row

/-- The unary membership gate agrees with the metered weighted row update. -/
theorem steinerChargeWeightedStateRow_binary {n labels : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) (code : Fin n → List Bool) (injective : Function.Injective code)
    (bounded : ∀ v, (code v).length ≤ labels) (matching : row.labels = (code row.arc.1,code row.arc.2)) :
    (chargeBinaryWeightedPairRowWithWork (binaryEncodeArcs code cut) row).1 = steinerChargeWeightedStateRow cut row := by
  have inside := (binaryArcMemWithWork_spec code injective labels bounded row.arc cut).1
  rw [← matching] at inside
  unfold chargeBinaryWeightedPairRowWithWork steinerChargeWeightedStateRow
  cases paid : row.paid with
  | none => by_cases member : row.arc ∈ cut <;> simp only [member,ite_true,ite_false]
  | some pair =>
    rcases pair with ⟨cost,state⟩
    dsimp only
    rw [inside]
    by_cases member : row.arc ∈ cut <;> simp only [member,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true]

private abbrev ChargeRowSymbol := SteinerAlignmentSymbol
private abbrev ChargeRowQuery := steinerUnaryArcQueryMachine
private abbrev ChargeRowCharge := steinerBinaryWeightedChargeMachine
private def chargeRowDelimiter : ChargeRowSymbol := Sum.inr (false,false)
private def chargeRowAbsent : ChargeRowSymbol := Sum.inr (false,true)
private def chargeRowPaid : ChargeRowSymbol := Sum.inr (true,false)
private def chargeRowWordEnd : ChargeRowSymbol := Sum.inl none
private def chargeRowTrue : ChargeRowSymbol := Sum.inl (some true)
private def chargeRowKeys {n : ℕ} (arcs : List (Fin n × Fin n)) : List ChargeRowSymbol :=
  (encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).map Sum.inl

private def chargeRowState (paid : Option (List Bool × BinaryWeightedLoad)) : List ChargeRowSymbol :=
  match paid with
  | none => [chargeRowAbsent]
  | some (cost,state) => chargeRowPaid::encodeSteinerBinaryWeightedCharge cost state

/-- Store the original unary key and an explicit absent or paid payload. -/
def encodeSteinerUnaryWeightedStateRow {n : ℕ} (row : BinaryWeightedPairRow (Fin n)) : List ChargeRowSymbol :=
  chargeRowKeys [row.arc]++chargeRowState row.paid

/-- The native row update reads an ordered key, a supplied cut and the original payload. -/
def encodeSteinerUnaryWeightedStateUpdate {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) : List ChargeRowSymbol :=
  chargeRowKeys [row.arc]++chargeRowDelimiter::(chargeRowKeys cut++chargeRowDelimiter::chargeRowState row.paid)

/-- The answer uses the same stable row representation for subsequent requests. -/
def steinerUnaryWeightedStateRowAnswer {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) : List ChargeRowSymbol :=
  encodeSteinerUnaryWeightedStateRow (steinerChargeWeightedStateRow cut row)

private theorem chargeRowPaidShape (cost : List Bool) (state : BinaryWeightedLoad) :
    encodeSteinerBinaryWeightedCharge cost state =
      encodeSteinerAlignmentWord cost++chargeRowWordEnd::(encodeSteinerBinaryWeightedLoad state++[chargeRowWordEnd]) := by
  simp only [encodeSteinerBinaryWeightedCharge,encodeSteinerBinaryWeightedLoad,List.append_assoc,List.cons_append]
  rfl

private theorem chargeRowLoadFits (cost : List Bool) (state : BinaryWeightedLoad) :
    (steinerBinaryWeightedChargeAnswer cost state).length ≤ 2*(encodeSteinerBinaryWeightedLoad state).length := by
  have remainder := (addBinaryWordsWithWork_spec state.remainder [] true).2.1
  have numerator := (addBinaryWordsWithWork_spec state.amount state.power false).2.1
  simp only [List.length_nil,Nat.add_zero] at remainder
  unfold steinerBinaryWeightedChargeAnswer chargeBinaryWeightedLoadWithWork
  dsimp only
  split <;> simp only [encodeSteinerBinaryWeightedLoad,encodeSteinerAlignmentWord,List.length_append,List.length_map,
    List.length_cons,List.length_nil] <;> omega

private theorem chargeRowOutputFits (cost : List Bool) (state : BinaryWeightedLoad) :
    (steinerBinaryWeightedChargeAnswer cost state).length ≤ 2*(encodeSteinerBinaryWeightedCharge cost state).length := by
  have load := chargeRowLoadFits cost state
  rw [chargeRowPaidShape]
  simp only [List.length_append,List.length_cons]
  omega

/-- The update frame contains the stored row, the cut stream and two separators. -/
theorem encodeSteinerUnaryWeightedStateUpdate_length {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) :
    (encodeSteinerUnaryWeightedStateUpdate cut row).length = (encodeSteinerUnaryWeightedStateRow row).length+
      (encodeSteinerUnaryArcRows (cut.map steinerUnaryArcValues)).length+2 := by
  simp only [encodeSteinerUnaryWeightedStateUpdate,encodeSteinerUnaryWeightedStateRow,
    List.length_append,List.length_cons,chargeRowKeys,List.length_map]
  omega

/-- Updating one stored row at most doubles its encoded length. -/
theorem steinerUnaryWeightedStateRowAnswer_length_le {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) :
    (steinerUnaryWeightedStateRowAnswer cut row).length ≤ 2*(encodeSteinerUnaryWeightedStateRow row).length := by
  unfold steinerUnaryWeightedStateRowAnswer steinerChargeWeightedStateRow
  by_cases selected : row.arc ∈ cut
  · rw [ite_eq_left selected]
    cases paid : row.paid with
    | none =>
      change (encodeSteinerUnaryWeightedStateRow row).length ≤ 2*(encodeSteinerUnaryWeightedStateRow row).length
      omega
    | some entry =>
      obtain ⟨cost,state⟩ := entry
      let R := (chargeBinaryWeightedLoadWithWork cost state).1
      have chargeLength : (encodeSteinerBinaryWeightedCharge cost R).length =
          (encodeSteinerAlignmentWord cost).length+(steinerBinaryWeightedChargeAnswer cost state).length+2 := by
        rw [chargeRowPaidShape]
        simp only [steinerBinaryWeightedChargeAnswer,R,List.length_append,List.length_cons,List.length_nil]
        omega
      have stronger : (encodeSteinerBinaryWeightedCharge cost R).length ≤
          2*(encodeSteinerBinaryWeightedCharge cost state).length := by
        have load := chargeRowLoadFits cost state
        rw [chargeLength,chargeRowPaidShape cost state]
        simp only [List.length_append,List.length_cons]
        omega
      simp only [encodeSteinerUnaryWeightedStateRow,paid,chargeRowState,List.length_append,List.length_cons]
      change (chargeRowKeys [row.arc]).length+((encodeSteinerBinaryWeightedCharge cost R).length+1) ≤ _
      omega
  · rw [ite_eq_right selected]
    omega

private instance : Fintype ChargeRowQuery.Λ := ChargeRowQuery.ΛFin
private instance : Fintype ChargeRowQuery.σ := ChargeRowQuery.σFin
private instance : Fintype ChargeRowCharge.Λ := ChargeRowCharge.ΛFin
private instance : Fintype ChargeRowCharge.σ := ChargeRowCharge.σFin

private inductive ChargeRowField where
  | key | cut | cost
  deriving DecidableEq

private instance : Fintype ChargeRowField where
  elems := {.key,.cut,.cost}
  complete := by intro field; cases field <;> simp

private inductive ChargeRowMove where
  | sendQuery | archiveUnchanged | chargeRest | sendCharge | archiveCharge | returnPayload | returnKey
  deriving DecidableEq

private instance : Fintype ChargeRowMove where
  elems := {.sendQuery,.archiveUnchanged,.chargeRest,.sendCharge,.archiveCharge,.returnPayload,.returnKey}
  complete := by intro part; cases part <;> simp

private inductive ChargeRowLabel where
  | read (field : ChargeRowField) | move (part : ChargeRowMove) | inspect | paid (inside : Bool) | chargeDelimiter
  | query (part : ChargeRowQuery.Λ) | charge (part : ChargeRowCharge.Λ)
  deriving Fintype

private inductive ChargeRowPort where
  | live | input | answer | key | staged
  deriving DecidableEq

private def chargeRowSlot : ChargeRowPort → Fin 13
  | .live => 0
  | .input => 9
  | .answer => 10
  | .key => 11
  | .staged => 12

private abbrev ChargeRowRegister := Option ChargeRowSymbol × ChargeRowQuery.σ × ChargeRowCharge.σ
private abbrev ChargeRowCode := StackMachineTag.Program (Fin 13) ChargeRowSymbol ChargeRowLabel ChargeRowRegister

private def chargeRowInitial : ChargeRowRegister := (none,ChargeRowQuery.initialState,ChargeRowCharge.initialState)
private def chargeRowNext (label : ChargeRowLabel) : ChargeRowCode := load (fun _ => chargeRowInitial) (goto fun _ => label)
private def chargeRowStop : ChargeRowCode := load (fun _ => chargeRowInitial) halt
private def chargeRowPop (port : ChargeRowPort) (rest : ChargeRowCode) : ChargeRowCode :=
  pop (chargeRowSlot port) (fun _ s => (s,ChargeRowQuery.initialState,ChargeRowCharge.initialState)) rest
private def chargeRowKeep (ports : List ChargeRowPort) (rest : ChargeRowCode) : ChargeRowCode :=
  ports.foldr (fun port code => push (chargeRowSlot port) (fun r => r.1.getD chargeRowDelimiter) code) rest

private def chargeRowQueryStart : ChargeRowLabel := .query ChargeRowQuery.main
private def chargeRowChargeStart : ChargeRowLabel := .charge ChargeRowCharge.main

private def chargeRowReadEnd : ChargeRowField → ChargeRowSymbol
  | .key | .cut => chargeRowDelimiter
  | .cost => chargeRowWordEnd

private def chargeRowReadRemaining : ChargeRowField → List ChargeRowPort
  | .key | .cost => [.staged,.key]
  | .cut => [.staged]

private def chargeRowReadKeepEnd : ChargeRowField → List ChargeRowPort
  | .key | .cut => []
  | .cost => [.staged,.key]

private def chargeRowAfterRead : ChargeRowField → ChargeRowLabel
  | .key => .read .cut
  | .cut => .move .sendQuery
  | .cost => .move .chargeRest

private def chargeRowSource : ChargeRowMove → ChargeRowPort
  | .archiveUnchanged | .chargeRest => .input
  | .sendQuery | .sendCharge | .returnPayload => .staged
  | .archiveCharge => .live
  | .returnKey => .key

private def chargeRowDestination : ChargeRowMove → List ChargeRowPort
  | .archiveUnchanged | .chargeRest | .archiveCharge => [.staged]
  | .sendQuery | .sendCharge => [.live]
  | .returnPayload | .returnKey => [.answer]

private def chargeRowAfter : ChargeRowMove → Option ChargeRowLabel
  | .sendQuery => some chargeRowQueryStart
  | .archiveUnchanged | .archiveCharge => some (.move .returnPayload)
  | .chargeRest => some (.move .sendCharge)
  | .sendCharge => some chargeRowChargeStart
  | .returnPayload => some (.move .returnKey)
  | .returnKey => none

private def chargeRowQueryTag :
    StackMachineTag (Option Bool) ChargeRowSymbol ChargeRowQuery.Λ ChargeRowLabel ChargeRowQuery.σ ChargeRowRegister where
  writeSymbol := Sum.inl
  readSymbol
    | .inl symbol => some symbol
    | .inr _ => none
  writeRegister r := (none,r,ChargeRowCharge.initialState)
  readRegister r := r.2.1
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chargeRowChargeTag :
    StackMachineTag ChargeRowSymbol ChargeRowSymbol ChargeRowCharge.Λ ChargeRowLabel ChargeRowCharge.σ ChargeRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ChargeRowQuery.initialState,r)
  readRegister r := r.2.2
  writeLabel := .charge
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def chargeRowSlots {k : ℕ} (fits : k ≤ 13) : Fin k ↪ Fin 13 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) same)

private def chargeRowQuerySlots : Fin 4 ↪ Fin 13 := chargeRowSlots (by decide)
private def chargeRowChargeSlots : Fin 9 ↪ Fin 13 := chargeRowSlots (by decide)

private def chargeRowProgram : ChargeRowLabel → ChargeRowCode
  | .read field => chargeRowPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some (chargeRowReadEnd field)))
          (chargeRowKeep (chargeRowReadKeepEnd field) (chargeRowNext (chargeRowAfterRead field)))
          (chargeRowKeep (chargeRowReadRemaining field) (chargeRowNext (.read field))))
        chargeRowStop
  | .move part => chargeRowPop (chargeRowSource part) <|
      branch (fun r => r.1.isSome) (chargeRowKeep (chargeRowDestination part) (chargeRowNext (.move part)))
        ((chargeRowAfter part).elim chargeRowStop chargeRowNext)
  | .inspect => chargeRowPop .live <|
      branch (fun r => decide (r.1 = some chargeRowTrue)) (chargeRowNext (.paid true)) (chargeRowNext (.paid false))
  | .paid inside => chargeRowPop .input <|
      branch (fun r => r.1.isSome)
        (chargeRowKeep [.key] <| branch (fun r => inside && decide (r.1 = some chargeRowPaid))
          (chargeRowNext (.read .cost)) (chargeRowNext (.move .archiveUnchanged)))
        chargeRowStop
  | .chargeDelimiter => push (chargeRowSlot .answer) (fun _ => chargeRowWordEnd) (chargeRowNext (.move .archiveCharge))
  | .query label => StackIndexEmbedding.statement chargeRowQuerySlots
      (chargeRowQueryTag.returningStatement .inspect (ChargeRowQuery.m label))
  | .charge label => StackIndexEmbedding.statement chargeRowChargeSlots
      (chargeRowChargeTag.returningStatement .chargeDelimiter (ChargeRowCharge.m label))

/-- Test membership and apply the native arithmetic charge to a selected paid payload. -/
abbrev steinerUnaryWeightedStateRowMachine : FinTM2 where
  K := Fin 13
  k₀ := 9
  k₁ := 10
  Γ _ := ChargeRowSymbol
  Λ := ChargeRowLabel
  main := .read .key
  σ := ChargeRowRegister
  initialState := chargeRowInitial
  m := chargeRowProgram

@[ext]
private structure ChargeRowWords where
  live : List ChargeRowSymbol := []
  input : List ChargeRowSymbol := []
  answer : List ChargeRowSymbol := []
  key : List ChargeRowSymbol := []
  staged : List ChargeRowSymbol := []

private def chargeRowGet (words : ChargeRowWords) : ChargeRowPort → List ChargeRowSymbol
  | .live => words.live
  | .input => words.input
  | .answer => words.answer
  | .key => words.key
  | .staged => words.staged

private def chargeRowPut (words : ChargeRowWords) (port : ChargeRowPort) (data : List ChargeRowSymbol) : ChargeRowWords :=
  match port with
  | .live => {words with live := data}
  | .input => {words with input := data}
  | .answer => {words with answer := data}
  | .key => {words with key := data}
  | .staged => {words with staged := data}

private def chargeRowTapes (words : ChargeRowWords) (i : Fin 13) : List ChargeRowSymbol :=
  if i = 0 then words.live else if i = 9 then words.input else if i = 10 then words.answer
  else if i = 11 then words.key else if i = 12 then words.staged else []

private def chargeRowCfg (label : Option ChargeRowLabel) (words : ChargeRowWords) : steinerUnaryWeightedStateRowMachine.Cfg :=
  ⟨label,chargeRowInitial,chargeRowTapes words⟩
private abbrev ChargeRowRun (a b : steinerUnaryWeightedStateRowMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStateRowMachine.step a (some b) time

private def chargeRowOne {a b : steinerUnaryWeightedStateRowMachine.Cfg}
    (step : steinerUnaryWeightedStateRowMachine.step a = some b) : ChargeRowRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def chargeRowThen {a b c : steinerUnaryWeightedStateRowMachine.Cfg} {x y : ℕ}
    (first : ChargeRowRun a b x) (second : ChargeRowRun b c y) : ChargeRowRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def chargeRowWithin {a b : steinerUnaryWeightedStateRowMachine.Cfg} {x y : ℕ}
    (run : ChargeRowRun a b x) (fits : x ≤ y) : ChargeRowRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem chargeRowTapeRead (words : ChargeRowWords) (port : ChargeRowPort) :
    chargeRowTapes words (chargeRowSlot port) = chargeRowGet words port := by
  cases port <;> rfl

private theorem chargeRowTapeWrite (words : ChargeRowWords) (port : ChargeRowPort) (data : List ChargeRowSymbol) :
    Function.update (chargeRowTapes words) (chargeRowSlot port) data =
      chargeRowTapes (chargeRowPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem chargeRowGetPut (words : ChargeRowWords) (port read : ChargeRowPort) (data : List ChargeRowSymbol) :
    chargeRowGet (chargeRowPut words port data) read = if read = port then data else chargeRowGet words read := by
  cases port <;> cases read <;> rfl

private theorem chargeRowPutPut (words : ChargeRowWords) (port : ChargeRowPort)
    (first second : List ChargeRowSymbol) :
    chargeRowPut (chargeRowPut words port first) port second = chargeRowPut words port second := by
  cases port <;> rfl

private theorem chargeRowWordsEq {a b : ChargeRowWords} (equal : ∀ port, chargeRowGet a port = chargeRowGet b port) :
    a = b :=
  ChargeRowWords.ext
    (equal .live) (equal .input) (equal .answer) (equal .key) (equal .staged)

private def chargeRowPrepend (ports : List ChargeRowPort) (data : List ChargeRowSymbol)
    (words : ChargeRowWords) : ChargeRowWords :=
  ports.foldl (fun ws port => chargeRowPut ws port (data++chargeRowGet ws port)) words

private theorem chargeRowPrependRead (ports : List ChargeRowPort) (unique : ports.Nodup)
    (data : List ChargeRowSymbol) (words : ChargeRowWords) (port : ChargeRowPort) :
    chargeRowGet (chargeRowPrepend ports data words) port =
      if port ∈ ports then data++chargeRowGet words port else chargeRowGet words port := by
  induction ports generalizing words with
  | nil => simp [chargeRowPrepend]
  | cons first rest ih =>
    let next := chargeRowPut words first (data++chargeRowGet words first)
    have separate := List.nodup_cons.mp unique
    change chargeRowGet (chargeRowPrepend rest data next) port =
      if port ∈ first::rest then data++chargeRowGet words port else chargeRowGet words port
    rw [ih separate.2,chargeRowGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem chargeRowPrependEmpty (ports : List ChargeRowPort) (unique : ports.Nodup) (words : ChargeRowWords) :
    chargeRowPrepend ports [] words = words := by
  apply chargeRowWordsEq
  intro port
  simp only [chargeRowPrependRead ports unique,List.nil_append,ite_self]

private theorem chargeRowPrependAppend (ports : List ChargeRowPort) (unique : ports.Nodup)
    (first second : List ChargeRowSymbol) (words : ChargeRowWords) :
    chargeRowPrepend ports first (chargeRowPrepend ports second words) = chargeRowPrepend ports (first++second) words := by
  apply chargeRowWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [chargeRowPrependRead ports unique,present,List.append_assoc]

private theorem chargeRowPrependWrite (ports : List ChargeRowPort) (unique : ports.Nodup)
    (part : ChargeRowPort) (apart : part ∉ ports) (prefixWord data : List ChargeRowSymbol) (words : ChargeRowWords) :
    chargeRowPrepend ports prefixWord (chargeRowPut words part data) =
      chargeRowPut (chargeRowPrepend ports prefixWord words) part data := by
  apply chargeRowWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [chargeRowPrependRead ports unique,chargeRowGetPut,apart]
  · simp [chargeRowPrependRead ports unique,chargeRowGetPut,same]

private theorem chargeRowKeepStepAux (ports : List ChargeRowPort) (symbol : ChargeRowSymbol)
    (rest : ChargeRowCode) (words : ChargeRowWords) :
    TM2.stepAux (chargeRowKeep ports rest)
        (some symbol,ChargeRowQuery.initialState,ChargeRowCharge.initialState)
        (chargeRowTapes words) =
      TM2.stepAux rest
        (some symbol,ChargeRowQuery.initialState,ChargeRowCharge.initialState)
        (chargeRowTapes (chargeRowPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (chargeRowKeep ports rest) _ (Function.update (chargeRowTapes words) (chargeRowSlot port)
        (symbol::chargeRowTapes words (chargeRowSlot port))) = _
    rw [chargeRowTapeRead,chargeRowTapeWrite]
    exact ih _

private theorem chargeRowMoveUnique (part : ChargeRowMove) : (chargeRowDestination part).Nodup := by
  cases part <;> decide +revert

private theorem chargeRowMoveApart (part : ChargeRowMove) : chargeRowSource part ∉ chargeRowDestination part := by
  cases part <;> decide +revert

private theorem chargeRowMoveOne (part : ChargeRowMove) (symbol : ChargeRowSymbol) (tail : List ChargeRowSymbol)
    (words : ChargeRowWords) :
    steinerUnaryWeightedStateRowMachine.step
      (chargeRowCfg (some (.move part)) (chargeRowPut words (chargeRowSource part) (symbol::tail))) =
      some (chargeRowCfg (some (.move part))
        (chargeRowPut (chargeRowPrepend (chargeRowDestination part) [symbol] words) (chargeRowSource part) tail)) := by
  change some (TM2.stepAux (chargeRowProgram (.move part)) chargeRowInitial
    (chargeRowTapes (chargeRowPut words (chargeRowSource part) (symbol::tail)))) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,chargeRowTapeWrite,chargeRowPutPut]
  rw [chargeRowKeepStepAux,chargeRowPrependWrite _ (chargeRowMoveUnique part) _ (chargeRowMoveApart part)]
  rfl

private theorem chargeRowMoveLast (part : ChargeRowMove) (words : ChargeRowWords) :
    steinerUnaryWeightedStateRowMachine.step
      (chargeRowCfg (some (.move part)) (chargeRowPut words (chargeRowSource part) [])) =
      some (chargeRowCfg (chargeRowAfter part) (chargeRowPut words (chargeRowSource part) [])) := by
  change some (TM2.stepAux (chargeRowProgram (.move part)) chargeRowInitial
    (chargeRowTapes (chargeRowPut words (chargeRowSource part) []))) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,chargeRowTapeWrite,chargeRowPutPut]
  cases chargeRowAfter part <;> rfl

private def chargeRowMove (part : ChargeRowMove) (word : List ChargeRowSymbol) (words : ChargeRowWords) :
    ChargeRowRun (chargeRowCfg (some (.move part)) (chargeRowPut words (chargeRowSource part) word))
      (chargeRowCfg (chargeRowAfter part) (chargeRowPut
        (chargeRowPrepend (chargeRowDestination part) word.reverse words) (chargeRowSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,chargeRowPrependEmpty _ (chargeRowMoveUnique part)]
    exact chargeRowOne (chargeRowMoveLast part words)
  | cons symbol word ih =>
    have first := chargeRowOne (chargeRowMoveOne part symbol word words)
    have all := chargeRowThen first (ih (chargeRowPrepend (chargeRowDestination part) [symbol] words))
    rw [chargeRowPrependAppend _ (chargeRowMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem chargeRowInit (word : List ChargeRowSymbol) :
    initList steinerUnaryWeightedStateRowMachine word = chargeRowCfg (some (.read .key)) {input := word} := by
  apply congrArg (fun stk : Fin 13 → List ChargeRowSymbol =>
    (⟨some (.read .key),chargeRowInitial,stk⟩ : steinerUnaryWeightedStateRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem chargeRowHalt (word : List ChargeRowSymbol) :
    haltList steinerUnaryWeightedStateRowMachine word = chargeRowCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 13 → List ChargeRowSymbol =>
    (⟨none,chargeRowInitial,stk⟩ : steinerUnaryWeightedStateRowMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem chargeRowReadRemainingUnique (field : ChargeRowField) : (chargeRowReadRemaining field).Nodup := by
  cases field <;> decide +revert

private theorem chargeRowReadRemainingApart (field : ChargeRowField) : .input ∉ chargeRowReadRemaining field := by
  cases field <;> decide +revert

private theorem chargeRowReadKeepEndUnique (field : ChargeRowField) : (chargeRowReadKeepEnd field).Nodup := by
  cases field <;> decide +revert

private theorem chargeRowReadKeepEndApart (field : ChargeRowField) : .input ∉ chargeRowReadKeepEnd field := by
  cases field <;> decide +revert

private theorem chargeRowReadOne (field : ChargeRowField) (symbol : ChargeRowSymbol) (tail : List ChargeRowSymbol)
    (words : ChargeRowWords) (different : symbol ≠ chargeRowReadEnd field) :
    steinerUnaryWeightedStateRowMachine.step (chargeRowCfg (some (.read field)) {words with input := symbol::tail}) =
      some (chargeRowCfg (some (.read field))
        (chargeRowPut (chargeRowPrepend (chargeRowReadRemaining field) [symbol] words) .input tail)) := by
  change some (TM2.stepAux (chargeRowProgram (.read field)) chargeRowInitial
    (chargeRowTapes (chargeRowPut words .input (symbol::tail)))) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGetPut,ite_true,chargeRowTapeWrite,chargeRowPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,decide_false,Bool.cond_false]
  rw [chargeRowKeepStepAux,chargeRowPrependWrite _ (chargeRowReadRemainingUnique field) _ (chargeRowReadRemainingApart field)]
  rfl

private theorem chargeRowReadLast (field : ChargeRowField) (tail : List ChargeRowSymbol) (words : ChargeRowWords) :
    steinerUnaryWeightedStateRowMachine.step
      (chargeRowCfg (some (.read field)) {words with input := chargeRowReadEnd field::tail}) =
      some (chargeRowCfg (some (chargeRowAfterRead field))
        (chargeRowPut (chargeRowPrepend (chargeRowReadKeepEnd field) [chargeRowReadEnd field] words) .input tail)) := by
  change some (TM2.stepAux (chargeRowProgram (.read field)) chargeRowInitial
    (chargeRowTapes (chargeRowPut words .input (chargeRowReadEnd field::tail)))) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGetPut,ite_true,chargeRowTapeWrite,chargeRowPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,decide_true]
  rw [chargeRowKeepStepAux,chargeRowPrependWrite _ (chargeRowReadKeepEndUnique field) _ (chargeRowReadKeepEndApart field)]
  rfl

private def chargeRowScan (field : ChargeRowField) (word tail : List ChargeRowSymbol) (words : ChargeRowWords)
    (safe : ∀ s ∈ word, s ≠ chargeRowReadEnd field) :
    ChargeRowRun (chargeRowCfg (some (.read field)) {words with input := word++chargeRowReadEnd field::tail})
      (chargeRowCfg (some (chargeRowAfterRead field)) (chargeRowPut
        (chargeRowPrepend (chargeRowReadKeepEnd field) [chargeRowReadEnd field]
          (chargeRowPrepend (chargeRowReadRemaining field) word.reverse words)) .input tail)) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,chargeRowPrependEmpty _ (chargeRowReadRemainingUnique field)]
    exact chargeRowOne (chargeRowReadLast field tail words)
  | cons symbol word ih =>
    have first := chargeRowOne (chargeRowReadOne field symbol (word++chargeRowReadEnd field::tail) words
      (safe symbol List.mem_cons_self))
    have rest := ih (chargeRowPrepend (chargeRowReadRemaining field) [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have joined := chargeRowThen first rest
    rw [chargeRowPrependAppend _ (chargeRowReadRemainingUnique field)] at joined
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_comm] using joined

private theorem chargeRowKeysSafe {n : ℕ} (arcs : List (Fin n × Fin n)) : ∀ s ∈ chargeRowKeys arcs, s ≠ chargeRowDelimiter := by
  intro s member
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

private theorem chargeRowCostSafe (cost : List Bool) : ∀ s ∈ encodeSteinerAlignmentWord cost, s ≠ chargeRowWordEnd := by
  intro s member
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp member
  intro same
  cases same

private theorem chargeRowInspect (inside : Bool) (frame key : List ChargeRowSymbol) :
    steinerUnaryWeightedStateRowMachine.step (chargeRowCfg (some .inspect)
      {live := [Sum.inl (some inside)],input := frame,key := key}) =
      some (chargeRowCfg (some (.paid inside)) {input := frame,key := key}) := by
  change some (TM2.stepAux (chargeRowProgram .inspect) chargeRowInitial
    (chargeRowTapes {live := [Sum.inl (some inside)],input := frame,key := key})) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGet,chargeRowTapeWrite,chargeRowPut,
    List.head?_cons,List.tail_cons,Option.some.injEq,Sum.inl.injEq,chargeRowTrue]
  cases inside <;> rfl

private theorem chargeRowPresence (inside paid : Bool) (tail key : List ChargeRowSymbol) :
    let mark := if paid then chargeRowPaid else chargeRowAbsent
    steinerUnaryWeightedStateRowMachine.step
      (chargeRowCfg (some (.paid inside)) {input := mark::tail,key := key}) =
      some (chargeRowCfg (some (if inside && paid then .read .cost else .move .archiveUnchanged))
        {input := tail,key := mark::key}) := by
  dsimp only
  change some (TM2.stepAux (chargeRowProgram (.paid inside)) chargeRowInitial
    (chargeRowTapes {input := (if paid then chargeRowPaid else chargeRowAbsent)::tail,key := key})) = _
  simp only [chargeRowProgram,chargeRowPop,TM2.stepAux,chargeRowTapeRead,chargeRowGet,chargeRowTapeWrite,chargeRowPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rw [chargeRowKeepStepAux]
  cases inside <;> cases paid <;> rfl

private theorem chargeRowWriteEnd (payload key : List ChargeRowSymbol) :
    steinerUnaryWeightedStateRowMachine.step (chargeRowCfg (some .chargeDelimiter) {live := payload,key := key}) =
      some (chargeRowCfg (some (.move .archiveCharge)) {live := payload,key := key,answer := [chargeRowWordEnd]}) := by
  change some (TM2.stepAux (chargeRowProgram .chargeDelimiter) chargeRowInitial (chargeRowTapes {live := payload,key := key})) = _
  simp only [chargeRowProgram,TM2.stepAux,chargeRowTapeRead,chargeRowGet,chargeRowTapeWrite,chargeRowPut]
  rfl

private theorem chargeRowUnused (frame key : List ChargeRowSymbol) (i : Fin 13) (below : i.val < 9) :
    chargeRowTapes {input := frame,key := key} i = [] := by
  have notInput : i ≠ (9 : Fin 13) := by intro same; rw [same] at below; omega
  have notAnswer : i ≠ (10 : Fin 13) := by intro same; rw [same] at below; omega
  have notKey : i ≠ (11 : Fin 13) := by intro same; rw [same] at below; omega
  simp [chargeRowTapes,notInput,notAnswer,notKey]

private theorem chargeRowBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 13) (below : ∀ i, (slot i).val < 9)
    (tag : StackMachineTag A ChargeRowSymbol L ChargeRowLabel R ChargeRowRegister) (returnTo label : ChargeRowLabel)
    (frame key : List ChargeRowSymbol) (port : Fin k) (hostPort : ChargeRowPort) (agrees : slot port = chargeRowSlot hostPort)
    (data : List A) (cfg : TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label) (atRegister : tag.writeRegister cfg.var = chargeRowInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (chargeRowTapes {input := frame,key := key}) cfg =
      chargeRowCfg (some label) (chargeRowPut {input := frame,key := key} hostPort (data.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => chargeRowUnused frame key _ (below i)) cfg port data label _ atLabel atRegister atTapes,agrees,chargeRowTapeWrite]
  rfl

private noncomputable def chargeRowRunQuery (request : SteinerUnaryArcQuery) (frame key : List ChargeRowSymbol) :
    ChargeRowRun (chargeRowCfg (some chargeRowQueryStart) {
        input := frame
        key := key
        live := (encodeSteinerUnaryArcQuery request).map Sum.inl })
      (chargeRowCfg (some (.paid (decide (request.1 ∈ request.2)))) {input := frame,key := key})
      (3*(encodeSteinerUnaryArcQuery request).length+2) := by
  let input := encodeSteinerUnaryArcQuery request
  let output := steinerUnaryArcQueryAnswer request
  have below (i : Fin 4) : (chargeRowQuerySlots i).val < 9 := i.isLt.trans_le (by decide)
  have first := chargeRowBoundary chargeRowQuerySlots below chargeRowQueryTag .inspect chargeRowQueryStart
    frame key 0 .live rfl input (initList ChargeRowQuery input) rfl rfl (fun _ => rfl)
  have last := chargeRowBoundary chargeRowQuerySlots below chargeRowQueryTag .inspect .inspect
    frame key 0 .live rfl output (haltList ChargeRowQuery output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run chargeRowQuerySlots chargeRowQueryTag .inspect
    (chargeRowTapes {input := frame,key := key}) (base := ChargeRowQuery.m) (host := chargeRowProgram)
    (fun _ => rfl) (steinerUnaryArcQueryMachine_run request)
  rw [first,last] at lifted
  have inspected := chargeRowOne (chargeRowInspect (decide (request.1 ∈ request.2)) frame key)
  have run := chargeRowThen lifted inspected
  exact chargeRowWithin run (by omega)

private noncomputable def chargeRowRunCharge (cost : List Bool) (state : BinaryWeightedLoad) (key : List ChargeRowSymbol) :
    ChargeRowRun (chargeRowCfg (some chargeRowChargeStart) {key := key,live := encodeSteinerBinaryWeightedCharge cost state})
      (chargeRowCfg (some (.move .archiveCharge)) {
        key := key
        live := steinerBinaryWeightedChargeAnswer cost state
        answer := [chargeRowWordEnd] }) (18*(encodeSteinerBinaryWeightedCharge cost state).length+1) := by
  let input := encodeSteinerBinaryWeightedCharge cost state
  let output := steinerBinaryWeightedChargeAnswer cost state
  have below (i : Fin 9) : (chargeRowChargeSlots i).val < 9 := i.isLt
  have first := chargeRowBoundary chargeRowChargeSlots below chargeRowChargeTag .chargeDelimiter chargeRowChargeStart
    [] key 0 .live rfl input (initList ChargeRowCharge input) rfl rfl (fun _ => rfl)
  have last := chargeRowBoundary chargeRowChargeSlots below chargeRowChargeTag .chargeDelimiter .chargeDelimiter
    [] key 0 .live rfl output (haltList ChargeRowCharge output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run chargeRowChargeSlots chargeRowChargeTag .chargeDelimiter
    (chargeRowTapes {key := key}) (base := ChargeRowCharge.m) (host := chargeRowProgram)
    (fun _ => rfl) (steinerBinaryWeightedChargeMachine_run cost state)
  rw [first,last] at lifted
  have inWord : input.map chargeRowChargeTag.writeSymbol = input := List.map_id _
  have outWord : output.map chargeRowChargeTag.writeSymbol = output := List.map_id _
  rw [inWord,outWord] at lifted
  exact chargeRowThen lifted (chargeRowOne (chargeRowWriteEnd output key))
private noncomputable def chargeRowGate {n : ℕ} (cut : List (Fin n × Fin n)) (arc : Fin n × Fin n) (frame : List ChargeRowSymbol) :
    let A := chargeRowKeys [arc]
    let C := chargeRowKeys cut
    ChargeRowRun (initList steinerUnaryWeightedStateRowMachine (A++chargeRowDelimiter::(C++chargeRowDelimiter::frame)))
      (chargeRowCfg (some (.paid (decide (arc ∈ cut)))) {input := frame,key := A.reverse}) (5*(A.length+C.length)+5) := by
  let A := chargeRowKeys [arc]
  let C := chargeRowKeys cut
  let request : SteinerUnaryArcQuery := (steinerUnaryArcValues arc,cut.map steinerUnaryArcValues)
  have queryShape : (encodeSteinerUnaryArcQuery request).map Sum.inl = A++C := by
    unfold request
    rw [encodeSteinerUnaryArcQuery_append,List.map_append]
    rfl
  have queryLen : (encodeSteinerUnaryArcQuery request).length = A.length+C.length := by
    have sizes := congrArg List.length queryShape
    simpa only [List.length_map,List.length_append] using sizes
  have same : decide (request.1 ∈ request.2) = decide (arc ∈ cut) := by
    apply decide_eq_decide.mpr
    simpa only [request,List.mem_toFinset] using steinerUnaryArcValues_mem_finset arc cut
  have key := chargeRowScan .key A (C++chargeRowDelimiter::frame) {} (chargeRowKeysSafe [arc])
  have cutRows := chargeRowScan .cut C frame {key := A.reverse,staged := A.reverse} (chargeRowKeysSafe cut)
  have move := chargeRowMove .sendQuery (A++C).reverse {key := A.reverse,input := frame}
  have query := chargeRowRunQuery request frame A.reverse
  dsimp only
  rw [chargeRowInit]
  simp only [chargeRowReadEnd,chargeRowAfterRead,chargeRowReadKeepEnd,chargeRowReadRemaining,chargeRowPut,chargeRowGet,chargeRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at key cutRows
  simp only [chargeRowSource,chargeRowAfter,chargeRowDestination,chargeRowPut,chargeRowGet,chargeRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse,List.length_append] at move
  rw [queryShape,queryLen,same] at query
  rw [← List.reverse_append] at cutRows
  have run := chargeRowThen (chargeRowThen (chargeRowThen key cutRows) move) query
  apply chargeRowWithin run
  change _ ≤ 5*(A.length+C.length)+5
  omega

private def chargeRowReturn (keys payload tail : List ChargeRowSymbol) :
    ChargeRowRun (chargeRowCfg (some (.move .returnPayload)) {staged := payload.reverse,key := keys.reverse,answer := tail})
      (haltList steinerUnaryWeightedStateRowMachine (keys++(payload++tail))) (payload.length+keys.length+2) := by
  have restore := chargeRowMove .returnPayload payload.reverse {key := keys.reverse,answer := tail}
  have restoreKey := chargeRowMove .returnKey keys.reverse {answer := payload++tail}
  simp only [chargeRowSource,chargeRowAfter,chargeRowDestination,chargeRowPut,chargeRowGet,chargeRowPrepend,
    List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at restore restoreKey
  rw [chargeRowHalt]
  exact chargeRowWithin (chargeRowThen restore restoreKey) (by omega)

private def chargeRowUnchanged (keys payload : List ChargeRowSymbol) :
    ChargeRowRun (chargeRowCfg (some (.move .archiveUnchanged)) {input := payload,key := keys.reverse})
      (haltList steinerUnaryWeightedStateRowMachine (keys++payload)) (2*payload.length+keys.length+3) := by
  have archive := chargeRowMove .archiveUnchanged payload {key := keys.reverse}
  have restore := chargeRowReturn keys payload []
  simp only [chargeRowSource,chargeRowAfter,chargeRowDestination,chargeRowPut,chargeRowGet,chargeRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at archive
  simp only [List.append_nil] at restore
  exact chargeRowWithin (chargeRowThen archive restore) (by omega)

private noncomputable def chargeRowSelected (keys : List ChargeRowSymbol) (cost : List Bool) (state : BinaryWeightedLoad) :
    ChargeRowRun (chargeRowCfg (some (.read .cost)) {input := encodeSteinerBinaryWeightedCharge cost state,key := keys.reverse})
      (haltList steinerUnaryWeightedStateRowMachine
        (keys++encodeSteinerBinaryWeightedCharge cost (chargeBinaryWeightedLoadWithWork cost state).1))
      (26*(encodeSteinerBinaryWeightedCharge cost state).length+keys.length+12) := by
  let I := encodeSteinerBinaryWeightedCharge cost state
  let C := encodeSteinerAlignmentWord cost
  let F := C++[chargeRowWordEnd]
  let T := encodeSteinerBinaryWeightedLoad state++[chargeRowWordEnd]
  let W := steinerBinaryWeightedChargeAnswer cost state
  have frame : I = F++T := by
    change encodeSteinerBinaryWeightedCharge cost state = _
    rw [chargeRowPaidShape]
    simp only [F,C,T,List.append_assoc,List.singleton_append]
  have costScan := chargeRowScan .cost C T {key := keys.reverse} (chargeRowCostSafe cost)
  have stage := chargeRowMove .chargeRest T {key := (keys++F).reverse,staged := F.reverse}
  have send := chargeRowMove .sendCharge I.reverse {key := (keys++F).reverse}
  have charged := chargeRowRunCharge cost state (keys++F).reverse
  have archive := chargeRowMove .archiveCharge W {key := (keys++F).reverse,answer := [chargeRowWordEnd]}
  have restore := chargeRowReturn (keys++F) W [chargeRowWordEnd]
  simp only [chargeRowReadEnd,chargeRowAfterRead,chargeRowReadKeepEnd,chargeRowReadRemaining,
    chargeRowPut,chargeRowGet,chargeRowPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.singleton_append] at costScan
  simp only [chargeRowSource,chargeRowAfter,chargeRowDestination,chargeRowPut,chargeRowGet,chargeRowPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at stage send archive
  have keyShape : (keys++F).reverse = chargeRowWordEnd::(C.reverse++keys.reverse) := by
    simp only [F,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
  have costShape : F.reverse = chargeRowWordEnd::C.reverse := by
    simp only [F,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have startShape : C++chargeRowWordEnd::T = I := by rw [frame]; simp only [F,List.append_assoc,List.singleton_append]
  rw [← costShape,← keyShape,startShape] at costScan
  rw [← List.reverse_append,← frame] at stage
  have run := chargeRowThen (chargeRowThen (chargeRowThen (chargeRowThen (chargeRowThen costScan stage) send) charged) archive) restore
  have exact : (keys++F)++(W++[chargeRowWordEnd]) = keys++encodeSteinerBinaryWeightedCharge cost (chargeBinaryWeightedLoadWithWork cost state).1 := by
    rw [chargeRowPaidShape]
    simp only [F,C,W,steinerBinaryWeightedChargeAnswer,List.append_assoc,List.singleton_append]
  rw [exact] at run
  have fits := chargeRowOutputFits cost state
  have inputLen := congrArg List.length frame
  simp only [List.length_append,F,List.length_singleton] at inputLen
  apply chargeRowWithin run
  change C.length+1+(T.length+1)+(I.length+1)+(18*I.length+1)+(W.length+1)+(W.length+(keys++F).length+2)
    ≤ 26*I.length+keys.length+12
  simp only [List.length_append,F,List.length_singleton]
  change W.length ≤ 2*I.length at fits
  omega

/-- The exact transition bound includes membership, copying and at most one charge. -/
def steinerUnaryWeightedStateRowTime (length : ℕ) : ℕ := 30*length+12

/-- A paid cut member advances once. Every other row is returned in its original encoding. -/
noncomputable def steinerUnaryWeightedStateRowMachine_run {n : ℕ} (cut : List (Fin n × Fin n))
    (row : BinaryWeightedPairRow (Fin n)) :
    let input := encodeSteinerUnaryWeightedStateUpdate cut row
    TM2OutputsInTime steinerUnaryWeightedStateRowMachine input (some (steinerUnaryWeightedStateRowAnswer cut row))
      (steinerUnaryWeightedStateRowTime input.length) := by
  let A := chargeRowKeys [row.arc]
  let C := chargeRowKeys cut
  let P := chargeRowState row.paid
  let X := (encodeSteinerUnaryWeightedStateUpdate cut row).length
  have inputShape : encodeSteinerUnaryWeightedStateUpdate cut row = A++chargeRowDelimiter::(C++chargeRowDelimiter::P) := rfl
  have size : X = A.length+C.length+P.length+2 := by
    change (A++chargeRowDelimiter::(C++chargeRowDelimiter::P)).length = _
    simp only [List.length_append,List.length_cons]
    omega
  have gate := chargeRowGate cut row.arc P
  dsimp only at gate
  change ChargeRowRun (initList steinerUnaryWeightedStateRowMachine (encodeSteinerUnaryWeightedStateUpdate cut row))
    (haltList steinerUnaryWeightedStateRowMachine (steinerUnaryWeightedStateRowAnswer cut row)) (30*X+12)
  rw [inputShape]
  cases paid : row.paid with
  | none =>
    have frame : P = [chargeRowAbsent] := by simp only [P,paid,chargeRowState]
    rw [frame] at gate
    have start := chargeRowOne (chargeRowPresence (decide (row.arc ∈ cut)) false [] A.reverse)
    simp only [Bool.and_false,Bool.false_eq_true,ite_false] at start
    have returnRow := chargeRowUnchanged (A++[chargeRowAbsent]) []
    have savedKey : (A++[chargeRowAbsent]).reverse = chargeRowAbsent::A.reverse := by simp
    rw [savedKey,List.append_nil] at returnRow
    have run := chargeRowThen (chargeRowThen gate start) returnRow
    have result : steinerUnaryWeightedStateRowAnswer cut row = A++[chargeRowAbsent] := by
      simp only [steinerUnaryWeightedStateRowAnswer,steinerChargeWeightedStateRow,paid,ite_self,encodeSteinerUnaryWeightedStateRow,chargeRowState,A]
    rw [frame,result]
    apply chargeRowWithin run
    simp only [P,paid,chargeRowState,List.length_singleton] at size
    change 5*(A.length+C.length)+5+1+(2*0+(A++[chargeRowAbsent]).length+3) ≤ _
    simp only [List.length_append,List.length_singleton]
    omega
  | some pair =>
    obtain ⟨cost,state⟩ := pair
    let I := encodeSteinerBinaryWeightedCharge cost state
    have savedKey : (A++[chargeRowPaid]).reverse = chargeRowPaid::A.reverse := by simp
    have exactSize : P.length = I.length+1 := by simp only [P,paid,chargeRowState,List.length_cons,I]
    have frame : P = chargeRowPaid::I := by simp only [P,paid,chargeRowState,I]
    by_cases member : row.arc ∈ cut
    · simp only [frame,member,decide_true] at gate
      have start := chargeRowOne (chargeRowPresence true true I A.reverse)
      have advanced := chargeRowSelected (A++[chargeRowPaid]) cost state
      rw [savedKey] at advanced
      have run := chargeRowThen (chargeRowThen gate start) advanced
      have result : steinerUnaryWeightedStateRowAnswer cut row =
          (A++[chargeRowPaid])++encodeSteinerBinaryWeightedCharge cost (chargeBinaryWeightedLoadWithWork cost state).1 := by
        simp only [steinerUnaryWeightedStateRowAnswer,steinerChargeWeightedStateRow,member,ite_true,paid,
          encodeSteinerUnaryWeightedStateRow,chargeRowState,A,List.append_assoc,List.singleton_append]
      rw [frame,result]
      apply chargeRowWithin run
      change 5*(A.length+C.length)+5+1+(26*I.length+(A++[chargeRowPaid]).length+12) ≤ _
      simp only [List.length_append,List.length_singleton]
      omega
    · simp only [frame,member,decide_false] at gate
      have start := chargeRowOne (chargeRowPresence false true I A.reverse)
      have returnRow := chargeRowUnchanged (A++[chargeRowPaid]) I
      rw [savedKey] at returnRow
      have run := chargeRowThen (chargeRowThen gate start) returnRow
      have result : steinerUnaryWeightedStateRowAnswer cut row = (A++[chargeRowPaid])++I := by
        simp only [steinerUnaryWeightedStateRowAnswer,steinerChargeWeightedStateRow,member,ite_false,paid,
          encodeSteinerUnaryWeightedStateRow,chargeRowState,A,I,List.append_assoc,List.singleton_append]
      rw [frame,result]
      apply chargeRowWithin run
      change 5*(A.length+C.length)+5+1+(2*I.length+(A++[chargeRowPaid]).length+3) ≤ _
      simp only [List.length_append,List.length_singleton]
      omega

/-- The conditional weighted row update is native linear time in its framed request. -/
noncomputable def steinerUnaryWeightedStateRowMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) × BinaryWeightedPairRow (Fin n) =>
        encodeSteinerUnaryWeightedStateUpdate request.2.1 request.2.2)
      id (fun request => steinerUnaryWeightedStateRowAnswer request.2.1 request.2.2) where
  tm := steinerUnaryWeightedStateRowMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 30*Polynomial.X+Polynomial.C 12
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_add,
      steinerUnaryWeightedStateRowTime] using steinerUnaryWeightedStateRowMachine_run request.2.1 request.2.2

end OnlineReachabilityPreservers
