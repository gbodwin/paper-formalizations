import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedLoadWork
import OnlineReachabilityPreservers.SteinerRawBinaryWordSumMachine

/-! Apply one charge to the exact weighted-load words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev WeightedChargeSymbol := SteinerAlignmentSymbol
private def weightedChargeDivider : WeightedChargeSymbol := Sum.inl none
private def weightedChargeBit (bit : Bool) : WeightedChargeSymbol := Sum.inl (some bit)
private abbrev weightedChargeWord := encodeSteinerAlignmentWord

/-- Supply the fixed cost, remainder, current power, and numerator in that order. -/
def encodeSteinerBinaryWeightedCharge (cost : List Bool) (row : BinaryWeightedLoad) : List WeightedChargeSymbol :=
  weightedChargeWord cost++weightedChargeDivider::(weightedChargeWord row.remainder++weightedChargeDivider::
    (weightedChargeWord row.power++weightedChargeDivider::(weightedChargeWord row.amount++[weightedChargeDivider])))

/-- The three returned words preserve the metered remainder, power and numerator. -/
def encodeSteinerBinaryWeightedLoad (row : BinaryWeightedLoad) : List WeightedChargeSymbol :=
  weightedChargeWord row.remainder++weightedChargeDivider::
    (weightedChargeWord row.power++weightedChargeDivider::weightedChargeWord row.amount)

def steinerBinaryWeightedChargeAnswer (cost : List Bool) (row : BinaryWeightedLoad) : List WeightedChargeSymbol :=
  encodeSteinerBinaryWeightedLoad (chargeBinaryWeightedLoadWithWork cost row).1

/-- The decoded output reflects exactly one additional charge. -/
theorem steinerBinaryWeightedChargeAnswer_refines (cost : List Bool) (row : BinaryWeightedLoad) (charge : ℕ)
    (positive : 0 < binaryWordValue cost) (encoded : row.Encodes (binaryWordValue cost) charge) :
    ∃ result : BinaryWeightedLoad, steinerBinaryWeightedChargeAnswer cost row = encodeSteinerBinaryWeightedLoad result ∧
      result.Encodes (binaryWordValue cost) (charge+1) ∧ result.remainder.length ≤ row.remainder.length+1 ∧
      result.power.length ≤ row.power.length+1 ∧ result.amount.length ≤ row.amount.length+row.power.length+1 := by
  obtain ⟨value,r,p,a,_⟩ := chargeBinaryWeightedLoadWithWork_spec cost charge row positive encoded
  exact ⟨(chargeBinaryWeightedLoadWithWork cost row).1,rfl,value,r,p,a⟩

private abbrev WeightedChargeCompare := steinerBinaryComparisonMachine
private abbrev WeightedChargeSum := steinerRawBinaryWordSumMachine
private instance : Fintype WeightedChargeCompare.Λ := WeightedChargeCompare.ΛFin
private instance : Fintype WeightedChargeCompare.σ := WeightedChargeCompare.σFin
private instance : Fintype WeightedChargeSum.Λ := WeightedChargeSum.ΛFin
private instance : Fintype WeightedChargeSum.σ := WeightedChargeSum.σFin

private inductive WeightedChargeField where
  | cost | remainder | power | amount
  deriving DecidableEq

private instance : Fintype WeightedChargeField where
  elems := {.cost,.remainder,.power,.amount}
  complete := by intro p; cases p <;> simp

private inductive WeightedChargeMove where
  | sendRemainder | saveRemainder | sendCost | copyRemainder | keepRemainder (stay : Bool)
  | stagePower (stay : Bool) | sendAmount (stay : Bool) | restorePower (stay : Bool) | returnPower (stay : Bool)
  | returnRemainder
  deriving DecidableEq,Fintype

private inductive WeightedChargeWrite where
  | remainderDivider | remainderCarry | compareDivider | amountDivider (stay : Bool) | amountCarry (stay : Bool)
  | resultPowerDivider (stay : Bool) | doublePower | resultRemainderDivider
  deriving DecidableEq,Fintype

private inductive WeightedChargeAddition where
  | remainder | amount (stay : Bool)
  deriving DecidableEq,Fintype

private inductive WeightedChargeLabel where
  | scan (part : WeightedChargeField) | move (part : WeightedChargeMove) | write (part : WeightedChargeWrite)
  | choose | compare (label : WeightedChargeCompare.Λ) | sum (part : WeightedChargeAddition) (label : WeightedChargeSum.Λ)
  deriving Fintype

private inductive WeightedChargePort where
  | live | cost | remainder | power | amount | spare
  deriving DecidableEq

private def weightedChargeSlot : WeightedChargePort → Fin 9
  | .live => 0
  | .cost => 4
  | .remainder => 5
  | .power => 6
  | .amount => 7
  | .spare => 8

private abbrev WeightedChargeRegister := Option WeightedChargeSymbol × WeightedChargeCompare.σ × WeightedChargeSum.σ
private abbrev WeightedChargeCode := StackMachineTag.Program (Fin 9) WeightedChargeSymbol WeightedChargeLabel WeightedChargeRegister

private def weightedChargeInitial : WeightedChargeRegister := (none,WeightedChargeCompare.initialState,WeightedChargeSum.initialState)
private def weightedChargeNext (label : WeightedChargeLabel) : WeightedChargeCode :=
  load (fun _ => weightedChargeInitial) (goto fun _ => label)
private def weightedChargeStop : WeightedChargeCode := load (fun _ => weightedChargeInitial) halt
private def weightedChargePop (port : WeightedChargePort) (rest : WeightedChargeCode) : WeightedChargeCode :=
  pop (weightedChargeSlot port) (fun _ s => (s,WeightedChargeCompare.initialState,WeightedChargeSum.initialState)) rest
private def weightedChargeKeep (ports : List WeightedChargePort) (rest : WeightedChargeCode) : WeightedChargeCode :=
  ports.foldr (fun port code => push (weightedChargeSlot port) (fun r => r.1.getD weightedChargeDivider) code) rest

private def weightedChargeCompareStart : WeightedChargeLabel := .compare WeightedChargeCompare.main
private def weightedChargeSumStart (part : WeightedChargeAddition) : WeightedChargeLabel := .sum part WeightedChargeSum.main

private def weightedChargeFieldPort : WeightedChargeField → WeightedChargePort
  | .cost => .cost
  | .remainder => .remainder
  | .power => .power
  | .amount => .amount

private def weightedChargeAfterField : WeightedChargeField → WeightedChargeLabel
  | .cost => .scan .remainder
  | .remainder => .scan .power
  | .power => .scan .amount
  | .amount => .write .remainderDivider

private def weightedChargeSource : WeightedChargeMove → WeightedChargePort
  | .sendRemainder | .copyRemainder | .returnRemainder => .remainder
  | .saveRemainder => .live
  | .sendCost => .cost
  | .keepRemainder _ | .restorePower _ => .spare
  | .stagePower _ | .returnPower _ => .power
  | .sendAmount _ => .amount

private def weightedChargeDestination : WeightedChargeMove → List WeightedChargePort
  | .copyRemainder | .stagePower _ => [.live,.spare]
  | .saveRemainder | .keepRemainder true => [.remainder]
  | .restorePower _ => [.power]
  | .keepRemainder false => []
  | .sendRemainder | .sendCost | .sendAmount _ | .returnPower _ | .returnRemainder => [.live]

private def weightedChargeAfter : WeightedChargeMove → Option WeightedChargeLabel
  | .sendRemainder => some (.write .remainderCarry)
  | .saveRemainder => some (.move .sendCost)
  | .sendCost => some (.write .compareDivider)
  | .copyRemainder => some weightedChargeCompareStart
  | .keepRemainder stay => some (.move (.stagePower stay))
  | .stagePower stay => some (.write (.amountDivider stay))
  | .sendAmount stay => some (.write (.amountCarry stay))
  | .restorePower stay => some (.write (.resultPowerDivider stay))
  | .returnPower true => some (.write .resultRemainderDivider)
  | .returnPower false => some (.write .doublePower)
  | .returnRemainder => none

private def weightedChargeWriteSymbol : WeightedChargeWrite → WeightedChargeSymbol
  | .remainderCarry => weightedChargeBit true
  | .amountCarry _ | .doublePower => weightedChargeBit false
  | _ => weightedChargeDivider

private def weightedChargeAfterWrite : WeightedChargeWrite → Option WeightedChargeLabel
  | .remainderDivider => some (.move .sendRemainder)
  | .remainderCarry => some (weightedChargeSumStart .remainder)
  | .compareDivider => some (.move .copyRemainder)
  | .amountDivider stay => some (.move (.sendAmount stay))
  | .amountCarry stay => some (weightedChargeSumStart (.amount stay))
  | .resultPowerDivider stay => some (.move (.returnPower stay))
  | .doublePower => some (.write .resultRemainderDivider)
  | .resultRemainderDivider => some (.move .returnRemainder)

private def weightedChargeSumReturn : WeightedChargeAddition → WeightedChargeLabel
  | .remainder => .move .saveRemainder
  | .amount stay => .move (.restorePower stay)

private def weightedChargeCompareTag :
    StackMachineTag (Option Bool) WeightedChargeSymbol WeightedChargeCompare.Λ WeightedChargeLabel
      WeightedChargeCompare.σ WeightedChargeRegister where
  writeSymbol := Sum.inl
  readSymbol
    | .inl s => some s
    | .inr _ => none
  writeRegister r := (none,r,WeightedChargeSum.initialState)
  readRegister r := r.2.1
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedChargeSumTag (part : WeightedChargeAddition) :
    StackMachineTag WeightedChargeSymbol WeightedChargeSymbol WeightedChargeSum.Λ WeightedChargeLabel
      WeightedChargeSum.σ WeightedChargeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,WeightedChargeCompare.initialState,r)
  readRegister r := r.2.2
  writeLabel := .sum part
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def weightedChargeSlots {k : ℕ} (fits : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def weightedChargeCompareSlots : Fin 3 ↪ Fin 9 := weightedChargeSlots (by decide)
private def weightedChargeSumSlots : Fin 4 ↪ Fin 9 := weightedChargeSlots (by decide)
private def weightedChargeChosen : WeightedChargeRegister → Bool
  | (some (.inl (some value)),_) => value
  | _ => false

private def weightedChargeProgram : WeightedChargeLabel → WeightedChargeCode
  | .scan field => weightedChargePop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some weightedChargeDivider)) (weightedChargeNext (weightedChargeAfterField field))
          (weightedChargeKeep [weightedChargeFieldPort field] (weightedChargeNext (.scan field))))
        weightedChargeStop
  | .move part => weightedChargePop (weightedChargeSource part) <|
      branch (fun r => r.1.isSome) (weightedChargeKeep (weightedChargeDestination part) (weightedChargeNext (.move part)))
        ((weightedChargeAfter part).elim weightedChargeStop weightedChargeNext)
  | .write token => push 0 (fun _ => weightedChargeWriteSymbol token)
      ((weightedChargeAfterWrite token).elim weightedChargeStop weightedChargeNext)
  | .choose => weightedChargePop .live <| pop 0 (fun r _ => r) <|
      branch weightedChargeChosen (weightedChargeNext (.move (.keepRemainder true))) (weightedChargeNext (.move (.keepRemainder false)))
  | .compare label => StackIndexEmbedding.statement weightedChargeCompareSlots
      (weightedChargeCompareTag.returningStatement .choose (WeightedChargeCompare.m label))
  | .sum part label => StackIndexEmbedding.statement weightedChargeSumSlots
      ((weightedChargeSumTag part).returningStatement (weightedChargeSumReturn part) (WeightedChargeSum.m label))

/-- Compute the new remainder, power and numerator with one weighted charge. -/
abbrev steinerBinaryWeightedChargeMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := WeightedChargeSymbol
  Λ := WeightedChargeLabel
  main := .scan .cost
  σ := WeightedChargeRegister
  initialState := weightedChargeInitial
  m := weightedChargeProgram

@[ext]
private structure WeightedChargeWords where
  live : List WeightedChargeSymbol := []
  cost : List WeightedChargeSymbol := []
  remainder : List WeightedChargeSymbol := []
  power : List WeightedChargeSymbol := []
  amount : List WeightedChargeSymbol := []
  spare : List WeightedChargeSymbol := []

private def weightedChargeGet (words : WeightedChargeWords) : WeightedChargePort → List WeightedChargeSymbol
  | .live => words.live
  | .cost => words.cost
  | .remainder => words.remainder
  | .power => words.power
  | .amount => words.amount
  | .spare => words.spare

private def weightedChargePut (words : WeightedChargeWords) (port : WeightedChargePort) (data : List WeightedChargeSymbol) : WeightedChargeWords :=
  match port with
  | .live => {words with live := data}
  | .cost => {words with cost := data}
  | .remainder => {words with remainder := data}
  | .power => {words with power := data}
  | .amount => {words with amount := data}
  | .spare => {words with spare := data}

private def weightedChargeTapes (words : WeightedChargeWords) (i : Fin 9) : List WeightedChargeSymbol :=
  if i = 0 then words.live else if i = 4 then words.cost else if i = 5 then words.remainder
  else if i = 6 then words.power else if i = 7 then words.amount else if i = 8 then words.spare else []

private def weightedChargeCfg (label : Option WeightedChargeLabel) (words : WeightedChargeWords) : steinerBinaryWeightedChargeMachine.Cfg :=
  ⟨label,weightedChargeInitial,weightedChargeTapes words⟩

private abbrev WeightedChargeRun (a b : steinerBinaryWeightedChargeMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryWeightedChargeMachine.step a (some b) time

private def weightedChargeOne {a b : steinerBinaryWeightedChargeMachine.Cfg}
    (step : steinerBinaryWeightedChargeMachine.step a = some b) : WeightedChargeRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def weightedChargeThen {a b c : steinerBinaryWeightedChargeMachine.Cfg} {x y : ℕ}
    (first : WeightedChargeRun a b x) (second : WeightedChargeRun b c y) : WeightedChargeRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def weightedChargeWithin {a b : steinerBinaryWeightedChargeMachine.Cfg} {x y : ℕ}
    (run : WeightedChargeRun a b x) (fits : x ≤ y) : WeightedChargeRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem weightedChargeTapeRead (words : WeightedChargeWords) (port : WeightedChargePort) :
    weightedChargeTapes words (weightedChargeSlot port) = weightedChargeGet words port := by
  cases port <;> rfl

private theorem weightedChargeTapeWrite (words : WeightedChargeWords) (port : WeightedChargePort) (data : List WeightedChargeSymbol) :
    Function.update (weightedChargeTapes words) (weightedChargeSlot port) data =
      weightedChargeTapes (weightedChargePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem weightedChargeGetPut (words : WeightedChargeWords) (port read : WeightedChargePort) (data : List WeightedChargeSymbol) :
    weightedChargeGet (weightedChargePut words port data) read = if read = port then data else weightedChargeGet words read := by
  cases port <;> cases read <;> rfl

private theorem weightedChargePutPut (words : WeightedChargeWords) (port : WeightedChargePort)
    (first second : List WeightedChargeSymbol) :
    weightedChargePut (weightedChargePut words port first) port second = weightedChargePut words port second := by
  cases port <;> rfl

private theorem weightedChargeWordsEq {a b : WeightedChargeWords} (equal : ∀ port, weightedChargeGet a port = weightedChargeGet b port) :
    a = b :=
  WeightedChargeWords.ext
    (equal .live) (equal .cost) (equal .remainder) (equal .power) (equal .amount) (equal .spare)

private def weightedChargePrepend (ports : List WeightedChargePort) (data : List WeightedChargeSymbol)
    (words : WeightedChargeWords) : WeightedChargeWords :=
  ports.foldl (fun ws port => weightedChargePut ws port (data++weightedChargeGet ws port)) words

private theorem weightedChargePrependRead (ports : List WeightedChargePort) (unique : ports.Nodup)
    (data : List WeightedChargeSymbol) (words : WeightedChargeWords) (port : WeightedChargePort) :
    weightedChargeGet (weightedChargePrepend ports data words) port =
      if port ∈ ports then data++weightedChargeGet words port else weightedChargeGet words port := by
  induction ports generalizing words with
  | nil => simp [weightedChargePrepend]
  | cons first rest ih =>
    let next := weightedChargePut words first (data++weightedChargeGet words first)
    have separate := List.nodup_cons.mp unique
    change weightedChargeGet (weightedChargePrepend rest data next) port =
      if port ∈ first::rest then data++weightedChargeGet words port else weightedChargeGet words port
    rw [ih separate.2,weightedChargeGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem weightedChargePrependEmpty (ports : List WeightedChargePort) (unique : ports.Nodup) (words : WeightedChargeWords) :
    weightedChargePrepend ports [] words = words := by
  apply weightedChargeWordsEq
  intro port
  simp only [weightedChargePrependRead ports unique,List.nil_append,ite_self]

private theorem weightedChargePrependAppend (ports : List WeightedChargePort) (unique : ports.Nodup)
    (first second : List WeightedChargeSymbol) (words : WeightedChargeWords) :
    weightedChargePrepend ports first (weightedChargePrepend ports second words) = weightedChargePrepend ports (first++second) words := by
  apply weightedChargeWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [weightedChargePrependRead ports unique,present,List.append_assoc]

private theorem weightedChargePrependWrite (ports : List WeightedChargePort) (unique : ports.Nodup)
    (part : WeightedChargePort) (apart : part ∉ ports) (prefixWord data : List WeightedChargeSymbol) (words : WeightedChargeWords) :
    weightedChargePrepend ports prefixWord (weightedChargePut words part data) =
      weightedChargePut (weightedChargePrepend ports prefixWord words) part data := by
  apply weightedChargeWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [weightedChargePrependRead ports unique,weightedChargeGetPut,apart]
  · simp [weightedChargePrependRead ports unique,weightedChargeGetPut,same]

private theorem weightedChargeKeepStepAux (ports : List WeightedChargePort) (symbol : WeightedChargeSymbol)
    (rest : WeightedChargeCode) (words : WeightedChargeWords) :
    TM2.stepAux (weightedChargeKeep ports rest)
        (some symbol,WeightedChargeCompare.initialState,WeightedChargeSum.initialState)
        (weightedChargeTapes words) =
      TM2.stepAux rest
        (some symbol,WeightedChargeCompare.initialState,WeightedChargeSum.initialState)
        (weightedChargeTapes (weightedChargePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (weightedChargeKeep ports rest) _ (Function.update (weightedChargeTapes words) (weightedChargeSlot port)
        (symbol::weightedChargeTapes words (weightedChargeSlot port))) = _
    rw [weightedChargeTapeRead,weightedChargeTapeWrite]
    exact ih _

private theorem weightedChargeMoveUnique (part : WeightedChargeMove) : (weightedChargeDestination part).Nodup := by
  cases part <;> decide +revert

private theorem weightedChargeMoveApart (part : WeightedChargeMove) : weightedChargeSource part ∉ weightedChargeDestination part := by
  cases part <;> decide +revert

private theorem weightedChargeMoveOne (part : WeightedChargeMove) (symbol : WeightedChargeSymbol) (tail : List WeightedChargeSymbol)
    (words : WeightedChargeWords) :
    steinerBinaryWeightedChargeMachine.step
      (weightedChargeCfg (some (.move part)) (weightedChargePut words (weightedChargeSource part) (symbol::tail))) =
      some (weightedChargeCfg (some (.move part))
        (weightedChargePut (weightedChargePrepend (weightedChargeDestination part) [symbol] words) (weightedChargeSource part) tail)) := by
  change some (TM2.stepAux (weightedChargeProgram (.move part)) weightedChargeInitial
    (weightedChargeTapes (weightedChargePut words (weightedChargeSource part) (symbol::tail)))) = _
  simp only [weightedChargeProgram,weightedChargePop,TM2.stepAux,weightedChargeTapeRead,weightedChargeGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,weightedChargeTapeWrite,weightedChargePutPut]
  rw [weightedChargeKeepStepAux,weightedChargePrependWrite _ (weightedChargeMoveUnique part) _ (weightedChargeMoveApart part)]
  rfl

private theorem weightedChargeMoveLast (part : WeightedChargeMove) (words : WeightedChargeWords) :
    steinerBinaryWeightedChargeMachine.step
      (weightedChargeCfg (some (.move part)) (weightedChargePut words (weightedChargeSource part) [])) =
      some (weightedChargeCfg (weightedChargeAfter part) (weightedChargePut words (weightedChargeSource part) [])) := by
  change some (TM2.stepAux (weightedChargeProgram (.move part)) weightedChargeInitial
    (weightedChargeTapes (weightedChargePut words (weightedChargeSource part) []))) = _
  simp only [weightedChargeProgram,weightedChargePop,TM2.stepAux,weightedChargeTapeRead,weightedChargeGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,weightedChargeTapeWrite,weightedChargePutPut]
  cases weightedChargeAfter part <;> rfl

private def weightedChargeMove (part : WeightedChargeMove) (word : List WeightedChargeSymbol) (words : WeightedChargeWords) :
    WeightedChargeRun (weightedChargeCfg (some (.move part)) (weightedChargePut words (weightedChargeSource part) word))
      (weightedChargeCfg (weightedChargeAfter part) (weightedChargePut
        (weightedChargePrepend (weightedChargeDestination part) word.reverse words) (weightedChargeSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedChargePrependEmpty _ (weightedChargeMoveUnique part)]
    exact weightedChargeOne (weightedChargeMoveLast part words)
  | cons symbol word ih =>
    have first := weightedChargeOne (weightedChargeMoveOne part symbol word words)
    have all := weightedChargeThen first (ih (weightedChargePrepend (weightedChargeDestination part) [symbol] words))
    rw [weightedChargePrependAppend _ (weightedChargeMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem weightedChargeInit (word : List WeightedChargeSymbol) :
    initList steinerBinaryWeightedChargeMachine word = weightedChargeCfg (some (.scan .cost)) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List WeightedChargeSymbol =>
    (⟨some (.scan .cost),weightedChargeInitial,stk⟩ : steinerBinaryWeightedChargeMachine.Cfg))
  funext i
  simp [steinerBinaryWeightedChargeMachine,weightedChargeTapes]

private theorem weightedChargeHalt (word : List WeightedChargeSymbol) :
    haltList steinerBinaryWeightedChargeMachine word = weightedChargeCfg none {live := word} := by
  apply congrArg (fun stk : Fin 9 → List WeightedChargeSymbol =>
    (⟨none,weightedChargeInitial,stk⟩ : steinerBinaryWeightedChargeMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem weightedChargeWordSafe (word : List Bool) :
    ∀ s ∈ weightedChargeWord word, s ≠ weightedChargeDivider := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem weightedChargeFieldApart (field : WeightedChargeField) : .live ∉ [weightedChargeFieldPort field] := by
  cases field <;> decide +revert

private theorem weightedChargeScanOne (field : WeightedChargeField) (symbol : WeightedChargeSymbol) (tail : List WeightedChargeSymbol)
    (words : WeightedChargeWords) (different : symbol ≠ weightedChargeDivider) :
    steinerBinaryWeightedChargeMachine.step
      (weightedChargeCfg (some (.scan field)) {words with live := symbol::tail}) =
      some (weightedChargeCfg (some (.scan field))
        {weightedChargePrepend [weightedChargeFieldPort field] [symbol] words with live := tail}) := by
  change some (TM2.stepAux (weightedChargeProgram (.scan field)) weightedChargeInitial
    (weightedChargeTapes {words with live := symbol::tail})) = _
  simp only [weightedChargeProgram,weightedChargePop,TM2.stepAux,weightedChargeTapeRead,weightedChargeGet,weightedChargeTapeWrite,
    weightedChargePut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [weightedChargeKeepStepAux]
  change some (TM2.stepAux (weightedChargeNext (.scan field)) _ (weightedChargeTapes
    (weightedChargePrepend [weightedChargeFieldPort field] [symbol] (weightedChargePut words .live tail)))) = _
  rw [weightedChargePrependWrite _ (by simp) _ (weightedChargeFieldApart field)]
  rfl

private theorem weightedChargeScanEnd (field : WeightedChargeField) (tail : List WeightedChargeSymbol) (words : WeightedChargeWords) :
    steinerBinaryWeightedChargeMachine.step
      (weightedChargeCfg (some (.scan field)) {words with live := weightedChargeDivider::tail}) =
      some (weightedChargeCfg (some (weightedChargeAfterField field)) {words with live := tail}) := by
  change some (⟨some (weightedChargeAfterField field),weightedChargeInitial,Function.update
    (weightedChargeTapes {words with live := weightedChargeDivider::tail}) (weightedChargeSlot .live) tail⟩ :
      steinerBinaryWeightedChargeMachine.Cfg) = _
  rw [weightedChargeTapeWrite]
  rfl

private def weightedChargeScan (field : WeightedChargeField) (word tail : List WeightedChargeSymbol) (words : WeightedChargeWords)
    (safe : ∀ s ∈ word, s ≠ weightedChargeDivider) :
    WeightedChargeRun (weightedChargeCfg (some (.scan field)) {words with live := word++weightedChargeDivider::tail})
      (weightedChargeCfg (some (weightedChargeAfterField field))
        {weightedChargePrepend [weightedChargeFieldPort field] word.reverse words with live := tail}) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,weightedChargePrependEmpty _ (by simp)]
    exact weightedChargeOne (weightedChargeScanEnd field tail words)
  | cons symbol word ih =>
    have first := weightedChargeOne (weightedChargeScanOne field symbol (word++weightedChargeDivider::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (weightedChargePrepend [weightedChargeFieldPort field] [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := weightedChargeThen first later
    rw [weightedChargePrependAppend _ (by simp)] at run
    simpa only [List.reverse_cons,List.cons_append,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem weightedChargeWriteOne (token : WeightedChargeWrite) (words : WeightedChargeWords) :
    steinerBinaryWeightedChargeMachine.step (weightedChargeCfg (some (.write token)) words) =
      some (weightedChargeCfg (weightedChargeAfterWrite token) {words with live := weightedChargeWriteSymbol token::words.live}) := by
  change some (TM2.stepAux (weightedChargeProgram (.write token)) weightedChargeInitial (weightedChargeTapes words)) = _
  simp only [weightedChargeProgram,TM2.stepAux]
  change some (TM2.stepAux ((weightedChargeAfterWrite token).elim weightedChargeStop weightedChargeNext) weightedChargeInitial
    (Function.update (weightedChargeTapes words) (weightedChargeSlot .live) (weightedChargeWriteSymbol token::words.live))) = _
  rw [weightedChargeTapeWrite]
  cases weightedChargeAfterWrite token <;> rfl

private theorem weightedChargeUnused (words : WeightedChargeWords) (empty : words.live = []) (i : Fin 9) (below : i.val < 4) :
    weightedChargeTapes words i = [] := by
  have separate (j : Fin 9) (large : 4 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [weightedChargeTapes,empty,separate 4 (by decide),separate 5 (by decide),separate 6 (by decide),
    separate 7 (by decide),separate 8 (by decide)]

private theorem weightedChargeBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 4)
    (tag : StackMachineTag A WeightedChargeSymbol L WeightedChargeLabel R WeightedChargeRegister)
    (returnTo label : WeightedChargeLabel) (words : WeightedChargeWords) (empty : words.live = [])
    (port : Fin k) (atZero : slot port = weightedChargeSlot .live) (data : List A)
    (cfg : TM2.Cfg (fun _ : Fin k => A) L R) (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = weightedChargeInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (weightedChargeTapes words) cfg =
      weightedChargeCfg (some label) {words with live := data.map tag.writeSymbol} := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => weightedChargeUnused words empty _ (below i)) cfg port data label _ atLabel atRegister atTapes,
    atZero,weightedChargeTapeWrite]
  rfl

private noncomputable def weightedChargeRunCompare (words : WeightedChargeWords) (empty : words.live = [])
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime WeightedChargeCompare input (some output) time) :
    WeightedChargeRun (weightedChargeCfg (some weightedChargeCompareStart) {words with live := input.map Sum.inl})
      (weightedChargeCfg (some .choose) {words with live := output.map Sum.inl}) time := by
  have below (i : Fin 3) : (weightedChargeCompareSlots i).val < 4 := i.isLt.trans_le (by decide)
  have first := weightedChargeBoundary weightedChargeCompareSlots below weightedChargeCompareTag .choose weightedChargeCompareStart
    words empty 0 rfl input (initList WeightedChargeCompare input) rfl rfl (fun _ => rfl)
  have last := weightedChargeBoundary weightedChargeCompareSlots below weightedChargeCompareTag .choose .choose
    words empty 0 rfl output (haltList WeightedChargeCompare output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedChargeCompareSlots weightedChargeCompareTag .choose (weightedChargeTapes words)
    (base := WeightedChargeCompare.m) (host := weightedChargeProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def weightedChargeRunSum (part : WeightedChargeAddition) (words : WeightedChargeWords) (empty : words.live = [])
    {input output : List WeightedChargeSymbol} {time : ℕ} (run : TM2OutputsInTime WeightedChargeSum input (some output) time) :
    WeightedChargeRun (weightedChargeCfg (some (weightedChargeSumStart part)) {words with live := input})
      (weightedChargeCfg (some (weightedChargeSumReturn part)) {words with live := output}) time := by
  let tag := weightedChargeSumTag part
  let target := weightedChargeSumReturn part
  have below (i : Fin 4) : (weightedChargeSumSlots i).val < 4 := i.isLt
  have first := weightedChargeBoundary weightedChargeSumSlots below tag target (weightedChargeSumStart part)
    words empty 0 rfl input (initList WeightedChargeSum input) rfl rfl (fun _ => rfl)
  have last := weightedChargeBoundary weightedChargeSumSlots below tag target target words empty 0 rfl output
    (haltList WeightedChargeSum output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run weightedChargeSumSlots tag target (weightedChargeTapes words)
    (base := WeightedChargeSum.m) (host := weightedChargeProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  have sameInput : input.map tag.writeSymbol = input := List.map_id _
  have sameOutput : output.map tag.writeSymbol = output := List.map_id _
  rw [sameInput,sameOutput] at lifted
  exact lifted

private theorem weightedChargeChoose (raise equal : Bool) (words : WeightedChargeWords) :
    steinerBinaryWeightedChargeMachine.step (weightedChargeCfg (some .choose)
      {words with live := [weightedChargeBit raise,weightedChargeBit equal]}) =
      some (weightedChargeCfg (some (.move (.keepRemainder raise))) {words with live := []}) := by
  suffices ∀ check : Bool,
      steinerBinaryWeightedChargeMachine.step (weightedChargeCfg (some .choose) {
          words with live := [weightedChargeBit check,weightedChargeBit equal] }) =
        some (weightedChargeCfg (some (.move (.keepRemainder check))) {words with live := []}) by exact this raise
  intro check
  cases check <;> (
    change some (⟨some (.move (.keepRemainder _)),weightedChargeInitial,Function.update
      (Function.update (weightedChargeTapes {words with live := [_,weightedChargeBit equal]}) (weightedChargeSlot .live)
        [weightedChargeBit equal]) (weightedChargeSlot .live) []⟩ : steinerBinaryWeightedChargeMachine.Cfg) = _
    rw [weightedChargeTapeWrite,weightedChargeTapeWrite]
    rfl)

private def weightedChargePrepare (cost : List Bool) (row : BinaryWeightedLoad) :
    WeightedChargeRun (initList steinerBinaryWeightedChargeMachine (encodeSteinerBinaryWeightedCharge cost row))
      (weightedChargeCfg (some (.write .remainderDivider)) {
        cost := (weightedChargeWord cost).reverse
        remainder := (weightedChargeWord row.remainder).reverse
        power := (weightedChargeWord row.power).reverse
        amount := (weightedChargeWord row.amount).reverse })
      (cost.length+row.remainder.length+row.power.length+row.amount.length+4) := by
  let C := weightedChargeWord cost
  let R := weightedChargeWord row.remainder
  let P := weightedChargeWord row.power
  let A := weightedChargeWord row.amount
  have readCost := weightedChargeScan .cost C (R++weightedChargeDivider::(P++weightedChargeDivider::(A++[weightedChargeDivider])))
    {} (weightedChargeWordSafe cost)
  have readRemainder := weightedChargeScan .remainder R (P++weightedChargeDivider::(A++[weightedChargeDivider]))
    {cost := C.reverse} (weightedChargeWordSafe row.remainder)
  have readPower := weightedChargeScan .power P (A++[weightedChargeDivider]) {cost := C.reverse,remainder := R.reverse}
    (weightedChargeWordSafe row.power)
  have readAmount := weightedChargeScan .amount A [] {cost := C.reverse,remainder := R.reverse,power := P.reverse}
    (weightedChargeWordSafe row.amount)
  simp only [weightedChargeFieldPort,weightedChargeAfterField,weightedChargePrepend,weightedChargePut,weightedChargeGet,
    List.foldl_cons,List.foldl_nil,List.append_nil] at readCost readRemainder readPower readAmount
  rw [weightedChargeInit]
  have run := weightedChargeThen (weightedChargeThen (weightedChargeThen readCost readRemainder) readPower) readAmount
  apply weightedChargeWithin run
  simp only [C,R,P,A,encodeSteinerAlignmentWord,List.length_map]
  omega

private noncomputable def weightedChargeIncrement (cost rem power amount : List Bool) :
    let inc := steinerBinaryAdditionAnswer (rem,[],true)
    WeightedChargeRun (weightedChargeCfg (some (.write .remainderDivider)) {
        cost := (weightedChargeWord cost).reverse
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (weightedChargeCfg (some (.move .sendCost)) {
        cost := (weightedChargeWord cost).reverse
        remainder := (weightedChargeWord inc).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (9*rem.length+inc.length+22) := by
  let C := weightedChargeWord cost
  let R := weightedChargeWord rem
  let P := weightedChargeWord power
  let A := weightedChargeWord amount
  let N := steinerBinaryAdditionAnswer (rem,[],true)
  let held : WeightedChargeWords := {cost := C.reverse,power := P.reverse,amount := A.reverse}
  have mark := weightedChargeOne (weightedChargeWriteOne .remainderDivider {held with remainder := R.reverse})
  have feed := weightedChargeMove .sendRemainder R.reverse {held with live := [weightedChargeDivider]}
  have carry := weightedChargeOne (weightedChargeWriteOne .remainderCarry {held with live := R++[weightedChargeDivider]})
  have add := steinerRawBinaryWordSumMachine_run (rem,[],true)
  change TM2OutputsInTime WeightedChargeSum (weightedChargeBit true::(R++[weightedChargeDivider]))
    (some (weightedChargeWord N)) (8*(encodeSteinerRawBinaryAddition (rem,[],true)).length+2) at add
  have step := weightedChargeRunSum .remainder held rfl add
  have save := weightedChargeMove .saveRemainder (weightedChargeWord N) held
  simp only [weightedChargeSource,weightedChargeDestination,weightedChargeAfter,weightedChargePrepend,weightedChargeGet,
    weightedChargePut,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at feed save
  dsimp only [held] at save
  simp only [List.append_nil] at save
  have run := weightedChargeThen (weightedChargeThen (weightedChargeThen (weightedChargeThen mark feed) carry) step) save
  apply weightedChargeWithin run
  change _ ≤ 9*rem.length+N.length+22
  simp only [R,encodeSteinerRawBinaryAddition,encodeSteinerAlignmentOperands,encodeSteinerAlignmentWord,
    List.length_map,List.length_cons,List.length_append,List.length_nil]
  omega

private def weightedChargeCompareInput (cost inc power amount : List Bool) :
    let C := weightedChargeWord cost
    let R := weightedChargeWord inc
    let P := weightedChargeWord power
    let A := weightedChargeWord amount
    WeightedChargeRun (weightedChargeCfg (some (.move .sendCost)) {
        cost := C.reverse
        remainder := R.reverse
        power := P.reverse
        amount := A.reverse })
      (weightedChargeCfg (some weightedChargeCompareStart) {
        live := (encodeSteinerBinaryComparison (inc,cost)).map Sum.inl
        power := P.reverse
        amount := A.reverse
        spare := R })
      (cost.length+inc.length+3) := by
  let C := weightedChargeWord cost
  let R := weightedChargeWord inc
  let P := weightedChargeWord power
  let A := weightedChargeWord amount
  have costRun := weightedChargeMove .sendCost C.reverse {remainder := R.reverse,power := P.reverse,amount := A.reverse}
  have mark := weightedChargeOne (weightedChargeWriteOne .compareDivider
    {live := C,remainder := R.reverse,power := P.reverse,amount := A.reverse})
  have send := weightedChargeMove .copyRemainder R.reverse
    {live := weightedChargeDivider::C,power := P.reverse,amount := A.reverse}
  simp only [weightedChargeSource,weightedChargeDestination,weightedChargeAfter,weightedChargePut,weightedChargeGet,
    weightedChargePrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at costRun send
  have run := weightedChargeThen (weightedChargeThen costRun mark) send
  have encoding : (encodeSteinerBinaryComparison (inc,cost)).map Sum.inl = R++weightedChargeDivider::C := by
    simp only [encodeSteinerBinaryComparison,List.map_append,List.map_cons,List.map_map]
    rfl
  rw [encoding]
  apply weightedChargeWithin run
  simp only [C,R,encodeSteinerAlignmentWord,List.length_map]
  omega

private def weightedChargeKeepRemainder (stay : Bool) (inc power amount : List Bool) :
    let rem := if stay then inc else []
    WeightedChargeRun (weightedChargeCfg (some (.move (.keepRemainder stay))) {
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse
        spare := weightedChargeWord inc })
      (weightedChargeCfg (some (.move (.stagePower stay))) {
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (inc.length+1) := by
  have moved := weightedChargeMove (.keepRemainder stay) (weightedChargeWord inc)
    {power := (weightedChargeWord power).reverse,amount := (weightedChargeWord amount).reverse}
  cases stay <;>
    simpa [weightedChargeSource,weightedChargeDestination,weightedChargeAfter,weightedChargePrepend,weightedChargeGet,
      weightedChargePut,encodeSteinerAlignmentWord] using moved

private noncomputable def weightedChargeCompareRemainder (cost inc power amount : List Bool) :
    let stay := (binaryLessWithWork inc cost false).1
    let rem := if stay then inc else []
    WeightedChargeRun (weightedChargeCfg (some (.move .sendCost)) {
        cost := (weightedChargeWord cost).reverse
        remainder := (weightedChargeWord inc).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (weightedChargeCfg (some (.move (.stagePower stay))) {
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (2*cost.length+5*inc.length+8) := by
  let stay := (binaryLessWithWork inc cost false).1
  let tie := (binaryEqualWithWork inc cost).1
  let held : WeightedChargeWords :=
    {power := (weightedChargeWord power).reverse,amount := (weightedChargeWord amount).reverse,spare := weightedChargeWord inc}
  have prep := weightedChargeCompareInput cost inc power amount
  have compare := weightedChargeRunCompare held rfl (steinerBinaryComparisonMachine_run (inc,cost))
  change WeightedChargeRun (weightedChargeCfg (some weightedChargeCompareStart) {
      held with live := (encodeSteinerBinaryComparison (inc,cost)).map Sum.inl })
    (weightedChargeCfg (some .choose) {held with live := [weightedChargeBit stay,weightedChargeBit tie]})
    (3*inc.length+cost.length+3) at compare
  have choose := weightedChargeOne (weightedChargeChoose stay tie held)
  have preserve := weightedChargeKeepRemainder stay inc power amount
  have run := weightedChargeThen (weightedChargeThen (weightedChargeThen prep compare) choose) preserve
  apply weightedChargeWithin run
  omega

private noncomputable def weightedChargeAddAmount (stay : Bool) (rem power amount : List Bool) :
    let total := steinerBinaryAdditionAnswer (amount,power,false)
    WeightedChargeRun (weightedChargeCfg (some (.move (.stagePower stay))) {
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse
        amount := (weightedChargeWord amount).reverse })
      (weightedChargeCfg (some (.write (.resultPowerDivider stay))) {
        live := weightedChargeWord total
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse })
      (10*power.length+9*amount.length+23) := by
  let R := weightedChargeWord rem
  let P := weightedChargeWord power
  let A := weightedChargeWord amount
  let T := weightedChargeWord (steinerBinaryAdditionAnswer (amount,power,false))
  let held : WeightedChargeWords := {remainder := R.reverse,spare := P}
  have powerRun := weightedChargeMove (.stagePower stay) P.reverse {remainder := R.reverse,amount := A.reverse}
  have mark := weightedChargeOne (weightedChargeWriteOne (.amountDivider stay) {held with live := P,amount := A.reverse})
  have amountRun := weightedChargeMove (.sendAmount stay) A.reverse {held with live := weightedChargeDivider::P}
  have carry := weightedChargeOne (weightedChargeWriteOne (.amountCarry stay) {held with live := A++weightedChargeDivider::P})
  have add := steinerRawBinaryWordSumMachine_run (amount,power,false)
  change TM2OutputsInTime WeightedChargeSum (weightedChargeBit false::(A++weightedChargeDivider::P))
    (some T) (8*(encodeSteinerRawBinaryAddition (amount,power,false)).length+2) at add
  have result := weightedChargeRunSum (.amount stay) held rfl add
  have restore := weightedChargeMove (.restorePower stay) P {live := T,remainder := R.reverse}
  simp only [weightedChargeSource,weightedChargeDestination,weightedChargeAfter,weightedChargePrepend,weightedChargeGet,
    weightedChargePut,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at powerRun amountRun restore
  have run := weightedChargeThen (weightedChargeThen (weightedChargeThen (weightedChargeThen
    (weightedChargeThen powerRun mark) amountRun) carry) result) restore
  apply weightedChargeWithin run
  simp only [P,A,encodeSteinerRawBinaryAddition,encodeSteinerAlignmentOperands,encodeSteinerAlignmentWord,
    List.length_map,List.length_cons,List.length_append]
  omega

private def weightedChargeOutputRemainder (rem power amount : List Bool) :
    WeightedChargeRun (weightedChargeCfg (some (.write .resultRemainderDivider)) {
        live := weightedChargeWord power++weightedChargeDivider::weightedChargeWord amount
        remainder := (weightedChargeWord rem).reverse })
      (haltList steinerBinaryWeightedChargeMachine (encodeSteinerBinaryWeightedLoad ⟨rem,power,amount⟩))
      (rem.length+2) := by
  let R := weightedChargeWord rem
  let W := weightedChargeWord power++weightedChargeDivider::weightedChargeWord amount
  have mark := weightedChargeOne (weightedChargeWriteOne .resultRemainderDivider {live := W,remainder := R.reverse})
  have restore := weightedChargeMove .returnRemainder R.reverse {live := weightedChargeDivider::W}
  simp only [weightedChargeSource,weightedChargeDestination,weightedChargeAfter,weightedChargePrepend,weightedChargeGet,
    weightedChargePut,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at restore
  rw [weightedChargeHalt]
  apply weightedChargeWithin (weightedChargeThen mark restore)
  simp only [R,encodeSteinerAlignmentWord,List.length_map]
  omega

private def weightedChargeFinish (stay : Bool) (rem power amount : List Bool) :
    let newPower := if stay then power else false::power
    WeightedChargeRun (weightedChargeCfg (some (.write (.resultPowerDivider stay))) {
        live := weightedChargeWord amount
        remainder := (weightedChargeWord rem).reverse
        power := (weightedChargeWord power).reverse })
      (haltList steinerBinaryWeightedChargeMachine (encodeSteinerBinaryWeightedLoad ⟨rem,newPower,amount⟩))
      (power.length+rem.length+5) := by
  let R := weightedChargeWord rem
  let P := weightedChargeWord power
  let A := weightedChargeWord amount
  have mark := weightedChargeOne (weightedChargeWriteOne (.resultPowerDivider stay)
    {live := A,remainder := R.reverse,power := P.reverse})
  have restored := weightedChargeMove (.returnPower stay) P.reverse {live := weightedChargeDivider::A,remainder := R.reverse}
  simp only [weightedChargeSource,weightedChargeDestination,weightedChargePut,weightedChargeGet,weightedChargePrepend,
    List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at restored
  cases stay
  · have double := weightedChargeOne (weightedChargeWriteOne .doublePower {live := P++weightedChargeDivider::A,remainder := R.reverse})
    have final := weightedChargeOutputRemainder rem (false::power) amount
    have run := weightedChargeThen (weightedChargeThen (weightedChargeThen mark restored) double) final
    apply weightedChargeWithin run
    simp only [P,encodeSteinerAlignmentWord,List.length_map]
    omega
  · have final := weightedChargeOutputRemainder rem power amount
    have run := weightedChargeThen (weightedChargeThen mark restored) final
    apply weightedChargeWithin run
    simp only [P,encodeSteinerAlignmentWord,List.length_map]
    omega

/-- The native weighted charge returns the exact metered load words. -/
noncomputable def steinerBinaryWeightedChargeMachine_run (cost : List Bool) (row : BinaryWeightedLoad) :
    let input := encodeSteinerBinaryWeightedCharge cost row
    TM2OutputsInTime steinerBinaryWeightedChargeMachine input (some (steinerBinaryWeightedChargeAnswer cost row))
      (18*input.length) := by
  let I := encodeSteinerBinaryWeightedCharge cost row
  let N := steinerBinaryAdditionAnswer (row.remainder,[],true)
  let stay := (binaryLessWithWork N cost false).1
  let rem : List Bool := if stay then N else []
  let newPower : List Bool := if stay then row.power else false::row.power
  let total := steinerBinaryAdditionAnswer (row.amount,row.power,false)
  have opening := weightedChargePrepare cost row
  have count := weightedChargeIncrement cost row.remainder row.power row.amount
  have boundary := weightedChargeCompareRemainder cost N row.power row.amount
  have load := weightedChargeAddAmount stay rem row.power row.amount
  have close := weightedChargeFinish stay rem row.power total
  have run := weightedChargeThen (weightedChargeThen (weightedChargeThen (weightedChargeThen opening count) boundary) load) close
  have exactValue : steinerBinaryWeightedChargeAnswer cost row =
      encodeSteinerBinaryWeightedLoad ⟨rem,newPower,total⟩ := by
    change encodeSteinerBinaryWeightedLoad (if stay then ⟨N,row.power,total⟩ else ⟨[],false::row.power,total⟩) =
      encodeSteinerBinaryWeightedLoad ⟨if stay then N else [],if stay then row.power else false::row.power,total⟩
    by_cases remains : stay <;> simp [remains]
  have frameSize : I.length = cost.length+row.remainder.length+row.power.length+row.amount.length+4 := by
    simp only [I,encodeSteinerBinaryWeightedCharge,encodeSteinerAlignmentWord,List.length_map,List.length_append,
      List.length_cons,List.length_nil]
    omega
  have remainderBound : N.length ≤ row.remainder.length+1 := by
    simpa only [N,steinerBinaryAdditionAnswer,List.length_nil,Nat.add_zero] using
      (addBinaryWordsWithWork_spec row.remainder [] true).2.1
  have keptBound : rem.length ≤ N.length := by
    unfold rem
    split <;> simp
  dsimp only
  rw [exactValue]
  apply weightedChargeWithin run
  change cost.length+row.remainder.length+row.power.length+row.amount.length+4+(9*row.remainder.length+N.length+22)+
    (2*cost.length+5*N.length+8)+(10*row.power.length+9*row.amount.length+23)+(row.power.length+rem.length+5) ≤ 18*I.length
  rw [frameSize]
  omega

/-- One native charge has a uniform linear transition bound. -/
noncomputable def steinerBinaryWeightedChargeMachine_polytime :
    TM2ComputableInPolyTime
      (fun req : List Bool × BinaryWeightedLoad => encodeSteinerBinaryWeightedCharge req.1 req.2)
      id (fun req => steinerBinaryWeightedChargeAnswer req.1 req.2) where
  tm := steinerBinaryWeightedChargeMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 18*Polynomial.X
  outputsFun req := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerBinaryWeightedChargeMachine_run req.1 req.2

end OnlineReachabilityPreservers
