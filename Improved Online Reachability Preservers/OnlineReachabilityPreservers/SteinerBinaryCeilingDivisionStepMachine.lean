import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedCapacityWork
import OnlineReachabilityPreservers.SteinerRawBinaryWordSumMachine

/-! Compare one weighted-capacity candidate and carry out the exact two advances. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- One step carries the decision and the resulting quotient and divisor multiple. -/
def steinerBinaryCeilingDivisionStep (amount divisor count multiple : List Bool) : Bool × List Bool × List Bool :=
  if (binaryLessWithWork multiple amount false).1 then
    (true,steinerBinaryAdditionAnswer (count,[],true),steinerBinaryAdditionAnswer (multiple,divisor,false))
  else
    (false,count,multiple)

/-- The metered loop continues with exactly the two returned words on a successful advance. -/
theorem steinerBinaryCeilingDivisionStep_metered (amount divisor count multiple : List Bool) (fuel : ℕ) :
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    (binaryCeilingDivLoopWithWork amount divisor (fuel+1) count multiple).1 =
      if next.1 then (binaryCeilingDivLoopWithWork amount divisor fuel next.2.1 next.2.2).1 else next.2.1 := by
  rw [binaryCeilingDivLoopWithWork]
  unfold steinerBinaryCeilingDivisionStep steinerBinaryAdditionAnswer
  dsimp only
  cases (binaryLessWithWork multiple amount false).1 <;> rfl

/-- The native decision uses a strict numeric comparison even for padded words. -/
theorem steinerBinaryCeilingDivisionStep_decision (amount divisor count multiple : List Bool) :
    (steinerBinaryCeilingDivisionStep amount divisor count multiple).1 =
      decide (binaryWordValue multiple < binaryWordValue amount) := by
  unfold steinerBinaryCeilingDivisionStep
  rw [(binaryLessWithWork_noBorrow_spec multiple amount).1]
  by_cases fits : binaryWordValue multiple < binaryWordValue amount <;> simp [fits]

private abbrev CeilingStepSymbol := SteinerAlignmentSymbol
private def ceilingStepDivider : CeilingStepSymbol := Sum.inl none
private def ceilingStepCarry (bit : Bool) : CeilingStepSymbol := Sum.inl (some bit)
private def ceilingStepFlag (raise : Bool) : CeilingStepSymbol := Sum.inr (raise,true)
private abbrev ceilingStepWord := encodeSteinerAlignmentWord

/-- Each original binary word ends at its own delimiter. -/
def encodeSteinerBinaryCeilingDivisionStep (amount divisor count multiple : List Bool) : List CeilingStepSymbol :=
  ceilingStepWord amount++ceilingStepDivider::(ceilingStepWord divisor++ceilingStepDivider::
    (ceilingStepWord count++ceilingStepDivider::(ceilingStepWord multiple++[ceilingStepDivider])))

def steinerBinaryCeilingDivisionStepAnswer (amount divisor count multiple : List Bool) : List CeilingStepSymbol :=
  let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
  ceilingStepFlag next.1::(ceilingStepWord next.2.1++ceilingStepDivider::ceilingStepWord next.2.2)

/-- The updated candidate words grow only by the supplied divisor width and carry. -/
theorem steinerBinaryCeilingDivisionStep_length (amount divisor count multiple : List Bool) :
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    next.2.1.length ≤ count.length+1 ∧ next.2.2.length ≤ multiple.length+divisor.length+1 := by
  have countBound : (steinerBinaryAdditionAnswer (count,[],true)).length ≤ count.length+1 := by
    simpa only [steinerBinaryAdditionAnswer,List.length_nil,Nat.add_zero] using (addBinaryWordsWithWork_spec count [] true).2.1
  have multipleBound : (steinerBinaryAdditionAnswer (multiple,divisor,false)).length ≤ multiple.length+divisor.length+1 :=
    (addBinaryWordsWithWork_spec multiple divisor false).2.1
  by_cases needs : (binaryLessWithWork multiple amount false).1
  · simpa only [steinerBinaryCeilingDivisionStep,needs,ite_true] using And.intro countBound multipleBound
  · simp only [steinerBinaryCeilingDivisionStep,needs,Bool.false_eq_true,ite_false]
    omega

/-- The comparison flag precedes the exact quotient and multiple, separated by one delimiter. -/
theorem steinerBinaryCeilingDivisionStepAnswer_fields (amount divisor count multiple : List Bool) :
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    steinerBinaryCeilingDivisionStepAnswer amount divisor count multiple =
      Sum.inr (next.1,true)::(encodeSteinerAlignmentWord next.2.1++Sum.inl none::encodeSteinerAlignmentWord next.2.2) := rfl

private abbrev CeilingStepCompare := steinerBinaryComparisonMachine
private abbrev CeilingStepSum := steinerRawBinaryWordSumMachine
private instance : Fintype CeilingStepCompare.Λ := CeilingStepCompare.ΛFin
private instance : Fintype CeilingStepCompare.σ := CeilingStepCompare.σFin
private instance : Fintype CeilingStepSum.Λ := CeilingStepSum.ΛFin
private instance : Fintype CeilingStepSum.σ := CeilingStepSum.σFin

private inductive CeilingStepField where
  | amount | divisor | count | multiple
  deriving DecidableEq

private instance : Fintype CeilingStepField where
  elems := {.amount,.divisor,.count,.multiple}
  complete := by intro item; cases item <;> simp

private inductive CeilingStepMove where
  | sendAmount | copyMultiple | archiveMultiple (raise : Bool) | discardDivisor
  | sendCount | saveCount | sendDivisor | sendMultiple (raise : Bool) | finishCount (raise : Bool)
  deriving DecidableEq,Fintype

private inductive CeilingStepWrite where
  | compareDivider | countDivider | countCarry | multipleDivider | multipleCarry
  | resultDivider (raise : Bool) | resultBit (raise : Bool)
  deriving DecidableEq,Fintype

private inductive CeilingStepAddition where
  | count | multiple
  deriving DecidableEq

private instance : Fintype CeilingStepAddition where
  elems := {.count,.multiple}
  complete := by intro item; cases item <;> simp

private inductive CeilingStepLabel where
  | scan (field : CeilingStepField) | move (part : CeilingStepMove) | write (token : CeilingStepWrite) | choose
  | compare (label : CeilingStepCompare.Λ) | sum (part : CeilingStepAddition) (label : CeilingStepSum.Λ)
  deriving Fintype

private inductive CeilingStepPort where
  | live | amount | divisor | count | multiple | spare
  deriving DecidableEq

private def ceilingStepSlot : CeilingStepPort → Fin 9
  | .live => 0
  | .amount => 4
  | .divisor => 5
  | .count => 6
  | .multiple => 7
  | .spare => 8

private abbrev CeilingStepRegister := Option CeilingStepSymbol × CeilingStepCompare.σ × CeilingStepSum.σ
private abbrev CeilingStepCode := StackMachineTag.Program (Fin 9) CeilingStepSymbol CeilingStepLabel CeilingStepRegister

private def ceilingStepInitial : CeilingStepRegister := (none,CeilingStepCompare.initialState,CeilingStepSum.initialState)
private def ceilingStepNext (label : CeilingStepLabel) : CeilingStepCode :=
  load (fun _ => ceilingStepInitial) (goto fun _ => label)
private def ceilingStepStop : CeilingStepCode := load (fun _ => ceilingStepInitial) halt
private def ceilingStepPop (port : CeilingStepPort) (rest : CeilingStepCode) : CeilingStepCode :=
  pop (ceilingStepSlot port) (fun _ s => (s,CeilingStepCompare.initialState,CeilingStepSum.initialState)) rest
private def ceilingStepKeep (ports : List CeilingStepPort) (rest : CeilingStepCode) : CeilingStepCode :=
  ports.foldr (fun port code => push (ceilingStepSlot port) (fun r => r.1.getD ceilingStepDivider) code) rest

private def ceilingStepCompareStart : CeilingStepLabel := .compare CeilingStepCompare.main
private def ceilingStepSumStart (part : CeilingStepAddition) : CeilingStepLabel := .sum part CeilingStepSum.main

private def ceilingStepFieldPort : CeilingStepField → CeilingStepPort
  | .amount => .amount
  | .divisor => .divisor
  | .count => .count
  | .multiple => .multiple

private def ceilingStepAfterField : CeilingStepField → CeilingStepLabel
  | .amount => .scan .divisor
  | .divisor => .scan .count
  | .count => .scan .multiple
  | .multiple => .move .sendAmount

private def ceilingStepSource : CeilingStepMove → CeilingStepPort
  | .sendAmount => .amount
  | .copyMultiple | .sendMultiple _ => .multiple
  | .archiveMultiple _ => .spare
  | .discardDivisor | .sendDivisor => .divisor
  | .sendCount | .finishCount _ => .count
  | .saveCount => .live

private def ceilingStepDestination : CeilingStepMove → List CeilingStepPort
  | .copyMultiple => [.live,.spare]
  | .archiveMultiple _ => [.multiple]
  | .saveCount => [.count]
  | .discardDivisor => []
  | .sendAmount | .sendCount | .sendDivisor | .sendMultiple _ | .finishCount _ => [.live]

private def ceilingStepAfter : CeilingStepMove → CeilingStepLabel
  | .sendAmount => .write .compareDivider
  | .copyMultiple => ceilingStepCompareStart
  | .archiveMultiple true => .write .countDivider
  | .archiveMultiple false => .move .discardDivisor
  | .discardDivisor => .move (.sendMultiple false)
  | .sendCount => .write .countCarry
  | .saveCount => .move .sendDivisor
  | .sendDivisor => .write .multipleDivider
  | .sendMultiple true => .write .multipleCarry
  | .sendMultiple false => .write (.resultDivider false)
  | .finishCount raise => .write (.resultBit raise)

private def ceilingStepWriteSymbol : CeilingStepWrite → CeilingStepSymbol
  | .countCarry => ceilingStepCarry true
  | .multipleCarry => ceilingStepCarry false
  | .resultBit raise => ceilingStepFlag raise
  | _ => ceilingStepDivider

private def ceilingStepAfterWrite : CeilingStepWrite → Option CeilingStepLabel
  | .compareDivider => some (.move .copyMultiple)
  | .countDivider => some (.move .sendCount)
  | .countCarry => some (ceilingStepSumStart .count)
  | .multipleDivider => some (.move (.sendMultiple true))
  | .multipleCarry => some (ceilingStepSumStart .multiple)
  | .resultDivider raise => some (.move (.finishCount raise))
  | .resultBit _ => none

private def ceilingStepSumReturn : CeilingStepAddition → CeilingStepLabel
  | .count => .move .saveCount
  | .multiple => .write (.resultDivider true)

private def ceilingStepCompareTag :
    StackMachineTag (Option Bool) CeilingStepSymbol CeilingStepCompare.Λ CeilingStepLabel
      CeilingStepCompare.σ CeilingStepRegister where
  writeSymbol := Sum.inl
  readSymbol
    | .inl s => some s
    | .inr _ => none
  writeRegister r := (none,r,CeilingStepSum.initialState)
  readRegister r := r.2.1
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def ceilingStepSumTag (part : CeilingStepAddition) :
    StackMachineTag CeilingStepSymbol CeilingStepSymbol CeilingStepSum.Λ CeilingStepLabel
      CeilingStepSum.σ CeilingStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,CeilingStepCompare.initialState,r)
  readRegister r := r.2.2
  writeLabel := .sum part
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def ceilingStepSlots {k : ℕ} (fits : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def ceilingStepCompareSlots : Fin 3 ↪ Fin 9 := ceilingStepSlots (by decide)
private def ceilingStepSumSlots : Fin 4 ↪ Fin 9 := ceilingStepSlots (by decide)
private def ceilingStepChosen : CeilingStepRegister → Bool
  | (some (.inl (some value)),_) => value
  | _ => false

private def ceilingStepProgram : CeilingStepLabel → CeilingStepCode
  | .scan field => ceilingStepPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some ceilingStepDivider)) (ceilingStepNext (ceilingStepAfterField field))
          (ceilingStepKeep [ceilingStepFieldPort field] (ceilingStepNext (.scan field))))
        ceilingStepStop
  | .move part => ceilingStepPop (ceilingStepSource part) <|
      branch (fun r => r.1.isSome) (ceilingStepKeep (ceilingStepDestination part) (ceilingStepNext (.move part)))
        (ceilingStepNext (ceilingStepAfter part))
  | .write token => push 0 (fun _ => ceilingStepWriteSymbol token)
      ((ceilingStepAfterWrite token).elim ceilingStepStop ceilingStepNext)
  | .choose => ceilingStepPop .live <| pop 0 (fun r _ => r) <|
      branch ceilingStepChosen (ceilingStepNext (.move (.archiveMultiple true))) (ceilingStepNext (.move (.archiveMultiple false)))
  | .compare label => StackIndexEmbedding.statement ceilingStepCompareSlots
      (ceilingStepCompareTag.returningStatement .choose (CeilingStepCompare.m label))
  | .sum part label => StackIndexEmbedding.statement ceilingStepSumSlots
      ((ceilingStepSumTag part).returningStatement (ceilingStepSumReturn part) (CeilingStepSum.m label))

/-- Compare one candidate and return the exact current or advanced quotient and multiple. -/
abbrev steinerBinaryCeilingDivisionStepMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := CeilingStepSymbol
  Λ := CeilingStepLabel
  main := .scan .amount
  σ := CeilingStepRegister
  initialState := ceilingStepInitial
  m := ceilingStepProgram

@[ext]
private structure CeilingStepWords where
  live : List CeilingStepSymbol := []
  amount : List CeilingStepSymbol := []
  divisor : List CeilingStepSymbol := []
  count : List CeilingStepSymbol := []
  multiple : List CeilingStepSymbol := []
  spare : List CeilingStepSymbol := []

private def ceilingStepGet (words : CeilingStepWords) : CeilingStepPort → List CeilingStepSymbol
  | .live => words.live
  | .amount => words.amount
  | .divisor => words.divisor
  | .count => words.count
  | .multiple => words.multiple
  | .spare => words.spare

private def ceilingStepPut (words : CeilingStepWords) (port : CeilingStepPort) (data : List CeilingStepSymbol) : CeilingStepWords :=
  match port with
  | .live => {words with live := data}
  | .amount => {words with amount := data}
  | .divisor => {words with divisor := data}
  | .count => {words with count := data}
  | .multiple => {words with multiple := data}
  | .spare => {words with spare := data}

private def ceilingStepTapes (words : CeilingStepWords) (i : Fin 9) : List CeilingStepSymbol :=
  if i = 0 then words.live else if i = 4 then words.amount else if i = 5 then words.divisor
  else if i = 6 then words.count else if i = 7 then words.multiple else if i = 8 then words.spare else []

private def ceilingStepCfg (label : Option CeilingStepLabel) (words : CeilingStepWords) : steinerBinaryCeilingDivisionStepMachine.Cfg :=
  ⟨label,ceilingStepInitial,ceilingStepTapes words⟩

private abbrev CeilingStepRun (a b : steinerBinaryCeilingDivisionStepMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryCeilingDivisionStepMachine.step a (some b) time

private def ceilingStepOne {a b : steinerBinaryCeilingDivisionStepMachine.Cfg}
    (step : steinerBinaryCeilingDivisionStepMachine.step a = some b) : CeilingStepRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def ceilingStepThen {a b c : steinerBinaryCeilingDivisionStepMachine.Cfg} {x y : ℕ}
    (first : CeilingStepRun a b x) (second : CeilingStepRun b c y) : CeilingStepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def ceilingStepWithin {a b : steinerBinaryCeilingDivisionStepMachine.Cfg} {x y : ℕ}
    (run : CeilingStepRun a b x) (fits : x ≤ y) : CeilingStepRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem ceilingStepTapeRead (words : CeilingStepWords) (port : CeilingStepPort) :
    ceilingStepTapes words (ceilingStepSlot port) = ceilingStepGet words port := by
  cases port <;> rfl

private theorem ceilingStepTapeWrite (words : CeilingStepWords) (port : CeilingStepPort) (data : List CeilingStepSymbol) :
    Function.update (ceilingStepTapes words) (ceilingStepSlot port) data =
      ceilingStepTapes (ceilingStepPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem ceilingStepGetPut (words : CeilingStepWords) (port read : CeilingStepPort) (data : List CeilingStepSymbol) :
    ceilingStepGet (ceilingStepPut words port data) read = if read = port then data else ceilingStepGet words read := by
  cases port <;> cases read <;> rfl

private theorem ceilingStepPutPut (words : CeilingStepWords) (port : CeilingStepPort)
    (first second : List CeilingStepSymbol) :
    ceilingStepPut (ceilingStepPut words port first) port second = ceilingStepPut words port second := by
  cases port <;> rfl

private theorem ceilingStepWordsEq {a b : CeilingStepWords} (equal : ∀ port, ceilingStepGet a port = ceilingStepGet b port) :
    a = b :=
  CeilingStepWords.ext
    (equal .live) (equal .amount) (equal .divisor) (equal .count) (equal .multiple) (equal .spare)

private def ceilingStepPrepend (ports : List CeilingStepPort) (data : List CeilingStepSymbol)
    (words : CeilingStepWords) : CeilingStepWords :=
  ports.foldl (fun ws port => ceilingStepPut ws port (data++ceilingStepGet ws port)) words

private theorem ceilingStepPrependRead (ports : List CeilingStepPort) (unique : ports.Nodup)
    (data : List CeilingStepSymbol) (words : CeilingStepWords) (port : CeilingStepPort) :
    ceilingStepGet (ceilingStepPrepend ports data words) port =
      if port ∈ ports then data++ceilingStepGet words port else ceilingStepGet words port := by
  induction ports generalizing words with
  | nil => simp [ceilingStepPrepend]
  | cons first rest ih =>
    let next := ceilingStepPut words first (data++ceilingStepGet words first)
    have separate := List.nodup_cons.mp unique
    change ceilingStepGet (ceilingStepPrepend rest data next) port =
      if port ∈ first::rest then data++ceilingStepGet words port else ceilingStepGet words port
    rw [ih separate.2,ceilingStepGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem ceilingStepPrependEmpty (ports : List CeilingStepPort) (unique : ports.Nodup) (words : CeilingStepWords) :
    ceilingStepPrepend ports [] words = words := by
  apply ceilingStepWordsEq
  intro port
  simp only [ceilingStepPrependRead ports unique,List.nil_append,ite_self]

private theorem ceilingStepPrependAppend (ports : List CeilingStepPort) (unique : ports.Nodup)
    (first second : List CeilingStepSymbol) (words : CeilingStepWords) :
    ceilingStepPrepend ports first (ceilingStepPrepend ports second words) = ceilingStepPrepend ports (first++second) words := by
  apply ceilingStepWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [ceilingStepPrependRead ports unique,present,List.append_assoc]

private theorem ceilingStepPrependWrite (ports : List CeilingStepPort) (unique : ports.Nodup)
    (part : CeilingStepPort) (apart : part ∉ ports) (prefixWord data : List CeilingStepSymbol) (words : CeilingStepWords) :
    ceilingStepPrepend ports prefixWord (ceilingStepPut words part data) =
      ceilingStepPut (ceilingStepPrepend ports prefixWord words) part data := by
  apply ceilingStepWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [ceilingStepPrependRead ports unique,ceilingStepGetPut,apart]
  · simp [ceilingStepPrependRead ports unique,ceilingStepGetPut,same]

private theorem ceilingStepKeepStepAux (ports : List CeilingStepPort) (symbol : CeilingStepSymbol)
    (rest : CeilingStepCode) (words : CeilingStepWords) :
    TM2.stepAux (ceilingStepKeep ports rest)
        (some symbol,CeilingStepCompare.initialState,CeilingStepSum.initialState)
        (ceilingStepTapes words) =
      TM2.stepAux rest
        (some symbol,CeilingStepCompare.initialState,CeilingStepSum.initialState)
        (ceilingStepTapes (ceilingStepPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (ceilingStepKeep ports rest) _ (Function.update (ceilingStepTapes words) (ceilingStepSlot port)
        (symbol::ceilingStepTapes words (ceilingStepSlot port))) = _
    rw [ceilingStepTapeRead,ceilingStepTapeWrite]
    exact ih _

private theorem ceilingStepMoveUnique (part : CeilingStepMove) : (ceilingStepDestination part).Nodup := by
  cases part <;> decide +revert

private theorem ceilingStepMoveApart (part : CeilingStepMove) : ceilingStepSource part ∉ ceilingStepDestination part := by
  cases part <;> decide +revert

private theorem ceilingStepMoveOne (part : CeilingStepMove) (symbol : CeilingStepSymbol) (tail : List CeilingStepSymbol)
    (words : CeilingStepWords) :
    steinerBinaryCeilingDivisionStepMachine.step
      (ceilingStepCfg (some (.move part)) (ceilingStepPut words (ceilingStepSource part) (symbol::tail))) =
      some (ceilingStepCfg (some (.move part))
        (ceilingStepPut (ceilingStepPrepend (ceilingStepDestination part) [symbol] words) (ceilingStepSource part) tail)) := by
  change some (TM2.stepAux (ceilingStepProgram (.move part)) ceilingStepInitial
    (ceilingStepTapes (ceilingStepPut words (ceilingStepSource part) (symbol::tail)))) = _
  simp only [ceilingStepProgram,ceilingStepPop,TM2.stepAux,ceilingStepTapeRead,ceilingStepGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ceilingStepTapeWrite,ceilingStepPutPut]
  rw [ceilingStepKeepStepAux,ceilingStepPrependWrite _ (ceilingStepMoveUnique part) _ (ceilingStepMoveApart part)]
  rfl

private theorem ceilingStepMoveLast (part : CeilingStepMove) (words : CeilingStepWords) :
    steinerBinaryCeilingDivisionStepMachine.step
      (ceilingStepCfg (some (.move part)) (ceilingStepPut words (ceilingStepSource part) [])) =
      some (ceilingStepCfg (some (ceilingStepAfter part)) (ceilingStepPut words (ceilingStepSource part) [])) := by
  change some (TM2.stepAux (ceilingStepProgram (.move part)) ceilingStepInitial
    (ceilingStepTapes (ceilingStepPut words (ceilingStepSource part) []))) = _
  simp only [ceilingStepProgram,ceilingStepPop,TM2.stepAux,ceilingStepTapeRead,ceilingStepGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,ceilingStepTapeWrite,ceilingStepPutPut]
  rfl

private def ceilingStepMove (part : CeilingStepMove) (word : List CeilingStepSymbol) (words : CeilingStepWords) :
    CeilingStepRun (ceilingStepCfg (some (.move part)) (ceilingStepPut words (ceilingStepSource part) word))
      (ceilingStepCfg (some (ceilingStepAfter part)) (ceilingStepPut
        (ceilingStepPrepend (ceilingStepDestination part) word.reverse words) (ceilingStepSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,ceilingStepPrependEmpty _ (ceilingStepMoveUnique part)]
    exact ceilingStepOne (ceilingStepMoveLast part words)
  | cons symbol word ih =>
    have first := ceilingStepOne (ceilingStepMoveOne part symbol word words)
    have all := ceilingStepThen first (ih (ceilingStepPrepend (ceilingStepDestination part) [symbol] words))
    rw [ceilingStepPrependAppend _ (ceilingStepMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem ceilingStepInit (word : List CeilingStepSymbol) :
    initList steinerBinaryCeilingDivisionStepMachine word = ceilingStepCfg (some (.scan .amount)) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List CeilingStepSymbol =>
    (⟨some (.scan .amount),ceilingStepInitial,stk⟩ : steinerBinaryCeilingDivisionStepMachine.Cfg))
  funext i
  simp [steinerBinaryCeilingDivisionStepMachine,ceilingStepTapes]

private theorem ceilingStepHalt (word : List CeilingStepSymbol) :
    haltList steinerBinaryCeilingDivisionStepMachine word = ceilingStepCfg none {live := word} := by
  apply congrArg (fun stk : Fin 9 → List CeilingStepSymbol =>
    (⟨none,ceilingStepInitial,stk⟩ : steinerBinaryCeilingDivisionStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem ceilingStepWordSafe (word : List Bool) :
    ∀ s ∈ ceilingStepWord word, s ≠ ceilingStepDivider := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem ceilingStepFieldApart (field : CeilingStepField) : .live ∉ [ceilingStepFieldPort field] := by
  cases field <;> decide +revert

private theorem ceilingStepScanOne (field : CeilingStepField) (symbol : CeilingStepSymbol) (tail : List CeilingStepSymbol)
    (words : CeilingStepWords) (different : symbol ≠ ceilingStepDivider) :
    steinerBinaryCeilingDivisionStepMachine.step
      (ceilingStepCfg (some (.scan field)) {words with live := symbol::tail}) =
      some (ceilingStepCfg (some (.scan field))
        {ceilingStepPrepend [ceilingStepFieldPort field] [symbol] words with live := tail}) := by
  change some (TM2.stepAux (ceilingStepProgram (.scan field)) ceilingStepInitial
    (ceilingStepTapes {words with live := symbol::tail})) = _
  simp only [ceilingStepProgram,ceilingStepPop,TM2.stepAux,ceilingStepTapeRead,ceilingStepGet,ceilingStepTapeWrite,
    ceilingStepPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [ceilingStepKeepStepAux]
  change some (TM2.stepAux (ceilingStepNext (.scan field)) _ (ceilingStepTapes
    (ceilingStepPrepend [ceilingStepFieldPort field] [symbol] (ceilingStepPut words .live tail)))) = _
  rw [ceilingStepPrependWrite _ (by simp) _ (ceilingStepFieldApart field)]
  rfl

private theorem ceilingStepScanEnd (field : CeilingStepField) (tail : List CeilingStepSymbol) (words : CeilingStepWords) :
    steinerBinaryCeilingDivisionStepMachine.step
      (ceilingStepCfg (some (.scan field)) {words with live := ceilingStepDivider::tail}) =
      some (ceilingStepCfg (some (ceilingStepAfterField field)) {words with live := tail}) := by
  change some (⟨some (ceilingStepAfterField field),ceilingStepInitial,Function.update
    (ceilingStepTapes {words with live := ceilingStepDivider::tail}) (ceilingStepSlot .live) tail⟩ :
      steinerBinaryCeilingDivisionStepMachine.Cfg) = _
  rw [ceilingStepTapeWrite]
  rfl

private def ceilingStepScan (field : CeilingStepField) (word tail : List CeilingStepSymbol) (words : CeilingStepWords)
    (safe : ∀ s ∈ word, s ≠ ceilingStepDivider) :
    CeilingStepRun (ceilingStepCfg (some (.scan field)) {words with live := word++ceilingStepDivider::tail})
      (ceilingStepCfg (some (ceilingStepAfterField field))
        {ceilingStepPrepend [ceilingStepFieldPort field] word.reverse words with live := tail}) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,ceilingStepPrependEmpty _ (by simp)]
    exact ceilingStepOne (ceilingStepScanEnd field tail words)
  | cons symbol word ih =>
    have first := ceilingStepOne (ceilingStepScanOne field symbol (word++ceilingStepDivider::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (ceilingStepPrepend [ceilingStepFieldPort field] [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := ceilingStepThen first later
    rw [ceilingStepPrependAppend _ (by simp)] at run
    simpa only [List.reverse_cons,List.cons_append,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using run

private def ceilingStepPrepare (amount divisor count multiple : List Bool) :
    CeilingStepRun (initList steinerBinaryCeilingDivisionStepMachine
      (encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple))
      (ceilingStepCfg (some (.move .sendAmount)) {
        amount := (ceilingStepWord amount).reverse
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord count).reverse
        multiple := (ceilingStepWord multiple).reverse })
      (amount.length+divisor.length+count.length+multiple.length+4) := by
  let A := ceilingStepWord amount
  let D := ceilingStepWord divisor
  let K := ceilingStepWord count
  let M := ceilingStepWord multiple
  have readAmount := ceilingStepScan .amount A
    (D++ceilingStepDivider::(K++ceilingStepDivider::(M++[ceilingStepDivider]))) {} (ceilingStepWordSafe amount)
  have readDivisor := ceilingStepScan .divisor D (K++ceilingStepDivider::(M++[ceilingStepDivider]))
    {amount := A.reverse} (ceilingStepWordSafe divisor)
  have readCount := ceilingStepScan .count K (M++[ceilingStepDivider])
    {amount := A.reverse,divisor := D.reverse} (ceilingStepWordSafe count)
  have readMultiple := ceilingStepScan .multiple M [] {amount := A.reverse,divisor := D.reverse,count := K.reverse}
    (ceilingStepWordSafe multiple)
  simp only [ceilingStepFieldPort,ceilingStepAfterField,ceilingStepPrepend,ceilingStepPut,ceilingStepGet,
    List.foldl_cons,List.foldl_nil,List.append_nil] at readAmount readDivisor readCount readMultiple
  rw [ceilingStepInit]
  have run := ceilingStepThen (ceilingStepThen (ceilingStepThen readAmount readDivisor) readCount) readMultiple
  apply ceilingStepWithin run
  simp only [A,D,K,M,encodeSteinerAlignmentWord,List.length_map]
  omega

private theorem ceilingStepWriteOne (token : CeilingStepWrite) (words : CeilingStepWords) :
    steinerBinaryCeilingDivisionStepMachine.step (ceilingStepCfg (some (.write token)) words) =
      some (ceilingStepCfg (ceilingStepAfterWrite token) {words with live := ceilingStepWriteSymbol token::words.live}) := by
  change some (TM2.stepAux (ceilingStepProgram (.write token)) ceilingStepInitial (ceilingStepTapes words)) = _
  simp only [ceilingStepProgram,TM2.stepAux]
  change some (TM2.stepAux ((ceilingStepAfterWrite token).elim ceilingStepStop ceilingStepNext) ceilingStepInitial
    (Function.update (ceilingStepTapes words) (ceilingStepSlot .live) (ceilingStepWriteSymbol token::words.live))) = _
  rw [ceilingStepTapeWrite]
  cases ceilingStepAfterWrite token <;> rfl

private def ceilingStepCompareInput (amount divisor count multiple : List Bool) :
    let A := ceilingStepWord amount
    let D := ceilingStepWord divisor
    let K := ceilingStepWord count
    let M := ceilingStepWord multiple
    CeilingStepRun (ceilingStepCfg (some (.move .sendAmount)) {
        amount := A.reverse
        divisor := D.reverse
        count := K.reverse
        multiple := M.reverse })
      (ceilingStepCfg (some ceilingStepCompareStart) {
        live := (encodeSteinerBinaryComparison (multiple,amount)).map Sum.inl
        divisor := D.reverse
        count := K.reverse
        spare := M })
      (amount.length+multiple.length+3) := by
  let A := ceilingStepWord amount
  let D := ceilingStepWord divisor
  let K := ceilingStepWord count
  let M := ceilingStepWord multiple
  have amountRun := ceilingStepMove .sendAmount A.reverse {divisor := D.reverse,count := K.reverse,multiple := M.reverse}
  have mark := ceilingStepOne (ceilingStepWriteOne .compareDivider
    {live := A,divisor := D.reverse,count := K.reverse,multiple := M.reverse})
  have original := ceilingStepMove .copyMultiple M.reverse {live := ceilingStepDivider::A,divisor := D.reverse,count := K.reverse}
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepAfter,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at amountRun original
  have run := ceilingStepThen (ceilingStepThen amountRun mark) original
  have encoding : (encodeSteinerBinaryComparison (multiple,amount)).map Sum.inl = M++ceilingStepDivider::A := by
    simp only [encodeSteinerBinaryComparison,List.map_append,List.map_cons,List.map_map]
    rfl
  rw [encoding]
  apply ceilingStepWithin run
  simp only [A,M,encodeSteinerAlignmentWord,List.length_map]
  omega

private theorem ceilingStepUnused (words : CeilingStepWords) (empty : words.live = []) (i : Fin 9) (below : i.val < 4) :
    ceilingStepTapes words i = [] := by
  have separate (j : Fin 9) (large : 4 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [ceilingStepTapes,empty,separate 4 (by decide),separate 5 (by decide),separate 6 (by decide),
    separate 7 (by decide),separate 8 (by decide)]

private theorem ceilingStepBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 4)
    (tag : StackMachineTag A CeilingStepSymbol L CeilingStepLabel R CeilingStepRegister)
    (returnTo label : CeilingStepLabel) (words : CeilingStepWords) (empty : words.live = [])
    (port : Fin k) (atZero : slot port = ceilingStepSlot .live) (data : List A)
    (cfg : TM2.Cfg (fun _ : Fin k => A) L R) (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = ceilingStepInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then data else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (ceilingStepTapes words) cfg =
      ceilingStepCfg (some label) {words with live := data.map tag.writeSymbol} := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    (fun i => ceilingStepUnused words empty _ (below i)) cfg port data label _ atLabel atRegister atTapes,
    atZero,ceilingStepTapeWrite]
  rfl

private noncomputable def ceilingStepRunCompare (words : CeilingStepWords) (empty : words.live = [])
    {input output : List (Option Bool)} {time : ℕ} (run : TM2OutputsInTime CeilingStepCompare input (some output) time) :
    CeilingStepRun (ceilingStepCfg (some ceilingStepCompareStart) {words with live := input.map Sum.inl})
      (ceilingStepCfg (some .choose) {words with live := output.map Sum.inl}) time := by
  have below (i : Fin 3) : (ceilingStepCompareSlots i).val < 4 := i.isLt.trans_le (by decide)
  have first := ceilingStepBoundary ceilingStepCompareSlots below ceilingStepCompareTag .choose ceilingStepCompareStart
    words empty 0 rfl input (initList CeilingStepCompare input) rfl rfl (fun _ => rfl)
  have last := ceilingStepBoundary ceilingStepCompareSlots below ceilingStepCompareTag .choose .choose
    words empty 0 rfl output (haltList CeilingStepCompare output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run ceilingStepCompareSlots ceilingStepCompareTag .choose (ceilingStepTapes words)
    (base := CeilingStepCompare.m) (host := ceilingStepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def ceilingStepRunSum (part : CeilingStepAddition) (words : CeilingStepWords) (empty : words.live = [])
    {input output : List CeilingStepSymbol} {time : ℕ} (run : TM2OutputsInTime CeilingStepSum input (some output) time) :
    CeilingStepRun (ceilingStepCfg (some (ceilingStepSumStart part)) {words with live := input})
      (ceilingStepCfg (some (ceilingStepSumReturn part)) {words with live := output}) time := by
  let tag := ceilingStepSumTag part
  let target := ceilingStepSumReturn part
  have below (i : Fin 4) : (ceilingStepSumSlots i).val < 4 := i.isLt
  have first := ceilingStepBoundary ceilingStepSumSlots below tag target (ceilingStepSumStart part)
    words empty 0 rfl input (initList CeilingStepSum input) rfl rfl (fun _ => rfl)
  have last := ceilingStepBoundary ceilingStepSumSlots below tag target target words empty 0 rfl output
    (haltList CeilingStepSum output) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run ceilingStepSumSlots tag target (ceilingStepTapes words)
    (base := CeilingStepSum.m) (host := ceilingStepProgram) (fun _ => rfl) run
  rw [first,last] at lifted
  have sameInput : input.map tag.writeSymbol = input := List.map_id _
  have sameOutput : output.map tag.writeSymbol = output := List.map_id _
  rw [sameInput,sameOutput] at lifted
  exact lifted

private theorem ceilingStepChoose (raise equal : Bool) (words : CeilingStepWords) :
    steinerBinaryCeilingDivisionStepMachine.step (ceilingStepCfg (some .choose)
      {words with live := [ceilingStepCarry raise,ceilingStepCarry equal]}) =
      some (ceilingStepCfg (some (.move (.archiveMultiple raise))) {words with live := []}) := by
  suffices ∀ check : Bool,
      steinerBinaryCeilingDivisionStepMachine.step (ceilingStepCfg (some .choose) {
          words with live := [ceilingStepCarry check,ceilingStepCarry equal] }) =
        some (ceilingStepCfg (some (.move (.archiveMultiple check))) {words with live := []}) by exact this raise
  intro check
  cases check <;> (
    change some (⟨some (.move (.archiveMultiple _)),ceilingStepInitial,Function.update
      (Function.update (ceilingStepTapes {words with live := [_,ceilingStepCarry equal]}) (ceilingStepSlot .live)
        [ceilingStepCarry equal]) (ceilingStepSlot .live) []⟩ : steinerBinaryCeilingDivisionStepMachine.Cfg) = _
    rw [ceilingStepTapeWrite,ceilingStepTapeWrite]
    rfl)

private def ceilingStepResult (raise : Bool) (count multiple : List Bool) : List CeilingStepSymbol :=
  ceilingStepFlag raise::(ceilingStepWord count++ceilingStepDivider::ceilingStepWord multiple)

private def ceilingStepFinish (raise : Bool) (count multiple : List Bool) :
    CeilingStepRun (ceilingStepCfg (some (.write (.resultDivider raise))) {
        live := ceilingStepWord multiple
        count := (ceilingStepWord count).reverse })
      (haltList steinerBinaryCeilingDivisionStepMachine (ceilingStepResult raise count multiple)) (count.length+3) := by
  let C := ceilingStepWord count
  let M := ceilingStepWord multiple
  have mark := ceilingStepOne (ceilingStepWriteOne (.resultDivider raise) {live := M,count := C.reverse})
  have countRun := ceilingStepMove (.finishCount raise) C.reverse {live := ceilingStepDivider::M}
  have bit := ceilingStepOne (ceilingStepWriteOne (.resultBit raise) {live := C++ceilingStepDivider::M})
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepAfter,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at countRun
  rw [ceilingStepHalt]
  apply ceilingStepWithin (ceilingStepThen (ceilingStepThen mark countRun) bit)
  simp only [C,encodeSteinerAlignmentWord,List.length_map]
  omega

private def ceilingStepStopAt (divisor count multiple : List Bool) :
    CeilingStepRun (ceilingStepCfg (some (.move .discardDivisor)) {
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord count).reverse
        multiple := (ceilingStepWord multiple).reverse })
      (haltList steinerBinaryCeilingDivisionStepMachine (ceilingStepResult false count multiple))
      (divisor.length+count.length+multiple.length+5) := by
  let D := ceilingStepWord divisor
  let C := ceilingStepWord count
  let M := ceilingStepWord multiple
  have drop := ceilingStepMove .discardDivisor D.reverse {count := C.reverse,multiple := M.reverse}
  have original := ceilingStepMove (.sendMultiple false) M.reverse {count := C.reverse}
  have finish := ceilingStepFinish false count multiple
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepAfter,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at drop original
  apply ceilingStepWithin (ceilingStepThen (ceilingStepThen drop original) finish)
  simp only [D,M,encodeSteinerAlignmentWord,List.length_map]
  omega

private noncomputable def ceilingStepAdvanceCount (divisor count multiple : List Bool) :
    let next := steinerBinaryAdditionAnswer (count,[],true)
    CeilingStepRun (ceilingStepCfg (some (.write .countDivider)) {
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord count).reverse
        multiple := (ceilingStepWord multiple).reverse })
      (ceilingStepCfg (some (.move .sendDivisor)) {
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord next).reverse
        multiple := (ceilingStepWord multiple).reverse })
      (9*count.length+next.length+22) := by
  let D := ceilingStepWord divisor
  let C := ceilingStepWord count
  let M := ceilingStepWord multiple
  let Q := steinerBinaryAdditionAnswer (count,[],true)
  let kept : CeilingStepWords := {divisor := D.reverse,multiple := M.reverse}
  have mark := ceilingStepOne (ceilingStepWriteOne .countDivider {kept with count := C.reverse})
  have feed := ceilingStepMove .sendCount C.reverse {kept with live := [ceilingStepDivider]}
  have carry := ceilingStepOne (ceilingStepWriteOne .countCarry {kept with live := C++[ceilingStepDivider]})
  have arithmetic := steinerRawBinaryWordSumMachine_run (count,[],true)
  change TM2OutputsInTime CeilingStepSum (ceilingStepCarry true::(C++[ceilingStepDivider]))
    (some (ceilingStepWord Q)) (8*(encodeSteinerRawBinaryAddition (count,[],true)).length+2) at arithmetic
  have addRun := ceilingStepRunSum .count kept rfl arithmetic
  have saveNew := ceilingStepMove .saveCount (ceilingStepWord Q) kept
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepAfter,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse] at feed saveNew
  dsimp only [kept] at saveNew
  simp only [List.append_nil] at saveNew
  have run := ceilingStepThen (ceilingStepThen (ceilingStepThen (ceilingStepThen mark feed) carry) addRun) saveNew
  apply ceilingStepWithin run
  change _ ≤ 9*count.length+Q.length+22
  simp only [C,encodeSteinerRawBinaryAddition,encodeSteinerAlignmentOperands,encodeSteinerAlignmentWord,
    List.length_map,List.length_cons,List.length_append,List.length_nil]
  omega

private noncomputable def ceilingStepAdvanceMultiple (divisor nextCount multiple : List Bool) :
    let updated := steinerBinaryAdditionAnswer (multiple,divisor,false)
    CeilingStepRun (ceilingStepCfg (some (.move .sendDivisor)) {
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord nextCount).reverse
        multiple := (ceilingStepWord multiple).reverse })
      (haltList steinerBinaryCeilingDivisionStepMachine (ceilingStepResult true nextCount updated))
      (9*(divisor.length+multiple.length)+nextCount.length+25) := by
  let D := ceilingStepWord divisor
  let C := ceilingStepWord nextCount
  let M := ceilingStepWord multiple
  let P := steinerBinaryAdditionAnswer (multiple,divisor,false)
  have right := ceilingStepMove .sendDivisor D.reverse {count := C.reverse,multiple := M.reverse}
  have mark := ceilingStepOne (ceilingStepWriteOne .multipleDivider {live := D,count := C.reverse,multiple := M.reverse})
  have left := ceilingStepMove (.sendMultiple true) M.reverse {live := ceilingStepDivider::D,count := C.reverse}
  have carry := ceilingStepOne (ceilingStepWriteOne .multipleCarry {live := M++ceilingStepDivider::D,count := C.reverse})
  have arithmetic := steinerRawBinaryWordSumMachine_run (multiple,divisor,false)
  change TM2OutputsInTime CeilingStepSum (ceilingStepCarry false::(M++ceilingStepDivider::D))
    (some (ceilingStepWord P)) (8*(encodeSteinerRawBinaryAddition (multiple,divisor,false)).length+2) at arithmetic
  have addRun := ceilingStepRunSum .multiple {count := C.reverse} rfl arithmetic
  have finish := ceilingStepFinish true nextCount P
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepAfter,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at right left
  have run := ceilingStepThen (ceilingStepThen (ceilingStepThen (ceilingStepThen (ceilingStepThen right mark) left) carry) addRun) finish
  apply ceilingStepWithin run
  simp only [D,M,encodeSteinerRawBinaryAddition,encodeSteinerAlignmentOperands,encodeSteinerAlignmentWord,
    List.length_map,List.length_cons,List.length_append]
  omega

private noncomputable def ceilingStepReturn (raise : Bool) (divisor count multiple : List Bool) :
    let nextCount := if raise then steinerBinaryAdditionAnswer (count,[],true) else count
    let nextMultiple := if raise then steinerBinaryAdditionAnswer (multiple,divisor,false) else multiple
    CeilingStepRun (ceilingStepCfg (some (.move (.archiveMultiple raise))) {
        divisor := (ceilingStepWord divisor).reverse
        count := (ceilingStepWord count).reverse
        spare := ceilingStepWord multiple })
      (haltList steinerBinaryCeilingDivisionStepMachine (ceilingStepResult raise nextCount nextMultiple))
      (multiple.length+1+12*(divisor.length+count.length+multiple.length)+50) := by
  let D := ceilingStepWord divisor
  let C := ceilingStepWord count
  let M := ceilingStepWord multiple
  have archive := ceilingStepMove (.archiveMultiple raise) M {divisor := D.reverse,count := C.reverse}
  simp only [ceilingStepSource,ceilingStepDestination,ceilingStepPut,ceilingStepGet,ceilingStepPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil] at archive
  cases raise
  · have stop := ceilingStepStopAt divisor count multiple
    apply ceilingStepWithin (ceilingStepThen archive stop)
    simp only [M,encodeSteinerAlignmentWord,List.length_map]
    omega
  · let Q := steinerBinaryAdditionAnswer (count,[],true)
    have addCount := ceilingStepAdvanceCount divisor count multiple
    have addMultiple := ceilingStepAdvanceMultiple divisor Q multiple
    have width : (steinerBinaryAdditionAnswer (count,[],true)).length ≤ count.length+1 := by
      simpa only [steinerBinaryAdditionAnswer,List.length_nil,Nat.add_zero] using (addBinaryWordsWithWork_spec count [] true).2.1
    apply ceilingStepWithin (ceilingStepThen (ceilingStepThen archive addCount) addMultiple)
    simp only [M,Q,encodeSteinerAlignmentWord,List.length_map]
    omega

/-- A candidate updates exactly when the current divisor multiple is too small. -/
noncomputable def steinerBinaryCeilingDivisionStepMachine_run (amount divisor count multiple : List Bool) :
    let input := encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple
    TM2OutputsInTime steinerBinaryCeilingDivisionStepMachine input
      (some (steinerBinaryCeilingDivisionStepAnswer amount divisor count multiple)) (18*input.length) := by
  let A := ceilingStepWord amount
  let D := ceilingStepWord divisor
  let C := ceilingStepWord count
  let M := ceilingStepWord multiple
  let needs := (binaryLessWithWork multiple amount false).1
  let equal := (binaryEqualWithWork multiple amount).1
  let I := encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple
  let context : CeilingStepWords := {divisor := D.reverse,count := C.reverse,spare := M}
  have opening := ceilingStepPrepare amount divisor count multiple
  have prep := ceilingStepCompareInput amount divisor count multiple
  have compare := ceilingStepRunCompare context rfl (steinerBinaryComparisonMachine_run (multiple,amount))
  change CeilingStepRun (ceilingStepCfg (some ceilingStepCompareStart) {
      context with live := (encodeSteinerBinaryComparison (multiple,amount)).map Sum.inl })
    (ceilingStepCfg (some .choose) {context with live := [ceilingStepCarry needs,ceilingStepCarry equal]})
    (3*multiple.length+amount.length+3) at compare
  have choose := ceilingStepOne (ceilingStepChoose needs equal context)
  have closing := ceilingStepReturn needs divisor count multiple
  have run := ceilingStepThen (ceilingStepThen (ceilingStepThen (ceilingStepThen opening prep) compare) choose) closing
  have output : steinerBinaryCeilingDivisionStepAnswer amount divisor count multiple =
      ceilingStepResult needs (if needs then steinerBinaryAdditionAnswer (count,[],true) else count)
        (if needs then steinerBinaryAdditionAnswer (multiple,divisor,false) else multiple) := by
    by_cases advance : (binaryLessWithWork multiple amount false).1 <;>
      simp [steinerBinaryCeilingDivisionStepAnswer,steinerBinaryCeilingDivisionStep,ceilingStepResult,needs,advance]
  have width : I.length = amount.length+divisor.length+count.length+multiple.length+4 := by
    simp only [I,encodeSteinerBinaryCeilingDivisionStep,encodeSteinerAlignmentWord,List.length_map,List.length_append,
      List.length_cons,List.length_nil]
    omega
  dsimp only
  rw [output]
  apply ceilingStepWithin run
  change _ ≤ 18*I.length
  rw [width]
  omega

/-- The exact single-candidate weighted capacity step has a uniform linear clock. -/
noncomputable def steinerBinaryCeilingDivisionStepMachine_polytime :
    TM2ComputableInPolyTime
      (fun req : List Bool × List Bool × List Bool × List Bool =>
        encodeSteinerBinaryCeilingDivisionStep req.1 req.2.1 req.2.2.1 req.2.2.2)
      id (fun req => steinerBinaryCeilingDivisionStepAnswer req.1 req.2.1 req.2.2.1 req.2.2.2) where
  tm := steinerBinaryCeilingDivisionStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 18*Polynomial.X
  outputsFun req := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerBinaryCeilingDivisionStepMachine_run req.1 req.2.1 req.2.2.1 req.2.2.2

end OnlineReachabilityPreservers
