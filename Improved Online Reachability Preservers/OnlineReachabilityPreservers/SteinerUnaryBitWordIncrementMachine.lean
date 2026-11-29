import OnlineReachabilityPreservers.SteinerThinBitLoadWork
import OnlineReachabilityPreservers.SteinerUnaryBitWordLookupMachine

/-! Increment one supplied binary load cell without changing any cell's width or position. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Keep the original table when the unary address is outside it. -/
def steinerIncrementBitLoadCell (cells : List (List Bool)) (address : ℕ) : List (List Bool) :=
  match cells[address]? with
  | none => cells
  | some word => cells.set address (incrementFixedBinaryWordWithWork word).1

private theorem incrementBitCell_nil (address : ℕ) : steinerIncrementBitLoadCell [] address = [] := by
  simp [steinerIncrementBitLoadCell]

private theorem incrementBitCell_zero (word : List Bool) (cells : List (List Bool)) :
    steinerIncrementBitLoadCell (word::cells) 0 = (incrementFixedBinaryWordWithWork word).1::cells := rfl

private theorem incrementBitCell_succ (word : List Bool) (cells : List (List Bool)) (address : ℕ) :
    steinerIncrementBitLoadCell (word::cells) (address+1) = word::steinerIncrementBitLoadCell cells address := by
  simp only [steinerIncrementBitLoadCell,List.getElem?_cons_succ]
  cases cells[address]? <;> rfl

/-- This replacement is exactly the original metered increment at a row-major address. -/
theorem steinerIncrementBitLoadCell_binary (cells : List (List Bool)) (base row column : List Bool) :
    (bumpBinaryThinLoadWithWork cells base row column).1 =
      steinerIncrementBitLoadCell cells (binaryWordValue column+binaryWordValue base*binaryWordValue row) := by
  let address := binaryPairAddressWithWork base row column
  let index := binaryWordValue column+binaryWordValue base*binaryWordValue row
  have addressValue : binaryWordValue address.1 = index := (binaryPairAddressWithWork_spec base row column).1
  have read := (accessBinaryIndexedListWithWork_spec (none : Option (List Bool)) address.1 cells).1
  rw [addressValue] at read
  change (match (accessBinaryIndexedListWithWork none address.1 cells).1.1 with
    | none => (cells,address.2+(accessBinaryIndexedListWithWork none address.1 cells).2+3)
    | some word =>
      let inc := incrementFixedBinaryWordWithWork word
      let update := accessBinaryIndexedListWithWork (some inc.1) address.1 cells
      (update.1.2,address.2+(accessBinaryIndexedListWithWork none address.1 cells).2+inc.2+update.2+7)).1 = _
  rw [read]
  change _ = steinerIncrementBitLoadCell cells index
  unfold steinerIncrementBitLoadCell
  cases cells[index]? with
  | none => rfl
  | some word =>
    have write := (accessBinaryIndexedListWithWork_spec (some (incrementFixedBinaryWordWithWork word).1) address.1 cells).2.1
    rw [addressValue] at write
    exact write

/-- The addressed cell's increment leaves the full encoded table length unchanged. -/
theorem steinerIncrementBitLoadCell_length {cells : List (List Bool)} (address : ℕ) :
    (encodeSteinerUnaryBitCells (steinerIncrementBitLoadCell cells address)).length = (encodeSteinerUnaryBitCells cells).length := by
  induction cells generalizing address with
  | nil => rw [incrementBitCell_nil]
  | cons word cells ih =>
    cases address with
    | zero =>
      simp only [incrementBitCell_zero,encodeSteinerUnaryBitCells_cons,List.length_append,List.length_cons,List.length_map,
        (incrementFixedBinaryWordWithWork_spec word).1]
    | succ address =>
      simp only [incrementBitCell_succ,encodeSteinerUnaryBitCells_cons,List.length_append,List.length_cons,ih address]

def steinerUnaryBitWordIncrementAnswer (cells : List (List Bool)) (address : ℕ) : List (Option Bool) :=
  encodeSteinerUnaryBitCells (steinerIncrementBitLoadCell cells address)

private def incrementCellWord (carry : Bool) (word : List Bool) : List Bool :=
  if carry then (incrementFixedBinaryWordWithWork word).1 else word

private theorem incrementCellWord_cons (carry bit : Bool) (word : List Bool) : incrementCellWord carry (bit::word) =
    (if carry then !bit else bit)::incrementCellWord (carry && bit) word := by
  cases carry <;> cases bit <;> rfl

private inductive IncrementCellLabel where
  | loadAddress | seek | copyCell | bump (carry : Bool) | suffix | dropAddress | reverse
  deriving DecidableEq

private instance : Fintype IncrementCellLabel where
  elems := {.loadAddress,.seek,.copyCell,.bump false,.bump true,.suffix,.dropAddress,.reverse}
  complete := by
    intro label
    cases label <;> try decide
    case bump carry => cases carry <;> decide

private abbrev IncrementCellRegister := Option (Option Bool)
private abbrev IncrementCellCode := StackMachineTag.Program (Fin 4) (Option Bool) IncrementCellLabel IncrementCellRegister

private def incrementCellNext (label : IncrementCellLabel) : IncrementCellCode := load (fun _ => none) (goto fun _ => label)
private def incrementCellStop : IncrementCellCode := load (fun _ => none) halt
private def incrementCellPop (slot : Fin 4) (rest : IncrementCellCode) : IncrementCellCode := pop slot (fun _ word => word) rest
private def incrementCellKeep (slot : Fin 4) (rest : IncrementCellCode) : IncrementCellCode := push slot (fun r => r.getD none) rest
private def incrementCellFieldEnd (r : IncrementCellRegister) : Bool := decide (r = some none)
private def incrementCellDigit (r : IncrementCellRegister) : Bool := r.join.getD false

private def incrementCellProgram : IncrementCellLabel → IncrementCellCode
  | .loadAddress => incrementCellPop 0 <|
      branch incrementCellFieldEnd (incrementCellNext .seek) (incrementCellKeep 1 (incrementCellNext .loadAddress))
  | .seek => peek 0 (fun _ word => word) <|
      branch Option.isSome
        (incrementCellPop 1 (branch Option.isSome (incrementCellNext .copyCell) (incrementCellNext (.bump true))))
        (incrementCellNext .dropAddress)
  | .copyCell => incrementCellPop 0 <| incrementCellKeep 2 <|
      branch incrementCellFieldEnd (incrementCellNext .seek) (incrementCellNext .copyCell)
  | .bump carry => incrementCellPop 0 <|
      branch incrementCellFieldEnd (incrementCellKeep 2 (incrementCellNext .suffix))
        (push 2 (fun r => some (if carry then !incrementCellDigit r else incrementCellDigit r))
          (branch (fun r => carry && incrementCellDigit r) (incrementCellNext (.bump true)) (incrementCellNext (.bump false))))
  | .suffix => incrementCellPop 0 <|
      branch Option.isSome (incrementCellKeep 2 (incrementCellNext .suffix)) (incrementCellNext .reverse)
  | .dropAddress => incrementCellPop 1 <|
      branch Option.isSome (incrementCellNext .dropAddress) (incrementCellNext .reverse)
  | .reverse => incrementCellPop 2 <|
      branch Option.isSome (incrementCellKeep 3 (incrementCellNext .reverse)) incrementCellStop

/-- Increment the selected word in the same frame used for a unary-address load read. -/
abbrev steinerUnaryBitWordIncrementMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := Option Bool
  Λ := IncrementCellLabel
  main := .loadAddress
  σ := IncrementCellRegister
  initialState := none
  m := incrementCellProgram

private abbrev incrementTallies (n : ℕ) : List (Option Bool) := List.replicate n (some true)

private structure IncrementCellWords where
  input : List (Option Bool) := []
  address : ℕ := 0
  saved : List (Option Bool) := []
  output : List (Option Bool) := []

private def incrementCellTapes (words : IncrementCellWords) (i : Fin 4) : List (Option Bool) :=
  if i = 0 then words.input else if i = 1 then incrementTallies words.address else if i = 2 then words.saved else words.output

private def incrementCellCfg (label : Option IncrementCellLabel) (words : IncrementCellWords) : steinerUnaryBitWordIncrementMachine.Cfg :=
  ⟨label,none,incrementCellTapes words⟩

private abbrev IncrementCellRun (a b : steinerUnaryBitWordIncrementMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryBitWordIncrementMachine.step a (some b) time

private def incrementCellOne {a b : steinerUnaryBitWordIncrementMachine.Cfg}
    (step : steinerUnaryBitWordIncrementMachine.step a = some b) : IncrementCellRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def incrementCellThen {a b c : steinerUnaryBitWordIncrementMachine.Cfg} {x y : ℕ}
    (first : IncrementCellRun a b x) (second : IncrementCellRun b c y) : IncrementCellRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def incrementCellWithin {a b : steinerUnaryBitWordIncrementMachine.Cfg} {x y : ℕ}
    (run : IncrementCellRun a b x) (fits : x ≤ y) : IncrementCellRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem incrementWriteInput (words : IncrementCellWords) (input : List (Option Bool)) :
    Function.update (incrementCellTapes words) 0 input = incrementCellTapes {words with input := input} := by
  funext i
  fin_cases i <;> rfl

private theorem incrementWriteAddress (words : IncrementCellWords) (address : ℕ) :
    Function.update (incrementCellTapes words) 1 (incrementTallies address) = incrementCellTapes {words with address := address} := by
  funext i
  fin_cases i <;> rfl

private theorem incrementWriteSaved (words : IncrementCellWords) (saved : List (Option Bool)) :
    Function.update (incrementCellTapes words) 2 saved = incrementCellTapes {words with saved := saved} := by
  funext i
  fin_cases i <;> rfl

private theorem incrementWriteOutput (words : IncrementCellWords) (output : List (Option Bool)) :
    Function.update (incrementCellTapes words) 3 output = incrementCellTapes {words with output := output} := by
  funext i
  fin_cases i <;> rfl

private theorem incrementCellInit (word : List (Option Bool)) :
    initList steinerUnaryBitWordIncrementMachine word = incrementCellCfg (some .loadAddress) {input := word} := by
  apply congrArg (fun stk : Fin 4 → List (Option Bool) =>
    (⟨some .loadAddress,none,stk⟩ : steinerUnaryBitWordIncrementMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem incrementCellHalt (word : List (Option Bool)) :
    haltList steinerUnaryBitWordIncrementMachine word = incrementCellCfg none {output := word} := by
  apply congrArg (fun stk : Fin 4 → List (Option Bool) =>
    (⟨none,none,stk⟩ : steinerUnaryBitWordIncrementMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem incrementAddressTally (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .loadAddress) {words with input := some true::remaining}) =
      some (incrementCellCfg (some .loadAddress) {words with input := remaining,address := words.address+1}) := by
  change some (⟨some .loadAddress,none,Function.update
    (Function.update (incrementCellTapes {words with input := some true::remaining}) 0 remaining) 1
    (some true::incrementTallies words.address)⟩ : steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteInput,← List.replicate_succ,incrementWriteAddress]
  rfl

private theorem incrementAddressEnd (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .loadAddress) {words with input := none::remaining}) =
      some (incrementCellCfg (some .seek) {words with input := remaining}) := by
  change some (⟨some .seek,none,Function.update (incrementCellTapes {words with input := none::remaining}) 0 remaining⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteInput]
  rfl

private def incrementLoadAddress (count : ℕ) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .loadAddress) {words with input := incrementTallies count++none::remaining})
      (incrementCellCfg (some .seek) {words with input := remaining,address := words.address+count}) (count+1) := by
  induction count generalizing words with
  | zero => exact incrementCellOne (incrementAddressEnd remaining words)
  | succ count ih =>
    have first := incrementCellOne (incrementAddressTally (incrementTallies count++none::remaining) words)
    have rest := ih {words with address := words.address+1}
    simpa only [List.replicate_succ,List.cons_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using incrementCellThen first rest

private theorem incrementSeekZero (symbol : Option Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .seek) {words with input := symbol::remaining,address := 0}) =
      some (incrementCellCfg (some (.bump true)) {words with input := symbol::remaining,address := 0}) := by
  change some (⟨some (.bump true),none,Function.update
    (incrementCellTapes {words with input := symbol::remaining,address := 0}) 1 (incrementTallies 0)⟩ :
      steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteAddress]
  rfl

private theorem incrementSeekSucc (symbol : Option Bool) (remaining : List (Option Bool)) (count : ℕ) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .seek) {words with input := symbol::remaining,address := count+1}) =
      some (incrementCellCfg (some .copyCell) {words with input := symbol::remaining,address := count}) := by
  change some (⟨some .copyCell,none,Function.update
    (incrementCellTapes {words with input := symbol::remaining,address := count+1}) 1 (incrementTallies count)⟩ :
      steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteAddress]
  rfl

private theorem incrementSeekEmpty (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .seek) {words with input := []}) =
      some (incrementCellCfg (some .dropAddress) {words with input := []}) := rfl

private theorem incrementDropTally (count : ℕ) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .dropAddress) {words with address := count+1}) =
      some (incrementCellCfg (some .dropAddress) {words with address := count}) := by
  change some (⟨some .dropAddress,none,Function.update (incrementCellTapes {words with address := count+1}) 1 (incrementTallies count)⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteAddress]
  rfl

private theorem incrementDropEnd (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .dropAddress) {words with address := 0}) =
      some (incrementCellCfg (some .reverse) {words with address := 0}) := by
  change some (⟨some .reverse,none,Function.update (incrementCellTapes {words with address := 0}) 1 (incrementTallies 0)⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteAddress]
  rfl

private def incrementDropAddress (count : ℕ) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .dropAddress) {words with address := count})
      (incrementCellCfg (some .reverse) {words with address := 0}) (count+1) := by
  induction count with
  | zero => exact incrementCellOne (incrementDropEnd words)
  | succ count ih =>
    simpa only [Nat.add_comm] using incrementCellThen (incrementCellOne (incrementDropTally count words)) ih

private def incrementCopyNext : Option Bool → IncrementCellLabel
  | none => .seek
  | some _ => .copyCell

private theorem incrementCopySymbol (symbol : Option Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .copyCell) {words with input := symbol::remaining}) =
      some (incrementCellCfg (some (incrementCopyNext symbol)) {words with input := remaining,saved := symbol::words.saved}) := by
  have transition : steinerUnaryBitWordIncrementMachine.step
      (incrementCellCfg (some .copyCell) {words with input := symbol::remaining}) =
      some (⟨some (incrementCopyNext symbol),none,Function.update
        (Function.update (incrementCellTapes {words with input := symbol::remaining}) 0 remaining) 2 (symbol::words.saved)⟩ :
        steinerUnaryBitWordIncrementMachine.Cfg) := by
    cases symbol <;> rfl
  rw [transition,incrementWriteInput,incrementWriteSaved]
  rfl

private def incrementCopyWord (bits : List Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .copyCell) {words with input := bits.map some++none::remaining})
      (incrementCellCfg (some .seek) {words with input := remaining,saved := none::((bits.map some).reverse++words.saved)})
      (bits.length+1) := by
  induction bits generalizing words with
  | nil => exact incrementCellOne (incrementCopySymbol none remaining words)
  | cons bit bits ih =>
    have first := incrementCellOne (incrementCopySymbol (some bit) (bits.map some++none::remaining) words)
    have rest := ih {words with saved := some bit::words.saved}
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using incrementCellThen first rest

private theorem incrementBumpDigit (carry bit : Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some (.bump carry)) {words with input := some bit::remaining}) =
      some (incrementCellCfg (some (.bump (carry && bit)))
        {words with input := remaining,saved := some (if carry then !bit else bit)::words.saved}) := by
  have transition : steinerUnaryBitWordIncrementMachine.step
      (incrementCellCfg (some (.bump carry)) {words with input := some bit::remaining}) =
      some (⟨some (.bump (carry && bit)),none,Function.update
        (Function.update (incrementCellTapes {words with input := some bit::remaining}) 0 remaining) 2
        (some (if carry then !bit else bit)::words.saved)⟩ : steinerUnaryBitWordIncrementMachine.Cfg) := by
    cases carry <;> cases bit <;> rfl
  rw [transition,incrementWriteInput,incrementWriteSaved]
  rfl

private theorem incrementBumpEnd (carry : Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some (.bump carry)) {words with input := none::remaining}) =
      some (incrementCellCfg (some .suffix) {words with input := remaining,saved := none::words.saved}) := by
  change some (⟨some .suffix,none,Function.update
    (Function.update (incrementCellTapes {words with input := none::remaining}) 0 remaining) 2 (none::words.saved)⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteInput,incrementWriteSaved]
  rfl

private def incrementBumpWord (carry : Bool) (bits : List Bool) (remaining : List (Option Bool)) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some (.bump carry)) {words with input := bits.map some++none::remaining})
      (incrementCellCfg (some .suffix)
        {words with input := remaining,saved := none::(((incrementCellWord carry bits).map some).reverse++words.saved)})
      (bits.length+1) := by
  induction bits generalizing carry words with
  | nil => cases carry <;> exact incrementCellOne (incrementBumpEnd _ remaining words)
  | cons bit bits ih =>
    have first := incrementCellOne (incrementBumpDigit carry bit (bits.map some++none::remaining) words)
    have rest := ih (carry && bit) {words with saved := some (if carry then !bit else bit)::words.saved}
    simpa only [incrementCellWord_cons,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons,Nat.add_comm] using incrementCellThen first rest

private theorem incrementSuffixDigit (symbol : Option Bool) (tail : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .suffix) {words with input := symbol::tail}) =
      some (incrementCellCfg (some .suffix) {words with input := tail,saved := symbol::words.saved}) := by
  change some (⟨some .suffix,none,Function.update
    (Function.update (incrementCellTapes {words with input := symbol::tail}) 0 tail) 2 (symbol::words.saved)⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteInput,incrementWriteSaved]
  rfl

private theorem incrementSuffixEnd (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .suffix) {words with input := []}) =
      some (incrementCellCfg (some .reverse) {words with input := []}) := by
  change some (⟨some .reverse,none,Function.update (incrementCellTapes {words with input := []}) 0 []⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteInput]
  rfl

private def incrementSuffix (word : List (Option Bool)) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .suffix) {words with input := word})
      (incrementCellCfg (some .reverse) {words with input := [],saved := word.reverse++words.saved}) (word.length+1) := by
  induction word generalizing words with
  | nil => exact incrementCellOne (incrementSuffixEnd words)
  | cons symbol tail ih =>
    have first := incrementCellOne (incrementSuffixDigit symbol tail words)
    have rest := ih {words with saved := symbol::words.saved}
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm]
      using incrementCellThen first rest

private theorem incrementReverseDigit (symbol : Option Bool) (tail : List (Option Bool)) (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .reverse) {words with saved := symbol::tail}) =
      some (incrementCellCfg (some .reverse) {words with saved := tail,output := symbol::words.output}) := by
  change some (⟨some .reverse,none,Function.update
    (Function.update (incrementCellTapes {words with saved := symbol::tail}) 2 tail) 3 (symbol::words.output)⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteSaved,incrementWriteOutput]
  rfl

private theorem incrementReverseEnd (words : IncrementCellWords) :
    steinerUnaryBitWordIncrementMachine.step (incrementCellCfg (some .reverse) {words with saved := []}) =
      some (incrementCellCfg none {words with saved := []}) := by
  change some (⟨none,none,Function.update (incrementCellTapes {words with saved := []}) 2 []⟩ :
    steinerUnaryBitWordIncrementMachine.Cfg) = _
  rw [incrementWriteSaved]
  rfl

private def incrementReverse (word : List (Option Bool)) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .reverse) {words with saved := word})
      (incrementCellCfg none {words with saved := [],output := word.reverse++words.output}) (word.length+1) := by
  induction word generalizing words with
  | nil => exact incrementCellOne (incrementReverseEnd words)
  | cons symbol tail ih =>
    have first := incrementCellOne (incrementReverseDigit symbol tail words)
    have rest := ih {words with output := symbol::words.output}
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm]
      using incrementCellThen first rest

private def incrementSeekTable (cells : List (List Bool)) (address : ℕ) (words : IncrementCellWords) :
    IncrementCellRun (incrementCellCfg (some .seek) {words with input := encodeSteinerUnaryBitCells cells,address := address})
      (incrementCellCfg (some .reverse)
        {words with input := [],address := 0,saved := (steinerUnaryBitWordIncrementAnswer cells address).reverse++words.saved})
      (2*(encodeSteinerUnaryBitCells cells).length+address+2) := by
  induction cells generalizing address words with
  | nil =>
    have first := incrementCellOne (incrementSeekEmpty {words with address := address})
    have drop := incrementDropAddress address {words with input := []}
    change IncrementCellRun (incrementCellCfg (some .seek) {words with input := [],address := address})
      (incrementCellCfg (some .reverse)
        {words with input := [],address := 0,saved := (steinerUnaryBitWordIncrementAnswer [] address).reverse++words.saved}) _
    simp only [steinerUnaryBitWordIncrementAnswer,incrementBitCell_nil]
    apply incrementCellWithin (incrementCellThen first drop)
    change 1+(address+1) ≤ 2*0+address+2
    omega
  | cons word cells ih =>
    let tail := encodeSteinerUnaryBitCells cells
    let frame := word.map some++none::tail
    have raw : encodeSteinerUnaryBitCells (word::cells) = frame := encodeSteinerUnaryBitCells_cons word cells
    have length : frame.length = word.length+tail.length+1 := by
      simp only [frame,List.length_append,List.length_map,List.length_cons]
      omega
    cases address with
    | zero =>
      have select : IncrementCellRun (incrementCellCfg (some .seek) {words with input := frame,address := 0})
          (incrementCellCfg (some (.bump true)) {words with input := frame,address := 0}) 1 := by
        apply incrementCellOne
        cases word with
        | nil => exact incrementSeekZero none tail words
        | cons bit bits => exact incrementSeekZero (some bit) (bits.map some++none::tail) words
      let bits := (incrementFixedBinaryWordWithWork word).1.map some
      let saved := none::(bits.reverse++words.saved)
      have bump := incrementBumpWord true word tail {words with address := 0}
      have rest := incrementSuffix tail {words with address := 0,saved := saved}
      have outShape : (steinerUnaryBitWordIncrementAnswer (word::cells) 0).reverse++words.saved = tail.reverse++saved := by
        rw [steinerUnaryBitWordIncrementAnswer,incrementBitCell_zero,encodeSteinerUnaryBitCells_cons]
        simp only [bits,saved,tail,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
      rw [raw,outShape]
      apply incrementCellWithin (incrementCellThen (incrementCellThen select bump) rest)
      omega
    | succ address =>
      have skip : IncrementCellRun (incrementCellCfg (some .seek) {words with input := frame,address := address+1})
          (incrementCellCfg (some .copyCell) {words with input := frame,address := address}) 1 := by
        apply incrementCellOne
        cases word with
        | nil => exact incrementSeekSucc none tail address words
        | cons bit bits => exact incrementSeekSucc (some bit) (bits.map some++none::tail) address words
      let saved := none::((word.map some).reverse++words.saved)
      have copy := incrementCopyWord word tail {words with address := address}
      have rest := ih address {words with saved := saved}
      have outShape : (steinerUnaryBitWordIncrementAnswer (word::cells) (address+1)).reverse++words.saved =
          (steinerUnaryBitWordIncrementAnswer cells address).reverse++saved := by
        rw [steinerUnaryBitWordIncrementAnswer,incrementBitCell_succ,encodeSteinerUnaryBitCells_cons]
        simp only [steinerUnaryBitWordIncrementAnswer,saved,List.reverse_append,List.reverse_cons,List.append_assoc,
          List.cons_append,List.nil_append]
      rw [raw,outShape]
      apply incrementCellWithin (incrementCellThen (incrementCellThen skip copy) rest)
      change 1+(word.length+1)+(2*tail.length+address+2) ≤ _
      omega

/-- Start from the original unary-address frame and return the exact replacement table. -/
def steinerUnaryBitWordIncrementMachine_run (cells : List (List Bool)) (address : ℕ) :
    let input := encodeSteinerUnaryBitWordLookup cells address
    TM2OutputsInTime steinerUnaryBitWordIncrementMachine input (some (steinerUnaryBitWordIncrementAnswer cells address))
      (3*input.length+1) := by
  let T := encodeSteinerUnaryBitCells cells
  let O := steinerUnaryBitWordIncrementAnswer cells address
  have load := incrementLoadAddress address T {}
  have scan := incrementSeekTable cells address {}
  have returnTable := incrementReverse O.reverse {}
  simp only [Nat.zero_add] at load
  simp only [List.append_nil] at scan
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at returnTable
  have outputSize : O.length = T.length := steinerIncrementBitLoadCell_length address
  change IncrementCellRun (initList steinerUnaryBitWordIncrementMachine (incrementTallies address++none::T))
    (haltList steinerUnaryBitWordIncrementMachine O) (3*(incrementTallies address++none::T).length+1)
  rw [incrementCellInit,incrementCellHalt]
  apply incrementCellWithin (incrementCellThen (incrementCellThen load scan) returnTable)
  change address+1+(2*T.length+address+2)+(O.length+1) ≤ _
  simp only [List.length_append,List.length_replicate,List.length_cons]
  omega

/-- One linear transition bound covers present, missing, empty, and overflowing words. -/
noncomputable def steinerUnaryBitWordIncrementMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ => encodeSteinerUnaryBitWordLookup input.1 input.2)
      id (fun input => steinerUnaryBitWordIncrementAnswer input.1 input.2) where
  tm := steinerUnaryBitWordIncrementMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 1
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryBitWordIncrementMachine_run input.1 input.2

end OnlineReachabilityPreservers
