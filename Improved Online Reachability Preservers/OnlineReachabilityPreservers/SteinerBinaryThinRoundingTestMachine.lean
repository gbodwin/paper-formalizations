import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerBinaryShiftRightMachine

/-! One native thin rounding decision without expanding the shifted factor. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The original factor precedes the native binary shift's exponent and sample. -/
def encodeSteinerBinaryThinRoundingTest (sample factor load : List Bool) : List (Option Bool) :=
  factor.map some++none::encodeSteinerBinaryShiftRight load sample

/-- Return the same one-bit decision as the original metered rounding test. -/
def steinerBinaryThinRoundingTestAnswer (sample factor load : List Bool) : List (Option Bool) :=
  [some (thinThresholdTestWithBinaryWork sample factor load).1]

/-- The bit encodes the reference strict rounding inequality. -/
theorem steinerBinaryThinRoundingTestAnswer_spec (sample factor load : List Bool) :
    steinerBinaryThinRoundingTestAnswer sample factor load =
      [some (decide (binaryWordValue sample < binaryWordValue factor*2^(binaryWordValue load)))] := by
  rw [steinerBinaryThinRoundingTestAnswer,(thinThresholdTestWithBinaryWork_spec sample factor load).1]

private abbrev ThinRoundingSymbol := Option Bool
private abbrev ThinRoundingShift := steinerBinaryShiftRightMachine
private abbrev ThinRoundingCompare := steinerBinaryComparisonMachine
private instance : Fintype ThinRoundingShift.Λ := ThinRoundingShift.ΛFin
private instance : Fintype ThinRoundingShift.σ := ThinRoundingShift.σFin
private instance : Fintype ThinRoundingCompare.Λ := ThinRoundingCompare.ΛFin
private instance : Fintype ThinRoundingCompare.σ := ThinRoundingCompare.σFin

private inductive ThinRoundingMove where
  | feedFactor | parkShifted | feedShifted
  deriving DecidableEq

private instance : Fintype ThinRoundingMove where
  elems := {.feedFactor,.parkShifted,.feedShifted}
  complete := by intro part; cases part <;> simp

private inductive ThinRoundingLabel where
  | factor | move (part : ThinRoundingMove) | delimiter | keepLess
  | shift (label : ThinRoundingShift.Λ) | compare (label : ThinRoundingCompare.Λ)
  deriving Fintype

private inductive ThinRoundingPort where
  | live | shifted | factor
  deriving DecidableEq

private def thinRoundingSlot : ThinRoundingPort → Fin 9
  | .live => 0
  | .shifted => 6
  | .factor => 8

private abbrev ThinRoundingRegister := Option ThinRoundingSymbol × ThinRoundingShift.σ × ThinRoundingCompare.σ
private abbrev ThinRoundingCode := StackMachineTag.Program (Fin 9) ThinRoundingSymbol ThinRoundingLabel ThinRoundingRegister

private def thinRoundingInitial : ThinRoundingRegister := (none,ThinRoundingShift.initialState,ThinRoundingCompare.initialState)
private def thinRoundingNext (label : ThinRoundingLabel) : ThinRoundingCode := load (fun _ => thinRoundingInitial) (goto fun _ => label)
private def thinRoundingStop : ThinRoundingCode := load (fun _ => thinRoundingInitial) halt
private def thinRoundingPop (port : ThinRoundingPort) (rest : ThinRoundingCode) : ThinRoundingCode :=
  pop (thinRoundingSlot port) (fun _ symbol => (symbol,ThinRoundingShift.initialState,ThinRoundingCompare.initialState)) rest
private def thinRoundingKeep (ports : List ThinRoundingPort) (rest : ThinRoundingCode) : ThinRoundingCode :=
  ports.foldr (fun port code => push (thinRoundingSlot port) (fun r => r.1.getD none) code) rest

private def thinRoundingShiftStart : ThinRoundingLabel := .shift ThinRoundingShift.main
private def thinRoundingCompareStart : ThinRoundingLabel := .compare ThinRoundingCompare.main

private def thinRoundingSource : ThinRoundingMove → ThinRoundingPort
  | .feedFactor | .feedShifted => .factor
  | .parkShifted => .shifted

private def thinRoundingDestination : ThinRoundingMove → List ThinRoundingPort
  | .feedFactor | .feedShifted => [.live]
  | .parkShifted => [.factor]

private def thinRoundingAfter : ThinRoundingMove → Option ThinRoundingLabel
  | .feedFactor => some .delimiter
  | .parkShifted => some (.move .feedShifted)
  | .feedShifted => some thinRoundingCompareStart

private def thinRoundingShiftTag :
    StackMachineTag ThinRoundingSymbol ThinRoundingSymbol ThinRoundingShift.Λ ThinRoundingLabel
      ThinRoundingShift.σ ThinRoundingRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinRoundingCompare.initialState)
  readRegister r := r.2.1
  writeLabel := .shift
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRoundingCompareTag :
    StackMachineTag ThinRoundingSymbol ThinRoundingSymbol ThinRoundingCompare.Λ ThinRoundingLabel
      ThinRoundingCompare.σ ThinRoundingRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinRoundingShift.initialState,r)
  readRegister r := r.2.2
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinRoundingSlots {k : ℕ} (fits : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def thinRoundingShiftSlots : Fin 8 ↪ Fin 9 := thinRoundingSlots (by decide)
private def thinRoundingCompareSlots : Fin 3 ↪ Fin 9 := thinRoundingSlots (by decide)

private def thinRoundingShiftCode : ThinRoundingLabel →
    StackMachineTag.Program (Fin 8) ThinRoundingSymbol ThinRoundingLabel ThinRoundingRegister
  | .shift label => thinRoundingShiftTag.returningStatement (.move .feedFactor) (ThinRoundingShift.m label)
  | _ => halt

private def thinRoundingCompareCode : ThinRoundingLabel →
    StackMachineTag.Program (Fin 3) ThinRoundingSymbol ThinRoundingLabel ThinRoundingRegister
  | .compare label => thinRoundingCompareTag.returningStatement .keepLess (ThinRoundingCompare.m label)
  | _ => halt

private def thinRoundingProgram : ThinRoundingLabel → ThinRoundingCode
  | .factor => thinRoundingPop .live <|
      branch (fun r => decide (r.1 = some none)) (thinRoundingNext thinRoundingShiftStart)
        (thinRoundingKeep [.factor] (thinRoundingNext .factor))
  | .move part => thinRoundingPop (thinRoundingSource part) <|
      branch (fun r => r.1.isSome)
        (thinRoundingKeep (thinRoundingDestination part) (thinRoundingNext (.move part)))
        ((thinRoundingAfter part).elim thinRoundingStop thinRoundingNext)
  | .delimiter => push (thinRoundingSlot .live) (fun _ => none) (thinRoundingNext (.move .parkShifted))
  | .keepLess => thinRoundingPop .live <|
      pop (thinRoundingSlot .live) (fun r _ => r) (thinRoundingKeep [.live] thinRoundingStop)
  | .shift label => StackIndexEmbedding.statement thinRoundingShiftSlots (thinRoundingShiftCode (.shift label))
  | .compare label => StackIndexEmbedding.statement thinRoundingCompareSlots (thinRoundingCompareCode (.compare label))

/-- Run the exact bounded shift and numeric comparison and keep its strict inequality flag. -/
abbrev steinerBinaryThinRoundingTestMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := ThinRoundingSymbol
  Λ := ThinRoundingLabel
  main := .factor
  σ := ThinRoundingRegister
  initialState := thinRoundingInitial
  m := thinRoundingProgram

@[ext]
private structure ThinRoundingWords where
  live : List ThinRoundingSymbol := []
  shifted : List ThinRoundingSymbol := []
  factor : List ThinRoundingSymbol := []

private def thinRoundingGet (words : ThinRoundingWords) : ThinRoundingPort → List ThinRoundingSymbol
  | .live => words.live
  | .shifted => words.shifted
  | .factor => words.factor

private def thinRoundingPut (words : ThinRoundingWords) (port : ThinRoundingPort)
    (word : List ThinRoundingSymbol) : ThinRoundingWords :=
  match port with
  | .live => {words with live := word}
  | .shifted => {words with shifted := word}
  | .factor => {words with factor := word}

private def thinRoundingTapes (words : ThinRoundingWords) (i : Fin 9) : List ThinRoundingSymbol :=
  if i = 0 then words.live else if i = 6 then words.shifted else if i = 8 then words.factor else []

private def thinRoundingCfg (label : Option ThinRoundingLabel) (words : ThinRoundingWords) : steinerBinaryThinRoundingTestMachine.Cfg :=
  ⟨label,thinRoundingInitial,thinRoundingTapes words⟩

private abbrev ThinRoundingRun (a b : steinerBinaryThinRoundingTestMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryThinRoundingTestMachine.step a (some b) time

private def thinRoundingOne {a b : steinerBinaryThinRoundingTestMachine.Cfg}
    (step : steinerBinaryThinRoundingTestMachine.step a = some b) : ThinRoundingRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinRoundingThen {a b c : steinerBinaryThinRoundingTestMachine.Cfg} {x y : ℕ}
    (first : ThinRoundingRun a b x) (second : ThinRoundingRun b c y) : ThinRoundingRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinRoundingWithin {a b : steinerBinaryThinRoundingTestMachine.Cfg} {x y : ℕ}
    (run : ThinRoundingRun a b x) (fits : x ≤ y) : ThinRoundingRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinRoundingTapeRead (words : ThinRoundingWords) (port : ThinRoundingPort) :
    thinRoundingTapes words (thinRoundingSlot port) = thinRoundingGet words port := by
  cases port <;> rfl

private theorem thinRoundingTapeWrite (words : ThinRoundingWords) (port : ThinRoundingPort) (data : List ThinRoundingSymbol) :
    Function.update (thinRoundingTapes words) (thinRoundingSlot port) data =
      thinRoundingTapes (thinRoundingPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinRoundingGetPut (words : ThinRoundingWords) (port read : ThinRoundingPort) (data : List ThinRoundingSymbol) :
    thinRoundingGet (thinRoundingPut words port data) read = if read = port then data else thinRoundingGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinRoundingPutPut (words : ThinRoundingWords) (port : ThinRoundingPort)
    (first second : List ThinRoundingSymbol) :
    thinRoundingPut (thinRoundingPut words port first) port second = thinRoundingPut words port second := by
  cases port <;> rfl

private theorem thinRoundingWordsEq {a b : ThinRoundingWords} (equal : ∀ port, thinRoundingGet a port = thinRoundingGet b port) :
    a = b :=
  ThinRoundingWords.ext
    (equal .live) (equal .shifted) (equal .factor)

private def thinRoundingPrepend (ports : List ThinRoundingPort) (data : List ThinRoundingSymbol)
    (words : ThinRoundingWords) : ThinRoundingWords :=
  ports.foldl (fun ws port => thinRoundingPut ws port (data++thinRoundingGet ws port)) words

private theorem thinRoundingPrependRead (ports : List ThinRoundingPort) (unique : ports.Nodup)
    (data : List ThinRoundingSymbol) (words : ThinRoundingWords) (port : ThinRoundingPort) :
    thinRoundingGet (thinRoundingPrepend ports data words) port =
      if port ∈ ports then data++thinRoundingGet words port else thinRoundingGet words port := by
  induction ports generalizing words with
  | nil => simp [thinRoundingPrepend]
  | cons first rest ih =>
    let next := thinRoundingPut words first (data++thinRoundingGet words first)
    have separate := List.nodup_cons.mp unique
    change thinRoundingGet (thinRoundingPrepend rest data next) port =
      if port ∈ first::rest then data++thinRoundingGet words port else thinRoundingGet words port
    rw [ih separate.2,thinRoundingGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinRoundingPrependEmpty (ports : List ThinRoundingPort) (unique : ports.Nodup) (words : ThinRoundingWords) :
    thinRoundingPrepend ports [] words = words := by
  apply thinRoundingWordsEq
  intro port
  simp only [thinRoundingPrependRead ports unique,List.nil_append,ite_self]

private theorem thinRoundingPrependAppend (ports : List ThinRoundingPort) (unique : ports.Nodup)
    (first second : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    thinRoundingPrepend ports first (thinRoundingPrepend ports second words) = thinRoundingPrepend ports (first++second) words := by
  apply thinRoundingWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinRoundingPrependRead ports unique,present,List.append_assoc]

private theorem thinRoundingPrependWrite (ports : List ThinRoundingPort) (unique : ports.Nodup)
    (part : ThinRoundingPort) (apart : part ∉ ports) (prefixWord data : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    thinRoundingPrepend ports prefixWord (thinRoundingPut words part data) =
      thinRoundingPut (thinRoundingPrepend ports prefixWord words) part data := by
  apply thinRoundingWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinRoundingPrependRead ports unique,thinRoundingGetPut,apart]
  · simp [thinRoundingPrependRead ports unique,thinRoundingGetPut,same]

private theorem thinRoundingKeepStepAux (ports : List ThinRoundingPort) (symbol : ThinRoundingSymbol)
    (rest : ThinRoundingCode) (words : ThinRoundingWords) :
    TM2.stepAux (thinRoundingKeep ports rest)
        (some symbol,ThinRoundingShift.initialState,ThinRoundingCompare.initialState)
        (thinRoundingTapes words) =
      TM2.stepAux rest
        (some symbol,ThinRoundingShift.initialState,ThinRoundingCompare.initialState)
        (thinRoundingTapes (thinRoundingPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinRoundingKeep ports rest) _ (Function.update (thinRoundingTapes words) (thinRoundingSlot port)
        (symbol::thinRoundingTapes words (thinRoundingSlot port))) = _
    rw [thinRoundingTapeRead,thinRoundingTapeWrite]
    exact ih _

private theorem thinRoundingMoveUnique (part : ThinRoundingMove) : (thinRoundingDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinRoundingMoveApart (part : ThinRoundingMove) : thinRoundingSource part ∉ thinRoundingDestination part := by
  cases part <;> decide +revert

private theorem thinRoundingMoveOne (part : ThinRoundingMove) (symbol : ThinRoundingSymbol) (tail : List ThinRoundingSymbol)
    (words : ThinRoundingWords) :
    steinerBinaryThinRoundingTestMachine.step
      (thinRoundingCfg (some (.move part)) (thinRoundingPut words (thinRoundingSource part) (symbol::tail))) =
      some (thinRoundingCfg (some (.move part))
        (thinRoundingPut (thinRoundingPrepend (thinRoundingDestination part) [symbol] words) (thinRoundingSource part) tail)) := by
  change some (TM2.stepAux (thinRoundingProgram (.move part)) thinRoundingInitial
    (thinRoundingTapes (thinRoundingPut words (thinRoundingSource part) (symbol::tail)))) = _
  simp only [thinRoundingProgram,thinRoundingPop,TM2.stepAux,thinRoundingTapeRead,thinRoundingGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinRoundingTapeWrite,thinRoundingPutPut]
  rw [thinRoundingKeepStepAux,thinRoundingPrependWrite _ (thinRoundingMoveUnique part) _ (thinRoundingMoveApart part)]
  rfl

private theorem thinRoundingMoveLast (part : ThinRoundingMove) (words : ThinRoundingWords) :
    steinerBinaryThinRoundingTestMachine.step
      (thinRoundingCfg (some (.move part)) (thinRoundingPut words (thinRoundingSource part) [])) =
      some (thinRoundingCfg (thinRoundingAfter part) (thinRoundingPut words (thinRoundingSource part) [])) := by
  change some (TM2.stepAux (thinRoundingProgram (.move part)) thinRoundingInitial
    (thinRoundingTapes (thinRoundingPut words (thinRoundingSource part) []))) = _
  simp only [thinRoundingProgram,thinRoundingPop,TM2.stepAux,thinRoundingTapeRead,thinRoundingGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinRoundingTapeWrite,thinRoundingPutPut]
  cases thinRoundingAfter part <;> rfl

private def thinRoundingMove (part : ThinRoundingMove) (word : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    ThinRoundingRun (thinRoundingCfg (some (.move part)) (thinRoundingPut words (thinRoundingSource part) word))
      (thinRoundingCfg (thinRoundingAfter part) (thinRoundingPut
        (thinRoundingPrepend (thinRoundingDestination part) word.reverse words) (thinRoundingSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinRoundingPrependEmpty _ (thinRoundingMoveUnique part)]
    exact thinRoundingOne (thinRoundingMoveLast part words)
  | cons symbol word ih =>
    have first := thinRoundingOne (thinRoundingMoveOne part symbol word words)
    have all := thinRoundingThen first (ih (thinRoundingPrepend (thinRoundingDestination part) [symbol] words))
    rw [thinRoundingPrependAppend _ (thinRoundingMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinRoundingInit (word : List ThinRoundingSymbol) :
    initList steinerBinaryThinRoundingTestMachine word = thinRoundingCfg (some .factor) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List ThinRoundingSymbol =>
    (⟨some .factor,thinRoundingInitial,stk⟩ : steinerBinaryThinRoundingTestMachine.Cfg))
  funext i
  simp [steinerBinaryThinRoundingTestMachine,thinRoundingTapes]

private theorem thinRoundingHalt (word : List ThinRoundingSymbol) :
    haltList steinerBinaryThinRoundingTestMachine word = thinRoundingCfg none {live := word} := by
  apply congrArg (fun stk : Fin 9 → List ThinRoundingSymbol =>
    (⟨none,thinRoundingInitial,stk⟩ : steinerBinaryThinRoundingTestMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinRoundingDigit (bit : Bool) (tail : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    steinerBinaryThinRoundingTestMachine.step (thinRoundingCfg (some .factor) {words with live := some bit::tail}) =
      some (thinRoundingCfg (some .factor) {words with live := tail,factor := some bit::words.factor}) := by
  let updated := Function.update (thinRoundingTapes {words with live := some bit::tail}) (thinRoundingSlot .live) tail
  change some (⟨some .factor,thinRoundingInitial,Function.update updated (thinRoundingSlot .factor)
    (some bit::updated (thinRoundingSlot .factor))⟩ : steinerBinaryThinRoundingTestMachine.Cfg) = _
  dsimp only [updated]
  rw [thinRoundingTapeWrite,thinRoundingTapeRead,thinRoundingTapeWrite]
  rfl

private theorem thinRoundingEndFactor (tail : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    steinerBinaryThinRoundingTestMachine.step (thinRoundingCfg (some .factor) {words with live := none::tail}) =
      some (thinRoundingCfg (some (thinRoundingShiftStart)) {words with live := tail}) := by
  change some (⟨some (thinRoundingShiftStart),thinRoundingInitial,
    Function.update (thinRoundingTapes {words with live := none::tail}) (thinRoundingSlot .live) tail⟩ :
    steinerBinaryThinRoundingTestMachine.Cfg) = _
  rw [thinRoundingTapeWrite]
  rfl

private def thinRoundingReadFactor (factor : List Bool) (tail : List ThinRoundingSymbol) (words : ThinRoundingWords) :
    ThinRoundingRun (thinRoundingCfg (some .factor) {words with live := factor.map some++none::tail})
      (thinRoundingCfg (some (thinRoundingShiftStart)) {words with live := tail,factor := (factor.map some).reverse++words.factor}) (factor.length+1) := by
  induction factor generalizing words with
  | nil => exact thinRoundingOne (thinRoundingEndFactor tail words)
  | cons bit rest ih =>
    have first := thinRoundingOne (thinRoundingDigit bit (rest.map some++none::tail) words)
    have later := ih {words with factor := some bit::words.factor}
    have run := thinRoundingThen first later
    simp only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    apply thinRoundingWithin run
    omega

private def thinRoundingHeld (factor : List ThinRoundingSymbol) : ThinRoundingWords :=
  {factor := factor.reverse}

private noncomputable def thinRoundingMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag ThinRoundingSymbol ThinRoundingSymbol L ThinRoundingLabel R ThinRoundingRegister)
    (returnTo : ThinRoundingLabel) (held : ThinRoundingWords) (c : Turing.TM2.Cfg (fun _ : Fin k => ThinRoundingSymbol) L R) :
    steinerBinaryThinRoundingTestMachine.Cfg :=
  StackIndexEmbedding.configuration slot (thinRoundingTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def thinRoundingMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag ThinRoundingSymbol ThinRoundingSymbol L ThinRoundingLabel R ThinRoundingRegister)
    (returnTo : ThinRoundingLabel) (held : ThinRoundingWords)
    (base : L → StackMachineTag.Program (Fin k) ThinRoundingSymbol L R)
    (code : ThinRoundingLabel → StackMachineTag.Program (Fin k) ThinRoundingSymbol ThinRoundingLabel ThinRoundingRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, thinRoundingProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => ThinRoundingSymbol) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ThinRoundingRun (thinRoundingMounted slot tag returnTo held a) (thinRoundingMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => ThinRoundingSymbol) L R} (step : TM2.step base c = some d) :
      steinerBinaryThinRoundingTestMachine.step (thinRoundingMounted slot tag returnTo held c) = some (thinRoundingMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (thinRoundingTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (thinRoundingMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinRoundingHeldBelow (factor : List ThinRoundingSymbol) (i : Fin 9) (below : i.val < 8) :
    thinRoundingTapes (thinRoundingHeld factor) i = [] := by
  have apart (j : Fin 9) (above : 8 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinRoundingTapes,thinRoundingHeld,apart 8 (by decide)]

private theorem thinRoundingBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 8)
    (tag : StackMachineTag ThinRoundingSymbol ThinRoundingSymbol L ThinRoundingLabel R ThinRoundingRegister) (write : tag.writeSymbol = id)
    (returnTo label : ThinRoundingLabel) (factor : List ThinRoundingSymbol)
    (port : Fin k) (hostPort : ThinRoundingPort) (portEq : slot port = thinRoundingSlot hostPort)
    (word : List ThinRoundingSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => ThinRoundingSymbol) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = thinRoundingInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    thinRoundingMounted slot tag returnTo (thinRoundingHeld factor) c =
      thinRoundingCfg (some label) (thinRoundingPut (thinRoundingHeld factor) hostPort word) := by
  let held := thinRoundingHeld factor
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (thinRoundingTapes held) =
      Function.update (thinRoundingTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),thinRoundingHeldBelow factor _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (thinRoundingTapes held)⟩ :
    steinerBinaryThinRoundingTestMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,thinRoundingTapeWrite]
  rfl

private def thinRoundingPrepare (factor : List Bool) (shiftInput : List ThinRoundingSymbol) :
    ThinRoundingRun (initList steinerBinaryThinRoundingTestMachine (factor.map some++none::shiftInput))
      (thinRoundingCfg (some thinRoundingShiftStart) {thinRoundingHeld (factor.map some) with live := shiftInput})
      (factor.length+1) := by
  rw [thinRoundingInit]
  simpa only [List.append_nil,thinRoundingHeld] using thinRoundingReadFactor factor shiftInput {}

private noncomputable def thinRoundingRunShift (factor : List ThinRoundingSymbol)
    {input output : List ThinRoundingSymbol} {time : ℕ}
    (run : TM2OutputsInTime ThinRoundingShift input (some output) time) :
    ThinRoundingRun (thinRoundingCfg (some thinRoundingShiftStart) {thinRoundingHeld factor with live := input})
      (thinRoundingCfg (some (.move .feedFactor)) {thinRoundingHeld factor with shifted := output}) time := by
  let returnTo : ThinRoundingLabel := .move .feedFactor
  have below (i : Fin 8) : (thinRoundingShiftSlots i).val < 8 := i.isLt
  have first := thinRoundingBoundary thinRoundingShiftSlots below thinRoundingShiftTag rfl returnTo thinRoundingShiftStart
    factor 0 .live rfl input (initList ThinRoundingShift input) rfl rfl (fun _ => rfl)
  have last := thinRoundingBoundary thinRoundingShiftSlots below thinRoundingShiftTag rfl returnTo returnTo
    factor 6 .shifted rfl output (haltList ThinRoundingShift output) rfl rfl (fun _ => rfl)
  have lifted := thinRoundingMountRun thinRoundingShiftSlots thinRoundingShiftTag returnTo (thinRoundingHeld factor)
    ThinRoundingShift.m thinRoundingShiftCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem thinRoundingDelimiterStep (words : ThinRoundingWords) :
    steinerBinaryThinRoundingTestMachine.step (thinRoundingCfg (some .delimiter) words) =
      some (thinRoundingCfg (some (.move .parkShifted)) {words with live := none::words.live}) := by
  change some (⟨some (.move .parkShifted),thinRoundingInitial,
    Function.update (thinRoundingTapes words) (thinRoundingSlot .live) (none::words.live)⟩ :
    steinerBinaryThinRoundingTestMachine.Cfg) = _
  rw [thinRoundingTapeWrite]
  rfl

private def thinRoundingFeedCompare (factor quotient : List ThinRoundingSymbol) :
    ThinRoundingRun (thinRoundingCfg (some (.move .feedFactor)) {thinRoundingHeld factor with shifted := quotient})
      (thinRoundingCfg (some thinRoundingCompareStart) {live := quotient++none::factor})
      (factor.length+2*quotient.length+4) := by
  have feedFactor := thinRoundingMove .feedFactor factor.reverse {shifted := quotient}
  have mark := thinRoundingOne (thinRoundingDelimiterStep {live := factor,shifted := quotient})
  have park := thinRoundingMove .parkShifted quotient {live := none::factor}
  have send := thinRoundingMove .feedShifted quotient.reverse {live := none::factor}
  simp only [thinRoundingSource,thinRoundingDestination,thinRoundingAfter,thinRoundingPut,thinRoundingGet,thinRoundingPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at feedFactor park send
  apply thinRoundingWithin (thinRoundingThen (thinRoundingThen (thinRoundingThen feedFactor mark) park) send)
  omega

private theorem thinRoundingKeepLessStep (less equal : Bool) :
    steinerBinaryThinRoundingTestMachine.step (thinRoundingCfg (some .keepLess) {live := [some less,some equal]}) =
      some (haltList steinerBinaryThinRoundingTestMachine [some less]) := by
  rw [thinRoundingHalt]
  let ts := thinRoundingTapes {live := [some less,some equal]}
  let p := thinRoundingSlot .live
  change some (⟨none,thinRoundingInitial,Function.update (Function.update (Function.update ts p [some equal]) p []) p [some less]⟩ :
    steinerBinaryThinRoundingTestMachine.Cfg) = _
  dsimp only [ts,p]
  rw [thinRoundingTapeWrite,thinRoundingTapeWrite,thinRoundingTapeWrite]
  rfl

private noncomputable def thinRoundingRunCompare {input : List ThinRoundingSymbol} {less equal : Bool} {time : ℕ}
    (run : TM2OutputsInTime ThinRoundingCompare input (some [some less,some equal]) time) :
    ThinRoundingRun (thinRoundingCfg (some thinRoundingCompareStart) {live := input})
      (haltList steinerBinaryThinRoundingTestMachine [some less]) (time+1) := by
  have below (i : Fin 3) : (thinRoundingCompareSlots i).val < 8 := i.isLt.trans_le (by decide)
  have first := thinRoundingBoundary thinRoundingCompareSlots below thinRoundingCompareTag rfl .keepLess thinRoundingCompareStart
    [] 0 .live rfl input (initList ThinRoundingCompare input) rfl rfl (fun _ => rfl)
  have last := thinRoundingBoundary thinRoundingCompareSlots below thinRoundingCompareTag rfl .keepLess .keepLess
    [] 0 .live rfl [some less,some equal] (haltList ThinRoundingCompare [some less,some equal]) rfl rfl (fun _ => rfl)
  have lifted := thinRoundingMountRun thinRoundingCompareSlots thinRoundingCompareTag .keepLess (thinRoundingHeld [])
    ThinRoundingCompare.m thinRoundingCompareCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact thinRoundingThen lifted (thinRoundingOne (thinRoundingKeepLessStep less equal))

private theorem thinRoundingEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- Both the shift and the comparison are bounded using the supplied bit lengths. -/
noncomputable def steinerBinaryThinRoundingTestTime (size : ℕ) : ℕ :=
  steinerBinaryShiftRightMachine_polytime.time.eval size+5*size+9

/-- The native threshold is exact, even if the binary exponent is much larger than the sample width. -/
noncomputable def steinerBinaryThinRoundingTestMachine_run (sample factor load : List Bool) :
    let input := encodeSteinerBinaryThinRoundingTest sample factor load
    TM2OutputsInTime steinerBinaryThinRoundingTestMachine input (some (steinerBinaryThinRoundingTestAnswer sample factor load))
      (steinerBinaryThinRoundingTestTime input.length) := by
  let I := encodeSteinerBinaryThinRoundingTest sample factor load
  let X := I.length
  let F := factor.map some
  let S := encodeSteinerBinaryShiftRight load sample
  let Q := (binaryShiftRightWithWork load sample).1
  let p := steinerBinaryShiftRightMachine_polytime.time
  have size : X = factor.length+load.length+sample.length+2 := by
    change (F++none::(load.map some++none::sample.map some)).length = _
    simp only [F,List.length_append,List.length_cons,List.length_map]
    omega
  have shiftSize : S.length = load.length+sample.length+1 := by
    change (load.map some++none::sample.map some).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have shiftFits : S.length ≤ X := by omega
  have shiftTime := thinRoundingEvalMono p shiftFits
  change p.eval S.length ≤ p.eval X at shiftTime
  have shorter : Q.length ≤ sample.length := (binaryShiftRightWithWork_spec load sample).2.1
  have prepare := thinRoundingPrepare factor S
  have shifted := steinerBinaryShiftRightMachine_polytime.outputsFun (load,sample)
  change TM2OutputsInTime ThinRoundingShift (S.map id)
    (some ((steinerBinaryShiftRightAnswer load sample).map id)) (p.eval S.length) at shifted
  simp only [List.map_id,steinerBinaryShiftRightAnswer_binary] at shifted
  have first := thinRoundingRunShift F shifted
  have feed := thinRoundingFeedCompare F (Q.map some)
  have compare := steinerBinaryComparisonMachine_run (Q,factor)
  change TM2OutputsInTime ThinRoundingCompare (Q.map some++none::F)
    (some [some (binaryLessWithWork Q factor false).1,some (binaryEqualWithWork Q factor).1])
    (3*Q.length+factor.length+3) at compare
  have finish := thinRoundingRunCompare compare
  change TM2OutputsInTime steinerBinaryThinRoundingTestMachine I
    (some [some (binaryLessWithWork Q factor false).1]) (steinerBinaryThinRoundingTestTime X)
  apply thinRoundingWithin (thinRoundingThen (thinRoundingThen (thinRoundingThen prepare first) feed) finish)
  simp only [F,List.length_map,steinerBinaryThinRoundingTestTime]
  change factor.length+1+p.eval S.length+(factor.length+2*Q.length+4)+(3*Q.length+factor.length+3+1) ≤
    p.eval X+5*X+9
  omega

/-- One uniform polynomial bounds the complete rounding comparison. -/
noncomputable def steinerBinaryThinRoundingTestMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List Bool × List Bool × List Bool => encodeSteinerBinaryThinRoundingTest input.1 input.2.1 input.2.2)
      id (fun input => steinerBinaryThinRoundingTestAnswer input.1 input.2.1 input.2.2) where
  tm := steinerBinaryThinRoundingTestMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerBinaryShiftRightMachine_polytime.time+Polynomial.C 5*Polynomial.X+Polynomial.C 9
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerBinaryThinRoundingTestTime] using steinerBinaryThinRoundingTestMachine_run input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
