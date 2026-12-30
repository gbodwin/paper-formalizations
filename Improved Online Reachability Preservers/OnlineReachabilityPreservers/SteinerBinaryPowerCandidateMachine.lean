import OnlineReachabilityPreservers.SteinerBinaryClippedPowerWork
import OnlineReachabilityPreservers.SteinerBinarySignedShiftMachine
import OnlineReachabilityPreservers.SteinerStackFrame

/-! Emit a one-hot power only when its high bit fits the supplied width. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PowerCandidateChild := steinerBinarySignedShiftMachine
private instance : Fintype PowerCandidateChild.Λ := PowerCandidateChild.ΛFin
private instance : Fintype PowerCandidateChild.σ := PowerCandidateChild.σFin

/-- The signed shift's zero case stops the bounded exponent scan. -/
private theorem powerCandidateDecrement (word : List Bool) :
    steinerBinarySignedShiftAnswer ⟨false,word⟩ false =
      if binaryWordValue word = 0 then [some true,some true]
      else some false::(binaryDecrementWithWork word).1.map some := by
  have value := (binaryZeroWithWork_spec word).1
  change (binaryZeroWithWork word).1 = decide (binaryWordValue word = 0) at value
  rw [steinerBinarySignedShiftAnswer,shiftBinaryFlowWithWork]
  simp only [Bool.not_false,Bool.false_eq_true,ite_false,value]
  by_cases zero : binaryWordValue word = 0 <;>
    simp only [zero,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,encodeSteinerBinarySignedShiftWord,
      List.map_singleton]

/-- The exponent digits precede a delimiter and one symbol per available bit position. -/
def encodeSteinerBinaryPowerCandidate (exponent witness : List Bool) : List (Option Bool) :=
  exponent.map some++none::witness.map some

private inductive PowerCandidateMove where
  | archiveWidth | restoreExponent | dropExponent (found : Bool) | dropWidth (found : Bool) | finish (found : Bool)
  deriving DecidableEq, Fintype

private inductive PowerCandidateLabel where
  | exponent | move (part : PowerCandidateMove) | tick | inspect | child (label : PowerCandidateChild.Λ)
  deriving Fintype

private inductive PowerCandidatePort where
  | live | width | savedExponent | zeros
  deriving DecidableEq

private def powerCandidateSlot : PowerCandidatePort → Fin 5
  | .live => 0
  | .width => 2
  | .savedExponent => 3
  | .zeros => 4

private abbrev PowerCandidateRegister := Option (Option Bool) × PowerCandidateChild.σ
private abbrev PowerCandidateCode := StackMachineTag.Program (Fin 5) (Option Bool) PowerCandidateLabel PowerCandidateRegister

private def powerCandidateInitial : PowerCandidateRegister := (none,PowerCandidateChild.initialState)
private def powerCandidateNext (label : PowerCandidateLabel) : PowerCandidateCode :=
  load (fun _ => powerCandidateInitial) (goto fun _ => label)
private def powerCandidateStop : PowerCandidateCode := load (fun _ => powerCandidateInitial) halt
private def powerCandidatePop (port : PowerCandidatePort) (rest : PowerCandidateCode) : PowerCandidateCode :=
  pop (powerCandidateSlot port) (fun _ word => (word,PowerCandidateChild.initialState)) rest

private def powerCandidateKeep (ports : List PowerCandidatePort) (rest : PowerCandidateCode) : PowerCandidateCode :=
  ports.foldr (fun port code => push (powerCandidateSlot port) (fun r => r.1.getD none) code) rest

private def powerCandidateChildStart : PowerCandidateLabel := .child PowerCandidateChild.main

private def powerCandidateMoveFrom : PowerCandidateMove → PowerCandidatePort
  | .archiveWidth | .dropExponent _ => .live
  | .restoreExponent => .savedExponent
  | .dropWidth _ => .width
  | .finish _ => .zeros

private def powerCandidateMoveTo : PowerCandidateMove → List PowerCandidatePort
  | .archiveWidth => [.width]
  | .restoreExponent | .finish true => [.live]
  | _ => []

private def powerCandidateMoveNext : PowerCandidateMove → Option PowerCandidateLabel
  | .archiveWidth => some (.move .restoreExponent)
  | .restoreExponent => some .tick
  | .dropExponent found => some (.move (.dropWidth found))
  | .dropWidth found => some (.move (.finish found))
  | .finish _ => none

private def powerCandidateMovePrefix : PowerCandidateMove → Option (PowerCandidatePort × Option Bool)
  | .dropWidth true => some (.live,some true)
  | .finish true => some (.live,none)
  | _ => none

private def powerCandidateMoveEnd (part : PowerCandidateMove) : PowerCandidateCode :=
  let next := (powerCandidateMoveNext part).elim powerCandidateStop powerCandidateNext
  (powerCandidateMovePrefix part).elim next (fun (port,symbol) => push (powerCandidateSlot port) (fun _ => symbol) next)

private def powerCandidateChildTag :
    StackMachineTag (Option Bool) (Option Bool) PowerCandidateChild.Λ PowerCandidateLabel
      PowerCandidateChild.σ PowerCandidateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def powerCandidateChildSlots : Fin 2 ↪ Fin 5 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) same)

private def powerCandidateChildCode : PowerCandidateLabel →
    StackMachineTag.Program (Fin 2) (Option Bool) PowerCandidateLabel PowerCandidateRegister
  | .child label => powerCandidateChildTag.returningStatement .inspect (PowerCandidateChild.m label)
  | _ => halt

private def powerCandidateProgram : PowerCandidateLabel → PowerCandidateCode
  | .exponent => powerCandidatePop .live <|
      branch (fun r => decide (r.1 = some none)) (powerCandidateNext (.move .archiveWidth))
        (powerCandidateKeep [.savedExponent] (powerCandidateNext .exponent))
  | .move part => powerCandidatePop (powerCandidateMoveFrom part) <|
      branch (fun r => r.1.isSome)
        (powerCandidateKeep (powerCandidateMoveTo part) (powerCandidateNext (.move part))) (powerCandidateMoveEnd part)
  | .tick => powerCandidatePop .width <|
      branch (fun r => r.1.isSome)
        (push (powerCandidateSlot .live) (fun _ => some false) <|
          push (powerCandidateSlot .live) (fun _ => some false) (powerCandidateNext powerCandidateChildStart))
        (powerCandidateNext (.move (.dropExponent false)))
  | .inspect => powerCandidatePop .live <|
      branch (fun r => decide (r.1 = some (some true))) (powerCandidateNext (.move (.dropExponent true)))
        (push (powerCandidateSlot .zeros) (fun _ => some false) (powerCandidateNext .tick))
  | .child label => StackIndexEmbedding.statement powerCandidateChildSlots (powerCandidateChildCode (.child label))

/-- Use one width symbol per signed decrement of the remaining exponent. -/
abbrev steinerBinaryPowerCandidateMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := Option Bool
  Λ := PowerCandidateLabel
  main := .exponent
  σ := PowerCandidateRegister
  initialState := powerCandidateInitial
  m := powerCandidateProgram

private abbrev PowerCandidateSymbol := Option Bool

@[ext]
private structure PowerCandidateWords where
  live : List PowerCandidateSymbol := []
  width : List PowerCandidateSymbol := []
  savedExponent : List PowerCandidateSymbol := []
  zeros : List PowerCandidateSymbol := []

private def powerCandidateGet (words : PowerCandidateWords) : PowerCandidatePort → List PowerCandidateSymbol
  | .live => words.live
  | .width => words.width
  | .savedExponent => words.savedExponent
  | .zeros => words.zeros

private def powerCandidatePut (words : PowerCandidateWords) (port : PowerCandidatePort) (word : List PowerCandidateSymbol) : PowerCandidateWords :=
  match port with
  | .live => {words with live := word}
  | .width => {words with width := word}
  | .savedExponent => {words with savedExponent := word}
  | .zeros => {words with zeros := word}

private def powerCandidateTapes (words : PowerCandidateWords) (i : Fin 5) : List PowerCandidateSymbol :=
  if i = 0 then words.live else if i = 2 then words.width else if i = 3 then words.savedExponent else if i = 4 then words.zeros else []

private def powerCandidateCfg (label : Option PowerCandidateLabel) (words : PowerCandidateWords) : steinerBinaryPowerCandidateMachine.Cfg :=
  ⟨label,powerCandidateInitial,powerCandidateTapes words⟩

private abbrev PowerCandidateRun (a b : steinerBinaryPowerCandidateMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryPowerCandidateMachine.step a (some b) time

private def powerCandidateOne {a b : steinerBinaryPowerCandidateMachine.Cfg}
    (step : steinerBinaryPowerCandidateMachine.step a = some b) : PowerCandidateRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def powerCandidateThen {a b c : steinerBinaryPowerCandidateMachine.Cfg} {x y : ℕ}
    (first : PowerCandidateRun a b x) (second : PowerCandidateRun b c y) : PowerCandidateRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def powerCandidateWithin {a b : steinerBinaryPowerCandidateMachine.Cfg} {x y : ℕ}
    (run : PowerCandidateRun a b x) (fits : x ≤ y) : PowerCandidateRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem powerCandidateRead (words : PowerCandidateWords) (port : PowerCandidatePort) :
    powerCandidateTapes words (powerCandidateSlot port) = powerCandidateGet words port := by
  cases port <;> rfl

private theorem powerCandidateWrite (words : PowerCandidateWords) (port : PowerCandidatePort) (data : List PowerCandidateSymbol) :
    Function.update (powerCandidateTapes words) (powerCandidateSlot port) data =
      powerCandidateTapes (powerCandidatePut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem powerCandidateGetPut (words : PowerCandidateWords) (port read : PowerCandidatePort) (data : List PowerCandidateSymbol) :
    powerCandidateGet (powerCandidatePut words port data) read = if read = port then data else powerCandidateGet words read := by
  cases port <;> cases read <;> rfl

private theorem powerCandidatePutPut (words : PowerCandidateWords) (port : PowerCandidatePort)
    (first second : List PowerCandidateSymbol) :
    powerCandidatePut (powerCandidatePut words port first) port second = powerCandidatePut words port second := by
  cases port <;> rfl

private theorem powerCandidateWordsEq {a b : PowerCandidateWords} (equal : ∀ port, powerCandidateGet a port = powerCandidateGet b port) :
    a = b :=
  PowerCandidateWords.ext (equal .live) (equal .width) (equal .savedExponent) (equal .zeros)

private def powerCandidatePrepend (ports : List PowerCandidatePort) (data : List PowerCandidateSymbol)
    (words : PowerCandidateWords) : PowerCandidateWords :=
  ports.foldl (fun ws port => powerCandidatePut ws port (data++powerCandidateGet ws port)) words

private theorem powerCandidatePrependRead (ports : List PowerCandidatePort) (unique : ports.Nodup)
    (data : List PowerCandidateSymbol) (words : PowerCandidateWords) (port : PowerCandidatePort) :
    powerCandidateGet (powerCandidatePrepend ports data words) port =
      if port ∈ ports then data++powerCandidateGet words port else powerCandidateGet words port := by
  induction ports generalizing words with
  | nil => simp [powerCandidatePrepend]
  | cons headPort rest ih =>
    let next := powerCandidatePut words headPort (data++powerCandidateGet words headPort)
    have separate := List.nodup_cons.mp unique
    change powerCandidateGet (powerCandidatePrepend rest data next) port =
      if port ∈ headPort::rest then data++powerCandidateGet words port else powerCandidateGet words port
    rw [ih separate.2,powerCandidateGetPut]
    by_cases same : port = headPort
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem powerCandidatePrependEmpty (ports : List PowerCandidatePort) (unique : ports.Nodup) (words : PowerCandidateWords) :
    powerCandidatePrepend ports [] words = words := by
  apply powerCandidateWordsEq
  intro port
  simp only [powerCandidatePrependRead ports unique,List.nil_append,ite_self]

private theorem powerCandidatePrependAppend (ports : List PowerCandidatePort) (unique : ports.Nodup)
    (first second : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    powerCandidatePrepend ports first (powerCandidatePrepend ports second words) = powerCandidatePrepend ports (first++second) words := by
  apply powerCandidateWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [powerCandidatePrependRead ports unique,present,List.append_assoc]

private theorem powerCandidatePrependWrite (ports : List PowerCandidatePort) (unique : ports.Nodup)
    (part : PowerCandidatePort) (apart : part ∉ ports) (prefixWord data : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    powerCandidatePrepend ports prefixWord (powerCandidatePut words part data) =
      powerCandidatePut (powerCandidatePrepend ports prefixWord words) part data := by
  apply powerCandidateWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [powerCandidatePrependRead ports unique,powerCandidateGetPut,apart]
  · simp [powerCandidatePrependRead ports unique,powerCandidateGetPut,same]

private theorem powerCandidateKeepStepAux (ports : List PowerCandidatePort) (symbol : PowerCandidateSymbol)
    (rest : PowerCandidateCode) (words : PowerCandidateWords) :
    TM2.stepAux (powerCandidateKeep ports rest)
        (some symbol,PowerCandidateChild.initialState)
        (powerCandidateTapes words) =
      TM2.stepAux rest
        (some symbol,PowerCandidateChild.initialState)
        (powerCandidateTapes (powerCandidatePrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (powerCandidateKeep ports rest) _ (Function.update (powerCandidateTapes words) (powerCandidateSlot port)
        (symbol::powerCandidateTapes words (powerCandidateSlot port))) = _
    rw [powerCandidateRead,powerCandidateWrite]
    exact ih _

private theorem powerCandidateMoveUnique (part : PowerCandidateMove) : (powerCandidateMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem powerCandidateMoveApart (part : PowerCandidateMove) : powerCandidateMoveFrom part ∉ powerCandidateMoveTo part := by
  cases part <;> decide +revert

private def powerCandidateFinalWords (part : PowerCandidateMove) (words : PowerCandidateWords) : PowerCandidateWords :=
  (powerCandidateMovePrefix part).elim words fun (port,symbol) => powerCandidatePut words port (symbol::powerCandidateGet words port)

private theorem powerCandidateMoveOne (part : PowerCandidateMove) (symbol : PowerCandidateSymbol) (tail : List PowerCandidateSymbol)
    (words : PowerCandidateWords) :
    steinerBinaryPowerCandidateMachine.step
      (powerCandidateCfg (some (.move part)) (powerCandidatePut words (powerCandidateMoveFrom part) (symbol::tail))) =
      some (powerCandidateCfg (some (.move part))
        (powerCandidatePut (powerCandidatePrepend (powerCandidateMoveTo part) [symbol] words) (powerCandidateMoveFrom part) tail)) := by
  change some (TM2.stepAux (powerCandidateProgram (.move part)) powerCandidateInitial
    (powerCandidateTapes (powerCandidatePut words (powerCandidateMoveFrom part) (symbol::tail)))) = _
  simp only [powerCandidateProgram,powerCandidatePop,TM2.stepAux,powerCandidateRead,powerCandidateGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,powerCandidateWrite,powerCandidatePutPut]
  rw [powerCandidateKeepStepAux,powerCandidatePrependWrite _ (powerCandidateMoveUnique part) _ (powerCandidateMoveApart part)]
  rfl

private theorem powerCandidateMoveLast (part : PowerCandidateMove) (words : PowerCandidateWords) :
    steinerBinaryPowerCandidateMachine.step
      (powerCandidateCfg (some (.move part)) (powerCandidatePut words (powerCandidateMoveFrom part) [])) =
      some (powerCandidateCfg (powerCandidateMoveNext part) (powerCandidateFinalWords part (powerCandidatePut words (powerCandidateMoveFrom part) []))) := by
  change some (TM2.stepAux (powerCandidateProgram (.move part)) powerCandidateInitial
    (powerCandidateTapes (powerCandidatePut words (powerCandidateMoveFrom part) []))) = _
  simp only [powerCandidateProgram,powerCandidatePop,TM2.stepAux,powerCandidateRead,powerCandidateGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,powerCandidateWrite,powerCandidatePutPut]
  unfold powerCandidateMoveEnd powerCandidateFinalWords
  cases chosen : powerCandidateMovePrefix part with
  | none => cases powerCandidateMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((powerCandidateMoveNext part).elim powerCandidateStop powerCandidateNext) powerCandidateInitial
      (Function.update _ _ _)) = _
    rw [powerCandidateWrite]
    simp only [powerCandidateRead]
    cases powerCandidateMoveNext part <;> rfl

private def powerCandidateMove (part : PowerCandidateMove) (word : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    PowerCandidateRun (powerCandidateCfg (some (.move part)) (powerCandidatePut words (powerCandidateMoveFrom part) word))
      (powerCandidateCfg (powerCandidateMoveNext part) (powerCandidateFinalWords part (powerCandidatePut
        (powerCandidatePrepend (powerCandidateMoveTo part) word.reverse words) (powerCandidateMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,powerCandidatePrependEmpty _ (powerCandidateMoveUnique part)]
    exact powerCandidateOne (powerCandidateMoveLast part words)
  | cons symbol word ih =>
    have first := powerCandidateOne (powerCandidateMoveOne part symbol word words)
    have all := powerCandidateThen first (ih (powerCandidatePrepend (powerCandidateMoveTo part) [symbol] words))
    rw [powerCandidatePrependAppend _ (powerCandidateMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem powerCandidateInit (word : List PowerCandidateSymbol) :
    initList steinerBinaryPowerCandidateMachine word = powerCandidateCfg (some .exponent) {live := word} := by
  apply congrArg (fun stk : Fin 5 → List PowerCandidateSymbol =>
    (⟨some .exponent,powerCandidateInitial,stk⟩ : steinerBinaryPowerCandidateMachine.Cfg))
  funext i
  simp [steinerBinaryPowerCandidateMachine,powerCandidateTapes]

private theorem powerCandidateHalt (word : List PowerCandidateSymbol) :
    haltList steinerBinaryPowerCandidateMachine word = powerCandidateCfg none {live := word} := by
  apply congrArg (fun stk : Fin 5 → List PowerCandidateSymbol =>
    (⟨none,powerCandidateInitial,stk⟩ : steinerBinaryPowerCandidateMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerBinaryPowerCandidateMachine,powerCandidateTapes,out]

private theorem powerCandidateExponentBit (bit : Bool) (rest : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    steinerBinaryPowerCandidateMachine.step (powerCandidateCfg (some .exponent) {words with live := some bit::rest}) =
      some (powerCandidateCfg (some .exponent) {words with live := rest,savedExponent := some bit::words.savedExponent}) := by
  change some (⟨some .exponent,powerCandidateInitial,Function.update (Function.update
    (powerCandidateTapes {words with live := some bit::rest}) (powerCandidateSlot .live) rest)
    (powerCandidateSlot .savedExponent) (some bit::words.savedExponent)⟩ : steinerBinaryPowerCandidateMachine.Cfg) = _
  rw [powerCandidateWrite,powerCandidateWrite]
  rfl

private theorem powerCandidateExponentEnd (rest : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    steinerBinaryPowerCandidateMachine.step (powerCandidateCfg (some .exponent) {words with live := none::rest}) =
      some (powerCandidateCfg (some (.move .archiveWidth)) {words with live := rest}) := by
  change some (⟨some (.move .archiveWidth),powerCandidateInitial,Function.update
    (powerCandidateTapes {words with live := none::rest}) (powerCandidateSlot .live) rest⟩ : steinerBinaryPowerCandidateMachine.Cfg) = _
  rw [powerCandidateWrite]
  rfl

private def powerCandidateReadExponent (bits : List Bool) (rest : List PowerCandidateSymbol) (words : PowerCandidateWords) :
    PowerCandidateRun (powerCandidateCfg (some .exponent) {words with live := bits.map some++none::rest})
      (powerCandidateCfg (some (.move .archiveWidth))
        {words with live := rest,savedExponent := (bits.map some).reverse++words.savedExponent}) (bits.length+1) := by
  induction bits generalizing words with
  | nil => exact powerCandidateOne (powerCandidateExponentEnd rest words)
  | cons bit bits ih =>
    have first := powerCandidateOne (powerCandidateExponentBit bit (bits.map some++none::rest) words)
    have tail := ih {words with savedExponent := some bit::words.savedExponent}
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using powerCandidateThen first tail

private def powerCandidatePrepare (bits : List Bool) (width : List PowerCandidateSymbol) :
    PowerCandidateRun (initList steinerBinaryPowerCandidateMachine (bits.map some++none::width))
      (powerCandidateCfg (some .tick) {live := bits.map some,width := width.reverse}) (2*bits.length+width.length+3) := by
  let E := bits.map some
  have read := powerCandidateReadExponent bits width {}
  have save := powerCandidateMove .archiveWidth width {savedExponent := E.reverse}
  have restore := powerCandidateMove .restoreExponent E.reverse {width := width.reverse}
  simp only [List.append_nil] at read
  simp only [powerCandidateMoveFrom,powerCandidateMoveTo,powerCandidateMoveNext,powerCandidateMovePrefix,
    powerCandidateFinalWords,Option.elim_none,powerCandidatePut,powerCandidateGet,powerCandidatePrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at save restore
  rw [powerCandidateInit]
  apply powerCandidateWithin (powerCandidateThen (powerCandidateThen read save) restore)
  change bits.length+1+(width.length+1)+(E.length+1) ≤ _
  simp only [E,List.length_map]
  omega

private theorem powerCandidateTickNone (word zeros : List PowerCandidateSymbol) :
    steinerBinaryPowerCandidateMachine.step (powerCandidateCfg (some .tick) {live := word,zeros := zeros}) =
      some (powerCandidateCfg (some (.move (.dropExponent false))) {live := word,zeros := zeros}) := by
  change some (⟨some (.move (.dropExponent false)),powerCandidateInitial,Function.update
    (powerCandidateTapes {live := word,zeros := zeros}) (powerCandidateSlot .width) []⟩ : steinerBinaryPowerCandidateMachine.Cfg) = _
  rw [powerCandidateWrite]
  rfl

private theorem powerCandidateTickSome (first : PowerCandidateSymbol) (width word zeros : List PowerCandidateSymbol) :
    steinerBinaryPowerCandidateMachine.step (powerCandidateCfg (some .tick) {live := word,width := first::width,zeros := zeros}) =
      some (powerCandidateCfg (some powerCandidateChildStart) {live := some false::some false::word,width := width,zeros := zeros}) := by
  change some (⟨some powerCandidateChildStart,powerCandidateInitial,Function.update (Function.update (Function.update
    (powerCandidateTapes {live := word,width := first::width,zeros := zeros}) (powerCandidateSlot .width) width)
    (powerCandidateSlot .live) (some false::word)) (powerCandidateSlot .live) (some false::some false::word)⟩ :
      steinerBinaryPowerCandidateMachine.Cfg) = _
  rw [powerCandidateWrite,powerCandidateWrite,powerCandidateWrite]
  rfl

private theorem powerCandidateInspect (negative : Bool) (word width zeros : List PowerCandidateSymbol) :
    steinerBinaryPowerCandidateMachine.step (powerCandidateCfg (some .inspect) {live := some negative::word,width := width,zeros := zeros}) =
      some (powerCandidateCfg (some (if negative then .move (.dropExponent true) else .tick))
        {live := word,width := width,zeros := if negative then zeros else some false::zeros}) := by
  cases negative with
  | false =>
    change some (⟨some .tick,powerCandidateInitial,Function.update (Function.update
      (powerCandidateTapes {live := some false::word,width := width,zeros := zeros}) (powerCandidateSlot .live) word)
      (powerCandidateSlot .zeros) (some false::zeros)⟩ : steinerBinaryPowerCandidateMachine.Cfg) = _
    rw [powerCandidateWrite,powerCandidateWrite]
    rfl
  | true =>
    change some (⟨some (.move (.dropExponent true)),powerCandidateInitial,Function.update
      (powerCandidateTapes {live := some true::word,width := width,zeros := zeros}) (powerCandidateSlot .live) word⟩ :
        steinerBinaryPowerCandidateMachine.Cfg) = _
    rw [powerCandidateWrite]
    rfl

private def powerCandidateFinish (found : Bool) (word width zeros : List PowerCandidateSymbol) :
    PowerCandidateRun (powerCandidateCfg (some (.move (.dropExponent found))) {live := word,width := width,zeros := zeros})
      (haltList steinerBinaryPowerCandidateMachine (if found then none::(zeros.reverse++[some true]) else []))
      (word.length+width.length+zeros.length+3) := by
  have dropExponent := powerCandidateMove (.dropExponent found) word {width := width,zeros := zeros}
  have dropWidth := powerCandidateMove (.dropWidth found) width {zeros := zeros}
  have result := powerCandidateMove (.finish found) zeros {live := if found then [some true] else []}
  rw [powerCandidateHalt]
  cases found <;>
    simp only [powerCandidateMoveFrom,powerCandidateMoveTo,powerCandidateMoveNext,powerCandidateMovePrefix,
      powerCandidateFinalWords,Option.elim_none,Option.elim_some,powerCandidatePut,powerCandidateGet,powerCandidatePrepend,
      List.foldl_cons,List.foldl_nil,Bool.false_eq_true,ite_false,ite_true] at dropExponent dropWidth result ⊢ <;>
    apply powerCandidateWithin (powerCandidateThen (powerCandidateThen dropExponent dropWidth) result) <;> omega

private def powerCandidateSaved (width zeros : List PowerCandidateSymbol) : PowerCandidateWords :=
  {width := width,zeros := zeros}

private noncomputable def powerCandidateMounted (width zeros : List PowerCandidateSymbol) (c : PowerCandidateChild.Cfg) :
    steinerBinaryPowerCandidateMachine.Cfg :=
  StackIndexEmbedding.configuration powerCandidateChildSlots (powerCandidateTapes (powerCandidateSaved width zeros))
    (powerCandidateChildTag.returningConfiguration .inspect c)

private noncomputable def powerCandidateMountRun (width zeros : List PowerCandidateSymbol)
    {a b : PowerCandidateChild.Cfg} {time : ℕ} (run : EvalsToInTime PowerCandidateChild.step a (some b) time) :
    PowerCandidateRun (powerCandidateMounted width zeros a) (powerCandidateMounted width zeros b) time := by
  have move {c d : PowerCandidateChild.Cfg} (step : PowerCandidateChild.step c = some d) :
      steinerBinaryPowerCandidateMachine.step (powerCandidateMounted width zeros c) = some (powerCandidateMounted width zeros d) := by
    have ret := powerCandidateChildTag.step_embedded_return .inspect (host := powerCandidateChildCode) (fun _ => rfl) step
    have lift := StackIndexEmbedding.step_on powerCandidateChildSlots (base := powerCandidateChildCode)
      (powerCandidateTapes (powerCandidateSaved width zeros)) (powerCandidateChildTag.returningConfiguration .inspect c)
    rw [ret] at lift
    rcases c with ⟨label,state,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lift
  have trace := iterate_map_some (powerCandidateMounted width zeros) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem powerCandidateMountedTapes (word width zeros : List PowerCandidateSymbol)
    (active : Fin 2 → List PowerCandidateSymbol) (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt powerCandidateChildSlots active (powerCandidateTapes (powerCandidateSaved width zeros)) =
      powerCandidateTapes {live := word,width := width,zeros := zeros} := by
  funext i
  by_cases used : ∃ j, powerCandidateChildSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    fin_cases j <;> rfl
  · have outside : ∀ j, powerCandidateChildSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have zero : i ≠ 0 := (outside 0).symm
    simp only [powerCandidateTapes,zero,ite_false,powerCandidateSaved]

private theorem powerCandidateBoundary (label : PowerCandidateLabel) (word width zeros : List PowerCandidateSymbol)
    (c : PowerCandidateChild.Cfg) (labelEq : (powerCandidateChildTag.returningConfiguration .inspect c).l = some label)
    (registerEq : c.var = PowerCandidateChild.initialState) (tapesEq : ∀ i, (c.stk i).map id = if i = 0 then word else []) :
    powerCandidateMounted width zeros c = powerCandidateCfg (some label) {live := word,width := width,zeros := zeros} := by
  change (⟨(powerCandidateChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt powerCandidateChildSlots (fun i => (c.stk i).map id)
      (powerCandidateTapes (powerCandidateSaved width zeros))⟩ : steinerBinaryPowerCandidateMachine.Cfg) = _
  rw [labelEq,registerEq,powerCandidateMountedTapes word width zeros _ tapesEq]
  rfl

private noncomputable def powerCandidateChildRun (width zeros : List PowerCandidateSymbol)
    {input output : List PowerCandidateSymbol} {time : ℕ} (run : TM2OutputsInTime PowerCandidateChild input (some output) time) :
    PowerCandidateRun (powerCandidateCfg (some powerCandidateChildStart) {live := input,width := width,zeros := zeros})
      (powerCandidateCfg (some .inspect) {live := output,width := width,zeros := zeros}) time := by
  have beginChild := powerCandidateBoundary powerCandidateChildStart input width zeros (initList PowerCandidateChild input) rfl rfl (by
    intro i
    rw [List.map_id]
    rfl)
  have done := powerCandidateBoundary .inspect output width zeros (haltList PowerCandidateChild output) rfl rfl (by
    intro i
    rw [List.map_id]
    rfl)
  have lifted := powerCandidateMountRun width zeros run
  rw [beginChild,done] at lifted
  exact lifted

private def powerCandidatePadded (zeros : ℕ) : Option (List Bool) → List PowerCandidateSymbol
  | none => []
  | some word => none::((List.replicate zeros false++word).map some)

private theorem powerCandidatePadded_succ (zeros : ℕ) (candidate : Option (List Bool)) :
    powerCandidatePadded (zeros+1) candidate = powerCandidatePadded zeros (candidate.map (false::·)) := by
  cases candidate with
  | none => rfl
  | some word =>
    simp only [powerCandidatePadded,Option.map_some,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]

/-- A present one-hot word starts with a delimiter. An empty answer has no candidate. -/
def steinerBinaryPowerCandidateAnswer (exponent witness : List Bool) : List PowerCandidateSymbol :=
  powerCandidatePadded 0 (steinerBinaryPowerTwoCandidate (binaryWordValue exponent) witness.length)

private noncomputable def powerCandidateLoop (exponent : List Bool) (width : List PowerCandidateSymbol) (zeros : ℕ) :
    PowerCandidateRun (powerCandidateCfg (some .tick)
      {live := exponent.map some,width := width,zeros := List.replicate zeros (some false)})
      (haltList steinerBinaryPowerCandidateMachine
        (powerCandidatePadded zeros (steinerBinaryPowerTwoCandidate (binaryWordValue exponent) width.length)))
      (width.length*(2*exponent.length+12)+exponent.length+width.length+2*zeros+10) := by
  induction width generalizing exponent zeros with
  | nil =>
    let E := exponent.map some
    let Z := List.replicate zeros (some false)
    have stop := powerCandidateOne (powerCandidateTickNone E Z)
    have finish := powerCandidateFinish false E [] Z
    simp only [Bool.false_eq_true,ite_false] at finish
    have all := powerCandidateThen stop finish
    simp only [List.length_nil,steinerBinaryPowerTwoCandidate,Nat.not_lt_zero,ite_false,powerCandidatePadded]
    apply powerCandidateWithin all
    simp only [E,Z,List.length_map,List.length_replicate,List.length_nil]
    omega
  | cons cell width ih =>
    let E := exponent.map some
    let Z := List.replicate zeros (some false)
    have tick := powerCandidateOne (powerCandidateTickSome cell width E Z)
    have shift := steinerBinarySignedShiftMachine_run ⟨false,exponent⟩ false
    simp only [encodeSteinerBinarySignedShift,encodeSteinerBinarySignedShiftWord,List.length_cons,List.length_map,
      powerCandidateDecrement] at shift
    by_cases empty : binaryWordValue exponent = 0
    · rw [ite_eq_left empty] at shift
      have run := powerCandidateChildRun width Z shift
      have sign := powerCandidateOne (powerCandidateInspect true [some true] width Z)
      have finish := powerCandidateFinish true [some true] width Z
      simp only [ite_true] at finish
      have all := powerCandidateThen (powerCandidateThen (powerCandidateThen tick run) sign) finish
      simp only [empty,steinerBinaryPowerTwoCandidate,List.length_cons,Nat.zero_lt_succ,ite_true,
        List.replicate_zero,List.nil_append,powerCandidatePadded,List.map_append,List.map_replicate,List.map_singleton]
      simp only [Z,List.reverse_replicate,List.length_singleton,List.length_replicate] at all
      apply powerCandidateWithin all
      rw [Nat.succ_mul width.length (2*exponent.length+12)]
      omega
    · let prior := (binaryDecrementWithWork exponent).1
      have widthEq : prior.length = exponent.length := (binaryDecrementWithWork_spec exponent).1
      have decrement : binaryWordValue prior+1 = binaryWordValue exponent :=
        (binaryDecrementWithWork_spec exponent).2.2 (Nat.pos_of_ne_zero empty)
      rw [ite_eq_right empty] at shift
      have run := powerCandidateChildRun width Z shift
      have sign := powerCandidateOne (powerCandidateInspect false (prior.map some) width Z)
      have next := ih prior (zeros+1)
      rw [List.replicate_succ] at next
      have all := powerCandidateThen (powerCandidateThen (powerCandidateThen tick run) sign) next
      simp only [List.length_cons,← decrement,steinerBinaryPowerTwoCandidate_succ,← powerCandidatePadded_succ]
      apply powerCandidateWithin all
      rw [widthEq,Nat.succ_mul width.length (2*exponent.length+12)]
      omega

/-- The original frame bounds both digit width and the number of decrements. -/
def steinerBinaryPowerCandidateTime (size : ℕ) : ℕ := size*(2*size+12)+3*size+12

/-- Compute the exact bounded one-hot word without expanding a large exponent. -/
noncomputable def steinerBinaryPowerCandidateMachine_run (exponent witness : List Bool) :
    let input := encodeSteinerBinaryPowerCandidate exponent witness
    TM2OutputsInTime steinerBinaryPowerCandidateMachine input (some (steinerBinaryPowerCandidateAnswer exponent witness))
      (steinerBinaryPowerCandidateTime input.length) := by
  let I := encodeSteinerBinaryPowerCandidate exponent witness
  let X := I.length
  have size : X = exponent.length+witness.length+1 := by
    change (exponent.map some++none::witness.map some).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have bitFits : exponent.length ≤ X := by omega
  have widthFits : witness.length ≤ X := by omega
  have start := powerCandidatePrepare exponent (witness.map some)
  have loop := powerCandidateLoop exponent (witness.map some).reverse 0
  simp only [List.length_map,List.length_reverse,List.replicate_zero] at start loop
  have all := powerCandidateThen start loop
  change TM2OutputsInTime steinerBinaryPowerCandidateMachine I (some (steinerBinaryPowerCandidateAnswer exponent witness))
    (steinerBinaryPowerCandidateTime X)
  apply powerCandidateWithin all
  have cycle := Nat.mul_le_mul widthFits (by omega : 2*exponent.length+12 ≤ 2*X+12)
  change 2*exponent.length+witness.length+3+
    (witness.length*(2*exponent.length+12)+exponent.length+witness.length+2*0+10) ≤ X*(2*X+12)+3*X+12
  omega

/-- The actual bounded exponent machine has one quadratic transition polynomial. -/
noncomputable def steinerBinaryPowerCandidateMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List Bool × List Bool => encodeSteinerBinaryPowerCandidate input.1 input.2)
      id (fun input => steinerBinaryPowerCandidateAnswer input.1 input.2) where
  tm := steinerBinaryPowerCandidateMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(Polynomial.C 2*Polynomial.X+Polynomial.C 12)+Polynomial.C 3*Polynomial.X+Polynomial.C 12
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerBinaryPowerCandidateTime] using steinerBinaryPowerCandidateMachine_run input.1 input.2

end OnlineReachabilityPreservers
