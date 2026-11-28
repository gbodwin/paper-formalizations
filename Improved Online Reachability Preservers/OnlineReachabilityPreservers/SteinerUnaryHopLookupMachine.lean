import OnlineReachabilityPreservers.SteinerUnaryHopTableMachine

/-! Read one exact source/target entry from the native unary hop table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopReadSymbol := SteinerUnaryCappedRowsSymbol
private abbrev HopReadRegister := Option HopReadSymbol

private inductive HopReadHeader where
  | target | source | size
  deriving DecidableEq

private instance : Fintype HopReadHeader where
  elems := {.target,.source,.size}
  complete := by intro part; cases part <;> simp

private inductive HopReadLabel where
  | loadHeader (part : HopReadHeader)
  | row | skipRow | field | skipField | inspect | takeField
  | drainWord | drainTarget | drainSource
  deriving Fintype

private abbrev HopReadCode := StackMachineTag.Program (Fin 4) HopReadSymbol HopReadLabel HopReadRegister

private def hopReadTally : HopReadSymbol := Sum.inr (some true)
private def hopReadFieldEnd : HopReadSymbol := Sum.inr none
private def hopReadRowEnd : HopReadSymbol := Sum.inl true
private def hopReadSizeEnd : HopReadSymbol := Sum.inl false

private def hopReadNext (label : HopReadLabel) : HopReadCode :=
  load (fun _ => none) (goto fun _ => label)
private def hopReadStop : HopReadCode := load (fun _ => none) halt
private def hopReadPop (slot : Fin 4) (rest : HopReadCode) : HopReadCode :=
  pop slot (fun _ symbol => symbol) rest
private def hopReadPush (slot : Fin 4) (symbol : HopReadSymbol) (rest : HopReadCode) : HopReadCode :=
  push slot (fun _ => symbol) rest

private def hopReadHeaderMore : HopReadHeader → HopReadCode
  | .target => hopReadPush 1 hopReadTally (hopReadNext (.loadHeader .target))
  | .source => hopReadPush 2 hopReadTally (hopReadNext (.loadHeader .source))
  | .size => hopReadNext (.loadHeader .size)

private def hopReadHeaderNext : HopReadHeader → HopReadLabel
  | .target => .loadHeader .source
  | .source => .loadHeader .size
  | .size => .row

private def hopReadIsField : HopReadRegister → Bool
  | some (.inr _) => true
  | _ => false

private def hopReadProgram : HopReadLabel → HopReadCode
  | .loadHeader part => hopReadPop 0 <|
      branch (fun r => decide (r = some hopReadTally)) (hopReadHeaderMore part) (hopReadNext (hopReadHeaderNext part))
  | .row => hopReadPop 1 <|
      branch Option.isSome (hopReadNext .skipRow) (hopReadNext .field)
  | .skipRow => hopReadPop 0 <|
      branch Option.isSome
        (branch (fun r => decide (r = some hopReadRowEnd)) (hopReadNext .row) (hopReadNext .skipRow))
        (hopReadNext .drainWord)
  | .field => hopReadPop 2 <|
      branch Option.isSome (hopReadNext .skipField) (hopReadNext .inspect)
  | .skipField => hopReadPop 0 <|
      branch (fun r => decide (r = some hopReadFieldEnd)) (hopReadNext .field)
        (branch (fun r => decide (r = some hopReadTally)) (hopReadNext .skipField) (hopReadNext .drainWord))
  | .inspect => peek 0 (fun _ symbol => symbol) <|
      branch hopReadIsField (hopReadPush 3 hopReadFieldEnd (hopReadNext .takeField)) (hopReadNext .drainWord)
  | .takeField => hopReadPop 0 <|
      branch (fun r => decide (r = some hopReadTally))
        (hopReadPush 3 hopReadTally (hopReadNext .takeField)) (hopReadNext .drainWord)
  | .drainWord => hopReadPop 0 <|
      branch Option.isSome (hopReadNext .drainWord) (hopReadNext .drainTarget)
  | .drainTarget => hopReadPop 1 <|
      branch Option.isSome (hopReadNext .drainTarget) (hopReadNext .drainSource)
  | .drainSource => hopReadPop 2 <|
      branch Option.isSome (hopReadNext .drainSource) hopReadStop

/-- Read the target row and source field of a unary table with the
original distance-table separators. An absent entry gives an empty result. -/
abbrev steinerUnaryHopLookupMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := HopReadSymbol
  Λ := HopReadLabel
  σ := HopReadRegister
  initialState := none
  main := .loadHeader .target
  m := hopReadProgram

private abbrev hopReadTallies (n : ℕ) : List HopReadSymbol := List.replicate n hopReadTally

private def hopReadTapes (word : List HopReadSymbol) (target source : ℕ) (out : List HopReadSymbol) :
    Fin 4 → List HopReadSymbol :=
  ![word,hopReadTallies target,hopReadTallies source,out]

private def hopReadCfg (label : Option HopReadLabel) (word : List HopReadSymbol) (target source : ℕ)
    (out : List HopReadSymbol) : steinerUnaryHopLookupMachine.Cfg :=
  ⟨label,none,hopReadTapes word target source out⟩

private abbrev HopReadRun (a b : steinerUnaryHopLookupMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryHopLookupMachine.step a (some b) time

private def hopReadOne {a b : steinerUnaryHopLookupMachine.Cfg}
    (move : steinerUnaryHopLookupMachine.step a = some b) : HopReadRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hopReadThen {a b c : steinerUnaryHopLookupMachine.Cfg} {x y : ℕ}
    (first : HopReadRun a b x) (second : HopReadRun b c y) : HopReadRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem hopReadUpdate0 (word : List HopReadSymbol) (r c : ℕ) (out next : List HopReadSymbol) :
    Function.update (hopReadTapes word r c out) 0 next = hopReadTapes next r c out := by
  funext i
  fin_cases i <;> rfl

private theorem hopReadUpdate1 (word : List HopReadSymbol) (r c next : ℕ) (out : List HopReadSymbol) :
    Function.update (hopReadTapes word r c out) 1 (hopReadTallies next) = hopReadTapes word next c out := by
  funext i
  fin_cases i <;> rfl

private theorem hopReadUpdate2 (word : List HopReadSymbol) (r c next : ℕ) (out : List HopReadSymbol) :
    Function.update (hopReadTapes word r c out) 2 (hopReadTallies next) = hopReadTapes word r next out := by
  funext i
  fin_cases i <;> rfl

private theorem hopReadUpdate3 (word : List HopReadSymbol) (r c : ℕ) (out next : List HopReadSymbol) :
    Function.update (hopReadTapes word r c out) 3 next = hopReadTapes word r c next := by
  funext i
  fin_cases i <;> rfl

private def hopReadHeaderExtraTarget : HopReadHeader → ℕ → ℕ
  | .target, n => n
  | _, _ => 0

private def hopReadHeaderExtraSource : HopReadHeader → ℕ → ℕ
  | .source, n => n
  | _, _ => 0

private def hopReadHeaderEnd : HopReadHeader → HopReadSymbol
  | .size => hopReadSizeEnd
  | _ => hopReadFieldEnd

private theorem hopReadHeaderStep (part : HopReadHeader) (word : List HopReadSymbol) (r c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some (.loadHeader part)) (hopReadTally::word) r c []) =
      some (hopReadCfg (some (.loadHeader part)) word (r+hopReadHeaderExtraTarget part 1)
        (c+hopReadHeaderExtraSource part 1) []) := by
  cases part with
  | target =>
    change some (⟨some (.loadHeader .target),none,
      Function.update (Function.update (hopReadTapes (hopReadTally::word) r c []) 0 word) 1
        (hopReadTallies (r+1))⟩ : steinerUnaryHopLookupMachine.Cfg) = _
    rw [hopReadUpdate0,hopReadUpdate1]
    rfl
  | source =>
    change some (⟨some (.loadHeader .source),none,
      Function.update (Function.update (hopReadTapes (hopReadTally::word) r c []) 0 word) 2
        (hopReadTallies (c+1))⟩ : steinerUnaryHopLookupMachine.Cfg) = _
    rw [hopReadUpdate0,hopReadUpdate2]
    rfl
  | size =>
    change some (⟨some (.loadHeader .size),none,
      Function.update (hopReadTapes (hopReadTally::word) r c []) 0 word⟩ : steinerUnaryHopLookupMachine.Cfg) = _
    rw [hopReadUpdate0]
    rfl

private theorem hopReadHeaderLast (part : HopReadHeader) (word : List HopReadSymbol) (r c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some (.loadHeader part)) (hopReadHeaderEnd part::word) r c []) =
      some (hopReadCfg (some (hopReadHeaderNext part)) word r c []) := by
  cases part <;>
    simp only [FinTM2.step,steinerUnaryHopLookupMachine,hopReadCfg,TM2.step,TM2.stepAux,hopReadProgram,
      hopReadPop,hopReadHeaderEnd,hopReadUpdate0] <;> rfl

private def hopReadHeaderRun (part : HopReadHeader) (n : ℕ) (word : List HopReadSymbol) (r c : ℕ) :
    HopReadRun (hopReadCfg (some (.loadHeader part)) (hopReadTallies n++hopReadHeaderEnd part::word) r c [])
      (hopReadCfg (some (hopReadHeaderNext part)) word (r+hopReadHeaderExtraTarget part n)
        (c+hopReadHeaderExtraSource part n) []) (n+1) := by
  induction n generalizing r c with
  | zero => cases part <;> exact hopReadOne (hopReadHeaderLast _ word r c)
  | succ n ih =>
    let suffix := hopReadTallies n++hopReadHeaderEnd part::word
    have first := hopReadOne (hopReadHeaderStep part suffix r c)
    have rest := ih (r+hopReadHeaderExtraTarget part 1) (c+hopReadHeaderExtraSource part 1)
    cases part <;>
      simpa only [List.replicate_succ,List.cons_append,hopReadHeaderExtraTarget,hopReadHeaderExtraSource,Nat.add_zero,
        Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hopReadThen first rest

private theorem hopReadRowMore (word : List HopReadSymbol) (r c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .row) word (r+1) c []) =
      some (hopReadCfg (some .skipRow) word r c []) := by
  change some (⟨some .skipRow,none,Function.update (hopReadTapes word (r+1) c []) 1
      (hopReadTallies r)⟩ : steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate1]
  rfl

private theorem hopReadRowHere (word : List HopReadSymbol) (c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .row) word 0 c []) =
      some (hopReadCfg (some .field) word 0 c []) := by
  change some (⟨some .field,none,Function.update (hopReadTapes word 0 c []) 1
      (hopReadTallies 0)⟩ : steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate1]
  rfl

private theorem hopReadFieldMore (word : List HopReadSymbol) (c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .field) word 0 (c+1) []) =
      some (hopReadCfg (some .skipField) word 0 c []) := by
  change some (⟨some .skipField,none,Function.update (hopReadTapes word 0 (c+1) []) 2
      (hopReadTallies c)⟩ : steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate2]
  rfl

private theorem hopReadFieldHere (word : List HopReadSymbol) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .field) word 0 0 []) =
      some (hopReadCfg (some .inspect) word 0 0 []) := by
  change some (⟨some .inspect,none,Function.update (hopReadTapes word 0 0 []) 2
      (hopReadTallies 0)⟩ : steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate2]
  rfl

private theorem hopReadSkipRowStep (s : HopReadSymbol) (word : List HopReadSymbol) (r c : ℕ)
    (apart : s ≠ hopReadRowEnd) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipRow) (s::word) r c []) =
      some (hopReadCfg (some .skipRow) word r c []) := by
  change some (TM2.stepAux
    (branch (fun seen : HopReadRegister => decide (seen = some hopReadRowEnd))
      (hopReadNext .row) (hopReadNext .skipRow))
    (some s) (Function.update (hopReadTapes (s::word) r c []) 0 word)) = _
  have test : decide (some s = some hopReadRowEnd) = false := by simp [apart]
  simp only [TM2.stepAux,test,Bool.cond_false,hopReadNext,hopReadUpdate0,hopReadCfg]
  rfl

private theorem hopReadSkipRowLast (word : List HopReadSymbol) (r c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipRow) (hopReadRowEnd::word) r c []) =
      some (hopReadCfg (some .row) word r c []) := by
  change some (⟨some .row,none,Function.update (hopReadTapes (hopReadRowEnd::word) r c []) 0 word⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0]
  rfl

private theorem hopReadSkipRowEmpty (r c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipRow) [] r c []) =
      some (hopReadCfg (some .drainWord) [] r c []) := by
  change some (⟨some .drainWord,none,Function.update (hopReadTapes [] r c []) 0 []⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0]
  rfl

private theorem hopReadSkipFieldStep (word : List HopReadSymbol) (c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipField) (hopReadTally::word) 0 c []) =
      some (hopReadCfg (some .skipField) word 0 c []) := by
  change some (⟨some .skipField,none,Function.update (hopReadTapes (hopReadTally::word) 0 c []) 0 word⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0]
  rfl

private theorem hopReadSkipFieldLast (word : List HopReadSymbol) (c : ℕ) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipField) (hopReadFieldEnd::word) 0 c []) =
      some (hopReadCfg (some .field) word 0 c []) := by
  change some (⟨some .field,none,Function.update (hopReadTapes (hopReadFieldEnd::word) 0 c []) 0 word⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0]
  rfl

private theorem hopReadSkipFieldAbsent (word : List HopReadSymbol) (c : ℕ)
    (shape : word = [] ∨ ∃ tail, word = hopReadRowEnd::tail) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .skipField) word 0 c []) =
      some (hopReadCfg (some .drainWord) word.tail 0 c []) := by
  rcases shape with rfl | ⟨tail,rfl⟩ <;>
    change some (⟨some .drainWord,none,Function.update (hopReadTapes _ 0 c []) 0 _⟩ :
        steinerUnaryHopLookupMachine.Cfg) = _ <;>
    rw [hopReadUpdate0] <;> rfl

private theorem hopReadInspectHere (value : Option Bool) (word : List HopReadSymbol) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .inspect) (Sum.inr value::word) 0 0 []) =
      some (hopReadCfg (some .takeField) (Sum.inr value::word) 0 0 [hopReadFieldEnd]) := by
  change some (⟨some .takeField,none,Function.update (hopReadTapes (Sum.inr value::word) 0 0 []) 3 [hopReadFieldEnd]⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate3]
  rfl

private theorem hopReadInspectAbsent (word : List HopReadSymbol)
    (shape : word = [] ∨ ∃ tail, word = hopReadRowEnd::tail) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .inspect) word 0 0 []) =
      some (hopReadCfg (some .drainWord) word 0 0 []) := by
  rcases shape with rfl | ⟨tail,rfl⟩ <;> rfl

private theorem hopReadInspectField (n : ℕ) (word : List HopReadSymbol) :
    steinerUnaryHopLookupMachine.step
      (hopReadCfg (some .inspect) (hopReadTallies n++hopReadFieldEnd::word) 0 0 []) =
      some (hopReadCfg (some .takeField) (hopReadTallies n++hopReadFieldEnd::word) 0 0 [hopReadFieldEnd]) := by
  cases n with
  | zero => exact hopReadInspectHere none word
  | succ n => exact hopReadInspectHere (some true) (hopReadTallies n++hopReadFieldEnd::word)

private theorem hopReadTakeStep (word out : List HopReadSymbol) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .takeField) (hopReadTally::word) 0 0 out) =
      some (hopReadCfg (some .takeField) word 0 0 (hopReadTally::out)) := by
  change some (⟨some .takeField,none,Function.update (Function.update (hopReadTapes (hopReadTally::word) 0 0 out)
    0 word) 3 (hopReadTally::out)⟩ : steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0,hopReadUpdate3]
  rfl

private theorem hopReadTakeLast (word out : List HopReadSymbol) :
    steinerUnaryHopLookupMachine.step (hopReadCfg (some .takeField) (hopReadFieldEnd::word) 0 0 out) =
      some (hopReadCfg (some .drainWord) word 0 0 out) := by
  change some (⟨some .drainWord,none,Function.update (hopReadTapes (hopReadFieldEnd::word) 0 0 out) 0 word⟩ :
      steinerUnaryHopLookupMachine.Cfg) = _
  rw [hopReadUpdate0]
  rfl

private def hopReadSkipRow (part word : List HopReadSymbol) (r c : ℕ) (apart : hopReadRowEnd ∉ part) :
    HopReadRun (hopReadCfg (some .skipRow) (part++hopReadRowEnd::word) r c [])
      (hopReadCfg (some .row) word r c []) (part.length+1) := by
  induction part with
  | nil => exact hopReadOne (hopReadSkipRowLast word r c)
  | cons symbol part ih =>
    have split : symbol ≠ hopReadRowEnd ∧ hopReadRowEnd ∉ part := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using apart
    have first := hopReadOne (hopReadSkipRowStep symbol (part++hopReadRowEnd::word) r c split.1)
    simpa only [List.cons_append,List.length_cons,Nat.add_comm] using hopReadThen first (ih split.2)

private def hopReadSkipField (n : ℕ) (word : List HopReadSymbol) (c : ℕ) :
    HopReadRun (hopReadCfg (some .skipField) (hopReadTallies n++hopReadFieldEnd::word) 0 c [])
      (hopReadCfg (some .field) word 0 c []) (n+1) := by
  induction n with
  | zero => exact hopReadOne (hopReadSkipFieldLast word c)
  | succ n ih =>
    have first := hopReadOne (hopReadSkipFieldStep (hopReadTallies n++hopReadFieldEnd::word) c)
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using hopReadThen first ih

private def hopReadTakeField (n : ℕ) (word out : List HopReadSymbol) :
    HopReadRun (hopReadCfg (some .takeField) (hopReadTallies n++hopReadFieldEnd::word) 0 0 out)
      (hopReadCfg (some .drainWord) word 0 0 (hopReadTallies n++out)) (n+1) := by
  induction n generalizing out with
  | zero => exact hopReadOne (hopReadTakeLast word out)
  | succ n ih =>
    have first := hopReadOne (hopReadTakeStep (hopReadTallies n++hopReadFieldEnd::word) out)
    have all := hopReadThen first (ih (hopReadTally::out))
    have outShape : hopReadTallies n++hopReadTally::out = hopReadTallies (n+1)++out := by
      simp only [hopReadTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [outShape] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def hopReadDrainSource (source : ℕ) (out : List HopReadSymbol) :
    HopReadRun (hopReadCfg (some .drainSource) [] 0 source out) (hopReadCfg none [] 0 0 out) (source+1) := by
  induction source with
  | zero =>
    apply hopReadOne
    change some (⟨none,none,Function.update (hopReadTapes [] 0 0 out) 2 (hopReadTallies 0)⟩ :
        steinerUnaryHopLookupMachine.Cfg) = _
    rw [hopReadUpdate2]
    rfl
  | succ source ih =>
    have step : steinerUnaryHopLookupMachine.step (hopReadCfg (some .drainSource) [] 0 (source+1) out) =
        some (hopReadCfg (some .drainSource) [] 0 source out) := by
      change some (⟨some .drainSource,none,Function.update (hopReadTapes [] 0 (source+1) out) 2 (hopReadTallies source)⟩ :
          steinerUnaryHopLookupMachine.Cfg) = _
      rw [hopReadUpdate2]
      rfl
    simpa only [Nat.add_comm] using hopReadThen (hopReadOne step) ih

private def hopReadDrainTarget (target source : ℕ) (out : List HopReadSymbol) :
    HopReadRun (hopReadCfg (some .drainTarget) [] target source out) (hopReadCfg none [] 0 0 out)
      (target+source+2) := by
  induction target with
  | zero =>
    have step : steinerUnaryHopLookupMachine.step (hopReadCfg (some .drainTarget) [] 0 source out) =
        some (hopReadCfg (some .drainSource) [] 0 source out) := by
      change some (⟨some .drainSource,none,Function.update (hopReadTapes [] 0 source out) 1 (hopReadTallies 0)⟩ :
          steinerUnaryHopLookupMachine.Cfg) = _
      rw [hopReadUpdate1]
      rfl
    simpa only [Nat.zero_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      hopReadThen (hopReadOne step) (hopReadDrainSource source out)
  | succ target ih =>
    have step : steinerUnaryHopLookupMachine.step (hopReadCfg (some .drainTarget) [] (target+1) source out) =
        some (hopReadCfg (some .drainTarget) [] target source out) := by
      change some (⟨some .drainTarget,none,Function.update (hopReadTapes [] (target+1) source out) 1 (hopReadTallies target)⟩ :
          steinerUnaryHopLookupMachine.Cfg) = _
      rw [hopReadUpdate1]
      rfl
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hopReadThen (hopReadOne step) ih

private def hopReadDrain (word : List HopReadSymbol) (r c : ℕ) (out : List HopReadSymbol) :
    HopReadRun (hopReadCfg (some .drainWord) word r c out) (hopReadCfg none [] 0 0 out)
      (word.length+r+c+3) := by
  induction word with
  | nil =>
    have step : steinerUnaryHopLookupMachine.step (hopReadCfg (some .drainWord) [] r c out) =
        some (hopReadCfg (some .drainTarget) [] r c out) := by
      change some (⟨some .drainTarget,none,Function.update (hopReadTapes [] r c out) 0 []⟩ :
          steinerUnaryHopLookupMachine.Cfg) = _
      rw [hopReadUpdate0]
      rfl
    simpa only [List.length_nil,Nat.zero_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      hopReadThen (hopReadOne step) (hopReadDrainTarget r c out)
  | cons s word ih =>
    have step : steinerUnaryHopLookupMachine.step (hopReadCfg (some .drainWord) (s::word) r c out) =
        some (hopReadCfg (some .drainWord) word r c out) := by
      change some (⟨some .drainWord,none,Function.update (hopReadTapes (s::word) r c out) 0 word⟩ :
          steinerUnaryHopLookupMachine.Cfg) = _
      rw [hopReadUpdate0]
      rfl
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hopReadThen (hopReadOne step) ih

private def hopReadWithin {a b : steinerUnaryHopLookupMachine.Cfg} {x y : ℕ}
    (run : HopReadRun a b x) (fits : x ≤ y) : HopReadRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def hopReadMissingField (word : List HopReadSymbol) (c : ℕ)
    (shape : word = [] ∨ ∃ tail, word = hopReadRowEnd::tail) :
    HopReadRun (hopReadCfg (some .field) word 0 c []) (hopReadCfg none [] 0 0 []) (word.length+c+5) := by
  cases c with
  | zero =>
    have first := hopReadThen (hopReadOne (hopReadFieldHere word)) (hopReadOne (hopReadInspectAbsent word shape))
    have finish := hopReadThen first (hopReadDrain word 0 0 [])
    exact hopReadWithin finish (by omega)
  | succ c =>
    have first := hopReadThen (hopReadOne (hopReadFieldMore word c)) (hopReadOne (hopReadSkipFieldAbsent word c shape))
    have finish := hopReadThen first (hopReadDrain word.tail 0 c [])
    have tailFits : word.tail.length ≤ word.length := by cases word <;> simp
    exact hopReadWithin finish (by omega)

private theorem hopReadPriorCons (v : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryRoundPriorVector (v::rest) =
      hopReadTallies v++hopReadFieldEnd::encodeSteinerUnaryRoundPriorVector rest := by
  simp only [encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.append_assoc,List.singleton_append]
  rfl

private theorem hopReadPriorNoRowEnd (values : List ℕ) :
    hopReadRowEnd ∉ encodeSteinerUnaryRoundPriorVector values := by
  induction values with
  | nil => simp [encodeSteinerUnaryRoundPriorVector]
  | cons value values ih =>
    rw [hopReadPriorCons]
    change Sum.inl true ∉ encodeSteinerUnaryRoundPriorVector values at ih
    simp [hopReadRowEnd,hopReadTally,hopReadFieldEnd,ih]

private theorem hopReadRowsCons (row : List ℕ) (rows : List (List ℕ)) :
    encodeSteinerUnaryRoundDistances (row::rows) =
      encodeSteinerUnaryRoundPriorVector row++hopReadRowEnd::encodeSteinerUnaryRoundDistances rows := by
  simp only [encodeSteinerUnaryRoundDistances,List.flatMap_cons,List.append_assoc,List.singleton_append]
  rfl

/-- An encoded zero is one delimiter. A missing entry is an empty word. -/
def encodeSteinerUnaryHopLookupResult : Option ℕ → List HopReadSymbol
  | some value => hopReadTallies value++[hopReadFieldEnd]
  | none => []

private def hopReadFields (row : List ℕ) (tail : List HopReadSymbol) (c : ℕ) :
    let word := encodeSteinerUnaryRoundPriorVector row++hopReadRowEnd::tail
    HopReadRun (hopReadCfg (some .field) word 0 c [])
      (hopReadCfg none [] 0 0 (encodeSteinerUnaryHopLookupResult row[c]?)) (word.length+c+5) := by
  induction c generalizing row with
  | zero =>
    cases row with
    | nil => exact hopReadMissingField (hopReadRowEnd::tail) 0 (Or.inr ⟨tail,rfl⟩)
    | cons v row =>
      let rest := encodeSteinerUnaryRoundPriorVector row++hopReadRowEnd::tail
      let word := hopReadTallies v++hopReadFieldEnd::rest
      have first := hopReadThen (hopReadOne (hopReadFieldHere word)) (hopReadOne (hopReadInspectField v rest))
      have take := hopReadTakeField v rest [hopReadFieldEnd]
      have last := hopReadDrain rest 0 0 (hopReadTallies v++[hopReadFieldEnd])
      have all := hopReadThen (hopReadThen first take) last
      change HopReadRun (hopReadCfg (some .field) (encodeSteinerUnaryRoundPriorVector (v::row)++hopReadRowEnd::tail)
        0 0 []) (hopReadCfg none [] 0 0 (hopReadTallies v++[hopReadFieldEnd])) _
      rw [hopReadPriorCons,List.append_assoc,List.cons_append]
      apply hopReadWithin all
      change 1+1+(v+1)+(rest.length+0+0+3) ≤ word.length+0+5
      simp only [word,List.length_append,List.length_replicate,List.length_cons]
      omega
  | succ c ih =>
    cases row with
    | nil => exact hopReadMissingField (hopReadRowEnd::tail) (c+1) (Or.inr ⟨tail,rfl⟩)
    | cons v row =>
      let rest := encodeSteinerUnaryRoundPriorVector row++hopReadRowEnd::tail
      let word := hopReadTallies v++hopReadFieldEnd::rest
      have first := hopReadThen (hopReadOne (hopReadFieldMore word c)) (hopReadSkipField v rest c)
      have all := hopReadThen first (ih row)
      change HopReadRun (hopReadCfg (some .field) (encodeSteinerUnaryRoundPriorVector (v::row)++hopReadRowEnd::tail)
        0 (c+1) []) (hopReadCfg none [] 0 0 (encodeSteinerUnaryHopLookupResult row[c]?)) _
      rw [hopReadPriorCons,List.append_assoc,List.cons_append]
      apply hopReadWithin all
      change 1+(v+1)+(rest.length+c+5) ≤ word.length+(c+1)+5
      simp only [word,List.length_append,List.length_replicate,List.length_cons]
      omega

private def hopReadMissingRow (r c : ℕ) :
    HopReadRun (hopReadCfg (some .row) [] r c []) (hopReadCfg none [] 0 0 []) (0+r+c+7) := by
  cases r with
  | zero =>
    have all := hopReadThen (hopReadOne (hopReadRowHere [] c)) (hopReadMissingField [] c (Or.inl rfl))
    exact hopReadWithin all (by simp only [List.length_nil]; omega)
  | succ r =>
    have first := hopReadThen (hopReadOne (hopReadRowMore [] r c)) (hopReadOne (hopReadSkipRowEmpty r c))
    have all := hopReadThen first (hopReadDrain [] r c [])
    exact hopReadWithin all (by simp only [List.length_nil]; omega)

private def hopReadRows (rows : List (List ℕ)) (r c : ℕ) :
    let word := encodeSteinerUnaryRoundDistances rows
    let value := rows[r]?.bind fun row => row[c]?
    HopReadRun (hopReadCfg (some .row) word r c [])
      (hopReadCfg none [] 0 0 (encodeSteinerUnaryHopLookupResult value)) (word.length+r+c+7) := by
  induction r generalizing rows with
  | zero =>
    cases rows with
    | nil => exact hopReadMissingRow 0 c
    | cons row rows =>
      let rest := encodeSteinerUnaryRoundDistances rows
      let word := encodeSteinerUnaryRoundPriorVector row++hopReadRowEnd::rest
      have all := hopReadThen (hopReadOne (hopReadRowHere word c)) (hopReadFields row rest c)
      dsimp only
      rw [hopReadRowsCons]
      apply hopReadWithin all
      change 1+(word.length+c+5) ≤ word.length+0+c+7
      omega
  | succ r ih =>
    cases rows with
    | nil => exact hopReadMissingRow (r+1) c
    | cons row rows =>
      let rest := encodeSteinerUnaryRoundDistances rows
      let head := encodeSteinerUnaryRoundPriorVector row
      let word := head++hopReadRowEnd::rest
      have first := hopReadThen (hopReadOne (hopReadRowMore word r c)) (hopReadSkipRow head rest r c (hopReadPriorNoRowEnd row))
      have all := hopReadThen first (ih rows)
      dsimp only
      rw [hopReadRowsCons]
      apply hopReadWithin all
      change 1+(head.length+1)+(rest.length+r+c+7) ≤ word.length+(r+1)+c+7
      simp only [word,List.length_append,List.length_cons]
      omega

/-- The query indices precede the native count and distance rows. -/
structure SteinerUnaryHopLookupRequest where
  target : ℕ
  source : ℕ
  size : ℕ
  rows : List (List ℕ)

def encodeSteinerUnaryHopLookupRequest (input : SteinerUnaryHopLookupRequest) : List HopReadSymbol :=
  encodeSteinerUnaryRoundPriorVector [input.target,input.source]++
    encodeSteinerUnaryRoundCap input.size++encodeSteinerUnaryRoundDistances input.rows

def steinerUnaryHopLookupAnswer (input : SteinerUnaryHopLookupRequest) : List HopReadSymbol :=
  encodeSteinerUnaryHopLookupResult (input.rows[input.target]?.bind fun row => row[input.source]?)

private theorem hopReadInit (word : List HopReadSymbol) :
    initList steinerUnaryHopLookupMachine word = hopReadCfg (some (.loadHeader .target)) word 0 0 [] := by
  apply congrArg (fun stk : Fin 4 → List HopReadSymbol =>
    (⟨some (.loadHeader .target),none,stk⟩ : steinerUnaryHopLookupMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopReadHalt (word : List HopReadSymbol) :
    haltList steinerUnaryHopLookupMachine word = hopReadCfg none [] 0 0 word := by
  apply congrArg (fun stk : Fin 4 → List HopReadSymbol =>
    (⟨none,none,stk⟩ : steinerUnaryHopLookupMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Read any supplied table entry, including zero and absent rows or
fields, with at most twice the frame length plus four transitions. -/
def steinerUnaryHopLookupMachine_run (request : SteinerUnaryHopLookupRequest) :
    let input := encodeSteinerUnaryHopLookupRequest request
    TM2OutputsInTime steinerUnaryHopLookupMachine input (some (steinerUnaryHopLookupAnswer request)) (2*input.length+4) := by
  obtain ⟨r,c,n,rows⟩ := request
  let R := encodeSteinerUnaryRoundDistances rows
  let size := hopReadTallies n++hopReadSizeEnd::R
  let source := hopReadTallies c++hopReadFieldEnd::size
  let input := hopReadTallies r++hopReadFieldEnd::source
  have targetRun := hopReadHeaderRun .target r source 0 0
  have sourceRun := hopReadHeaderRun .source c size r 0
  have sizeRun := hopReadHeaderRun .size n R r c
  have rowsRun := hopReadRows rows r c
  simp only [hopReadHeaderExtraTarget,hopReadHeaderExtraSource,Nat.zero_add,Nat.add_zero] at targetRun sourceRun sizeRun
  have all := hopReadThen (hopReadThen (hopReadThen targetRun sourceRun) sizeRun) rowsRun
  have frame : encodeSteinerUnaryHopLookupRequest ⟨r,c,n,rows⟩ = input := by
    change (encodeSteinerUnaryRoundPriorVector [r,c]++encodeSteinerUnaryRoundCap n)++R = input
    have empty : encodeSteinerUnaryRoundPriorVector [] = [] := rfl
    rw [hopReadPriorCons,hopReadPriorCons,empty]
    simp only [encodeSteinerUnaryRoundCap,List.append_assoc,List.cons_append,List.nil_append,
      input,source,size,hopReadTallies,hopReadTally,hopReadSizeEnd]
  change HopReadRun (initList steinerUnaryHopLookupMachine (encodeSteinerUnaryHopLookupRequest ⟨r,c,n,rows⟩))
    (haltList steinerUnaryHopLookupMachine (steinerUnaryHopLookupAnswer ⟨r,c,n,rows⟩)) _
  rw [frame,hopReadInit,hopReadHalt]
  apply hopReadWithin all
  change r+1+(c+1)+(n+1)+(R.length+r+c+7) ≤ 2*input.length+4
  simp only [input,source,size,List.length_append,List.length_replicate,List.length_cons]
  omega

/-- The table exactly agrees with the target-major layout of the
native all-target computation, including the unreachable sentinel. -/
def steinerUnaryHopLookupMachine_graph {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryRoundPriorVector [target.val,source.val]++steinerUnaryHopTableAnswer G
    TM2OutputsInTime steinerUnaryHopLookupMachine input
      (some (encodeSteinerUnaryHopLookupResult (some (hops G source target)))) (2*input.length+4) := by
  let rows := List.ofFn (fun t : Fin n => List.ofFn fun s : Fin n => hops G s t)
  let request : SteinerUnaryHopLookupRequest := ⟨target.val,source.val,n,rows⟩
  have input : encodeSteinerUnaryHopLookupRequest request =
      encodeSteinerUnaryRoundPriorVector [target.val,source.val]++steinerUnaryHopTableAnswer G := by
    rw [steinerUnaryHopTableAnswer_columns]
    exact List.append_assoc _ _ _
  have answer : steinerUnaryHopLookupAnswer request = encodeSteinerUnaryHopLookupResult (some (hops G source target)) := by
    have targetBound : target.val < rows.length := by simp [rows]
    have sourceBound : source.val < (List.ofFn fun s : Fin n => hops G s target).length := by simp
    change encodeSteinerUnaryHopLookupResult (rows[target.val]?.bind fun row => row[source.val]?) = _
    rw [List.getElem?_eq_getElem targetBound]
    simp only [rows,List.getElem_ofFn,Option.bind_some,Fin.eta,List.getElem?_eq_getElem sourceBound]
  have run := steinerUnaryHopLookupMachine_run request
  change TM2OutputsInTime steinerUnaryHopLookupMachine (encodeSteinerUnaryHopLookupRequest request)
    (some (steinerUnaryHopLookupAnswer request)) (2*(encodeSteinerUnaryHopLookupRequest request).length+4) at run
  rw [input,answer] at run
  exact run

/-- The lookup bound is linear in the entire query and table frame. -/
noncomputable def steinerUnaryHopLookupMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryHopLookupRequest id steinerUnaryHopLookupAnswer where
  tm := steinerUnaryHopLookupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 4
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryHopLookupMachine_run request

end OnlineReachabilityPreservers
