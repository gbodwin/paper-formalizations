import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryUnrankMachine

/-! Compare two native history words and return the child's unique extra label. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- A strict one-label extension returns the extra label. -/
def steinerHistoryChildLabel (parent child : List ℕ) : Option ℕ :=
  if child.dropLast = parent then child.getLast? else none

/-- The comparison recognizes exactly an immediate extension. -/
theorem steinerHistoryChildLabel_some_iff {parent child : List ℕ} {label : ℕ} :
    steinerHistoryChildLabel parent child = some label ↔ child = parent ++ [label] := by
  constructor
  · intro result
    by_cases shorter : child.dropLast = parent
    · simp only [steinerHistoryChildLabel,shorter,ite_true] at result
      have full := List.dropLast_append_getLast? label (by simpa only [Option.mem_def] using result)
      rw [shorter] at full
      exact full.symm
    · simp [steinerHistoryChildLabel,shorter] at result
  · rintro rfl
    simp [steinerHistoryChildLabel]

private abbrev ChildSymbol := Option Bool
private def childTally : ChildSymbol := some true
private def childMark : ChildSymbol := some false
private def childUnary (count : ℕ) : List ChildSymbol := List.replicate count childTally

/-- The parent and child label words are separated by the distinct inner none mark. -/
def encodeSteinerUnaryHistoryChild (input : List ℕ × List ℕ) : List (Option Bool) :=
  encodeSteinerUnaryHistoryLabels input.1 ++ none :: encodeSteinerUnaryHistoryLabels input.2

/-- A positive mark carries the exact extra label, and a negative mark records failure. -/
def encodeSteinerUnaryHistoryChildAnswer (label : Option ℕ) : List (Option Bool) :=
  match label with
  | none => [childMark]
  | some value => childTally :: childUnary value

/-- The answer is the original label on an immediate child. -/
def steinerUnaryHistoryChildAnswer (input : List ℕ × List ℕ) : List (Option Bool) :=
  encodeSteinerUnaryHistoryChildAnswer (steinerHistoryChildLabel input.1 input.2)

private inductive ChildLabel where
  | reverseParent | restoreParent | matchPrefix | scanTail | checkEnd | reject
  deriving DecidableEq

private instance : Fintype ChildLabel where
  elems := {.reverseParent,.restoreParent,.matchPrefix,.scanTail,.checkEnd,.reject}
  complete label := by cases label <;> decide

private abbrev ChildRegister := Option ChildSymbol × Option ChildSymbol
private abbrev ChildCode := StackMachineTag.Program (Fin 4) ChildSymbol ChildLabel ChildRegister
private abbrev ChildTapes := Fin 4 → List ChildSymbol

private def childInitial : ChildRegister := (none,none)
private def childGoto (label : ChildLabel) : ChildCode := load (fun _ => childInitial) (goto fun _ => label)
private def childHalt (mark : ChildSymbol) : ChildCode :=
  push 3 (fun _ => mark) (load (fun _ => childInitial) halt)

private def childRead (slot : Fin 4) (rest : ChildCode) : ChildCode :=
  pop slot (fun _ seen => (seen,none)) rest

private def childParentMove (reverse : Bool) : StackPrefixMove (Fin 4) ChildSymbol ChildLabel ChildRegister where
  source := if reverse then 0 else 1
  destination := if reverse then 1 else 2
  apart := by cases reverse <;> decide
  delimiter := if reverse then some none else none
  insert := []
  again := if reverse then .reverseParent else .restoreParent
  after := some (if reverse then .restoreParent else .matchPrefix)
  initial := childInitial
  record seen := (seen,none)
  read := Prod.fst
  read_record _ := rfl

private def childProgram : ChildLabel → ChildCode
  | .reverseParent => (childParentMove true).code
  | .restoreParent => (childParentMove false).code
  | .matchPrefix =>
    childRead 2 <| branch (fun r => r.1.isSome)
      (pop 0 (fun r seen => (r.1,seen)) <|
        branch (fun r => r.1 == r.2) (childGoto .matchPrefix) (childGoto .reject))
      (childGoto .scanTail)
  | .scanTail =>
    childRead 0 <| branch (fun r => r.1 == some childTally)
      (push 3 (fun _ => childTally) (childGoto .scanTail)) <|
        branch (fun r => r.1 == some childMark) (childGoto .checkEnd) (childGoto .reject)
  | .checkEnd =>
    peek 0 (fun _ seen => (seen,none)) <|
      branch (fun r => r.1.isSome) (childGoto .reject) (childHalt childTally)
  | .reject =>
    childRead 2 <| branch (fun r => r.1.isSome) (childGoto .reject) <|
      childRead 0 <| branch (fun r => r.1.isSome) (childGoto .reject) <|
        childRead 3 <| branch (fun r => r.1.isSome) (childGoto .reject) (childHalt childMark)

/-- Verify that the child history extends the parent by one complete unary label record. -/
abbrev steinerUnaryHistoryChildMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := ChildSymbol
  Λ := ChildLabel
  σ := ChildRegister
  m := childProgram
  main := .reverseParent
  initialState := childInitial

private def childTapes (raw scratch parent answer : List ChildSymbol) : ChildTapes :=
  ![raw,scratch,parent,answer]

private def childCfg (state : Option ChildLabel) (raw scratch parent answer : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.Cfg :=
  ⟨state,childInitial,childTapes raw scratch parent answer⟩

private abbrev ChildRun (a b : steinerUnaryHistoryChildMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryHistoryChildMachine.step a (some b) clock

private def childOne {a b : steinerUnaryHistoryChildMachine.Cfg}
    (step : steinerUnaryHistoryChildMachine.step a = some b) : ChildRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def childThen {a b c : steinerUnaryHistoryChildMachine.Cfg} {x y : ℕ}
    (first : ChildRun a b x) (next : ChildRun b c y) : ChildRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def childWithin {a b : steinerUnaryHistoryChildMachine.Cfg} {x y : ℕ}
    (run : ChildRun a b x) (fits : x ≤ y) : ChildRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def childPrefixRest : List ChildSymbol → List ChildSymbol → Option (List ChildSymbol)
  | [], child => some child
  | _::_, [] => none
  | symbol::parent, next::child => if symbol = next then childPrefixRest parent child else none

private theorem childPrefixRest_some {parent child suffix : List ChildSymbol} :
    childPrefixRest parent child = some suffix ↔ child = parent ++ suffix := by
  induction parent generalizing child with
  | nil => simp [childPrefixRest]
  | cons first parent ih =>
    cases child with
    | nil => simp [childPrefixRest]
    | cons next child =>
      by_cases same : first = next
      · subst next
        simp [childPrefixRest,ih]
      · have apart := Ne.symm same
        simp [childPrefixRest,same,apart]

private def childTailLabel : List ChildSymbol → Option ℕ
  | some true::rest => (childTailLabel rest).map Nat.succ
  | [some false] => some 0
  | _ => none

private theorem childTailLabel_encoded (label : ℕ) :
    childTailLabel (childUnary label ++ [childMark]) = some label := by
  induction label with
  | zero => rfl
  | succ label ih =>
    change (childTailLabel (childUnary label ++ [childMark])).map Nat.succ = some (label+1)
    rw [ih]
    rfl

private theorem childTailLabel_some {word : List ChildSymbol} {label : ℕ} :
    childTailLabel word = some label → word = childUnary label ++ [childMark] := by
  induction word generalizing label with
  | nil => simp [childTailLabel]
  | cons mark rest ih =>
    rcases mark with _ | present
    · simp [childTailLabel]
    · cases present with
      | false =>
        cases rest with
        | nil =>
          intro equal
          have zero : label = 0 := (Option.some.inj equal).symm
          subst label
          rfl
        | cons _ _ => simp [childTailLabel]
      | true =>
        intro equal
        cases parsed : childTailLabel rest with
        | none =>
          change (childTailLabel rest).map Nat.succ = some label at equal
          rw [parsed] at equal
          cases equal
        | some count =>
          change (childTailLabel rest).map Nat.succ = some label at equal
          rw [parsed,Option.map_some] at equal
          have countEq := Option.some.inj equal
          subst label
          rw [ih parsed]
          rfl

private theorem childLabelsAppend (first rest : List ℕ) :
    encodeSteinerUnaryHistoryLabels (first ++ rest) =
      encodeSteinerUnaryHistoryLabels first ++ encodeSteinerUnaryHistoryLabels rest := by
  induction first with
  | nil => rfl
  | cons value first ih =>
    simp only [List.cons_append,encodeSteinerUnaryHistoryLabels,ih,List.append_assoc]

private theorem childLabelsValue (label : ℕ) :
    encodeSteinerUnaryHistoryLabels [label] = childUnary label ++ [childMark] := rfl

private def childDecodeWords (count : ℕ) : List ChildSymbol → List ℕ
  | [] => []
  | some true::rest => childDecodeWords (count+1) rest
  | some false::rest => count :: childDecodeWords 0 rest
  | none::_ => []

private theorem childDecodeUnary (count value : ℕ) (word : List ChildSymbol) :
    childDecodeWords count (childUnary value ++ childMark :: word) = (count+value) :: childDecodeWords 0 word := by
  induction value generalizing count with
  | zero => simp [childUnary,childMark,childDecodeWords]
  | succ value ih =>
    change childDecodeWords (count+1) (childUnary value ++ childMark :: word) = _
    rw [ih]
    congr 1
    omega

private theorem childDecodeEncoded (history : List ℕ) :
    childDecodeWords 0 (encodeSteinerUnaryHistoryLabels history) = history := by
  induction history with
  | nil => rfl
  | cons label history ih =>
    change childDecodeWords 0 (childUnary label ++ childMark :: encodeSteinerUnaryHistoryLabels history) = _
    rw [childDecodeUnary,Nat.zero_add,ih]

private def childWordResult (parent child : List ChildSymbol) : Option ℕ :=
  (childPrefixRest parent child).bind childTailLabel

private theorem childWordResult_some {parent child : List ℕ} {label : ℕ} :
    childWordResult (encodeSteinerUnaryHistoryLabels parent) (encodeSteinerUnaryHistoryLabels child) = some label ↔
      child = parent++[label] := by
  constructor
  · intro selected
    unfold childWordResult at selected
    cases rest : childPrefixRest (encodeSteinerUnaryHistoryLabels parent) (encodeSteinerUnaryHistoryLabels child) with
    | none => rw [rest] at selected; cases selected
    | some suffix =>
      rw [rest] at selected
      change childTailLabel suffix = some label at selected
      have words := childPrefixRest_some.mp rest
      rw [childTailLabel_some selected,← childLabelsValue,← childLabelsAppend] at words
      exact (show Function.LeftInverse (childDecodeWords 0) encodeSteinerUnaryHistoryLabels from childDecodeEncoded).injective words
  · rintro rfl
    have suffix : childPrefixRest (encodeSteinerUnaryHistoryLabels parent)
        (encodeSteinerUnaryHistoryLabels (parent++[label])) = some (childUnary label++[childMark]) :=
      childPrefixRest_some.mpr (by rw [childLabelsAppend,childLabelsValue])
    rw [childWordResult,suffix]
    exact childTailLabel_encoded label

private theorem childWordResult_exact (parent child : List ℕ) :
    childWordResult (encodeSteinerUnaryHistoryLabels parent) (encodeSteinerUnaryHistoryLabels child) =
      steinerHistoryChildLabel parent child := by
  cases result : steinerHistoryChildLabel parent child with
  | some label => exact childWordResult_some.mpr (steinerHistoryChildLabel_some_iff.mp result)
  | none =>
    cases word : childWordResult (encodeSteinerUnaryHistoryLabels parent) (encodeSteinerUnaryHistoryLabels child) with
    | none => rfl
    | some label =>
      have chosen := steinerHistoryChildLabel_some_iff.mpr (childWordResult_some.mp word)
      rw [result] at chosen
      cases chosen

private theorem childCfg_eq {c : steinerUnaryHistoryChildMachine.Cfg} {state : Option ChildLabel}
    {raw scratch parent answer : List ChildSymbol}
    (label : c.l = state) (register : c.var = childInitial)
    (first : c.stk 0 = raw) (second : c.stk 1 = scratch) (third : c.stk 2 = parent) (fourth : c.stk 3 = answer) :
    c = childCfg state raw scratch parent answer := by
  rcases c with ⟨old,seen,tapes⟩
  cases label
  cases register
  apply congrArg (fun word => (⟨old,childInitial,word⟩ : steinerUnaryHistoryChildMachine.Cfg))
  funext slot
  fin_cases slot <;> first | exact first | exact second | exact third | exact fourth

private abbrev childExecuted (label : ChildLabel) (raw scratch parent answer : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.Cfg := TM2.stepAux (childProgram label) childInitial (childTapes raw scratch parent answer)

private theorem childStep {label : ChildLabel} {state : Option ChildLabel}
    {raw scratch parent answer raw' scratch' parent' answer' : List ChildSymbol}
    (next : (childExecuted label raw scratch parent answer).l = state)
    (register : (childExecuted label raw scratch parent answer).var = childInitial)
    (first : (childExecuted label raw scratch parent answer).stk 0 = raw')
    (second : (childExecuted label raw scratch parent answer).stk 1 = scratch')
    (third : (childExecuted label raw scratch parent answer).stk 2 = parent')
    (fourth : (childExecuted label raw scratch parent answer).stk 3 = answer') :
    steinerUnaryHistoryChildMachine.step (childCfg (some label) raw scratch parent answer) =
      some (childCfg state raw' scratch' parent' answer') :=
  congrArg some (childCfg_eq next register first second third fourth)

private theorem childMatchDone (child : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .matchPrefix) child [] [] []) =
      some (childCfg (some .scanTail) child [] [] []) := by
  apply childStep <;> rfl

private theorem childMatchShort (first : ChildSymbol) (parent : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .matchPrefix) [] [] (first::parent) []) =
      some (childCfg (some .reject) [] [] parent []) := by
  apply childStep <;> rfl

private theorem childMatchBoth (first next : ChildSymbol) (parent child : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .matchPrefix) (next::child) [] (first::parent) []) =
      some (childCfg (some (if first = next then .matchPrefix else .reject)) child [] parent []) := by
  fin_cases first <;> fin_cases next <;> apply childStep <;> rfl

private theorem childScanTally (word stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .scanTail) (childTally::word) [] [] stored) =
      some (childCfg (some .scanTail) word [] [] (childTally::stored)) := by
  apply childStep <;> rfl

private theorem childScanMark (word stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .scanTail) (childMark::word) [] [] stored) =
      some (childCfg (some .checkEnd) word [] [] stored) := by
  apply childStep <;> rfl

private theorem childScanBadMark (word stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .scanTail) (none::word) [] [] stored) =
      some (childCfg (some .reject) word [] [] stored) := by
  apply childStep <;> rfl

private theorem childScanExhausted (stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .scanTail) [] [] [] stored) =
      some (childCfg (some .reject) [] [] [] stored) := by
  apply childStep <;> rfl

private theorem childCheckDone (stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .checkEnd) [] [] [] stored) =
      some (childCfg none [] [] [] (childTally::stored)) := by
  apply childStep <;> rfl

private theorem childCheckMore (mark : ChildSymbol) (word stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .checkEnd) (mark::word) [] [] stored) =
      some (childCfg (some .reject) (mark::word) [] [] stored) := by
  apply childStep <;> rfl

private theorem childRejectParent (mark : ChildSymbol) (parent child stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .reject) child [] (mark::parent) stored) =
      some (childCfg (some .reject) child [] parent stored) := by
  apply childStep <;> rfl

private theorem childRejectChild (mark : ChildSymbol) (child stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .reject) (mark::child) [] [] stored) =
      some (childCfg (some .reject) child [] [] stored) := by
  apply childStep <;> rfl

private theorem childRejectAnswer (mark : ChildSymbol) (stored : List ChildSymbol) :
    steinerUnaryHistoryChildMachine.step (childCfg (some .reject) [] [] [] (mark::stored)) =
      some (childCfg (some .reject) [] [] [] stored) := by
  apply childStep <;> rfl

private theorem childRejectDone :
    steinerUnaryHistoryChildMachine.step (childCfg (some .reject) [] [] [] []) =
      some (childCfg none [] [] [] [childMark]) := by
  apply childStep <;> rfl

private def childReject (parent child stored : List ChildSymbol) :
    ChildRun (childCfg (some .reject) child [] parent stored)
      (childCfg none [] [] [] [childMark]) (parent.length+child.length+stored.length+1) := by
  induction parent with
  | cons mark parent ih =>
    exact childWithin (childThen (childOne (childRejectParent mark parent child stored)) ih)
      (by simp only [List.length_cons]; omega)
  | nil =>
    induction child with
    | cons mark child ih =>
      exact childWithin (childThen (childOne (childRejectChild mark child stored)) ih)
        (by simp only [List.length_cons]; omega)
    | nil =>
      induction stored with
      | nil => exact childOne childRejectDone
      | cons mark stored ih =>
        exact childWithin (childThen (childOne (childRejectAnswer mark stored)) ih)
          (by simp only [List.length_cons]; omega)

private def childScan (raw : List ChildSymbol) (stored : ℕ) :
    ChildRun (childCfg (some .scanTail) raw [] [] (childUnary stored))
      (childCfg none [] [] [] (encodeSteinerUnaryHistoryChildAnswer ((childTailLabel raw).map (fun value => stored+value))))
      (2*raw.length+stored+3) := by
  induction raw generalizing stored with
  | nil =>
    apply childWithin (childThen (childOne (childScanExhausted (childUnary stored))) (childReject [] [] (childUnary stored)))
    simp only [childUnary,List.length_replicate,List.length_nil]
    omega
  | cons mark rest ih =>
    cases mark with
    | none =>
      have discard := childReject [] rest (childUnary stored)
      apply childWithin (childThen (childOne (childScanBadMark rest (childUnary stored))) discard)
      simp only [childUnary,List.length_replicate,List.length_nil,List.length_cons]
      omega
    | some mark =>
      cases mark with
      | false =>
        have read := childOne (childScanMark rest (childUnary stored))
        cases rest with
        | nil =>
          apply childWithin (childThen read (childOne (childCheckDone (childUnary stored))))
          simp only [List.length_nil,List.length_cons]
          omega
        | cons next rest =>
          have extra := childOne (childCheckMore next rest (childUnary stored))
          have discard := childReject [] (next::rest) (childUnary stored)
          apply childWithin (childThen (childThen read extra) discard)
          simp only [childUnary,List.length_replicate,List.length_nil,List.length_cons]
          omega
      | true =>
        have read := childOne (childScanTally rest (childUnary stored))
        have next := ih (stored+1)
        have result : (childTailLabel (childTally::rest)).map (fun value => stored+value) =
            (childTailLabel rest).map (fun value => stored+1+value) := by
          change ((childTailLabel rest).map Nat.succ).map (fun value => stored+value) = _
          simp only [Option.map_map,Function.comp_def,Nat.succ_eq_add_one]
          congr 1
          funext value
          omega
        change ChildRun _ (childCfg none [] [] []
          (encodeSteinerUnaryHistoryChildAnswer ((childTailLabel (childTally::rest)).map (fun value => stored+value)))) _
        rw [result]
        apply childWithin (childThen read next)
        simp only [List.length_cons]
        omega

private def childMatch (parent child : List ChildSymbol) :
    ChildRun (childCfg (some .matchPrefix) child [] parent [])
      (childCfg none [] [] [] (encodeSteinerUnaryHistoryChildAnswer (childWordResult parent child)))
      (2*(parent.length+child.length)+4) := by
  induction parent generalizing child with
  | nil =>
    have scan := childScan child 0
    have identity : (childTailLabel child).map (fun value => 0+value) = childWordResult [] child := by
      cases parsed : childTailLabel child <;> simp [childWordResult,childPrefixRest,parsed]
    rw [identity] at scan
    apply childWithin (childThen (childOne (childMatchDone child)) scan)
    simp only [List.length_nil]
    omega
  | cons first parent ih =>
    cases child with
    | nil =>
      have rejected := childReject parent [] []
      apply childWithin (childThen (childOne (childMatchShort first parent)) rejected)
      simp only [List.length_cons,List.length_nil]
      omega
    | cons next child =>
      have matchOne := childOne (childMatchBoth first next parent child)
      by_cases same : first = next
      · subst next
        simp only [ite_true] at matchOne
        have result : childWordResult (first::parent) (first::child) = childWordResult parent child := by
          simp only [childWordResult,childPrefixRest,ite_true]
        rw [result]
        apply childWithin (childThen matchOne (ih child))
        simp only [List.length_cons]
        omega
      · simp only [same,ite_false] at matchOne
        have result : childWordResult (first::parent) (next::child) = none := by
          simp only [childWordResult,childPrefixRest,same,ite_false,Option.bind_none]
        rw [result]
        apply childWithin (childThen matchOne (childReject parent child []))
        simp only [List.length_cons,List.length_nil]
        omega

private theorem childLabelsNoNone (labels : List ℕ) :
    ∀ symbol ∈ encodeSteinerUnaryHistoryLabels labels, symbol ≠ none := by
  induction labels with
  | nil => simp [encodeSteinerUnaryHistoryLabels]
  | cons label labels ih =>
    intro symbol present
    change symbol ∈ childUnary label ++ childMark :: encodeSteinerUnaryHistoryLabels labels at present
    obtain tally | rest := List.mem_append.mp present
    · obtain rfl := List.eq_of_mem_replicate tally
      decide
    · obtain rfl | label := List.mem_cons.mp rest
      · decide
      · exact ih symbol label

private def childPrepare (parent child : List ChildSymbol) (noMark : ∀ a ∈ parent, a ≠ none) :
    ChildRun (childCfg (some .reverseParent) (parent++none::child) [] [] [])
      (childCfg (some .matchPrefix) child [] parent []) (2*parent.length+2) := by
  let first := childParentMove true
  let initial := childTapes (parent++none::child) [] [] []
  let reversed := childTapes child parent.reverse [] []
  let second := childParentMove false
  have allowed (mark : ChildSymbol) (present : mark ∈ parent) : first.accept (some mark) = true := by
    simp [first,childParentMove,StackPrefixMove.accept,noMark mark present]
  have move := first.run (host := childProgram) rfl parent (none::child) initial rfl allowed rfl
  have arrange : first.afterTapes parent (none::child) initial = reversed := by
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  rw [arrange] at move
  have unreverse := second.runAll (host := childProgram) rfl parent.reverse reversed rfl rfl
  have place : second.afterTapes parent.reverse [] reversed = childTapes child [] parent [] := by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _)
  rw [place,List.length_reverse] at unreverse
  have left : ChildRun (childCfg (some .reverseParent) (parent++none::child) [] [] [])
      (childCfg (some .restoreParent) child parent.reverse [] []) (parent.length+1) := move
  have right : ChildRun (childCfg (some .restoreParent) child parent.reverse [] [])
      (childCfg (some .matchPrefix) child [] parent []) (parent.length+1) := unreverse
  exact childWithin (childThen left right) (by omega)

private theorem childInit (word : List ChildSymbol) :
    initList steinerUnaryHistoryChildMachine word = childCfg (some .reverseParent) word [] [] [] := by
  apply childCfg_eq <;> rfl

private theorem childDone (word : List ChildSymbol) :
    haltList steinerUnaryHistoryChildMachine word = childCfg none [] [] [] word := by
  apply childCfg_eq <;> rfl

/-- The accept mark and label fit inside the original comparison frame. -/
theorem steinerUnaryHistoryChildAnswer_length_le (input : List ℕ × List ℕ) :
    (steinerUnaryHistoryChildAnswer input).length ≤ (encodeSteinerUnaryHistoryChild input).length := by
  rcases input with ⟨parent,child⟩
  cases result : steinerHistoryChildLabel parent child with
  | none =>
    simp only [steinerUnaryHistoryChildAnswer,result,encodeSteinerUnaryHistoryChildAnswer,
      encodeSteinerUnaryHistoryChild,List.length_append,List.length_cons,List.length_nil]
    omega
  | some label =>
    have decoded := steinerHistoryChildLabel_some_iff.mp result
    rw [steinerUnaryHistoryChildAnswer,result]
    simp only [encodeSteinerUnaryHistoryChildAnswer,encodeSteinerUnaryHistoryChild,decoded,childLabelsAppend,childLabelsValue,
      List.length_append,List.length_cons,List.length_nil,childUnary,List.length_replicate]
    omega

/-- The native comparison returns the exact child label in time linear in the supplied histories. -/
def steinerUnaryHistoryChildMachine_run (input : List ℕ × List ℕ) :
    let word := encodeSteinerUnaryHistoryChild input
    TM2OutputsInTime steinerUnaryHistoryChildMachine word (some (steinerUnaryHistoryChildAnswer input)) (4*word.length+2) := by
  rcases input with ⟨parent,child⟩
  let p := encodeSteinerUnaryHistoryLabels parent
  let c := encodeSteinerUnaryHistoryLabels child
  have setup := childPrepare p c (childLabelsNoNone parent)
  have run := childMatch p c
  change ChildRun (childCfg (some .matchPrefix) c [] p []) (childCfg none [] [] []
    (encodeSteinerUnaryHistoryChildAnswer
      (childWordResult (encodeSteinerUnaryHistoryLabels parent) (encodeSteinerUnaryHistoryLabels child)))) _ at run
  rw [childWordResult_exact] at run
  change ChildRun (initList _ _) (haltList _ _) _
  rw [childInit,childDone]
  apply childWithin (childThen setup run)
  change 2*p.length+2+(2*(p.length+c.length)+4) ≤ 4*(p++none::c).length+2
  simp only [List.length_append,List.length_cons]
  omega

/-- The immediate-child comparison has a uniform linear transition certificate. -/
noncomputable def steinerUnaryHistoryChildMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryHistoryChild id steinerUnaryHistoryChildAnswer where
  tm := steinerUnaryHistoryChildMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 4*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryHistoryChildMachine_run input

end OnlineReachabilityPreservers
