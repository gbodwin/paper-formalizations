import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestPairEnumerationMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankPriceMachine

/-! Reuse the original graph and dimensions to assemble every ranked candidate price frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Packet boundaries live outside the entire ranked price alphabet. -/
abbrev SteinerForestPriceFramesSymbol := Unit ⊕ SteinerForestArcPriceSymbol

/-- The two common prefixes and an ordered stream of unary rank pairs. -/
abbrev SteinerForestPriceFramesInput :=
  List SteinerForestArcPriceSymbol × List SteinerForestArcPriceSymbol × List (ℕ × ℕ)

private def priceFramesBoundary : SteinerForestPriceFramesSymbol := .inl ()
private def priceFramesRankSymbol (symbol : Option Bool) : SteinerForestArcPriceSymbol :=
  embedSteinerUnaryForestRankSymbol (.inr symbol)

/-- Retag a unary rank-row symbol for the price packet machine. -/
def steinerForestPriceFramesRowSymbol (symbol : Option Bool) : SteinerForestPriceFramesSymbol :=
  .inr (priceFramesRankSymbol symbol)

private def priceFramesTally := steinerForestPriceFramesRowSymbol (some true)
private def priceFramesMark := steinerForestPriceFramesRowSymbol none
private def priceFramesUnary (rank : ℕ) := List.replicate rank priceFramesTally
private def priceFramesPrefix (word : List SteinerForestArcPriceSymbol) : List SteinerForestPriceFramesSymbol :=
  word.map Sum.inr
private def priceFramesRows (rows : List (ℕ × ℕ)) : List SteinerForestPriceFramesSymbol :=
  (encodeSteinerUnaryArcRows rows).map steinerForestPriceFramesRowSymbol

/-- Store each shared prefix once, followed by the original ordered rank rows. -/
def encodeSteinerUnaryForestPriceFrames (input : SteinerForestPriceFramesInput) : List SteinerForestPriceFramesSymbol :=
  priceFramesPrefix input.1++priceFramesBoundary::
    (priceFramesPrefix input.2.1++priceFramesBoundary::priceFramesRows input.2.2)

private def priceFramesPacket (first second : List SteinerForestArcPriceSymbol) (pair : ℕ × ℕ) :
    List SteinerForestPriceFramesSymbol :=
  priceFramesPrefix first++priceFramesUnary pair.1++
    priceFramesPrefix second++priceFramesUnary pair.2++[priceFramesBoundary]

/-- The list of fully assembled price inputs, with one outer boundary per query. -/
def steinerUnaryForestPriceFramesAnswer (input : SteinerForestPriceFramesInput) : List SteinerForestPriceFramesSymbol :=
  input.2.2.flatMap (priceFramesPacket input.1 input.2.1)

private theorem priceFramesRows_cons (a b : ℕ) (rows : List (ℕ × ℕ)) :
    priceFramesRows ((a,b)::rows) =
      priceFramesUnary a++priceFramesMark::(priceFramesUnary b++priceFramesMark::priceFramesRows rows) := by
  simp only [priceFramesRows,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_cons,List.map_replicate,
    priceFramesUnary,priceFramesTally,priceFramesMark]

private abbrev PriceFramesSymbol := SteinerForestPriceFramesSymbol
private inductive PriceFramesLabel where
  | readFirst | restoreFirst | readSecond | restoreSecond | next
  | copyFirst | keepFirst | leftRank | copySecond | keepSecond | rightRank
  | clearFirst | clearSecond | output
  deriving DecidableEq

private instance : Fintype PriceFramesLabel where
  elems := {.readFirst,.restoreFirst,.readSecond,.restoreSecond,.next,.copyFirst,.keepFirst,.leftRank,
    .copySecond,.keepSecond,.rightRank,.clearFirst,.clearSecond,.output}
  complete label := by cases label <;> decide

private abbrev PriceFramesRegister := Option PriceFramesSymbol
private abbrev PriceFramesTapes := Fin 6 → List PriceFramesSymbol
private abbrev PriceFramesCode := StackMachineTag.Program (Fin 6) PriceFramesSymbol PriceFramesLabel PriceFramesRegister

private def priceFramesMove (source destination : Fin 6) (apart : source ≠ destination)
    (delimiter : Option PriceFramesSymbol) (insert : List PriceFramesSymbol)
    (again : PriceFramesLabel) (after : Option PriceFramesLabel) :
    StackPrefixMove (Fin 6) PriceFramesSymbol PriceFramesLabel PriceFramesRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priceFramesReadFirst := priceFramesMove 0 3 (by decide) (some priceFramesBoundary) [] .readFirst (some .restoreFirst)
private def priceFramesRestoreFirst := priceFramesMove 3 1 (by decide) none [] .restoreFirst (some .readSecond)
private def priceFramesReadSecond := priceFramesMove 0 3 (by decide) (some priceFramesBoundary) [] .readSecond (some .restoreSecond)
private def priceFramesRestoreSecond := priceFramesMove 3 2 (by decide) none [] .restoreSecond (some .next)
private def priceFramesLeftRank := priceFramesMove 0 4 (by decide) (some priceFramesMark) [] .leftRank (some .copySecond)
private def priceFramesRightRank := priceFramesMove 0 4 (by decide) (some priceFramesMark) [priceFramesBoundary] .rightRank (some .next)
private def priceFramesOutput := priceFramesMove 4 5 (by decide) none [] .output none

private def priceFramesCopy (source : Fin 6) (scratch : source ≠ 3) (destination : source ≠ 4)
    (scan restore after : PriceFramesLabel) : StackWordCopy (Fin 6) PriceFramesSymbol PriceFramesLabel PriceFramesRegister where
  source := source
  scratch := 3
  destination := 4
  source_scratch := scratch
  source_destination := destination
  scratch_destination := by decide
  scan := scan
  restore := restore
  after := some after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priceFramesCopyFirst := priceFramesCopy 1 (by decide) (by decide) .copyFirst .keepFirst .leftRank
private def priceFramesCopySecond := priceFramesCopy 2 (by decide) (by decide) .copySecond .keepSecond .rightRank

private def priceFramesGoto (label : PriceFramesLabel) : PriceFramesCode :=
  load (fun _ => none) (goto fun _ => label)

private def priceFramesClear (slot : Fin 6) (again after : PriceFramesLabel) : PriceFramesCode :=
  pop slot (fun _ seen => seen) <|
    branch Option.isSome (priceFramesGoto again) (priceFramesGoto after)

private def priceFramesProgram : PriceFramesLabel → PriceFramesCode
  | .readFirst => priceFramesReadFirst.code
  | .restoreFirst => priceFramesRestoreFirst.code
  | .readSecond => priceFramesReadSecond.code
  | .restoreSecond => priceFramesRestoreSecond.code
  | .next => peek 0 (fun _ seen => seen) <|
    branch Option.isSome (priceFramesGoto .copyFirst) (priceFramesGoto .clearFirst)
  | .copyFirst => priceFramesCopyFirst.scanCode
  | .keepFirst => priceFramesCopyFirst.restorePart.code
  | .leftRank => priceFramesLeftRank.code
  | .copySecond => priceFramesCopySecond.scanCode
  | .keepSecond => priceFramesCopySecond.restorePart.code
  | .rightRank => priceFramesRightRank.code
  | .clearFirst => priceFramesClear 1 .clearFirst .clearSecond
  | .clearSecond => priceFramesClear 2 .clearSecond .output
  | .output => priceFramesOutput.code

/-- Two preserved prefix tapes supply each candidate's ranked price frame. -/
abbrev steinerUnaryForestPriceFramesMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 5
  Γ _ := PriceFramesSymbol
  Λ := PriceFramesLabel
  σ := PriceFramesRegister
  m := priceFramesProgram
  main := .readFirst
  initialState := none

private def priceFramesTapes (raw first second scratch stream output : List PriceFramesSymbol) : PriceFramesTapes :=
  ![raw,first,second,scratch,stream,output]

private def priceFramesCfg (label : Option PriceFramesLabel) (raw first second scratch stream output : List PriceFramesSymbol) :
    steinerUnaryForestPriceFramesMachine.Cfg := ⟨label,none,priceFramesTapes raw first second scratch stream output⟩

private abbrev PriceFramesRun (a b : steinerUnaryForestPriceFramesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPriceFramesMachine.step a (some b) clock

private def priceFramesOne {a b : steinerUnaryForestPriceFramesMachine.Cfg}
    (step : steinerUnaryForestPriceFramesMachine.step a = some b) : PriceFramesRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def priceFramesThen {a b c : steinerUnaryForestPriceFramesMachine.Cfg} {x y : ℕ}
    (first : PriceFramesRun a b x) (next : PriceFramesRun b c y) : PriceFramesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem priceFramesInit (raw : List PriceFramesSymbol) :
    initList steinerUnaryForestPriceFramesMachine raw = priceFramesCfg (some .readFirst) raw [] [] [] [] [] := by
  apply congrArg (fun stk : PriceFramesTapes =>
    (⟨some .readFirst,none,stk⟩ : steinerUnaryForestPriceFramesMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem priceFramesHalt (output : List PriceFramesSymbol) :
    haltList steinerUnaryForestPriceFramesMachine output = priceFramesCfg none [] [] [] [] [] output := by
  apply congrArg (fun stk : PriceFramesTapes => (⟨none,none,stk⟩ : steinerUnaryForestPriceFramesMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem priceFramesAllowed (word : List SteinerForestArcPriceSymbol) {symbol : PriceFramesSymbol}
    (present : symbol ∈ priceFramesPrefix word) : ∃ value, symbol = Sum.inr value := by
  obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
  exact ⟨value,rfl⟩

private def priceFramesPrepareFirst (first : List SteinerForestArcPriceSymbol) (rest : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .readFirst) (priceFramesPrefix first++priceFramesBoundary::rest) [] [] [] [] [])
      (priceFramesCfg (some .readSecond) rest (priceFramesPrefix first) [] [] [] []) (2*first.length+2) := by
  let saved := priceFramesPrefix first
  let initial := priceFramesTapes (saved++priceFramesBoundary::rest) [] [] [] [] []
  let middle := priceFramesTapes rest [] [] saved.reverse [] []
  have read := priceFramesReadFirst.run (host := priceFramesProgram) rfl saved (priceFramesBoundary::rest) initial rfl
    (fun symbol present => by obtain ⟨_,rfl⟩ := priceFramesAllowed first present; rfl) rfl
  have preview : priceFramesReadFirst.afterTapes saved (priceFramesBoundary::rest) initial = middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceFramesReadFirst,priceFramesMove,initial,middle,priceFramesTapes]
  rw [preview] at read
  have restore := priceFramesRestoreFirst.runAll (host := priceFramesProgram) rfl saved.reverse middle rfl rfl
  have restored : priceFramesRestoreFirst.afterTapes saved.reverse [] middle = priceFramesTapes rest saved [] [] [] [] := by
    funext slot
    fin_cases slot <;>
      simp [StackPrefixMove.afterTapes,priceFramesRestoreFirst,priceFramesMove,middle,priceFramesTapes]
  rw [restored] at restore
  have total := priceFramesThen read restore
  change PriceFramesRun (priceFramesCfg (some .readFirst) (saved++priceFramesBoundary::rest) [] [] [] [] [])
    (priceFramesCfg (some .readSecond) rest saved [] [] [] []) (saved.length+1+(saved.reverse.length+1)) at total
  simpa only [List.length_reverse,saved,priceFramesPrefix,List.length_map,
    show first.length+1+(first.length+1) = 2*first.length+2 by omega] using total

private def priceFramesPrepareSecond (first second : List SteinerForestArcPriceSymbol) (rest : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .readSecond) (priceFramesPrefix second++priceFramesBoundary::rest)
        (priceFramesPrefix first) [] [] [] [])
      (priceFramesCfg (some .next) rest (priceFramesPrefix first) (priceFramesPrefix second) [] [] []) (2*second.length+2) := by
  let saved := priceFramesPrefix second
  let initial := priceFramesTapes (saved++priceFramesBoundary::rest) (priceFramesPrefix first) [] [] [] []
  let middle := priceFramesTapes rest (priceFramesPrefix first) [] saved.reverse [] []
  have read := priceFramesReadSecond.run (host := priceFramesProgram) rfl saved (priceFramesBoundary::rest) initial rfl
    (fun symbol present => by obtain ⟨_,rfl⟩ := priceFramesAllowed second present; rfl) rfl
  have preview : priceFramesReadSecond.afterTapes saved (priceFramesBoundary::rest) initial = middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceFramesReadSecond,priceFramesMove,initial,middle,priceFramesTapes]
  rw [preview] at read
  have restore := priceFramesRestoreSecond.runAll (host := priceFramesProgram) rfl saved.reverse middle rfl rfl
  have restored : priceFramesRestoreSecond.afterTapes saved.reverse [] middle =
      priceFramesTapes rest (priceFramesPrefix first) saved [] [] [] := by
    funext slot
    fin_cases slot <;>
      simp [StackPrefixMove.afterTapes,priceFramesRestoreSecond,priceFramesMove,middle,priceFramesTapes]
  rw [restored] at restore
  have total := priceFramesThen read restore
  change PriceFramesRun (priceFramesCfg (some .readSecond) (saved++priceFramesBoundary::rest) (priceFramesPrefix first) [] [] [] [])
    (priceFramesCfg (some .next) rest (priceFramesPrefix first) saved [] [] []) (saved.length+1+(saved.reverse.length+1)) at total
  simpa only [List.length_reverse,saved,priceFramesPrefix,List.length_map,
    show second.length+1+(second.length+1) = 2*second.length+2 by omega] using total

private def priceFramesOneRow (first second : List SteinerForestArcPriceSymbol) (a b : ℕ)
    (rest stream : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .next)
        (priceFramesUnary a++priceFramesMark::(priceFramesUnary b++priceFramesMark::rest))
        (priceFramesPrefix first) (priceFramesPrefix second) [] stream [])
      (priceFramesCfg (some .next) rest (priceFramesPrefix first) (priceFramesPrefix second) []
        ((priceFramesPacket first second (a,b)).reverse++stream) [])
      (2*first.length+2*second.length+a+b+7) := by
  let P := priceFramesPrefix first
  let Q := priceFramesPrefix second
  let A := priceFramesUnary a
  let B := priceFramesUnary b
  let tail := B++priceFramesMark::rest
  let raw := A++priceFramesMark::tail
  let one := P.reverse++stream
  let two := A.reverse++one
  let three := Q.reverse++two
  let state (raw out : List PriceFramesSymbol) := priceFramesTapes raw P Q [] out []
  have start : PriceFramesRun (priceFramesCfg (some .next) raw P Q [] stream [])
      (priceFramesCfg (some .copyFirst) raw P Q [] stream []) 1 := by
    apply priceFramesOne
    cases a <;> rfl
  have copyFirst := priceFramesCopyFirst.run (host := priceFramesProgram) rfl rfl P (state raw stream) rfl rfl
  have copiedFirst : Function.update (state raw stream) 4 one = state raw one := by
    funext slot
    fin_cases slot <;> rfl
  change PriceFramesRun (priceFramesCfg (some .copyFirst) raw P Q [] stream [])
    ⟨some .leftRank,none,Function.update (state raw stream) 4 one⟩ (2*P.length+2) at copyFirst
  rw [copiedFirst] at copyFirst
  have left := priceFramesLeftRank.runUnary (host := priceFramesProgram) rfl priceFramesTally a
    (priceFramesMark::tail) (state raw one) rfl rfl rfl
  change PriceFramesRun (priceFramesCfg (some .leftRank) raw P Q [] one [])
    ⟨some .copySecond,none,priceFramesLeftRank.afterTapes A (priceFramesMark::tail) (state raw one)⟩ (a+1) at left
  have movedLeft : priceFramesLeftRank.afterTapes A (priceFramesMark::tail) (state raw one) = state tail two := by
    funext slot
    fin_cases slot <;> rfl
  rw [movedLeft] at left
  have copySecond := priceFramesCopySecond.run (host := priceFramesProgram) rfl rfl Q (state tail two) rfl rfl
  have copiedSecond : Function.update (state tail two) 4 three = state tail three := by
    funext slot
    fin_cases slot <;> rfl
  change PriceFramesRun (priceFramesCfg (some .copySecond) tail P Q [] two [])
    ⟨some .rightRank,none,Function.update (state tail two) 4 three⟩ (2*Q.length+2) at copySecond
  rw [copiedSecond] at copySecond
  have right := priceFramesRightRank.runUnary (host := priceFramesProgram) rfl priceFramesTally b
    (priceFramesMark::rest) (state tail three) rfl rfl rfl
  change PriceFramesRun (priceFramesCfg (some .rightRank) tail P Q [] three [])
    ⟨some .next,none,priceFramesRightRank.afterTapes B (priceFramesMark::rest) (state tail three)⟩ (b+1) at right
  have movedRight : priceFramesRightRank.afterTapes B (priceFramesMark::rest) (state tail three) =
      state rest ((priceFramesPacket first second (a,b)).reverse++stream) := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceFramesRightRank,priceFramesMove,state,priceFramesTapes,
      priceFramesPacket,P,Q,A,B,one,two,three,List.reverse_append,List.append_assoc]
  rw [movedRight] at right
  have total := priceFramesThen (priceFramesThen (priceFramesThen (priceFramesThen start copyFirst) left) copySecond) right
  change PriceFramesRun (priceFramesCfg (some .next) raw P Q [] stream [])
    (priceFramesCfg (some .next) rest P Q [] ((priceFramesPacket first second (a,b)).reverse++stream) [])
    (1+(2*P.length+2)+(a+1)+(2*Q.length+2)+(b+1)) at total
  simpa only [raw,tail,A,B,P,Q,priceFramesPrefix,List.length_map,
    show 1+(2*first.length+2)+(a+1)+(2*second.length+2)+(b+1) =
      2*first.length+2*second.length+a+b+7 by omega] using total

private def priceFramesAllRows (first second : List SteinerForestArcPriceSymbol) (rows : List (ℕ × ℕ))
    (stream : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .next) (priceFramesRows rows) (priceFramesPrefix first)
        (priceFramesPrefix second) [] stream [])
      (priceFramesCfg (some .clearFirst) [] (priceFramesPrefix first) (priceFramesPrefix second) []
        ((steinerUnaryForestPriceFramesAnswer (first,second,rows)).reverse++stream) [])
      ((priceFramesRows rows).length+rows.length*(2*first.length+2*second.length+5)+1) := by
  induction rows generalizing stream with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact priceFramesOne (by rfl)
  | cons pair rows ih =>
    obtain ⟨a,b⟩ := pair
    have row := priceFramesOneRow first second a b (priceFramesRows rows) stream
    have rest := ih ((priceFramesPacket first second (a,b)).reverse++stream)
    have total := priceFramesThen row rest
    rw [priceFramesRows_cons]
    simp only [steinerUnaryForestPriceFramesAnswer,List.flatMap_cons,List.reverse_append,List.append_assoc]
    refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
    simp only [List.length_append,List.length_cons,priceFramesUnary,List.length_replicate,Nat.succ_mul]
    omega

private theorem priceFramesClearFirstStep (first second stream : List PriceFramesSymbol) :
    steinerUnaryForestPriceFramesMachine.step (priceFramesCfg (some .clearFirst) [] first second [] stream []) =
      some (priceFramesCfg (some (if first.isEmpty then .clearSecond else .clearFirst)) [] first.tail second [] stream []) := by
  cases first <;>
    change some (⟨some _,none,Function.update (priceFramesTapes [] _ second [] stream []) 1 _⟩ :
      steinerUnaryForestPriceFramesMachine.Cfg) = some ⟨some _,none,priceFramesTapes [] _ second [] stream []⟩ <;>
    congr 2 <;> (funext slot; fin_cases slot <;> rfl)

private def priceFramesClearFirst (first second stream : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .clearFirst) [] first second [] stream [])
      (priceFramesCfg (some .clearSecond) [] [] second [] stream []) (first.length+1) := by
  induction first with
  | nil => exact priceFramesOne (priceFramesClearFirstStep [] second stream)
  | cons symbol rest ih =>
    have step : PriceFramesRun (priceFramesCfg (some .clearFirst) [] (symbol::rest) second [] stream [])
        (priceFramesCfg (some .clearFirst) [] rest second [] stream []) 1 :=
      priceFramesOne (priceFramesClearFirstStep (symbol::rest) second stream)
    simpa only [List.length_cons,Nat.add_comm] using priceFramesThen step ih

private theorem priceFramesClearSecondStep (second stream : List PriceFramesSymbol) :
    steinerUnaryForestPriceFramesMachine.step (priceFramesCfg (some .clearSecond) [] [] second [] stream []) =
      some (priceFramesCfg (some (if second.isEmpty then .output else .clearSecond)) [] [] second.tail [] stream []) := by
  cases second <;>
    change some (⟨some _,none,Function.update (priceFramesTapes [] [] _ [] stream []) 2 _⟩ :
      steinerUnaryForestPriceFramesMachine.Cfg) = some ⟨some _,none,priceFramesTapes [] [] _ [] stream []⟩ <;>
    congr 2 <;> (funext slot; fin_cases slot <;> rfl)

private def priceFramesClearSecond (second stream : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .clearSecond) [] [] second [] stream [])
      (priceFramesCfg (some .output) [] [] [] [] stream []) (second.length+1) := by
  induction second with
  | nil => exact priceFramesOne (priceFramesClearSecondStep [] stream)
  | cons symbol rest ih =>
    have step : PriceFramesRun (priceFramesCfg (some .clearSecond) [] [] (symbol::rest) [] stream [])
        (priceFramesCfg (some .clearSecond) [] [] rest [] stream []) 1 :=
      priceFramesOne (priceFramesClearSecondStep (symbol::rest) stream)
    simpa only [List.length_cons,Nat.add_comm] using priceFramesThen step ih

private def priceFramesOutputRun (answer : List PriceFramesSymbol) :
    PriceFramesRun (priceFramesCfg (some .output) [] [] [] [] answer.reverse [])
      (priceFramesCfg none [] [] [] [] [] answer) (answer.length+1) := by
  let initial := priceFramesTapes [] [] [] [] answer.reverse []
  have moved := priceFramesOutput.runAll (host := priceFramesProgram) rfl answer.reverse initial rfl rfl
  have tapes : priceFramesOutput.afterTapes answer.reverse [] initial = priceFramesTapes [] [] [] [] [] answer := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceFramesOutput,priceFramesMove,initial,priceFramesTapes]
  rw [tapes,List.length_reverse] at moved
  exact moved

private theorem priceFramesRows_length_ge (rows : List (ℕ × ℕ)) : rows.length ≤ (priceFramesRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons pair rows ih =>
    obtain ⟨a,b⟩ := pair
    rw [priceFramesRows_cons]
    simp only [List.length_cons,List.length_append]
    omega

private theorem priceFramesAnswer_length (first second : List SteinerForestArcPriceSymbol) (rows : List (ℕ × ℕ)) :
    (steinerUnaryForestPriceFramesAnswer (first,second,rows)).length+rows.length =
      (priceFramesRows rows).length+rows.length*(first.length+second.length) := by
  induction rows with
  | nil => simp only [List.length_nil,Nat.zero_mul,Nat.add_zero]; rfl
  | cons pair rows ih =>
    obtain ⟨a,b⟩ := pair
    rw [priceFramesRows_cons]
    simp only [steinerUnaryForestPriceFramesAnswer,List.flatMap_cons,priceFramesPacket,priceFramesPrefix,List.length_map,
      priceFramesUnary,List.length_replicate,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.succ_mul]
    simp only [steinerUnaryForestPriceFramesAnswer] at ih
    omega

private theorem priceFramesInput_length (first second : List SteinerForestArcPriceSymbol) (rows : List (ℕ × ℕ)) :
    (encodeSteinerUnaryForestPriceFrames (first,second,rows)).length =
      first.length+second.length+(priceFramesRows rows).length+2 := by
  simp only [encodeSteinerUnaryForestPriceFrames,priceFramesPrefix,List.length_map,List.length_append,List.length_cons]
  omega

/-- Copying the shared prefixes once per candidate produces a quadratic-size stream. -/
theorem steinerUnaryForestPriceFramesAnswer_length_le (input : SteinerForestPriceFramesInput) :
    let X := (encodeSteinerUnaryForestPriceFrames input).length
    (steinerUnaryForestPriceFramesAnswer input).length ≤ X^2+X := by
  obtain ⟨first,second,rows⟩ := input
  let X := (encodeSteinerUnaryForestPriceFrames (first,second,rows)).length
  have sizes := priceFramesInput_length first second rows
  have rowCount := priceFramesRows_length_ge rows
  have count : rows.length ≤ X := by dsimp only [X]; omega
  have prefixes : first.length+second.length ≤ X := by dsimp only [X]; omega
  have product := Nat.mul_le_mul count prefixes
  have length := priceFramesAnswer_length first second rows
  change (steinerUnaryForestPriceFramesAnswer (first,second,rows)).length ≤ X^2+X
  rw [pow_two]
  dsimp only [X] at *
  omega

/-- The quadratic clock includes all prefix copies, rank transfers and final reversal. -/
def steinerUnaryForestPriceFramesTime (X : ℕ) : ℕ := 3*X^2+10*X+8

/-- Assemble the exact price packets with a native machine on the shared input and rank rows. -/
def steinerUnaryForestPriceFramesMachine_run (input : SteinerForestPriceFramesInput) :
    let raw := encodeSteinerUnaryForestPriceFrames input
    TM2OutputsInTime steinerUnaryForestPriceFramesMachine raw (some (steinerUnaryForestPriceFramesAnswer input))
      (steinerUnaryForestPriceFramesTime raw.length) := by
  obtain ⟨first,second,rows⟩ := input
  let input : SteinerForestPriceFramesInput := (first,second,rows)
  let raw := encodeSteinerUnaryForestPriceFrames input
  let output := steinerUnaryForestPriceFramesAnswer input
  let X := raw.length
  let P := priceFramesPrefix first
  let Q := priceFramesPrefix second
  let R := priceFramesRows rows
  have prepFirst := priceFramesPrepareFirst first (Q++priceFramesBoundary::R)
  have prepSecond := priceFramesPrepareSecond first second R
  have all := priceFramesAllRows first second rows []
  rw [List.append_nil] at all
  have cleanFirst := priceFramesClearFirst P Q output.reverse
  have cleanSecond := priceFramesClearSecond Q output.reverse
  have finish := priceFramesOutputRun output
  have run := priceFramesThen (priceFramesThen (priceFramesThen (priceFramesThen
    (priceFramesThen prepFirst prepSecond) all) cleanFirst) cleanSecond) finish
  change PriceFramesRun (initList _ raw) (haltList _ output) _
  rw [priceFramesInit,priceFramesHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have size : X = first.length+second.length+R.length+2 := priceFramesInput_length first second rows
  have rowCount := priceFramesRows_length_ge rows
  have count : rows.length ≤ X := by change rows.length ≤ R.length at rowCount; omega
  have prefixes : 2*first.length+2*second.length+5 ≤ 2*X+5 := by omega
  have rowCost : rows.length*(2*first.length+2*second.length+5) ≤ 2*(X*X)+5*X :=
    (Nat.mul_le_mul count prefixes).trans_eq (by ring)
  have outputSize : output.length ≤ X^2+X := steinerUnaryForestPriceFramesAnswer_length_le input
  change (2*first.length+2)+(2*second.length+2)+(R.length+rows.length*(2*first.length+2*second.length+5)+1)+
    (P.length+1)+(Q.length+1)+(output.length+1) ≤ steinerUnaryForestPriceFramesTime X
  simp only [P,Q,priceFramesPrefix,List.length_map,steinerUnaryForestPriceFramesTime,pow_two] at *
  omega

/-- The packet preparation clock is polynomial in the actual shared input word. -/
noncomputable def steinerUnaryForestPriceFramesMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestPriceFrames id steinerUnaryForestPriceFramesAnswer where
  tm := steinerUnaryForestPriceFramesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X^2+Polynomial.C 10*Polynomial.X+Polynomial.C 8
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryForestPriceFramesTime]
      using steinerUnaryForestPriceFramesMachine_run input

private def priceFramesDimensions (vertices height : ℕ) : List SteinerForestArcPriceSymbol :=
  (encodeSteinerUnaryForestVertexInput height vertices 0).map priceFramesRankSymbol

/-- The two reusable prefixes of every candidate for one original graph and height. -/
def steinerUnaryForestPriceSharedPrefixes {vertices : ℕ} (height : ℕ)
    (graph : List (Fin vertices × Fin vertices)) : List SteinerForestArcPriceSymbol × List SteinerForestArcPriceSymbol :=
  let dimensions := priceFramesDimensions vertices height
  (encodeSteinerUnaryForestPriceGraphShared graph++Sum.inl false::dimensions,
    embedSteinerUnaryForestRankSymbol (.inl ())::dimensions)

/-- All canonical rank pairs with the two prefixes supplied once. -/
def steinerUnaryForestPriceFramesForGraph {vertices : ℕ} (height : ℕ)
    (graph : List (Fin vertices × Fin vertices)) : SteinerForestPriceFramesInput :=
  let shared := steinerUnaryForestPriceSharedPrefixes height graph
  (shared.1,shared.2,(steinerAllArcQueries (steinerForestNetworkSize vertices height)).map steinerUnaryArcValues)

/-- The rank row payload is exactly the output of native canonical pair enumeration. -/
theorem encodeSteinerUnaryForestPriceFramesForGraph_eq {vertices : ℕ} (height : ℕ)
    (graph : List (Fin vertices × Fin vertices)) :
    let shared := steinerUnaryForestPriceSharedPrefixes height graph
    encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph) =
      shared.1.map Sum.inr++Sum.inl ()::(shared.2.map Sum.inr++Sum.inl ()::
        (steinerUnaryForestPairEnumerationAnswer height vertices).map steinerForestPriceFramesRowSymbol) := rfl

private theorem priceFramesDimensionSplit (vertices height rank : ℕ) :
    (encodeSteinerUnaryForestVertexInput height vertices rank).map priceFramesRankSymbol =
      priceFramesDimensions vertices height++List.replicate rank (priceFramesRankSymbol (some true)) := by
  have split : encodeSteinerUnaryForestVertexInput height vertices rank =
      encodeSteinerUnaryForestVertexInput height vertices 0++List.replicate rank (some true) := by
    change List.replicate vertices (some true)++some false::
      (List.replicate height (some true)++some false::List.replicate rank (some true)) =
      (List.replicate vertices (some true)++some false::(List.replicate height (some true)++[some false]))++
        List.replicate rank (some true)
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [split,List.map_append,List.map_replicate]
  rfl

private theorem priceFramesSharedRankPrice (input : SteinerForestDecodedPriceInput) :
    let shared := steinerUnaryForestPriceSharedPrefixes input.height input.graph
    encodeSteinerUnaryForestRankPrice input =
      shared.1++List.replicate input.left.val (priceFramesRankSymbol (some true))++
      shared.2++List.replicate input.right.val (priceFramesRankSymbol (some true)) := by
  simp only [encodeSteinerUnaryForestRankPrice,encodeSteinerUnaryForestRankPair,
    encodeSteinerUnaryForestPriceGraph_eq_shared,List.map_append,List.map_cons,List.map_map]
  change encodeSteinerUnaryForestPriceGraphShared input.graph++Sum.inl false::
      ((encodeSteinerUnaryForestVertexInput input.height input.vertices input.left.val).map priceFramesRankSymbol++
        embedSteinerUnaryForestRankSymbol (.inl ())::
        (encodeSteinerUnaryForestVertexInput input.height input.vertices input.right.val).map priceFramesRankSymbol) = _
  rw [priceFramesDimensionSplit,priceFramesDimensionSplit]
  simp only [steinerUnaryForestPriceSharedPrefixes,List.append_assoc,List.cons_append]

private theorem priceFramesPacket_eq_rankPrice (input : SteinerForestDecodedPriceInput) :
    let shared := steinerUnaryForestPriceSharedPrefixes input.height input.graph
    priceFramesPacket shared.1 shared.2 (input.left.val,input.right.val) =
      (encodeSteinerUnaryForestRankPrice input).map Sum.inr++[Sum.inl ()] := by
  rw [priceFramesSharedRankPrice]
  simp only [priceFramesPacket,priceFramesPrefix,priceFramesUnary,List.map_append,List.map_replicate,List.append_assoc]
  rfl

/-- Each emitted packet is exactly the native ranked price machine's input for that pair. -/
theorem steinerUnaryForestPriceFramesForGraph_exact {vertices : ℕ} (height : ℕ)
    (graph : List (Fin vertices × Fin vertices)) :
    steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph) =
      (steinerAllArcQueries (steinerForestNetworkSize vertices height)).flatMap (fun arc =>
        (encodeSteinerUnaryForestRankPrice ⟨vertices,height,graph,arc.1,arc.2⟩).map Sum.inr++[Sum.inl ()]) := by
  simp only [steinerUnaryForestPriceFramesAnswer,steinerUnaryForestPriceFramesForGraph,List.flatMap_map]
  apply congrArg (List.flatMap · (steinerAllArcQueries (steinerForestNetworkSize vertices height)))
  funext arc
  exact priceFramesPacket_eq_rankPrice ⟨vertices,height,graph,arc.1,arc.2⟩

/-- The shared input stores the graph once and the complete canonical pair enumeration. -/
theorem encodeSteinerUnaryForestPriceFramesForGraph_length {vertices : ℕ} (height : ℕ)
    (graph : List (Fin vertices × Fin vertices)) :
    let N := steinerForestNetworkSize vertices height
    (encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)).length =
      3*vertices+2*height+(encodeSteinerUnaryGraphHopCodes graph).length+11+N^3+N^2 := by
  have dimensions : (priceFramesDimensions vertices height).length = vertices+height+2 := by
    change ((List.replicate vertices (some true)++some false::(List.replicate height (some true)++[some false])).map
      priceFramesRankSymbol).length = _
    simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
    omega
  rw [encodeSteinerUnaryForestPriceFramesForGraph_eq]
  simp only [steinerUnaryForestPriceSharedPrefixes,List.length_append,List.length_cons,List.length_map,
    encodeSteinerUnaryForestPriceGraphShared_length,dimensions,steinerUnaryForestPairEnumerationAnswer_length]
  omega

end OnlineReachabilityPreservers
