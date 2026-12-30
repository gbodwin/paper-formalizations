import OnlineReachabilityPreservers.SteinerUnaryHopLookupMachine
import OnlineReachabilityPreservers.SteinerDistanceTable

/-! Classify one metric link from its unary distance and original vertex count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev MetricPriceSymbol := SteinerUnaryCappedRowsSymbol
private def metricPriceTally : MetricPriceSymbol := Sum.inr (some true)
private def metricPriceTallies (n : ℕ) : List MetricPriceSymbol := List.replicate n metricPriceTally

/-- A present distance comes from the native hop lookup, including its sentinel. -/
def encodeSteinerUnaryMetricPrice (vertices : ℕ) (distance : Option ℕ) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap vertices++encodeSteinerUnaryHopLookupResult distance

/-- A missing or out-of-range distance is absent. A valid zero is a free link. -/
def steinerBoundedMetricPrice (vertices : ℕ) (distance : Option ℕ) : Option ℕ :=
  distance.filter fun count => decide (count ≤ vertices)

/-- The result marks an absent link, a free link, or a paid link followed by its unary price. -/
def encodeSteinerUnaryMetricPriceResult : Option ℕ → List SteinerUnaryCappedRowsSymbol
  | none => [Sum.inl false]
  | some 0 => [Sum.inl true]
  | some (count+1) => Sum.inr (some false)::metricPriceTallies (count+1)

def steinerUnaryMetricPriceAnswer (vertices : ℕ) (distance : Option ℕ) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryMetricPriceResult (steinerBoundedMetricPrice vertices distance)

private inductive MetricPriceMark where
  | absent | free | paid
  deriving DecidableEq

private instance : Fintype MetricPriceMark where
  elems := {.absent,.free,.paid}
  complete := by intro mark; cases mark <;> simp

private def metricPriceMarkSymbol : MetricPriceMark → MetricPriceSymbol
  | .absent => .inl false
  | .free => .inl true
  | .paid => .inr (some false)

private inductive MetricPriceLabel where
  | cap | price (positive : Bool) | discard | clearWords | finish (mark : MetricPriceMark)
  deriving Fintype

private abbrev MetricPriceCode :=
  StackMachineTag.Program (Fin 3) MetricPriceSymbol MetricPriceLabel (Option MetricPriceSymbol)

private def metricPriceGoto (label : MetricPriceLabel) : MetricPriceCode := load (fun _ => none) (goto fun _ => label)
private def metricPriceHalt : MetricPriceCode := load (fun _ => none) halt
private def metricPricePop (port : Fin 3) (rest : MetricPriceCode) : MetricPriceCode :=
  pop port (fun _ symbol => symbol) rest
private def metricPricePush (port : Fin 3) (symbol : MetricPriceSymbol) (rest : MetricPriceCode) : MetricPriceCode :=
  push port (fun _ => symbol) rest

private def metricPriceIsTally : Option MetricPriceSymbol → Bool
  | some (.inr (some true)) => true
  | _ => false

private def metricPriceProgram : MetricPriceLabel → MetricPriceCode
  | .cap => metricPricePop 0 <| branch metricPriceIsTally
      (metricPricePush 1 metricPriceTally (metricPriceGoto .cap)) (metricPriceGoto (.price false))
  | .price positive => metricPricePop 0 <| branch metricPriceIsTally
      (metricPricePop 1 <| branch Option.isSome
        (metricPricePush 2 metricPriceTally (metricPriceGoto (.price true))) (metricPriceGoto .discard))
      (branch Option.isSome
        (metricPriceGoto (.finish (if positive then .paid else .free))) (metricPriceGoto (.finish .absent)))
  | .discard => metricPricePop 0 <| branch Option.isSome (metricPriceGoto .discard) (metricPriceGoto .clearWords)
  | .clearWords => metricPricePop 2 <| branch Option.isSome (metricPriceGoto .clearWords)
      (metricPricePush 2 (metricPriceMarkSymbol .absent) metricPriceHalt)
  | .finish mark => metricPricePop 1 <| branch Option.isSome (metricPriceGoto (.finish mark))
      (metricPricePush 2 (metricPriceMarkSymbol mark) metricPriceHalt)

/-- Consume the vertex budget alongside the unary distance and return its exact three-way classification. -/
abbrev steinerUnaryMetricPriceMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := MetricPriceSymbol
  Λ := MetricPriceLabel
  σ := Option MetricPriceSymbol
  m := metricPriceProgram
  main := .cap
  initialState := none

private def metricPriceCfg (label : Option MetricPriceLabel) (input cap answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.Cfg :=
  ⟨label,none,![input,cap,answer]⟩

private theorem metricPriceWrite0 (input cap answer new : List MetricPriceSymbol) :
    Function.update (![input,cap,answer] : Fin 3 → List MetricPriceSymbol) 0 new = ![new,cap,answer] := by
  funext i
  fin_cases i <;> rfl

private theorem metricPriceWrite1 (input cap answer new : List MetricPriceSymbol) :
    Function.update (![input,cap,answer] : Fin 3 → List MetricPriceSymbol) 1 new = ![input,new,answer] := by
  funext i
  fin_cases i <;> rfl

private theorem metricPriceWrite2 (input cap answer new : List MetricPriceSymbol) :
    Function.update (![input,cap,answer] : Fin 3 → List MetricPriceSymbol) 2 new = ![input,cap,new] := by
  funext i
  fin_cases i <;> rfl

private abbrev MetricPriceRun (a b : steinerUnaryMetricPriceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryMetricPriceMachine.step a (some b) clock
private def metricPriceOne {a b : steinerUnaryMetricPriceMachine.Cfg}
    (step : steinerUnaryMetricPriceMachine.step a = some b) : MetricPriceRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def metricPriceThen {a b c : steinerUnaryMetricPriceMachine.Cfg} {x y : ℕ}
    (first : MetricPriceRun a b x) (next : MetricPriceRun b c y) : MetricPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def metricPriceWithin {a b : steinerUnaryMetricPriceMachine.Cfg} {x y : ℕ}
    (run : MetricPriceRun a b x) (fits : x ≤ y) : MetricPriceRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem metricPriceReadCapOne (input cap : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .cap) (metricPriceTally::input) cap []) =
      some (metricPriceCfg (some .cap) input (metricPriceTally::cap) []) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceWrite1,metricPriceIsTally,metricPriceTally,metricPricePush,metricPriceGoto]
  rfl

private theorem metricPriceReadCapEnd (input cap : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .cap) (Sum.inl false::input) cap []) =
      some (metricPriceCfg (some (.price false)) input cap []) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceIsTally,metricPriceGoto]
  rfl

private theorem metricPriceConsumeOne (positive : Bool) (input cap answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step
      (metricPriceCfg (some (.price positive)) (metricPriceTally::input) (metricPriceTally::cap) answer) =
      some (metricPriceCfg (some (.price true)) input cap (metricPriceTally::answer)) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceWrite1,metricPriceWrite2,metricPriceIsTally,metricPriceTally,
    metricPricePush,metricPriceGoto]
  rfl

private theorem metricPriceConsumeEnd (positive : Bool) (cap answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some (.price positive)) [Sum.inr none] cap answer) =
      some (metricPriceCfg (some (.finish (if positive then .paid else .free))) [] cap answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceIsTally,metricPriceGoto]
  rfl

private theorem metricPriceMissing (cap : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some (.price false)) [] cap []) =
      some (metricPriceCfg (some (.finish .absent)) [] cap []) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceIsTally,metricPriceGoto]
  rfl

private theorem metricPriceOverCap (positive : Bool) (input answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some (.price positive)) (metricPriceTally::input) [] answer) =
      some (metricPriceCfg (some .discard) input [] answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceWrite1,metricPriceIsTally,metricPriceTally,metricPriceGoto]
  rfl

private theorem metricPriceDiscardOne (head : MetricPriceSymbol) (input answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .discard) (head::input) [] answer) =
      some (metricPriceCfg (some .discard) input [] answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceGoto]
  rfl

private theorem metricPriceDiscardEnd (answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .discard) [] [] answer) =
      some (metricPriceCfg (some .clearWords) [] [] answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite0,metricPriceGoto]
  rfl

private theorem metricPriceClearOne (head : MetricPriceSymbol) (answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .clearWords) [] [] (head::answer)) =
      some (metricPriceCfg (some .clearWords) [] [] answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite2,metricPriceGoto]
  rfl

private theorem metricPriceClearEnd :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some .clearWords) [] [] []) =
      some (metricPriceCfg none [] [] [metricPriceMarkSymbol .absent]) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite2,metricPricePush,metricPriceHalt]
  rfl

private theorem metricPriceFinishOne (mark : MetricPriceMark) (head : MetricPriceSymbol) (cap answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some (.finish mark)) [] (head::cap) answer) =
      some (metricPriceCfg (some (.finish mark)) [] cap answer) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite1,metricPriceGoto]
  rfl

private theorem metricPriceFinishEnd (mark : MetricPriceMark) (answer : List MetricPriceSymbol) :
    steinerUnaryMetricPriceMachine.step (metricPriceCfg (some (.finish mark)) [] [] answer) =
      some (metricPriceCfg none [] [] (metricPriceMarkSymbol mark::answer)) := by
  simp [FinTM2.step,steinerUnaryMetricPriceMachine,metricPriceCfg,TM2.step,TM2.stepAux,metricPriceProgram,
    metricPricePop,metricPriceWrite1,metricPriceWrite2,metricPricePush,metricPriceHalt]
  rfl

private def metricPriceLoadCap (n : ℕ) (input cap : List MetricPriceSymbol) :
    MetricPriceRun (metricPriceCfg (some .cap) (metricPriceTallies n++Sum.inl false::input) cap [])
      (metricPriceCfg (some (.price false)) input (metricPriceTallies n++cap) []) (n+1) := by
  induction n generalizing cap with
  | zero => exact metricPriceOne (metricPriceReadCapEnd input cap)
  | succ n ih =>
    have first := metricPriceOne (metricPriceReadCapOne (metricPriceTallies n++Sum.inl false::input) cap)
    have next := ih (metricPriceTally::cap)
    have gained : metricPriceTallies (n+1)++cap = metricPriceTallies n++metricPriceTally::cap := by
      simp only [metricPriceTallies,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
    rw [gained]
    simpa only [metricPriceTallies,List.replicate_succ,List.cons_append,Nat.add_comm] using metricPriceThen first next

private def metricPriceConsume (count budget : ℕ) (fits : count ≤ budget) (collected : ℕ)
    (tail : List MetricPriceSymbol) :
    MetricPriceRun (metricPriceCfg (some (.price (decide (0 < collected)))) (metricPriceTallies count++tail)
        (metricPriceTallies budget) (metricPriceTallies collected))
      (metricPriceCfg (some (.price (decide (0 < collected+count)))) tail
        (metricPriceTallies (budget-count)) (metricPriceTallies (collected+count))) count := by
  induction count generalizing budget collected with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ count ih =>
    cases budget with
    | zero => exact (Nat.not_succ_le_zero _ fits).elim
    | succ budget =>
      have first := metricPriceOne (metricPriceConsumeOne (decide (0 < collected)) (metricPriceTallies count++tail)
        (metricPriceTallies budget) (metricPriceTallies collected))
      have next := ih budget (Nat.le_of_succ_le_succ fits) (collected+1)
      have positive : decide (0 < collected+1) = true := by simp
      rw [positive] at next
      have sum : collected+1+count = collected+(count+1) := by omega
      have cap : budget+1-(count+1) = budget-count := by omega
      rw [sum] at next
      simpa only [metricPriceTallies,List.replicate_succ,List.cons_append,cap,Nat.add_comm] using metricPriceThen first next

private def metricPriceDiscardInput (input answer : List MetricPriceSymbol) :
    MetricPriceRun (metricPriceCfg (some .discard) input [] answer)
      (metricPriceCfg (some .clearWords) [] [] answer) (input.length+1) := by
  induction input with
  | nil => exact metricPriceOne (metricPriceDiscardEnd answer)
  | cons symbol input ih =>
    simpa only [List.length_cons,Nat.add_comm] using metricPriceThen
      (metricPriceOne (metricPriceDiscardOne symbol input answer)) ih

private def metricPriceClearResult (answer : List MetricPriceSymbol) :
    MetricPriceRun (metricPriceCfg (some .clearWords) [] [] answer)
      (metricPriceCfg none [] [] [metricPriceMarkSymbol .absent]) (answer.length+1) := by
  induction answer with
  | nil => exact metricPriceOne metricPriceClearEnd
  | cons symbol answer ih =>
    simpa only [List.length_cons,Nat.add_comm] using metricPriceThen (metricPriceOne (metricPriceClearOne symbol answer)) ih

private def metricPriceFinish (mark : MetricPriceMark) (cap answer : List MetricPriceSymbol) :
    MetricPriceRun (metricPriceCfg (some (.finish mark)) [] cap answer)
      (metricPriceCfg none [] [] (metricPriceMarkSymbol mark::answer)) (cap.length+1) := by
  induction cap with
  | nil => exact metricPriceOne (metricPriceFinishEnd mark answer)
  | cons symbol cap ih =>
    simpa only [List.length_cons,Nat.add_comm] using metricPriceThen (metricPriceOne (metricPriceFinishOne mark symbol cap answer)) ih

private theorem metricPriceInit (word : List MetricPriceSymbol) :
    initList steinerUnaryMetricPriceMachine word = metricPriceCfg (some .cap) word [] [] := by
  apply congrArg (fun tapes : Fin 3 → List MetricPriceSymbol => (⟨some .cap,none,tapes⟩ : steinerUnaryMetricPriceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem metricPriceDone (word : List MetricPriceSymbol) :
    haltList steinerUnaryMetricPriceMachine word = metricPriceCfg none [] [] word := by
  apply congrArg (fun tapes : Fin 3 → List MetricPriceSymbol => (⟨none,none,tapes⟩ : steinerUnaryMetricPriceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem metricPriceInput_some (n d : ℕ) :
    encodeSteinerUnaryMetricPrice n (some d) = metricPriceTallies n++Sum.inl false::(metricPriceTallies d++[Sum.inr none]) := by
  simp only [encodeSteinerUnaryMetricPrice,encodeSteinerUnaryRoundCap,metricPriceTallies,metricPriceTally,
    List.append_assoc,List.singleton_append]
  rfl

private theorem metricPriceInput_none (n : ℕ) :
    encodeSteinerUnaryMetricPrice n none = metricPriceTallies n++[Sum.inl false] := by
  simp [encodeSteinerUnaryMetricPrice,encodeSteinerUnaryRoundCap,encodeSteinerUnaryHopLookupResult,metricPriceTallies,metricPriceTally]

private def metricPriceAbsent (n : ℕ) :
    MetricPriceRun (metricPriceCfg (some .cap) (encodeSteinerUnaryMetricPrice n none) [] [])
      (metricPriceCfg none [] [] (steinerUnaryMetricPriceAnswer n none)) (2*n+3) := by
  have first := metricPriceLoadCap n [] []
  rw [List.append_nil] at first
  have missing := metricPriceOne (metricPriceMissing (metricPriceTallies n))
  have finish := metricPriceFinish .absent (metricPriceTallies n) []
  have all := metricPriceThen (metricPriceThen first missing) finish
  rw [metricPriceInput_none]
  apply metricPriceWithin all
  simp only [metricPriceTallies,List.length_replicate]
  omega

private def metricPriceValid (n d : ℕ) (fits : d ≤ n) :
    MetricPriceRun (metricPriceCfg (some .cap) (encodeSteinerUnaryMetricPrice n (some d)) [] [])
      (metricPriceCfg none [] [] (steinerUnaryMetricPriceAnswer n (some d))) (2*n+3) := by
  let fence : List MetricPriceSymbol := [Sum.inr none]
  let kind : MetricPriceMark := if decide (0 < d) then .paid else .free
  have first := metricPriceLoadCap n (metricPriceTallies d++fence) []
  rw [List.append_nil] at first
  have count := metricPriceConsume d n fits 0 fence
  simp only [Nat.zero_add] at count
  have value := metricPriceOne (metricPriceConsumeEnd (decide (0 < d)) (metricPriceTallies (n-d)) (metricPriceTallies d))
  have finish := metricPriceFinish kind (metricPriceTallies (n-d)) (metricPriceTallies d)
  have all := metricPriceThen (metricPriceThen (metricPriceThen first count) value) finish
  rw [metricPriceInput_some]
  have expected : steinerUnaryMetricPriceAnswer n (some d) = metricPriceMarkSymbol kind::metricPriceTallies d := by
    have price : steinerBoundedMetricPrice n (some d) = some d := by simp [steinerBoundedMetricPrice,fits]
    unfold steinerUnaryMetricPriceAnswer
    rw [price]
    cases d <;> rfl
  rw [expected]
  apply metricPriceWithin all
  simp only [metricPriceTallies,List.length_replicate]
  omega

private def metricPriceInvalid (n d : ℕ) (tooLarge : n < d) :
    MetricPriceRun (metricPriceCfg (some .cap) (encodeSteinerUnaryMetricPrice n (some d)) [] [])
      (metricPriceCfg none [] [] (steinerUnaryMetricPriceAnswer n (some d))) (2*n+d+4) := by
  let excess := d-n-1
  let rest := metricPriceTallies excess++[Sum.inr none]
  have countSplit : d = n+(excess+1) := by unfold excess; omega
  have wordSplit : metricPriceTallies d++[Sum.inr none] = metricPriceTallies n++metricPriceTally::rest := by
    conv_lhs => rw [countSplit]
    simp only [rest,metricPriceTallies,List.replicate_add,List.replicate_succ,List.cons_append,List.append_assoc]
  rw [metricPriceInput_some,wordSplit]
  have first := metricPriceLoadCap n (metricPriceTallies n++metricPriceTally::rest) []
  rw [List.append_nil] at first
  have count := metricPriceConsume n n le_rfl 0 (metricPriceTally::rest)
  simp only [Nat.zero_add,Nat.sub_self] at count
  have exceed := metricPriceOne (metricPriceOverCap (decide (0 < n)) rest (metricPriceTallies n))
  have discard := metricPriceDiscardInput rest (metricPriceTallies n)
  have clear := metricPriceClearResult (metricPriceTallies n)
  have all := metricPriceThen (metricPriceThen (metricPriceThen (metricPriceThen first count) exceed) discard) clear
  have expected : steinerUnaryMetricPriceAnswer n (some d) = [metricPriceMarkSymbol .absent] := by
    simp [steinerUnaryMetricPriceAnswer,steinerBoundedMetricPrice,Option.filter,tooLarge.not_ge,
      encodeSteinerUnaryMetricPriceResult,metricPriceMarkSymbol]
  rw [expected]
  apply metricPriceWithin all
  simp only [rest,metricPriceTallies,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

/-- The native classifier has a linear transition bound in the cap and lookup-result frame. -/
def steinerUnaryMetricPriceMachine_run (n : ℕ) (distance : Option ℕ) :
    let input := encodeSteinerUnaryMetricPrice n distance
    TM2OutputsInTime steinerUnaryMetricPriceMachine input (some (steinerUnaryMetricPriceAnswer n distance))
      (2*input.length+1) := by
  change MetricPriceRun (initList _ _) (haltList _ _) _
  rw [metricPriceInit,metricPriceDone]
  cases distance with
  | none =>
    apply metricPriceWithin (metricPriceAbsent n)
    rw [metricPriceInput_none]
    simp only [metricPriceTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  | some d =>
    have length : (encodeSteinerUnaryMetricPrice n (some d)).length = n+d+2 := by
      rw [metricPriceInput_some]
      simp only [metricPriceTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    by_cases fits : d ≤ n
    · apply metricPriceWithin (metricPriceValid n d fits)
      rw [length]
      omega
    · apply metricPriceWithin (metricPriceInvalid n d (Nat.lt_of_not_ge fits))
      rw [length]
      omega

/-- In the original graph the sentinel is the only excluded hop result. -/
theorem steinerBoundedMetricPrice_hops {n : ℕ} (G : Arcs (Fin n)) (source target : Fin n) :
    steinerBoundedMetricPrice n (some (hops G source target)) = some (hops G source target) ↔ Reach G source target := by
  have below : hops G source target ≤ n ↔ Reach G source target := by
    simpa only [Fintype.card_fin] using hops_le_vertices_iff G source target
  by_cases valid : hops G source target ≤ n
  · simp [steinerBoundedMetricPrice,Option.filter,valid,below.mp valid]
  · have absent : ¬ Reach G source target := valid ∘ below.mpr
    simp [steinerBoundedMetricPrice,Option.filter,valid,absent]

/-- The classified word and its status marker fit inside the supplied frame. -/
theorem steinerUnaryMetricPriceAnswer_length_le (n : ℕ) (distance : Option ℕ) :
    (steinerUnaryMetricPriceAnswer n distance).length ≤ (encodeSteinerUnaryMetricPrice n distance).length := by
  cases distance with
  | none => simp [steinerUnaryMetricPriceAnswer,steinerBoundedMetricPrice,encodeSteinerUnaryMetricPriceResult,
      metricPriceInput_none,metricPriceTallies]
  | some d =>
    rw [metricPriceInput_some]
    by_cases fits : d ≤ n
    · cases d <;> simp [steinerUnaryMetricPriceAnswer,steinerBoundedMetricPrice,Option.filter,fits,
        encodeSteinerUnaryMetricPriceResult,metricPriceTallies]
      all_goals omega
    · simp [steinerUnaryMetricPriceAnswer,steinerBoundedMetricPrice,Option.filter,fits,
        encodeSteinerUnaryMetricPriceResult,metricPriceTallies]
      omega

/-- Classifying a supplied unary metric entry takes native polynomial time. -/
noncomputable def steinerUnaryMetricPriceMachine_polytime :
    TM2ComputableInPolyTime (fun request : ℕ × Option ℕ => encodeSteinerUnaryMetricPrice request.1 request.2)
      id (fun request => steinerUnaryMetricPriceAnswer request.1 request.2) where
  tm := steinerUnaryMetricPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 1
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryMetricPriceMachine_run request.1 request.2

end OnlineReachabilityPreservers
