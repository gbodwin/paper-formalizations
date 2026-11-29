import OnlineReachabilityPreservers.SteinerForestMetricQueries

/-! Require every history lookup to be present before retaining a candidate's price. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Distinguish outer history record boundaries from the classified distance symbols. -/
abbrev SteinerForestHistoryGateSymbol := Unit ⊕ SteinerUnaryCappedRowsSymbol

private abbrev HistoryGateSymbol := SteinerForestHistoryGateSymbol
private def historyGateBoundary : HistoryGateSymbol := Sum.inl ()
private def historyGatePrice : HistoryGateSymbol := Sum.inr (Sum.inr none)
private def historyGateAbsent : HistoryGateSymbol := Sum.inr (Sum.inl false)

private def historyGateRow (result : Option ℕ) : List HistoryGateSymbol :=
  (encodeSteinerUnaryMetricPriceResult result).map Sum.inr++[historyGateBoundary]

/-- Supply the classified history lookups, a price boundary, and the final price word. -/
def encodeSteinerUnaryForestHistoryGate (history : List (Option ℕ)) (price : Option ℕ) :
    List SteinerForestHistoryGateSymbol :=
  history.flatMap historyGateRow++historyGatePrice::(encodeSteinerUnaryMetricPriceResult price).map Sum.inr

/-- Keep the exact price if every history lookup succeeded. -/
def steinerUnaryForestHistoryGateAnswer (history : List (Option ℕ)) (price : Option ℕ) :
    List SteinerForestHistoryGateSymbol :=
  (encodeSteinerUnaryMetricPriceResult (if history.all Option.isSome then price else none)).map Sum.inr

private inductive HistoryGateLabel where
  | scan (valid : Bool) | skip (valid : Bool) | takePrice | emit | discard
  deriving Fintype

private abbrev HistoryGateCode :=
  StackMachineTag.Program (Fin 3) HistoryGateSymbol HistoryGateLabel (Option HistoryGateSymbol)

private def historyGateGoto (label : HistoryGateLabel) : HistoryGateCode := load (fun _ => none) (goto fun _ => label)
private def historyGateHalt : HistoryGateCode := load (fun _ => none) halt
private def historyGatePop (slot : Fin 3) (rest : HistoryGateCode) : HistoryGateCode :=
  pop slot (fun _ seen => seen) rest
private def historyGateKeep (slot : Fin 3) (rest : HistoryGateCode) : HistoryGateCode :=
  push slot (fun seen => seen.getD historyGateBoundary) rest

private def historyGateIsPrice : Option HistoryGateSymbol → Bool
  | some (.inr (.inr none)) => true
  | _ => false
private def historyGateIsBoundary : Option HistoryGateSymbol → Bool
  | some (.inl ()) => true
  | _ => false
private def historyGateIsPresent : Option HistoryGateSymbol → Bool
  | some (.inr (.inl false)) => false
  | _ => true

private def historyGateProgram : HistoryGateLabel → HistoryGateCode
  | .scan valid => historyGatePop 0 <| branch historyGateIsPrice
      (historyGateGoto (if valid then .takePrice else .discard))
      (branch (fun seen => valid && historyGateIsPresent seen)
        (historyGateGoto (.skip true)) (historyGateGoto (.skip false)))
  | .skip valid => historyGatePop 0 <| branch historyGateIsBoundary
      (historyGateGoto (.scan valid)) (historyGateGoto (.skip valid))
  | .takePrice => historyGatePop 0 <| branch Option.isSome
      (historyGateKeep 1 (historyGateGoto .takePrice)) (historyGateGoto .emit)
  | .emit => historyGatePop 1 <| branch Option.isSome
      (historyGateKeep 2 (historyGateGoto .emit)) historyGateHalt
  | .discard => historyGatePop 0 <| branch Option.isSome (historyGateGoto .discard)
      (push 2 (fun _ => historyGateAbsent) historyGateHalt)

/-- Scan the classified history and emit the retained price or the absent mark. -/
abbrev steinerUnaryForestHistoryGateMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := HistoryGateSymbol
  Λ := HistoryGateLabel
  σ := Option HistoryGateSymbol
  main := .scan true
  initialState := none
  m := historyGateProgram

private def historyGateCfg (label : Option HistoryGateLabel) (input scratch answer : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.Cfg :=
  ⟨label,none,![input,scratch,answer]⟩

private theorem historyGateWrite0 (input scratch answer word : List HistoryGateSymbol) :
    Function.update (![input,scratch,answer] : Fin 3 → List HistoryGateSymbol) 0 word = ![word,scratch,answer] := by
  funext i
  fin_cases i <;> rfl

private theorem historyGateWrite1 (input scratch answer word : List HistoryGateSymbol) :
    Function.update (![input,scratch,answer] : Fin 3 → List HistoryGateSymbol) 1 word = ![input,word,answer] := by
  funext i
  fin_cases i <;> rfl

private theorem historyGateWrite2 (input scratch answer word : List HistoryGateSymbol) :
    Function.update (![input,scratch,answer] : Fin 3 → List HistoryGateSymbol) 2 word = ![input,scratch,word] := by
  funext i
  fin_cases i <;> rfl

private abbrev HistoryGateRun (a b : steinerUnaryForestHistoryGateMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestHistoryGateMachine.step a (some b) clock
private def historyGateOne {a b : steinerUnaryForestHistoryGateMachine.Cfg}
    (step : steinerUnaryForestHistoryGateMachine.step a = some b) : HistoryGateRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def historyGateThen {a b c : steinerUnaryForestHistoryGateMachine.Cfg} {x y : ℕ}
    (first : HistoryGateRun a b x) (next : HistoryGateRun b c y) : HistoryGateRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def historyGateWithin {a b : steinerUnaryForestHistoryGateMachine.Cfg} {x y : ℕ}
    (run : HistoryGateRun a b x) (fits : x ≤ y) : HistoryGateRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem historyGateReadEntry (entry : Option ℕ) (valid : Bool) (rest : List HistoryGateSymbol) :
    let data := (encodeSteinerUnaryMetricPriceResult entry).map Sum.inr
    steinerUnaryForestHistoryGateMachine.step
      (historyGateCfg (some (.scan valid)) (data++historyGateBoundary::rest) [] []) =
      some (historyGateCfg (some (.skip (valid && entry.isSome))) (data.tail++historyGateBoundary::rest) [] []) := by
  cases valid <;> cases entry with
  | none =>
    simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
      historyGatePop,historyGateWrite0,historyGateIsPrice,historyGateIsPresent,historyGateGoto,encodeSteinerUnaryMetricPriceResult]
    rfl
  | some value =>
    cases value <;>
      simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
        historyGatePop,historyGateWrite0,historyGateIsPrice,historyGateIsPresent,historyGateGoto,encodeSteinerUnaryMetricPriceResult] <;> rfl

private theorem historyGateSkipOne (valid : Bool) (symbol : SteinerUnaryCappedRowsSymbol) (rest : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some (.skip valid)) (Sum.inr symbol::rest) [] []) =
      some (historyGateCfg (some (.skip valid)) rest [] []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateIsBoundary,historyGateGoto]
  rfl

private theorem historyGateSkipEnd (valid : Bool) (rest : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some (.skip valid)) (historyGateBoundary::rest) [] []) =
      some (historyGateCfg (some (.scan valid)) rest [] []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateBoundary,historyGateIsBoundary,historyGateGoto]
  rfl

private theorem historyGateReadPrice (valid : Bool) (word : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some (.scan valid)) (historyGatePrice::word) [] []) =
      some (historyGateCfg (some (if valid then .takePrice else .discard)) word [] []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGatePrice,historyGateIsPrice,historyGateGoto]
  rfl

private theorem historyGateTakeOne (symbol : HistoryGateSymbol) (rest scratch : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .takePrice) (symbol::rest) scratch []) =
      some (historyGateCfg (some .takePrice) rest (symbol::scratch) []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateWrite1,historyGateKeep,historyGateGoto]
  rfl

private theorem historyGateTakeEnd (scratch : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .takePrice) [] scratch []) =
      some (historyGateCfg (some .emit) [] scratch []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateGoto]
  rfl

private theorem historyGateEmitOne (symbol : HistoryGateSymbol) (scratch answer : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .emit) [] (symbol::scratch) answer) =
      some (historyGateCfg (some .emit) [] scratch (symbol::answer)) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite1,historyGateWrite2,historyGateKeep,historyGateGoto]
  rfl

private theorem historyGateEmitEnd (answer : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .emit) [] [] answer) =
      some (historyGateCfg none [] [] answer) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite1,historyGateHalt]
  rfl

private theorem historyGateDiscardOne (symbol : HistoryGateSymbol) (rest : List HistoryGateSymbol) :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .discard) (symbol::rest) [] []) =
      some (historyGateCfg (some .discard) rest [] []) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateGoto]
  rfl

private theorem historyGateDiscardEnd :
    steinerUnaryForestHistoryGateMachine.step (historyGateCfg (some .discard) [] [] []) =
      some (historyGateCfg none [] [] [historyGateAbsent]) := by
  simp [FinTM2.step,steinerUnaryForestHistoryGateMachine,historyGateCfg,TM2.step,TM2.stepAux,historyGateProgram,
    historyGatePop,historyGateWrite0,historyGateWrite2,historyGateHalt]
  rfl

private def historyGateSkip (symbols : List SteinerUnaryCappedRowsSymbol) (rest : List HistoryGateSymbol) (valid : Bool) :
    HistoryGateRun (historyGateCfg (some (.skip valid)) (symbols.map Sum.inr++historyGateBoundary::rest) [] [])
      (historyGateCfg (some (.scan valid)) rest [] []) (symbols.length+1) := by
  induction symbols with
  | nil => exact historyGateOne (historyGateSkipEnd valid rest)
  | cons symbol symbols ih =>
    simpa only [List.map_cons,List.cons_append,List.length_cons,Nat.add_comm] using historyGateThen
      (historyGateOne (historyGateSkipOne valid symbol (symbols.map Sum.inr++historyGateBoundary::rest))) ih

private def historyGateRead (entry : Option ℕ) (rest : List HistoryGateSymbol) (valid : Bool) :
    HistoryGateRun (historyGateCfg (some (.scan valid)) (historyGateRow entry++rest) [] [])
      (historyGateCfg (some (.scan (valid && entry.isSome))) rest [] []) (historyGateRow entry).length := by
  let symbols := encodeSteinerUnaryMetricPriceResult entry
  have first := historyGateOne (historyGateReadEntry entry valid rest)
  have next := historyGateSkip symbols.tail rest (valid && entry.isSome)
  rw [List.map_tail] at next
  have all := historyGateThen first next
  have length : symbols.tail.length+1 = symbols.length := by
    cases entry with
    | none => rfl
    | some d => cases d <;> rfl
  rw [length] at all
  simpa only [historyGateRow,List.append_assoc,List.singleton_append,List.length_append,List.length_map,List.length_cons,
    List.length_nil,Nat.add_comm] using all

private def historyGateScan (history : List (Option ℕ)) (tail : List HistoryGateSymbol) (valid : Bool) :
    HistoryGateRun (historyGateCfg (some (.scan valid)) (history.flatMap historyGateRow++tail) [] [])
      (historyGateCfg (some (.scan (valid && history.all Option.isSome))) tail [] [])
      (history.flatMap historyGateRow).length := by
  induction history generalizing valid with
  | nil => simpa only [List.flatMap_nil,List.nil_append,List.all_nil,Bool.and_true,List.length_nil] using
      (show HistoryGateRun (historyGateCfg (some (.scan valid)) tail [] [])
        (historyGateCfg (some (.scan valid)) tail [] []) 0 from ⟨⟨0,rfl⟩,le_rfl⟩)
  | cons head rest ih =>
    have first := historyGateRead head (rest.flatMap historyGateRow++tail) valid
    have next := ih (valid && head.isSome)
    simpa only [List.flatMap_cons,List.append_assoc,List.all_cons,List.length_append,Bool.and_assoc] using
      historyGateThen first next

private def historyGateTake (input scratch : List HistoryGateSymbol) :
    HistoryGateRun (historyGateCfg (some .takePrice) input scratch [])
      (historyGateCfg (some .emit) [] (input.reverse++scratch) []) (input.length+1) := by
  induction input generalizing scratch with
  | nil => exact historyGateOne (historyGateTakeEnd scratch)
  | cons head rest ih =>
    have first := historyGateOne (historyGateTakeOne head rest scratch)
    have next := ih (head::scratch)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      historyGateThen first next

private def historyGateEmit (scratch answer : List HistoryGateSymbol) :
    HistoryGateRun (historyGateCfg (some .emit) [] scratch answer)
      (historyGateCfg none [] [] (scratch.reverse++answer)) (scratch.length+1) := by
  induction scratch generalizing answer with
  | nil => exact historyGateOne (historyGateEmitEnd answer)
  | cons head rest ih =>
    have first := historyGateOne (historyGateEmitOne head rest answer)
    have next := ih (head::answer)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      historyGateThen first next

private def historyGateDiscard (input : List HistoryGateSymbol) :
    HistoryGateRun (historyGateCfg (some .discard) input [] [])
      (historyGateCfg none [] [] [historyGateAbsent]) (input.length+1) := by
  induction input with
  | nil => exact historyGateOne historyGateDiscardEnd
  | cons head rest ih =>
    simpa only [List.length_cons,Nat.add_comm] using historyGateThen
      (historyGateOne (historyGateDiscardOne head rest)) ih

private theorem historyGateInit (word : List HistoryGateSymbol) :
    initList steinerUnaryForestHistoryGateMachine word = historyGateCfg (some (.scan true)) word [] [] := by
  apply congrArg (fun tapes : Fin 3 → List HistoryGateSymbol => (⟨some (.scan true),none,tapes⟩ :
    steinerUnaryForestHistoryGateMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem historyGateDone (word : List HistoryGateSymbol) :
    haltList steinerUnaryForestHistoryGateMachine word = historyGateCfg none [] [] word := by
  apply congrArg (fun tapes : Fin 3 → List HistoryGateSymbol => (⟨none,none,tapes⟩ :
    steinerUnaryForestHistoryGateMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Checking the whole history and emitting the price costs at most twice the input length plus one. -/
def steinerUnaryForestHistoryGateMachine_run (history : List (Option ℕ)) (price : Option ℕ) :
    let input := encodeSteinerUnaryForestHistoryGate history price
    TM2OutputsInTime steinerUnaryForestHistoryGateMachine input (some (steinerUnaryForestHistoryGateAnswer history price))
      (2*input.length+1) := by
  let word : List HistoryGateSymbol := (encodeSteinerUnaryMetricPriceResult price).map Sum.inr
  let input := encodeSteinerUnaryForestHistoryGate history price
  let historyWord := history.flatMap historyGateRow
  have scan := historyGateScan history (historyGatePrice::word) true
  simp only [Bool.true_and] at scan
  have next := historyGateOne (historyGateReadPrice (history.all Option.isSome) word)
  have count : input.length = historyWord.length+1+word.length := by
    simp only [input,encodeSteinerUnaryForestHistoryGate,List.length_append,List.length_cons,historyWord,word]
    omega
  change HistoryGateRun (initList _ input) (haltList _ _) (2*input.length+1)
  rw [historyGateInit,historyGateDone]
  by_cases valid : history.all Option.isSome = true
  · rw [ite_eq_left valid] at next
    have take := historyGateTake word []
    rw [List.append_nil] at take
    have emit := historyGateEmit word.reverse []
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at emit
    have all := historyGateThen (historyGateThen (historyGateThen scan next) take) emit
    have answer : steinerUnaryForestHistoryGateAnswer history price = word := by
      simp only [steinerUnaryForestHistoryGateAnswer,valid,ite_true,word]
    rw [answer]
    apply historyGateWithin all
    change historyWord.length+1+(word.length+1)+(word.length+1) ≤ 2*input.length+1
    omega
  · rw [ite_eq_right valid] at next
    have all := historyGateThen (historyGateThen scan next) (historyGateDiscard word)
    have answer : steinerUnaryForestHistoryGateAnswer history price = [historyGateAbsent] := by
      unfold steinerUnaryForestHistoryGateAnswer
      rw [ite_eq_right valid]
      rfl
    rw [answer]
    apply historyGateWithin all
    change historyWord.length+1+(word.length+1) ≤ 2*input.length+1
    omega

/-- The gate's single result word is no longer than the full input frame. -/
theorem steinerUnaryForestHistoryGateAnswer_length_le (history : List (Option ℕ)) (price : Option ℕ) :
    (steinerUnaryForestHistoryGateAnswer history price).length ≤ (encodeSteinerUnaryForestHistoryGate history price).length := by
  unfold steinerUnaryForestHistoryGateAnswer
  split
  · simp only [encodeSteinerUnaryForestHistoryGate,List.length_map,List.length_append,List.length_cons]
    omega
  · simp only [encodeSteinerUnaryForestHistoryGate,encodeSteinerUnaryMetricPriceResult,List.length_map,List.length_append,
      List.length_cons,List.length_nil]
    omega

/-- The native history gate has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestHistoryGateMachine_polytime :
    TM2ComputableInPolyTime (fun request : List (Option ℕ) × Option ℕ => encodeSteinerUnaryForestHistoryGate request.1 request.2)
      id (fun request => steinerUnaryForestHistoryGateAnswer request.1 request.2) where
  tm := steinerUnaryForestHistoryGateMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 1
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestHistoryGateMachine_run request.1 request.2

/-- Classifying the queried history and final distance gives the exact local forest price. -/
theorem steinerUnaryForestHistoryGateAnswer_forest {V : Type*} [LinearOrder V] [Fintype V] {height : ℕ}
    (read : V × V → ℕ) (arc : ForestNetworkVertex V height × ForestNetworkVertex V height)
    (tests : List (V × V)) (selected : forestMetricArcQueries arc = some tests) :
    let history := tests.map fun e => steinerBoundedMetricPrice (Fintype.card V) (some (read e))
    let price := steinerBoundedMetricPrice (Fintype.card V) (some (read (forestMetricArcEndpoints arc)))
    steinerUnaryForestHistoryGateAnswer history price =
      (encodeSteinerUnaryMetricPriceResult (forestMetricArcPriceFromHops read arc)).map Sum.inr := by
  have simple (value : ℕ) : (steinerBoundedMetricPrice (Fintype.card V) (some value)).isSome =
      decide (value ≤ Fintype.card V) := by
    by_cases fits : value ≤ Fintype.card V <;> simp [steinerBoundedMetricPrice,Option.filter,fits]
  simp only [steinerUnaryForestHistoryGateAnswer,forestMetricArcPriceFromHops,selected,List.all_map,Function.comp_def,simple]

end OnlineReachabilityPreservers
