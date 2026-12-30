import OnlineReachabilityPreservers.SteinerBinaryComparisonMachine
import OnlineReachabilityPreservers.SteinerBinaryFlowCutWork
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Decide whether a supplied unsigned capacity exceeds a signed flow word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ResidualTestChild := steinerBinaryComparisonMachine
private instance : Fintype ResidualTestChild.Λ := ResidualTestChild.ΛFin
private instance : Fintype ResidualTestChild.σ := ResidualTestChild.σFin

private inductive ResidualTestLabel where
  | start | negative | compare (label : ResidualTestChild.Λ) | takeFlag
  deriving Fintype

private abbrev ResidualTestRegister := Option (Option Bool) × Bool × ResidualTestChild.σ
private abbrev ResidualTestCode := StackMachineTag.Program (Fin 3) (Option Bool) ResidualTestLabel ResidualTestRegister

private def residualTestInitial : ResidualTestRegister := (none,false,ResidualTestChild.initialState)

private def residualTestTag :
    StackMachineTag (Option Bool) (Option Bool) ResidualTestChild.Λ ResidualTestLabel
      ResidualTestChild.σ ResidualTestRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,false,r)
  readRegister r := r.2.2
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def residualTestPop (rest : ResidualTestCode) : ResidualTestCode :=
  pop 0 (fun r seen => (seen,r.2)) rest
private def residualTestNext (label : ResidualTestLabel) : ResidualTestCode :=
  load (fun _ => residualTestInitial) (goto fun _ => label)
private def residualTestStop : ResidualTestCode := load (fun _ => residualTestInitial) halt

private def residualTestDigit (symbol : Option Bool) : Bool := symbol.getD false

private def residualTestProgram : ResidualTestLabel → ResidualTestCode
  | .start => residualTestPop <| branch (fun r => r.1.join.getD false)
      (residualTestNext .negative) (residualTestNext (.compare ResidualTestChild.main))
  | .negative => residualTestPop <| branch (fun r => r.1.isSome)
      (load (fun r => (none,r.2.1 || residualTestDigit (r.1.getD none),ResidualTestChild.initialState))
        (goto fun _ => .negative))
      (push 0 (fun r => some r.2.1) residualTestStop)
  | .compare label => residualTestTag.returningStatement .takeFlag (ResidualTestChild.m label)
  | .takeFlag => residualTestPop <| pop 0 (fun r _ => r) <| push 0 (fun r => r.1.getD none) residualTestStop

/-- With a nonnegative sign, use numeric binary comparison. With a
negative sign, at least one magnitude must be nonzero for strict residual capacity. -/
abbrev steinerBinaryResidualTestMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Option Bool
  Λ := ResidualTestLabel
  main := .start
  σ := ResidualTestRegister
  initialState := residualTestInitial
  m := residualTestProgram

/-- One sign bit precedes the two least-significant-bit-first words. -/
def encodeSteinerBinaryResidualTest (flow : BinarySignedWord) (capacity : List Bool) : List (Option Bool) :=
  some flow.negative::encodeSteinerBinaryComparison (flow.magnitude,capacity)

def steinerBinaryResidualTestAnswer (flow : BinarySignedWord) (capacity : List Bool) : List (Option Bool) :=
  [some (binaryFlowBelowCapacityWithWork flow capacity).1]

/-- The native decision reads the signed and unsigned numeric values.
Both signs of zero are interpreted as zero. -/
theorem steinerBinaryResidualTestAnswer_spec (flow : BinarySignedWord) (capacity : List Bool) :
    steinerBinaryResidualTestAnswer flow capacity = [some (decide (flow.value < (binaryWordValue capacity : ℤ)))] := by
  rw [steinerBinaryResidualTestAnswer,(binaryFlowBelowCapacityWithWork_spec flow capacity).1]

private def residualTestTapes (live : List (Option Bool)) : Fin 3 → List (Option Bool) := ![live,[],[]]

private def residualTestCfg (label : Option ResidualTestLabel) (live : List (Option Bool)) (seen : Bool) :
    steinerBinaryResidualTestMachine.Cfg :=
  ⟨label,(none,seen,ResidualTestChild.initialState),residualTestTapes live⟩

private abbrev ResidualTestRun (a b : steinerBinaryResidualTestMachine.Cfg) (x : ℕ) :=
  EvalsToInTime steinerBinaryResidualTestMachine.step a (some b) x

private def residualTestOne {a b : steinerBinaryResidualTestMachine.Cfg}
    (move : steinerBinaryResidualTestMachine.step a = some b) : ResidualTestRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def residualTestThen {a b c : steinerBinaryResidualTestMachine.Cfg} {x y : ℕ}
    (first : ResidualTestRun a b x) (second : ResidualTestRun b c y) : ResidualTestRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def residualTestWithin {a b : steinerBinaryResidualTestMachine.Cfg} {x y : ℕ}
    (run : ResidualTestRun a b x) (fits : x ≤ y) : ResidualTestRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem residualTestWrite (live next : List (Option Bool)) :
    Function.update (residualTestTapes live) 0 next = residualTestTapes next := by
  funext i
  fin_cases i <;> rfl

private theorem residualTestInit (word : List (Option Bool)) :
    initList steinerBinaryResidualTestMachine word = residualTestCfg (some .start) word false := by
  apply congrArg (fun stk : Fin 3 → List (Option Bool) =>
    (⟨some .start,residualTestInitial,stk⟩ : steinerBinaryResidualTestMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem residualTestHalt (word : List (Option Bool)) :
    haltList steinerBinaryResidualTestMachine word = residualTestCfg none word false := by
  apply congrArg (fun stk : Fin 3 → List (Option Bool) =>
    (⟨none,residualTestInitial,stk⟩ : steinerBinaryResidualTestMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem residualTestStart (negative : Bool) (word : List (Option Bool)) :
    steinerBinaryResidualTestMachine.step (residualTestCfg (some .start) (some negative::word) false) =
      some (residualTestCfg (some (if negative then .negative else .compare ResidualTestChild.main)) word false) := by
  cases negative with
  | false =>
    change some (⟨some (.compare ResidualTestChild.main),residualTestInitial,
      Function.update (residualTestTapes (some false::word)) 0 word⟩ : steinerBinaryResidualTestMachine.Cfg) = _
    rw [residualTestWrite]
    rfl
  | true =>
    change some (⟨some .negative,residualTestInitial,
      Function.update (residualTestTapes (some true::word)) 0 word⟩ : steinerBinaryResidualTestMachine.Cfg) = _
    rw [residualTestWrite]
    rfl

private theorem residualTestNegativeMore (seen : Bool) (first : Option Bool) (word : List (Option Bool)) :
    steinerBinaryResidualTestMachine.step (residualTestCfg (some .negative) (first::word) seen) =
      some (residualTestCfg (some .negative) word (seen || residualTestDigit first)) := by
  change some (⟨some .negative,(none,seen || residualTestDigit first,ResidualTestChild.initialState),
    Function.update (residualTestTapes (first::word)) 0 word⟩ : steinerBinaryResidualTestMachine.Cfg) = _
  rw [residualTestWrite]
  rfl

private theorem residualTestNegativeLast (seen : Bool) :
    steinerBinaryResidualTestMachine.step (residualTestCfg (some .negative) [] seen) =
      some (residualTestCfg none [some seen] false) := by
  change some (⟨none,residualTestInitial,Function.update (Function.update (residualTestTapes []) 0 []) 0 [some seen]⟩ :
    steinerBinaryResidualTestMachine.Cfg) = _
  rw [residualTestWrite,residualTestWrite]
  rfl

private def residualTestNegativeRun (word : List (Option Bool)) (seen : Bool) :
    ResidualTestRun (residualTestCfg (some .negative) word seen)
      (residualTestCfg none [some (seen || word.any residualTestDigit)] false) (word.length+1) := by
  induction word generalizing seen with
  | nil =>
    simpa only [List.any_nil,Bool.or_false,List.length_nil,Nat.zero_add] using residualTestOne (residualTestNegativeLast seen)
  | cons first word ih =>
    have step := residualTestOne (residualTestNegativeMore seen first word)
    have all := residualTestThen step (ih (seen || residualTestDigit first))
    simpa only [List.length_cons,List.any_cons,Bool.or_assoc,Nat.add_comm] using all

private theorem residualTestTrim (less same : Bool) :
    steinerBinaryResidualTestMachine.step (residualTestCfg (some .takeFlag) [some less,some same] false) =
      some (residualTestCfg none [some less] false) := by
  change some (⟨none,residualTestInitial,Function.update (Function.update (Function.update
    (residualTestTapes [some less,some same]) 0 [some same]) 0 []) 0 [some less]⟩ :
    steinerBinaryResidualTestMachine.Cfg) = _
  rw [residualTestWrite,residualTestWrite,residualTestWrite]
  rfl

private theorem residualTestChildStart (word : List (Option Bool)) :
    residualTestTag.returningConfiguration .takeFlag (initList ResidualTestChild word) =
      residualTestCfg (some (.compare ResidualTestChild.main)) word false := by
  apply congrArg (fun stk : Fin 3 → List (Option Bool) =>
    (⟨some (.compare ResidualTestChild.main),residualTestInitial,stk⟩ : steinerBinaryResidualTestMachine.Cfg))
  funext i
  change ((initList ResidualTestChild word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem residualTestChildHalt (word : List (Option Bool)) :
    residualTestTag.returningConfiguration .takeFlag (haltList ResidualTestChild word) =
      residualTestCfg (some .takeFlag) word false := by
  apply congrArg (fun stk : Fin 3 → List (Option Bool) =>
    (⟨some .takeFlag,residualTestInitial,stk⟩ : steinerBinaryResidualTestMachine.Cfg))
  funext i
  change ((haltList ResidualTestChild word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private def residualTestCompare (flow capacity : List Bool) :
    ResidualTestRun (residualTestCfg (some (.compare ResidualTestChild.main))
        (encodeSteinerBinaryComparison (flow,capacity)) false)
      (residualTestCfg none [some (binaryLessWithWork flow capacity false).1] false)
      (3*flow.length+capacity.length+4) := by
  let less := (binaryLessWithWork flow capacity false).1
  let same := (binaryEqualWithWork flow capacity).1
  have source := steinerBinaryComparisonMachine_run (flow,capacity)
  have lifted := residualTestTag.evaluationReturning .takeFlag (base := ResidualTestChild.m) (host := residualTestProgram)
    (fun _ => rfl) source
  change ResidualTestRun (residualTestTag.returningConfiguration .takeFlag
      (initList ResidualTestChild (encodeSteinerBinaryComparison (flow,capacity))))
    (residualTestTag.returningConfiguration .takeFlag (haltList ResidualTestChild [some less,some same]))
    (3*flow.length+capacity.length+3) at lifted
  rw [residualTestChildStart,residualTestChildHalt] at lifted
  have all := residualTestThen lifted (residualTestOne (residualTestTrim less same))
  exact all

private theorem residualTestAny (word : List Bool) : word.any id = decide (0 < binaryWordValue word) := by
  induction word with
  | nil => rfl
  | cons first word ih =>
    cases first with
    | false =>
      change word.any id = decide (0 < 0+2*binaryWordValue word)
      rw [ih,decide_eq_decide]
      omega
    | true =>
      change true = decide (0 < 1+2*binaryWordValue word)
      exact (decide_eq_true (by omega)).symm

private theorem residualTestNegativeValue (flow capacity : List Bool) :
    (encodeSteinerBinaryComparison (flow,capacity)).any residualTestDigit =
      (binaryFlowBelowCapacityWithWork ⟨true,flow⟩ capacity).1 := by
  rw [(binaryFlowBelowCapacityWithWork_spec ⟨true,flow⟩ capacity).1]
  simp only [encodeSteinerBinaryComparison,List.any_append,List.any_cons,List.any_map]
  change (flow.any id || capacity.any id) = decide (-(binaryWordValue flow : ℤ) < (binaryWordValue capacity : ℤ))
  rw [residualTestAny,residualTestAny,← Bool.decide_or,decide_eq_decide]
  omega

/-- Run the signed residual comparison with a uniform linear bound in
both supplied word lengths, including their sign and separator. -/
def steinerBinaryResidualTestMachine_run (flow : BinarySignedWord) (capacity : List Bool) :
    let input := encodeSteinerBinaryResidualTest flow capacity
    TM2OutputsInTime steinerBinaryResidualTestMachine input (some (steinerBinaryResidualTestAnswer flow capacity))
      (3*input.length) := by
  rcases flow with ⟨negative,flow⟩
  let framed := encodeSteinerBinaryComparison (flow,capacity)
  have size : framed.length = flow.length+capacity.length+1 := by
    simp only [framed,encodeSteinerBinaryComparison,List.length_append,List.length_map,List.length_cons]
    omega
  change ResidualTestRun (initList steinerBinaryResidualTestMachine (some negative::framed))
    (haltList steinerBinaryResidualTestMachine (steinerBinaryResidualTestAnswer ⟨negative,flow⟩ capacity))
    (3*(some negative::framed).length)
  rw [residualTestInit,residualTestHalt]
  have start := residualTestOne (residualTestStart negative framed)
  cases negative with
  | false =>
    have all := residualTestThen start (residualTestCompare flow capacity)
    apply residualTestWithin all
    simp only [List.length_cons,size]
    omega
  | true =>
    have scan := residualTestNegativeRun framed false
    simp only [Bool.false_or,framed,residualTestNegativeValue] at scan
    have all := residualTestThen start scan
    apply residualTestWithin all
    change 1+(framed.length+1) ≤ 3*(some true::framed).length
    simp only [List.length_cons,size]
    omega

/-- A verified native strict comparison for a signed flow and nonnegative capacity. -/
noncomputable def steinerBinaryResidualTestMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : BinarySignedWord × List Bool => encodeSteinerBinaryResidualTest input.1 input.2)
      id (fun input => steinerBinaryResidualTestAnswer input.1 input.2) where
  tm := steinerBinaryResidualTestMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerBinaryResidualTestMachine_run input.1 input.2

end OnlineReachabilityPreservers
