import OnlineReachabilityPreservers.SteinerHubs
import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn
import OnlineReachabilityPreservers.SteinerUnaryProductMachine
import OnlineReachabilityPreservers.SteinerUnaryQuotientMachine

/-! Assemble the prepared hub-draw arithmetic using native product and quotient calls. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubProduct := steinerUnaryProductMachine
private abbrev HubQuotient := steinerUnaryQuotientMachine
private instance : Fintype HubProduct.Λ := HubProduct.ΛFin
private instance : Fintype HubProduct.σ := HubProduct.σFin
private instance : Fintype HubQuotient.Λ := HubQuotient.ΛFin
private instance : Fintype HubQuotient.σ := HubQuotient.σFin

private inductive HubCountLabel where
  | vertices (positive : Bool) | logarithm | threshold | stageVertices | stageLogarithm
  | multiply (label : HubProduct.Λ) | stageNumerator | stageDivisor | divide (label : HubQuotient.Λ)
  | addOne | empty
  deriving Fintype

private abbrev HubSymbol := Option Bool
private abbrev HubCountRegister := Option HubSymbol × HubProduct.σ × HubQuotient.σ
private abbrev HubCountProgram := StackMachineTag.Program (Fin 7) HubSymbol HubCountLabel HubCountRegister

private def hubCountInitial : HubCountRegister := (none,HubProduct.initialState,HubQuotient.initialState)
private def hubCountNext (label : HubCountLabel) : HubCountProgram := load (fun _ => hubCountInitial) (goto fun _ => label)
private def hubCountPop (slot : Fin 7) (code : HubCountProgram) : HubCountProgram :=
  pop slot (fun _ seen => (seen,HubProduct.initialState,HubQuotient.initialState)) code
private def hubCountPush (slot : Fin 7) (code : HubCountProgram) : HubCountProgram := push slot (fun _ => some true) code
private def hubCountProductField (code : HubCountProgram) : HubCountProgram := push 0 (fun _ => some false) code
private def hubCountTally (r : HubCountRegister) : Bool := r.1 == some (some true)

private def hubCountSlots (k : ℕ) (fits : k ≤ 7) : Fin k ↪ Fin 7 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)

private abbrev hubCountProductSlots := hubCountSlots 5 (by decide)
private abbrev hubCountQuotientSlots := hubCountSlots 4 (by decide)

private def hubCountProductTag :
    StackMachineTag Bool HubSymbol HubProduct.Λ HubCountLabel HubProduct.σ HubCountRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,r,HubQuotient.initialState)
  readRegister r := r.2.1
  writeLabel := .multiply
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubCountQuotientTag :
    StackMachineTag HubSymbol HubSymbol HubQuotient.Λ HubCountLabel HubQuotient.σ HubCountRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,HubProduct.initialState,r)
  readRegister r := r.2.2
  writeLabel := .divide
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubCountProductCode : HubCountLabel → StackMachineTag.Program (Fin 5) HubSymbol HubCountLabel HubCountRegister
  | .multiply label => hubCountProductTag.returningStatement .stageNumerator (HubProduct.m label)
  | _ => halt

private def hubCountQuotientCode : HubCountLabel → StackMachineTag.Program (Fin 4) HubSymbol HubCountLabel HubCountRegister
  | .divide label => hubCountQuotientTag.returningStatement .addOne (HubQuotient.m label)
  | _ => halt

private def hubCountProductStart : HubCountLabel := .multiply HubProduct.main
private def hubCountQuotientStart : HubCountLabel := .divide HubQuotient.main

private def hubCountProgram : HubCountLabel → HubCountProgram
  | .vertices positive => hubCountPop 0 <| branch hubCountTally
      (hubCountPush 4 <| hubCountPush 4 <| hubCountPush 4 <| hubCountPush 4 (hubCountNext (.vertices true)))
      (hubCountNext (if positive then .logarithm else .empty))
  | .logarithm => hubCountPop 0 <| branch hubCountTally (hubCountPush 5 (hubCountNext .logarithm)) (hubCountNext .threshold)
  | .threshold => hubCountPop 0 <| branch hubCountTally (hubCountPush 6 (hubCountNext .threshold))
      (hubCountPush 6 (hubCountProductField (hubCountNext .stageVertices)))
  | .stageVertices => hubCountPop 4 <| branch (fun r => r.1.isSome)
      (hubCountPush 0 (hubCountNext .stageVertices)) (hubCountProductField (hubCountNext .stageLogarithm))
  | .stageLogarithm => hubCountPop 5 <| branch (fun r => r.1.isSome)
      (hubCountPush 0 (hubCountNext .stageLogarithm)) (hubCountNext hubCountProductStart)
  | .multiply label => StackIndexEmbedding.statement hubCountProductSlots (hubCountProductCode (.multiply label))
  | .stageNumerator => hubCountPop 4 <| branch (fun r => r.1.isSome)
      (hubCountPush 0 (hubCountNext .stageNumerator)) (push 0 (fun _ => none) (hubCountNext .stageDivisor))
  | .stageDivisor => hubCountPop 6 <| branch (fun r => r.1.isSome)
      (hubCountPush 0 (hubCountNext .stageDivisor)) (hubCountNext hubCountQuotientStart)
  | .divide label => StackIndexEmbedding.statement hubCountQuotientSlots (hubCountQuotientCode (.divide label))
  | .addOne => hubCountPush 0 (load (fun _ => hubCountInitial) halt)
  | .empty => hubCountPop 0 <| branch (fun r => r.1.isSome) (hubCountNext .empty) (load (fun _ => hubCountInitial) halt)

/-- Multiply four times the vertex count by the prepared logarithm, divide
by one plus the threshold, and add the final draw for a nonempty vertex set. -/
abbrev steinerUnaryHubCountMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := HubSymbol
  Λ := HubCountLabel
  main := .vertices false
  σ := HubCountRegister
  initialState := hubCountInitial
  m := hubCountProgram

private def hubCountTallies (n : ℕ) : List HubSymbol := List.replicate n (some true)

private def hubCountTapes (word product logarithm divisor : List HubSymbol) : Fin 7 → List HubSymbol :=
  ![word,[],[],[],product,logarithm,divisor]

private def hubCountCfg (label : Option HubCountLabel) (word product logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.Cfg := ⟨label,hubCountInitial,hubCountTapes word product logarithm divisor⟩

private theorem hubCountUpdate0 (word product logarithm divisor new : List HubSymbol) :
    Function.update (hubCountTapes word product logarithm divisor) 0 new = hubCountTapes new product logarithm divisor := by
  funext i
  fin_cases i <;> simp [hubCountTapes,Function.update]

private theorem hubCountUpdate4 (word product logarithm divisor new : List HubSymbol) :
    Function.update (hubCountTapes word product logarithm divisor) 4 new = hubCountTapes word new logarithm divisor := by
  funext i
  fin_cases i <;> simp [hubCountTapes,Function.update]

private theorem hubCountUpdate5 (word product logarithm divisor new : List HubSymbol) :
    Function.update (hubCountTapes word product logarithm divisor) 5 new = hubCountTapes word product new divisor := by
  funext i
  fin_cases i <;> simp [hubCountTapes,Function.update]

private theorem hubCountUpdate6 (word product logarithm divisor new : List HubSymbol) :
    Function.update (hubCountTapes word product logarithm divisor) 6 new = hubCountTapes word product logarithm new := by
  funext i
  fin_cases i <;> simp [hubCountTapes,Function.update]

private abbrev HubCountRun (a b : steinerUnaryHubCountMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryHubCountMachine.step a (some b) time

private def hubCountOne {a b : steinerUnaryHubCountMachine.Cfg}
    (move : steinerUnaryHubCountMachine.step a = some b) : HubCountRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hubCountThen {a b c : steinerUnaryHubCountMachine.Cfg} {x y : ℕ}
    (first : HubCountRun a b x) (second : HubCountRun b c y) : HubCountRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def hubCountRelax {a b : steinerUnaryHubCountMachine.Cfg} {x y : ℕ}
    (run : HubCountRun a b x) (bound : x ≤ y) : HubCountRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem hubCountAppend_push (n : ℕ) (tail : List HubSymbol) :
    hubCountTallies n++some true::tail = hubCountTallies (n+1)++tail := by
  simp only [hubCountTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem hubCountVertices_push (positive : Bool) (word product : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some (.vertices positive)) (some true::word) product [] []) =
      some (hubCountCfg (some (.vertices true)) word (hubCountTallies 4++product) [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate4]
  rfl

private theorem hubCountVertices_end (positive : Bool) (word product : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some (.vertices positive)) (none::word) product [] []) =
      some (hubCountCfg (some (if positive then .logarithm else .empty)) word product [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate4]
  rfl

private def hubCountReadVertices (n : ℕ) (positive : Bool) (word product : List HubSymbol) :
    HubCountRun (hubCountCfg (some (.vertices positive)) (hubCountTallies n++none::word) product [] [])
      (hubCountCfg (some (if positive || decide (0 < n) then .logarithm else .empty)) word (hubCountTallies (4*n)++product) [] [])
      (n+1) := by
  induction n generalizing positive product with
  | zero =>
    cases positive
    · exact hubCountOne (hubCountVertices_end false word product)
    · exact hubCountOne (hubCountVertices_end true word product)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountVertices_push positive _ product)) (ih true (hubCountTallies 4++product))
    have accumulated : hubCountTallies (4*n)++(hubCountTallies 4++product) = hubCountTallies (4*(n+1))++product := by
      rw [Nat.mul_succ]
      simp only [hubCountTallies,List.replicate_add,List.append_assoc]
    rw [accumulated] at run
    refine hubCountRelax ?_ (show 1+(n+1) ≤ (n+1)+1 by omega)
    have wordFrame : hubCountTallies (n+1)++none::word = some true::(hubCountTallies n++none::word) := rfl
    rw [wordFrame]
    simpa [show 0 < n+1 by omega] using run

private theorem hubCountLogarithm_push (word product logarithm : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .logarithm) (some true::word) product logarithm []) =
      some (hubCountCfg (some .logarithm) word product (some true::logarithm) []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate5]
  rfl

private theorem hubCountLogarithm_end (word product logarithm : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .logarithm) (none::word) product logarithm []) =
      some (hubCountCfg (some .threshold) word product logarithm []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate5]
  rfl

private def hubCountReadLogarithm (n : ℕ) (word product logarithm : List HubSymbol) :
    HubCountRun (hubCountCfg (some .logarithm) (hubCountTallies n++none::word) product logarithm [])
      (hubCountCfg (some .threshold) word product (hubCountTallies n++logarithm) []) (n+1) := by
  induction n generalizing logarithm with
  | zero => exact hubCountOne (hubCountLogarithm_end word product logarithm)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountLogarithm_push _ product logarithm)) (ih (some true::logarithm))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountThreshold_push (word product logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .threshold) (some true::word) product logarithm divisor) =
      some (hubCountCfg (some .threshold) word product logarithm (some true::divisor)) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountProductField,hubCountUpdate0,hubCountUpdate6]
  rfl

private theorem hubCountThreshold_end (product logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .threshold) [] product logarithm divisor) =
      some (hubCountCfg (some .stageVertices) [some false] product logarithm (some true::divisor)) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountProductField,hubCountUpdate0,hubCountUpdate6]
  rfl

private def hubCountReadThreshold (r : ℕ) (product logarithm divisor : List HubSymbol) :
    HubCountRun (hubCountCfg (some .threshold) (hubCountTallies r) product logarithm divisor)
      (hubCountCfg (some .stageVertices) [some false] product logarithm (some true::(hubCountTallies r++divisor))) (r+1) := by
  induction r generalizing divisor with
  | zero => exact hubCountOne (hubCountThreshold_end product logarithm divisor)
  | succ r ih =>
    have run := hubCountThen (hubCountOne (hubCountThreshold_push _ product logarithm divisor)) (ih (some true::divisor))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountStageVertices_push (word product logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageVertices) word (some true::product) logarithm divisor) =
      some (hubCountCfg (some .stageVertices) (some true::word) product logarithm divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountProductField,hubCountUpdate0,hubCountUpdate4]
  rfl

private theorem hubCountStageVertices_end (word logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageVertices) word [] logarithm divisor) =
      some (hubCountCfg (some .stageLogarithm) (some false::word) [] logarithm divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountProductField,hubCountUpdate0,hubCountUpdate4]
  rfl

private def hubCountStageVertices (n : ℕ) (word logarithm divisor : List HubSymbol) :
    HubCountRun (hubCountCfg (some .stageVertices) word (hubCountTallies n) logarithm divisor)
      (hubCountCfg (some .stageLogarithm) (some false::(hubCountTallies n++word)) [] logarithm divisor) (n+1) := by
  induction n generalizing word with
  | zero => exact hubCountOne (hubCountStageVertices_end word logarithm divisor)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountStageVertices_push word _ logarithm divisor)) (ih (some true::word))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountStageLogarithm_push (word logarithm divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageLogarithm) word [] (some true::logarithm) divisor) =
      some (hubCountCfg (some .stageLogarithm) (some true::word) [] logarithm divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate5]
  rfl

private theorem hubCountStageLogarithm_end (word divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageLogarithm) word [] [] divisor) =
      some (hubCountCfg (some hubCountProductStart) word [] [] divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate5]
  rfl

private def hubCountStageLogarithm (n : ℕ) (word divisor : List HubSymbol) :
    HubCountRun (hubCountCfg (some .stageLogarithm) word [] (hubCountTallies n) divisor)
      (hubCountCfg (some hubCountProductStart) (hubCountTallies n++word) [] [] divisor) (n+1) := by
  induction n generalizing word with
  | zero => exact hubCountOne (hubCountStageLogarithm_end word divisor)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountStageLogarithm_push word _ divisor)) (ih (some true::word))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountStageNumerator_push (word numerator divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageNumerator) word (some true::numerator) [] divisor) =
      some (hubCountCfg (some .stageNumerator) (some true::word) numerator [] divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate4]
  rfl

private theorem hubCountStageNumerator_end (word divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageNumerator) word [] [] divisor) =
      some (hubCountCfg (some .stageDivisor) (none::word) [] [] divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate4]
  rfl

private def hubCountStageNumerator (n : ℕ) (word divisor : List HubSymbol) :
    HubCountRun (hubCountCfg (some .stageNumerator) word (hubCountTallies n) [] divisor)
      (hubCountCfg (some .stageDivisor) (none::(hubCountTallies n++word)) [] [] divisor) (n+1) := by
  induction n generalizing word with
  | zero => exact hubCountOne (hubCountStageNumerator_end word divisor)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountStageNumerator_push word _ divisor)) (ih (some true::word))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountStageDivisor_push (word divisor : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageDivisor) word [] [] (some true::divisor)) =
      some (hubCountCfg (some .stageDivisor) (some true::word) [] [] divisor) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate6]
  rfl

private theorem hubCountStageDivisor_end (word : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .stageDivisor) word [] [] []) =
      some (hubCountCfg (some hubCountQuotientStart) word [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountPush,hubCountNext,hubCountUpdate0,hubCountUpdate6]
  rfl

private def hubCountStageDivisor (n : ℕ) (word : List HubSymbol) :
    HubCountRun (hubCountCfg (some .stageDivisor) word [] [] (hubCountTallies n))
      (hubCountCfg (some hubCountQuotientStart) (hubCountTallies n++word) [] [] []) (n+1) := by
  induction n generalizing word with
  | zero => exact hubCountOne (hubCountStageDivisor_end word)
  | succ n ih =>
    have run := hubCountThen (hubCountOne (hubCountStageDivisor_push word _)) (ih (some true::word))
    rw [hubCountAppend_push] at run
    exact hubCountRelax run (by omega)

private theorem hubCountAddOne (word : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .addOne) word [] [] []) =
      some (hubCountCfg none (some true::word) [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPush,
    hubCountUpdate0]
  rfl

private theorem hubCountEmpty_push (symbol : HubSymbol) (word : List HubSymbol) :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .empty) (symbol::word) [] [] []) =
      some (hubCountCfg (some .empty) word [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountNext,hubCountUpdate0]
  rfl

private theorem hubCountEmpty_end :
    steinerUnaryHubCountMachine.step (hubCountCfg (some .empty) [] [] [] []) = some (hubCountCfg none [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHubCountMachine,hubCountCfg,TM2.step,TM2.stepAux,hubCountProgram,hubCountPop,
    hubCountNext,hubCountUpdate0]
  rfl

private def hubCountEmpty (word : List HubSymbol) :
    HubCountRun (hubCountCfg (some .empty) word [] [] []) (hubCountCfg none [] [] [] []) (word.length+1) := by
  induction word with
  | nil => exact hubCountOne hubCountEmpty_end
  | cons symbol word ih =>
    exact hubCountRelax (hubCountThen (hubCountOne (hubCountEmpty_push symbol word)) ih) (by simp only [List.length_cons]; omega)

private theorem hubCountMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 7)
    (active : Fin k → List HubSymbol) (extra expected : Fin 7 → List HubSymbol)
    (inside : ∀ i, active i = expected (slots i)) (outside : ∀ j, (∀ i, slots i ≠ j) → extra j = expected j) :
    StackIndexEmbedding.tapesAt slots active extra = expected := by
  funext j
  by_cases found : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    exact inside i
  · have absent : ∀ i, slots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra slots _ _ absent]
    exact outside j absent

private noncomputable def hubCountProductMounted (divisor : List HubSymbol) (c : HubProduct.Cfg) :
    steinerUnaryHubCountMachine.Cfg :=
  StackIndexEmbedding.configuration hubCountProductSlots (hubCountTapes [] [] [] divisor)
    (hubCountProductTag.returningConfiguration .stageNumerator c)

private theorem hubCountProductStep (divisor : List HubSymbol) {a b : HubProduct.Cfg} (move : HubProduct.step a = some b) :
    steinerUnaryHubCountMachine.step (hubCountProductMounted divisor a) = some (hubCountProductMounted divisor b) := by
  have tagged := hubCountProductTag.step_embedded_return .stageNumerator (base := HubProduct.m)
    (host := hubCountProductCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on hubCountProductSlots (base := hubCountProductCode)
    (hubCountTapes [] [] [] divisor) (hubCountProductTag.returningConfiguration .stageNumerator a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem hubCountProductTapes (word product : List Bool) (divisor : List HubSymbol) (c : HubProduct.Cfg)
    (shape : c.stk = ![word,[],[],[],product]) :
    (hubCountProductMounted divisor c).stk = hubCountTapes (word.map some) (product.map some) [] divisor := by
  change StackIndexEmbedding.tapesAt hubCountProductSlots (fun k => (c.stk k).map some)
    (hubCountTapes [] [] [] divisor) = _
  apply hubCountMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outside4 : j ≠ 4 := fun same => outside 4 same.symm
    have same0 := congrFun (hubCountUpdate0 [] [] [] divisor (word.map some)) j
    have same4 := congrFun (hubCountUpdate4 (word.map some) [] [] divisor (product.map some)) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem hubCountProductInit (word : List Bool) (divisor : List HubSymbol) :
    hubCountProductMounted divisor (initList HubProduct word) =
      hubCountCfg (some hubCountProductStart) (word.map some) [] [] divisor := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨some hubCountProductStart,hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  exact hubCountProductTapes word [] divisor _ (by funext i; fin_cases i <;> rfl)

private theorem hubCountProductHalt (product : List Bool) (divisor : List HubSymbol) :
    hubCountProductMounted divisor (haltList HubProduct product) =
      hubCountCfg (some .stageNumerator) [] (product.map some) [] divisor := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨some .stageNumerator,hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  exact hubCountProductTapes [] product divisor _ (by funext i; fin_cases i <;> rfl)

private theorem hubCountProductInput (l v : ℕ) :
    encodeSteinerUnaryProductRequests [(l,v)] = List.replicate l true++false::(List.replicate v true++[false]) := by
  change (List.replicate l true++false::(List.replicate v true++[false]))++[] = _
  exact List.append_nil _

private noncomputable def hubCountProductRun (l v : ℕ) (divisor : List HubSymbol) :
    let Y := l+v+2
    HubCountRun (hubCountCfg (some hubCountProductStart)
      (hubCountTallies l++some false::(hubCountTallies v++[some false])) [] [] divisor)
      (hubCountCfg (some .stageNumerator) [] (hubCountTallies (l*v)) [] divisor) (Y^2+4*Y+1) := by
  let run := steinerUnaryProductMachine_run [(l,v)]
  let steps := run.steps
  have moved := iterate_map_some (hubCountProductMounted divisor) (fun move => hubCountProductStep divisor move) steps run.evals_in_steps
  rw [hubCountProductInit,hubCountProductHalt,hubCountProductInput] at moved
  have maps (n : ℕ) : (List.replicate n true).map some = hubCountTallies n := by
    simp only [hubCountTallies,List.map_replicate]
  have output (n : ℕ) : (encodeSteinerUnaryProductCount n).map some = hubCountTallies n := maps n
  simp only [List.map_append,List.map_cons,List.map_nil,maps,output,steinerUnaryProductSum,List.sum_cons,
    List.sum_nil,Nat.add_zero] at moved
  have cost := steinerUnaryProductSteps_le [(l,v)]
  rw [hubCountProductInput] at cost
  have length : (List.replicate l true++false::(List.replicate v true++[false])).length = l+v+2 := by
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  rw [length] at cost
  exact ⟨⟨steps,moved⟩,run.steps_le_m.trans cost⟩

private noncomputable def hubCountQuotientMounted (c : HubQuotient.Cfg) : steinerUnaryHubCountMachine.Cfg :=
  StackIndexEmbedding.configuration hubCountQuotientSlots (hubCountTapes [] [] [] [])
    (hubCountQuotientTag.returningConfiguration .addOne c)

private theorem hubCountQuotientStep {a b : HubQuotient.Cfg} (move : HubQuotient.step a = some b) :
    steinerUnaryHubCountMachine.step (hubCountQuotientMounted a) = some (hubCountQuotientMounted b) := by
  have tagged := hubCountQuotientTag.step_embedded_return .addOne (base := HubQuotient.m)
    (host := hubCountQuotientCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on hubCountQuotientSlots (base := hubCountQuotientCode)
    (hubCountTapes [] [] [] []) (hubCountQuotientTag.returningConfiguration .addOne a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem hubCountQuotientTapes (word : List HubSymbol) (c : HubQuotient.Cfg) (shape : c.stk = ![word,[],[],[]]) :
    (hubCountQuotientMounted c).stk = hubCountTapes word [] [] [] := by
  change StackIndexEmbedding.tapesAt hubCountQuotientSlots (fun k => (c.stk k).map id)
    (hubCountTapes [] [] [] []) = _
  apply hubCountMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (hubCountUpdate0 [] [] [] [] word) j
    rw [Function.update_of_ne outside0] at same0
    exact same0

private theorem hubCountQuotientInit (word : List HubSymbol) :
    hubCountQuotientMounted (initList HubQuotient word) = hubCountCfg (some hubCountQuotientStart) word [] [] [] := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨some hubCountQuotientStart,hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  exact hubCountQuotientTapes word _ (by funext i; fin_cases i <;> rfl)

private theorem hubCountQuotientHalt (word : List HubSymbol) :
    hubCountQuotientMounted (haltList HubQuotient word) = hubCountCfg (some .addOne) word [] [] [] := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨some .addOne,hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  exact hubCountQuotientTapes word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def hubCountQuotientRun (p d : ℕ) :
    HubCountRun (hubCountCfg (some hubCountQuotientStart) (hubCountTallies d++none::hubCountTallies p) [] [] [])
      (hubCountCfg (some .addOne) (hubCountTallies (p/d)) [] [] []) (6*(p+d+1)+8) := by
  let run := steinerUnaryQuotientMachine_run (p,d)
  let steps := run.steps
  have moved := iterate_map_some hubCountQuotientMounted (fun move => hubCountQuotientStep move) steps run.evals_in_steps
  rw [hubCountQuotientInit,hubCountQuotientHalt] at moved
  have size : (encodeSteinerUnaryQuotient (p,d)).length = p+d+1 := by
    change (hubCountTallies d++none::hubCountTallies p).length = _
    simp only [hubCountTallies,List.length_append,List.length_replicate,List.length_cons]
    omega
  have cost : steps ≤ 6*(p+d+1)+8 := calc
    _ ≤ 6*(encodeSteinerUnaryQuotient (p,d)).length+8 := run.steps_le_m
    _ = _ := congrArg (fun length => 6*length+8) size
  exact ⟨⟨steps,moved⟩,cost⟩

/-- Supply the vertex count, logarithm bound and thin threshold in that order. -/
def encodeSteinerUnaryHubCount (request : ℕ × ℕ × ℕ) : List HubSymbol :=
  hubCountTallies request.1++none::(hubCountTallies request.2.1++none::hubCountTallies request.2.2)

/-- The numerical hub count from the three prepared dimensions. -/
def steinerUnaryHubCountValue (request : ℕ × ℕ × ℕ) : ℕ :=
  let (n,l,r) := request
  if n = 0 then 0 else 4*l*n/(r+1)+1

/-- A unary tally per planned hub draw. -/
def steinerUnaryHubCountAnswer (request : ℕ × ℕ × ℕ) : List HubSymbol :=
  hubCountTallies (steinerUnaryHubCountValue request)

/-- The formalization's integer hub draw count uses this logarithm bound. -/
theorem steinerUnaryHubCountValue_source (n r : ℕ) :
    steinerUnaryHubCountValue (n,n.log2+1,r) = steinerHubDraws n r := rfl

/-- Account for the framing, one product and one quotient in the unary input length. -/
def steinerUnaryHubCountTime (X : ℕ) : ℕ :=
  let Y := 4*X+2
  let Z := 4*X^2+X+2
  Y^2+5*Y+7*Z+X+12

private theorem hubCountInit (word : List HubSymbol) :
    initList steinerUnaryHubCountMachine word = hubCountCfg (some (.vertices false)) word [] [] [] := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨some (.vertices false),hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hubCountHalt (word : List HubSymbol) :
    haltList steinerUnaryHubCountMachine word = hubCountCfg none word [] [] [] := by
  apply congrArg (fun tapes : Fin 7 → List HubSymbol =>
    (⟨none,hubCountInitial,tapes⟩ : steinerUnaryHubCountMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The native product and quotient compute the exact prepared hub count. -/
noncomputable def steinerUnaryHubCountMachine_run (request : ℕ × ℕ × ℕ) :
    let input := encodeSteinerUnaryHubCount request
    TM2OutputsInTime steinerUnaryHubCountMachine input (some (steinerUnaryHubCountAnswer request))
      (steinerUnaryHubCountTime input.length) := by
  rcases request with ⟨n,l,r⟩
  let input := encodeSteinerUnaryHubCount (n,l,r)
  let X := input.length
  have xlen : X = n+l+r+2 := by
    simp only [X,input,encodeSteinerUnaryHubCount,hubCountTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  change HubCountRun (initList steinerUnaryHubCountMachine input)
    (haltList steinerUnaryHubCountMachine (steinerUnaryHubCountAnswer (n,l,r))) (steinerUnaryHubCountTime X)
  rw [hubCountInit,hubCountHalt]
  have read := hubCountReadVertices n false (hubCountTallies l++none::hubCountTallies r) []
  rw [List.append_nil] at read
  by_cases empty : n = 0
  · subst n
    have clear := hubCountEmpty (hubCountTallies l++none::hubCountTallies r)
    have run := hubCountThen read clear
    refine hubCountRelax run ?_
    simp only [hubCountTallies,List.length_append,List.length_cons,List.length_replicate]
    dsimp only [steinerUnaryHubCountTime]
    omega
  · have positive : 0 < n := Nat.pos_of_ne_zero empty
    simp only [positive,decide_true,Bool.false_or,ite_true] at read
    have log := hubCountReadLogarithm l (hubCountTallies r) (hubCountTallies (4*n)) []
    rw [List.append_nil] at log
    have threshold := hubCountReadThreshold r (hubCountTallies (4*n)) (hubCountTallies l) []
    rw [List.append_nil] at threshold
    have stageN := hubCountStageVertices (4*n) [some false] (hubCountTallies l) (hubCountTallies (r+1))
    have stageL := hubCountStageLogarithm l (some false::(hubCountTallies (4*n)++[some false])) (hubCountTallies (r+1))
    have product := hubCountProductRun l (4*n) (hubCountTallies (r+1))
    let P := l*(4*n)
    have stageProduct := hubCountStageNumerator P [] (hubCountTallies (r+1))
    rw [List.append_nil] at stageProduct
    have stageDivisor := hubCountStageDivisor (r+1) (none::hubCountTallies P)
    have division := hubCountQuotientRun P (r+1)
    have finish := hubCountOne (hubCountAddOne (hubCountTallies (P/(r+1))))
    have staged := hubCountThen (hubCountThen (hubCountThen read log) threshold) (hubCountThen stageN stageL)
    have divided := hubCountThen (hubCountThen (hubCountThen product stageProduct) stageDivisor) division
    have run := hubCountThen (hubCountThen staged divided) finish
    have answer : steinerUnaryHubCountAnswer (n,l,r) = some true::hubCountTallies (P/(r+1)) := by
      dsimp only [steinerUnaryHubCountAnswer,steinerUnaryHubCountValue]
      rw [ite_eq_right empty,show 4*l*n = P by dsimp only [P]; ring]
      rfl
    rw [answer]
    refine hubCountRelax run ?_
    let Y := 4*X+2
    let Z := 4*X^2+X+2
    have productLength : l+4*n+2 ≤ Y := by dsimp only [Y]; omega
    have square := Nat.pow_le_pow_left productLength 2
    have productSize : P ≤ 4*X^2 := calc
      _ = 4*(l*n) := by dsimp only [P]; ring
      _ ≤ 4*(X*X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
    have quotientLength : P+(r+1)+1 ≤ Z := by dsimp only [Z]; omega
    change (n+1+(l+1)+(r+1)+(4*n+1+(l+1)))+
      ((l+4*n+2)^2+4*(l+4*n+2)+1+(P+1)+(r+1+1)+(6*(P+(r+1)+1)+8))+1 ≤ Y^2+5*Y+7*Z+X+12
    omega

/-- The fixed prepared hub calculation has a quadratic native transition certificate. -/
noncomputable def steinerUnaryHubCountMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryHubCount id steinerUnaryHubCountAnswer where
  tm := steinerUnaryHubCountMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let Y := Polynomial.C 4*X+Polynomial.C 2
    let Z := Polynomial.C 4*X^2+X+Polynomial.C 2
    Y^2+Polynomial.C 5*Y+Polynomial.C 7*Z+X+Polynomial.C 12
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHubCountTime] using steinerUnaryHubCountMachine_run request

/-- The polynomial evaluates to the explicit native transition bound. -/
theorem steinerUnaryHubCountTime_eval (X : ℕ) :
    steinerUnaryHubCountMachine_polytime.time.eval X = steinerUnaryHubCountTime X := by
  simp only [steinerUnaryHubCountMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHubCountTime]

/-- A longer input-length cap gives a valid budget for the same run. -/
theorem steinerUnaryHubCountTime_mono : Monotone steinerUnaryHubCountTime := by
  intro a b bound
  dsimp only [steinerUnaryHubCountTime]
  gcongr

end OnlineReachabilityPreservers
