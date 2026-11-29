import OnlineReachabilityPreservers.SteinerBinaryWeightedInitWork
import OnlineReachabilityPreservers.SteinerUnaryWeightedStateTableMachine

/-! Initialize stored weighted rows from an ordered table of optional cost words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Each key retains its labels and starts with zero charge when its cost is present. -/
def steinerWeightedInitialCostRows {n : ℕ} (code : Fin n → List Bool)
    (costs : List ((Fin n × Fin n) × Option (List Bool))) : List (BinaryWeightedPairRow (Fin n)) :=
  costs.map fun (arc,cost) =>
    ⟨arc,(code arc.1,code arc.2),cost.map fun word => (word,(binaryWeightedLoadZeroWithWork word).1)⟩

/-- Use the same cost words and zero states as the metered initializer. -/
theorem steinerWeightedInitialCostRows_binary {n : ℕ} (keys : List (Fin n × Fin n))
    (readCost : Fin n × Fin n → Option ℕ × ℕ) (readLabel : Fin n → List Bool × ℕ) (width : ℕ) :
    let packets := keys.map fun arc => (arc,(readCost arc).1.map fun cost => (encodeBoundedNatWithBinaryWork cost width).1)
    steinerWeightedInitialCostRows (fun v => (readLabel v).1) packets =
      (binaryWeightedInitialTableWithWork readCost readLabel width keys).rows := by
  induction keys with
  | nil => rfl
  | cons arc keys ih =>
    cases cost : (readCost arc).1 with
    | none => simp [List.map_cons,steinerWeightedInitialCostRows,binaryWeightedInitialTableWithWork,cost,← ih]
    | some value => simp [List.map_cons,steinerWeightedInitialCostRows,binaryWeightedInitialTableWithWork,cost,← ih]

private abbrev InitialSymbol := SteinerAlignmentSymbol
private def initialPaid : InitialSymbol := Sum.inr (true,false)
private def initialAbsent : InitialSymbol := Sum.inr (false,true)
private def initialRowEnd : InitialSymbol := Sum.inr (true,true)
private def initialWordEnd : InitialSymbol := Sum.inl none
private def initialBit (bit : Bool) : InitialSymbol := Sum.inl (some bit)
private abbrev initialWord := encodeSteinerAlignmentWord

private def initialKey {n : ℕ} (arc : Fin n × Fin n) : List InitialSymbol :=
  (encodeSteinerUnaryArcRows [steinerUnaryArcValues arc]).map Sum.inl

private def initialCostRow {n : ℕ} (packet : (Fin n × Fin n) × Option (List Bool)) : List InitialSymbol :=
  initialKey packet.1 ++ match packet.2 with
  | none => [initialAbsent,initialRowEnd]
  | some cost => initialPaid::(initialWord cost++[initialWordEnd,initialRowEnd])

/-- Supply a unary key and either an absent marker or a single delimited cost word per row. -/
def encodeSteinerUnaryWeightedInitialCosts {n : ℕ}
    (costs : List ((Fin n × Fin n) × Option (List Bool))) : List SteinerAlignmentSymbol :=
  costs.flatMap initialCostRow

/-- Return the stable table used by native weighted separation and charging. -/
def steinerUnaryWeightedInitialTableAnswer {n : ℕ} (code : Fin n → List Bool)
    (costs : List ((Fin n × Fin n) × Option (List Bool))) : List SteinerAlignmentSymbol :=
  encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialCostRows code costs)

private def initialAnswerRow {n : ℕ} (packet : (Fin n × Fin n) × Option (List Bool)) : List InitialSymbol :=
  initialKey packet.1 ++ match packet.2 with
  | none => [initialAbsent,initialRowEnd]
  | some cost => initialPaid::(initialWord cost++[initialWordEnd,initialWordEnd,initialBit true,initialWordEnd]++
      initialWord cost++[initialWordEnd,initialRowEnd])

private theorem initialAnswerShape {n : ℕ} (code : Fin n → List Bool)
    (packets : List ((Fin n × Fin n) × Option (List Bool))) :
    steinerUnaryWeightedInitialTableAnswer code packets = packets.flatMap initialAnswerRow := by
  induction packets with
  | nil => rfl
  | cons packet packets ih =>
    obtain ⟨arc,cost⟩ := packet
    cases cost with
    | none =>
      change ((initialKey arc++[initialAbsent])++[initialRowEnd])++steinerUnaryWeightedInitialTableAnswer code packets = _
      rw [ih]
      simp only [initialAnswerRow,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
    | some cost =>
      change ((initialKey arc++initialPaid::encodeSteinerBinaryWeightedCharge cost ⟨[],[true],cost⟩)++[initialRowEnd])++
        steinerUnaryWeightedInitialTableAnswer code packets = _
      rw [ih]
      simp only [initialAnswerRow,List.flatMap_cons,encodeSteinerBinaryWeightedCharge,List.append_assoc,List.cons_append]
      rfl

private inductive InitialLabel where
  | keys | cost | restoreCost | copyCost | returnResult
  deriving DecidableEq

private instance : Fintype InitialLabel where
  elems := {.keys,.cost,.restoreCost,.copyCost,.returnResult}
  complete := by intro label; cases label <;> simp

private abbrev InitialCode := StackMachineTag.Program (Fin 5) InitialSymbol InitialLabel (Option InitialSymbol)
private def initialGoto (label : InitialLabel) : InitialCode := load (fun _ => none) (goto fun _ => label)
private def initialStop : InitialCode := load (fun _ => none) halt
private def initialPop (port : Fin 5) (rest : InitialCode) : InitialCode := pop port (fun _ read => read) rest
private def initialKeep (port : Fin 5) (rest : InitialCode) : InitialCode :=
  push port (fun value => value.getD initialWordEnd) rest
private def initialStamp (symbol : InitialSymbol) (rest : InitialCode) : InitialCode := push 2 (fun _ => symbol) rest

private def initialProgram : InitialLabel → InitialCode
  | .keys => initialPop 0 <|
      branch Option.isSome
        (initialKeep 2 (branch (fun value => decide (value = some initialPaid)) (initialGoto .cost) (initialGoto .keys)))
        (initialGoto .returnResult)
  | .cost => initialPop 0 <|
      branch Option.isSome
        (branch (· == some initialWordEnd)
          (initialStamp initialWordEnd (initialStamp initialWordEnd (initialStamp (initialBit true)
            (initialStamp initialWordEnd (initialGoto .restoreCost)))))
          (initialKeep 2 (initialKeep 3 (initialGoto .cost))))
        initialStop
  | .restoreCost => initialPop 3 <|
      branch Option.isSome (initialKeep 4 (initialGoto .restoreCost)) (initialGoto .copyCost)
  | .copyCost => initialPop 4 <|
      branch Option.isSome (initialKeep 2 (initialGoto .copyCost)) (initialStamp initialWordEnd (initialGoto .keys))
  | .returnResult => initialPop 2 <|
      branch Option.isSome (initialKeep 1 (initialGoto .returnResult)) initialStop

/-- Initialize the paid numerator by copying the supplied cost word and inserting zero remainder and unit power. -/
abbrev steinerUnaryWeightedInitialTableMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ _ := InitialSymbol
  Λ := InitialLabel
  main := .keys
  σ := Option InitialSymbol
  initialState := none
  m := initialProgram

private def initialTapes (input answer result reversed cost : List InitialSymbol) : Fin 5 → List InitialSymbol :=
  ![input,answer,result,reversed,cost]

private def initialCfg (label : Option InitialLabel) (input answer result reversed cost : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.Cfg :=
  ⟨label,none,initialTapes input answer result reversed cost⟩

private theorem initialWrite0 (input answer result reversed cost word : List InitialSymbol) :
    Function.update (initialTapes input answer result reversed cost) 0 word = initialTapes word answer result reversed cost := by
  funext i; fin_cases i <;> rfl

private theorem initialWrite1 (input answer result reversed cost word : List InitialSymbol) :
    Function.update (initialTapes input answer result reversed cost) 1 word = initialTapes input word result reversed cost := by
  funext i; fin_cases i <;> rfl

private theorem initialWrite2 (input answer result reversed cost word : List InitialSymbol) :
    Function.update (initialTapes input answer result reversed cost) 2 word = initialTapes input answer word reversed cost := by
  funext i; fin_cases i <;> rfl

private theorem initialWrite3 (input answer result reversed cost word : List InitialSymbol) :
    Function.update (initialTapes input answer result reversed cost) 3 word = initialTapes input answer result word cost := by
  funext i; fin_cases i <;> rfl

private theorem initialWrite4 (input answer result reversed cost word : List InitialSymbol) :
    Function.update (initialTapes input answer result reversed cost) 4 word = initialTapes input answer result reversed word := by
  funext i; fin_cases i <;> rfl

private abbrev InitialRun (a b : steinerUnaryWeightedInitialTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedInitialTableMachine.step a (some b) time

private def initialOne {a b : steinerUnaryWeightedInitialTableMachine.Cfg}
    (step : steinerUnaryWeightedInitialTableMachine.step a = some b) : InitialRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def initialThen {a b c : steinerUnaryWeightedInitialTableMachine.Cfg} {x y : ℕ}
    (first : InitialRun a b x) (second : InitialRun b c y) : InitialRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def initialWithin {a b : steinerUnaryWeightedInitialTableMachine.Cfg} {x y : ℕ}
    (run : InitialRun a b x) (fits : x ≤ y) : InitialRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem initialKeysOne (symbol : InitialSymbol) (tail result : List InitialSymbol) (ordinary : symbol ≠ initialPaid) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .keys) (symbol::tail) [] result [] []) =
      some (initialCfg (some .keys) tail [] (symbol::result) [] []) := by
  have no : decide (some symbol = some initialPaid) = false := by simp [ordinary]
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite0,initialWrite2,initialGoto]
  change (some (bif decide (some symbol = some initialPaid)
    then initialCfg (some .cost) tail [] (symbol::result) [] []
    else initialCfg (some .keys) tail [] (symbol::result) [] [])) = _
  rw [no]
  rfl

private theorem initialKeysPaid (tail result : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .keys) (initialPaid::tail) [] result [] []) =
      some (initialCfg (some .cost) tail [] (initialPaid::result) [] []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite0,initialWrite2,initialGoto]
  rfl

private theorem initialKeysEnd (result : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .keys) [] [] result [] []) =
      some (initialCfg (some .returnResult) [] [] result [] []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialWrite0,initialGoto]
  rfl

private theorem initialCostBit (bit : Bool) (tail result reversed : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .cost) (initialBit bit::tail) [] result reversed []) =
      some (initialCfg (some .cost) tail [] (initialBit bit::result) (initialBit bit::reversed) []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite0,initialWrite2,initialWrite3,initialGoto]
  rfl

private theorem initialCostEnd (tail result reversed : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .cost) (initialWordEnd::tail) [] result reversed []) =
      some (initialCfg (some .restoreCost) tail []
        (initialWordEnd::initialBit true::initialWordEnd::initialWordEnd::result) reversed []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialWrite0,initialWrite2,initialStamp,initialGoto]
  rfl

private theorem initialRestoreOne (symbol : InitialSymbol) (tail result reversed cost : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .restoreCost) tail [] result (symbol::reversed) cost) =
      some (initialCfg (some .restoreCost) tail [] result reversed (symbol::cost)) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite3,initialWrite4,initialGoto]
  rfl

private theorem initialRestoreEnd (tail result cost : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .restoreCost) tail [] result [] cost) =
      some (initialCfg (some .copyCost) tail [] result [] cost) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialWrite3,initialGoto]
  rfl

private theorem initialCopyOne (symbol : InitialSymbol) (tail result cost : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .copyCost) tail [] result [] (symbol::cost)) =
      some (initialCfg (some .copyCost) tail [] (symbol::result) [] cost) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite2,initialWrite4,initialGoto]
  rfl

private theorem initialCopyEnd (tail result : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .copyCost) tail [] result [] []) =
      some (initialCfg (some .keys) tail [] (initialWordEnd::result) [] []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialWrite2,initialWrite4,initialStamp,initialGoto]
  rfl

private theorem initialReturnOne (symbol : InitialSymbol) (result answer : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .returnResult) [] answer (symbol::result) [] []) =
      some (initialCfg (some .returnResult) [] (symbol::answer) result [] []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialKeep,initialWrite1,initialWrite2,initialGoto]
  rfl

private theorem initialReturnEnd (answer : List InitialSymbol) :
    steinerUnaryWeightedInitialTableMachine.step (initialCfg (some .returnResult) [] answer [] [] []) =
      some (initialCfg none [] answer [] [] []) := by
  simp only [FinTM2.step,steinerUnaryWeightedInitialTableMachine,initialCfg,TM2.step,TM2.stepAux,
    initialProgram,initialPop,initialWrite2,initialStop]
  rfl

private def initialKeys (word tail result : List InitialSymbol) (ordinary : ∀ s ∈ word, s ≠ initialPaid) :
    InitialRun (initialCfg (some .keys) (word++tail) [] result [] [])
      (initialCfg (some .keys) tail [] (word.reverse++result) [] []) word.length := by
  induction word generalizing result with
  | nil => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons s word ih =>
    have one := initialOne (initialKeysOne s (word++tail) result (ordinary s List.mem_cons_self))
    have more := ih (s::result) (fun bit member => ordinary bit (List.mem_cons_of_mem _ member))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm]
      using initialThen one more

private def initialReadCost (bits : List Bool) (tail result reversed : List InitialSymbol) :
    InitialRun (initialCfg (some .cost) (initialWord bits++initialWordEnd::tail) [] result reversed [])
      (initialCfg (some .restoreCost) tail []
        (initialWordEnd::initialBit true::initialWordEnd::initialWordEnd::((initialWord bits).reverse++result))
        ((initialWord bits).reverse++reversed) []) (bits.length+1) := by
  induction bits generalizing result reversed with
  | nil => exact initialOne (initialCostEnd tail result reversed)
  | cons bit bits ih =>
    have one := initialOne (initialCostBit bit (initialWord bits++initialWordEnd::tail) result reversed)
    have more := ih (initialBit bit::result) (initialBit bit::reversed)
    simpa only [encodeSteinerAlignmentWord,List.map_cons,initialBit,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,List.length_cons,Nat.add_left_comm,Nat.add_assoc] using initialThen one more

private def initialRestoreCost (tail result reversed cost : List InitialSymbol) :
    InitialRun (initialCfg (some .restoreCost) tail [] result reversed cost)
      (initialCfg (some .copyCost) tail [] result [] (reversed.reverse++cost)) (reversed.length+1) := by
  induction reversed generalizing cost with
  | nil => exact initialOne (initialRestoreEnd tail result cost)
  | cons s reversed ih =>
    have one := initialOne (initialRestoreOne s tail result reversed cost)
    have more := ih (s::cost)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm]
      using initialThen one more

private def initialCopyCost (tail result cost : List InitialSymbol) :
    InitialRun (initialCfg (some .copyCost) tail [] result [] cost)
      (initialCfg (some .keys) tail [] (initialWordEnd::(cost.reverse++result)) [] []) (cost.length+1) := by
  induction cost generalizing result with
  | nil => exact initialOne (initialCopyEnd tail result)
  | cons s cost ih =>
    have one := initialOne (initialCopyOne s tail result cost)
    have more := ih (s::result)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm]
      using initialThen one more

private def initialReturn (result answer : List InitialSymbol) :
    InitialRun (initialCfg (some .returnResult) [] answer result [] [])
      (initialCfg none [] (result.reverse++answer) [] [] []) (result.length+1) := by
  induction result generalizing answer with
  | nil => exact initialOne (initialReturnEnd answer)
  | cons s result ih =>
    have one := initialOne (initialReturnOne s result answer)
    have more := ih (s::answer)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm]
      using initialThen one more

private theorem initialKeyOrdinary {n : ℕ} (arc : Fin n × Fin n) :
    ∀ s ∈ initialKey arc, s ≠ initialPaid := by
  intro s member
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  intro impossible
  cases impossible

private def initialProcessRow {n : ℕ} (arc : Fin n × Fin n) (cost : Option (List Bool)) (tail result : List InitialSymbol) :
    InitialRun (initialCfg (some .keys) (initialCostRow (arc,cost)++tail) [] result [] [])
      (initialCfg (some .keys) tail [] ((initialAnswerRow (arc,cost)).reverse++result) [] [])
      (3*(initialCostRow (arc,cost)).length) := by
  cases cost with
  | none =>
    let row := initialKey arc++[initialAbsent,initialRowEnd]
    have ordinary : ∀ s ∈ row, s ≠ initialPaid := by
      intro s member
      rcases List.mem_append.mp member with key | mark
      · exact initialKeyOrdinary arc s key
      · rcases List.mem_cons.mp mark with rfl | mark
        · decide
        · rcases List.mem_singleton.mp mark with rfl
          decide
    apply initialWithin (initialKeys row tail result ordinary)
    change row.length ≤ 3*row.length
    omega
  | some cost =>
    let key := initialKey arc
    let word := initialWord cost
    let ends := [initialWordEnd,initialWordEnd,initialBit true,initialWordEnd]
    let tail' := initialRowEnd::tail
    let archived := initialPaid::(key.reverse++result)
    let marker := initialWordEnd::initialBit true::initialWordEnd::initialWordEnd::(word.reverse++archived)
    have keys := initialKeys key (initialPaid::(word++initialWordEnd::tail')) result (initialKeyOrdinary arc)
    have tag := initialOne (initialKeysPaid (word++initialWordEnd::tail') (key.reverse++result))
    have bits := initialReadCost cost tail' archived []
    rw [List.append_nil] at bits
    have restored := initialRestoreCost tail' marker word.reverse []
    rw [List.reverse_reverse,List.append_nil] at restored
    have copied := initialCopyCost tail' marker word
    have endRow := initialKeys [initialRowEnd] tail (initialWordEnd::(word.reverse++marker)) (by
      intro s member
      obtain rfl := List.mem_singleton.mp member
      decide)
    have run := initialThen (initialThen (initialThen (initialThen (initialThen keys tag) bits) restored) copied) endRow
    apply initialWithin
    · simpa only [initialCostRow,initialAnswerRow,List.append_assoc,List.cons_append,List.nil_append,List.reverse_append,
        List.reverse_cons,List.reverse_nil,List.singleton_append,ends,tail',archived,marker,key,word] using run
    · simp only [initialCostRow,List.length_append,List.length_cons,List.length_nil,List.length_reverse,
        encodeSteinerAlignmentWord,List.length_map]
      omega

private def initialProcessRows {n : ℕ} (costs : List ((Fin n × Fin n) × Option (List Bool)))
    (tail result : List InitialSymbol) :
    InitialRun (initialCfg (some .keys) (encodeSteinerUnaryWeightedInitialCosts costs++tail) [] result [] [])
      (initialCfg (some .keys) tail [] ((costs.flatMap initialAnswerRow).reverse++result) [] [])
      (3*(encodeSteinerUnaryWeightedInitialCosts costs).length) := by
  induction costs generalizing result with
  | nil => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons packet costs ih =>
    obtain ⟨arc,cost⟩ := packet
    have one := initialProcessRow arc cost (encodeSteinerUnaryWeightedInitialCosts costs++tail) result
    have more := ih ((initialAnswerRow (arc,cost)).reverse++result)
    simpa only [encodeSteinerUnaryWeightedInitialCosts,List.flatMap_cons,List.append_assoc,List.reverse_append,
      List.length_append,Nat.mul_add] using initialThen one more

/-- The expanded stable table has at most three times the length of its cost frame. -/
theorem steinerUnaryWeightedInitialTableAnswer_length_le {n : ℕ} (code : Fin n → List Bool)
    (costs : List ((Fin n × Fin n) × Option (List Bool))) :
    (steinerUnaryWeightedInitialTableAnswer code costs).length ≤ 3*(encodeSteinerUnaryWeightedInitialCosts costs).length := by
  rw [initialAnswerShape]
  induction costs with
  | nil => exact le_rfl
  | cons packet costs ih =>
    obtain ⟨arc,cost⟩ := packet
    have one : (initialAnswerRow (arc,cost)).length ≤ 3*(initialCostRow (arc,cost)).length := by
      cases cost <;> simp only [initialAnswerRow,initialCostRow,List.length_append,List.length_cons,List.length_nil] <;> omega
    calc
      _ = (initialAnswerRow (arc,cost)).length+(costs.flatMap initialAnswerRow).length := List.length_append ..
      _ ≤ 3*(initialCostRow (arc,cost)).length+3*(encodeSteinerUnaryWeightedInitialCosts costs).length :=
        Nat.add_le_add one ih
      _ = _ := by
        simp only [encodeSteinerUnaryWeightedInitialCosts,List.flatMap_cons,List.length_append,Nat.mul_add]

private theorem initialStart (word : List InitialSymbol) :
    initList steinerUnaryWeightedInitialTableMachine word = initialCfg (some .keys) word [] [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List InitialSymbol => (⟨some .keys,none,stk⟩ : steinerUnaryWeightedInitialTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem initialFinish (word : List InitialSymbol) :
    haltList steinerUnaryWeightedInitialTableMachine word = initialCfg none [] word [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List InitialSymbol => (⟨none,none,stk⟩ : steinerUnaryWeightedInitialTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Native initialization returns the exact zero-charge table in at most six times the frame length plus two transitions. -/
def steinerUnaryWeightedInitialTableMachine_run {n : ℕ} (code : Fin n → List Bool)
    (costs : List ((Fin n × Fin n) × Option (List Bool))) :
    let input := encodeSteinerUnaryWeightedInitialCosts costs
    TM2OutputsInTime steinerUnaryWeightedInitialTableMachine input
      (some (steinerUnaryWeightedInitialTableAnswer code costs)) (6*input.length+2) := by
  let answer := costs.flatMap initialAnswerRow
  have read := initialProcessRows costs [] []
  simp only [List.append_nil] at read
  have done := initialOne (initialKeysEnd answer.reverse)
  have returned := initialReturn answer.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at returned
  have run := initialThen (initialThen read done) returned
  have bound := steinerUnaryWeightedInitialTableAnswer_length_le code costs
  rw [initialAnswerShape] at bound
  change InitialRun (initList _ _) (haltList _ _) _
  rw [initialStart,initialFinish,initialAnswerShape]
  apply initialWithin run
  change answer.length ≤ _ at bound
  omega

/-- The compact native initializer has a linear transition polynomial in the cost frame length. -/
noncomputable def steinerUnaryWeightedInitialTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, (Fin n → List Bool) × List ((Fin n × Fin n) × Option (List Bool)) =>
        encodeSteinerUnaryWeightedInitialCosts request.2.2)
      id (fun request => steinerUnaryWeightedInitialTableAnswer request.2.1 request.2.2) where
  tm := steinerUnaryWeightedInitialTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 6*Polynomial.X+Polynomial.C 2
  outputsFun request := by
    rcases request with ⟨n,code,costs⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryWeightedInitialTableMachine_run code costs

end OnlineReachabilityPreservers
