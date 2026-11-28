import OnlineReachabilityPreservers.SteinerSeedDecoderWork
import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn
import OnlineReachabilityPreservers.SteinerUnaryProductMachine

/-! Fold exact unary multiplication over a factor list. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev FactorPair := steinerUnaryProductMachine
private instance : Fintype FactorPair.Λ := FactorPair.ΛFin
private instance : Fintype FactorPair.σ := FactorPair.σFin

private inductive FactorLabel where
  | archive | restore | read | right | left | multiply (label : FactorPair.Λ)
  deriving Fintype

private abbrev FactorRegister := Option Bool × FactorPair.σ
private abbrev FactorProgram := StackMachineTag.Program (Fin 7) Bool FactorLabel FactorRegister

private def factorInitial : FactorRegister := (none,FactorPair.initialState)
private def factorNext (label : FactorLabel) : FactorProgram := load (fun _ => factorInitial) (goto fun _ => label)
private def factorPop (slot : Fin 7) (code : FactorProgram) : FactorProgram :=
  pop slot (fun _ seen => (seen,FactorPair.initialState)) code
private def factorTally (slot : Fin 7) (code : FactorProgram) : FactorProgram := push slot (fun _ => true) code
private def factorField (code : FactorProgram) : FactorProgram := push 0 (fun _ => false) code

private def factorSlots : Fin 5 ↪ Fin 7 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)

private def factorTag : StackMachineTag Bool Bool FactorPair.Λ FactorLabel FactorPair.σ FactorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .multiply
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def factorCode : FactorLabel → StackMachineTag.Program (Fin 5) Bool FactorLabel FactorRegister
  | .multiply label => factorTag.returningStatement .read (FactorPair.m label)
  | _ => halt

private def factorStart : FactorLabel := .multiply FactorPair.main

private def factorProgram : FactorLabel → FactorProgram
  | .archive => factorPop 0 <| branch (fun r => r.1.isSome)
      (push 5 (fun r => r.1.getD false) (factorNext .archive)) (factorNext .restore)
  | .restore => factorPop 5 <| branch (fun r => r.1.isSome)
      (push 6 (fun r => r.1.getD false) (factorNext .restore)) (factorTally 4 (factorNext .read))
  | .read => factorPop 6 <| branch (fun r => r.1.isSome)
      (branch (fun r => r.1.getD false) (factorTally 5 (factorNext .read)) (factorField (factorNext .right)))
      (load (fun _ => factorInitial) halt)
  | .right => factorPop 5 <| branch (fun r => r.1.isSome)
      (factorTally 0 (factorNext .right)) (factorField (factorNext .left))
  | .left => factorPop 4 <| branch (fun r => r.1.isSome)
      (factorTally 0 (factorNext .left)) (factorNext factorStart)
  | .multiply label => StackIndexEmbedding.statement factorSlots (factorCode (.multiply label))

/-- Archive a framed factor list and multiply each successive operand
into the result, starting with the empty product one. -/
abbrev steinerUnaryFactorProductMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := FactorLabel
  main := .archive
  σ := FactorRegister
  initialState := factorInitial
  m := factorProgram

private def factorTallies (n : ℕ) : List Bool := List.replicate n true

private def factorTapes (word result side rest : List Bool) : Fin 7 → List Bool := ![word,[],[],[],result,side,rest]

private def factorCfg (label : Option FactorLabel) (word result side rest : List Bool) :
    steinerUnaryFactorProductMachine.Cfg := ⟨label,factorInitial,factorTapes word result side rest⟩

private theorem factorUpdate0 (word result side rest new : List Bool) :
    Function.update (factorTapes word result side rest) 0 new = factorTapes new result side rest := by
  funext i
  fin_cases i <;> simp [factorTapes,Function.update]

private theorem factorUpdate4 (word result side rest new : List Bool) :
    Function.update (factorTapes word result side rest) 4 new = factorTapes word new side rest := by
  funext i
  fin_cases i <;> simp [factorTapes,Function.update]

private theorem factorUpdate5 (word result side rest new : List Bool) :
    Function.update (factorTapes word result side rest) 5 new = factorTapes word result new rest := by
  funext i
  fin_cases i <;> simp [factorTapes,Function.update]

private theorem factorUpdate6 (word result side rest new : List Bool) :
    Function.update (factorTapes word result side rest) 6 new = factorTapes word result side new := by
  funext i
  fin_cases i <;> simp [factorTapes,Function.update]

private abbrev FactorRun (a b : steinerUnaryFactorProductMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryFactorProductMachine.step a (some b) time

private def factorOne {a b : steinerUnaryFactorProductMachine.Cfg}
    (move : steinerUnaryFactorProductMachine.step a = some b) : FactorRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def factorThen {a b c : steinerUnaryFactorProductMachine.Cfg} {x y : ℕ}
    (first : FactorRun a b x) (second : FactorRun b c y) : FactorRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def factorRelax {a b : steinerUnaryFactorProductMachine.Cfg} {x y : ℕ}
    (run : FactorRun a b x) (bound : x ≤ y) : FactorRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem factorAppend_push (n : ℕ) (tail : List Bool) :
    factorTallies n++true::tail = factorTallies (n+1)++tail := by
  simp only [factorTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

/-- A false delimiter follows each unary factor, including a zero factor. -/
def encodeSteinerUnaryFactorProduct (factors : List ℕ) : List Bool :=
  factors.flatMap fun factor => factorTallies factor++[false]

/-- The exact numerical product in unary. -/
def steinerUnaryFactorProductAnswer (factors : List ℕ) : List Bool := factorTallies factors.prod

private theorem factorArchive_push (symbol : Bool) (word side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .archive) (symbol::word) [] side rest) =
      some (factorCfg (some .archive) word [] (symbol::side) rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorUpdate0,factorUpdate5]
  rfl

private theorem factorArchive_end (side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .archive) [] [] side rest) =
      some (factorCfg (some .restore) [] [] side rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorUpdate0,factorUpdate5]
  rfl

private def factorArchive (word side rest : List Bool) :
    FactorRun (factorCfg (some .archive) word [] side rest)
      (factorCfg (some .restore) [] [] (word.reverse++side) rest) (word.length+1) := by
  induction word generalizing side with
  | nil => exact factorOne (factorArchive_end side rest)
  | cons symbol word ih =>
    have run := factorThen (factorOne (factorArchive_push symbol word side rest)) (ih (symbol::side))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem factorRestore_push (symbol : Bool) (side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .restore) [] [] (symbol::side) rest) =
      some (factorCfg (some .restore) [] [] side (symbol::rest)) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorUpdate5,factorUpdate6,factorUpdate4]
  rfl

private theorem factorRestore_end (rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .restore) [] [] [] rest) =
      some (factorCfg (some .read) [] [true] [] rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorUpdate5,factorUpdate6,factorUpdate4]
  rfl

private def factorRestore (side rest : List Bool) :
    FactorRun (factorCfg (some .restore) [] [] side rest) (factorCfg (some .read) [] [true] [] (side.reverse++rest))
      (side.length+1) := by
  induction side generalizing rest with
  | nil => exact factorOne (factorRestore_end rest)
  | cons symbol side ih =>
    have run := factorThen (factorOne (factorRestore_push symbol side rest)) (ih (symbol::rest))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem factorRead_push (result side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .read) [] result side (true::rest)) =
      some (factorCfg (some .read) [] result (true::side) rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorField,factorUpdate6,factorUpdate5,factorUpdate0]
  rfl

private theorem factorRead_boundary (result side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .read) [] result side (false::rest)) =
      some (factorCfg (some .right) [false] result side rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorField,factorUpdate6,factorUpdate5,factorUpdate0]
  rfl

private def factorRead (n : ℕ) (result side rest : List Bool) :
    FactorRun (factorCfg (some .read) [] result side (factorTallies n++false::rest))
      (factorCfg (some .right) [false] result (factorTallies n++side) rest) (n+1) := by
  induction n generalizing side with
  | zero => exact factorOne (factorRead_boundary result side rest)
  | succ n ih =>
    have run := factorThen (factorOne (factorRead_push result side _)) (ih (true::side))
    rw [factorAppend_push] at run
    exact factorRelax run (by omega)

private theorem factorRead_end (result : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .read) [] result [] []) =
      some (factorCfg none [] result [] []) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorField,factorUpdate6,factorUpdate5,factorUpdate0]
  rfl

private theorem factorRight_push (word result side rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .right) word result (true::side) rest) =
      some (factorCfg (some .right) (true::word) result side rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorField,factorUpdate5,factorUpdate0]
  rfl

private theorem factorRight_end (word result rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .right) word result [] rest) =
      some (factorCfg (some .left) (false::word) result [] rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorField,factorUpdate5,factorUpdate0]
  rfl

private def factorRight (n : ℕ) (word result rest : List Bool) :
    FactorRun (factorCfg (some .right) word result (factorTallies n) rest)
      (factorCfg (some .left) (false::(factorTallies n++word)) result [] rest) (n+1) := by
  induction n generalizing word with
  | zero => exact factorOne (factorRight_end word result rest)
  | succ n ih =>
    have run := factorThen (factorOne (factorRight_push word result _ rest)) (ih (true::word))
    rw [factorAppend_push] at run
    exact factorRelax run (by omega)

private theorem factorLeft_push (word result rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .left) word (true::result) [] rest) =
      some (factorCfg (some .left) (true::word) result [] rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorUpdate4,factorUpdate0]
  rfl

private theorem factorLeft_end (word rest : List Bool) :
    steinerUnaryFactorProductMachine.step (factorCfg (some .left) word [] [] rest) =
      some (factorCfg (some factorStart) word [] [] rest) := by
  simp only [FinTM2.step,steinerUnaryFactorProductMachine,factorCfg,TM2.step,TM2.stepAux,factorProgram,factorPop,
    factorNext,factorTally,factorUpdate4,factorUpdate0]
  rfl

private def factorLeft (n : ℕ) (word rest : List Bool) :
    FactorRun (factorCfg (some .left) word (factorTallies n) [] rest)
      (factorCfg (some factorStart) (factorTallies n++word) [] [] rest) (n+1) := by
  induction n generalizing word with
  | zero => exact factorOne (factorLeft_end word rest)
  | succ n ih =>
    have run := factorThen (factorOne (factorLeft_push word _ rest)) (ih (true::word))
    rw [factorAppend_push] at run
    exact factorRelax run (by omega)

private noncomputable def factorMounted (rest : List Bool) (c : FactorPair.Cfg) : steinerUnaryFactorProductMachine.Cfg :=
  StackIndexEmbedding.configuration factorSlots (factorTapes [] [] [] rest) (factorTag.returningConfiguration .read c)

private theorem factorMountedStep (rest : List Bool) {a b : FactorPair.Cfg} (move : FactorPair.step a = some b) :
    steinerUnaryFactorProductMachine.step (factorMounted rest a) = some (factorMounted rest b) := by
  have tagged := factorTag.step_embedded_return .read (base := FactorPair.m) (host := factorCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on factorSlots (base := factorCode)
    (factorTapes [] [] [] rest) (factorTag.returningConfiguration .read a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem factorMountedTapes (word result rest : List Bool) (c : FactorPair.Cfg)
    (shape : c.stk = ![word,[],[],[],result]) : (factorMounted rest c).stk = factorTapes word result [] rest := by
  change StackIndexEmbedding.tapesAt factorSlots (fun k => (c.stk k).map id) (factorTapes [] [] [] rest) = _
  funext j
  by_cases found : ∃ i, factorSlots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, factorSlots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra factorSlots _ _ outside]
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outside4 : j ≠ 4 := fun same => outside 4 same.symm
    have same0 := congrFun (factorUpdate0 [] [] [] rest word) j
    have same4 := congrFun (factorUpdate4 word [] [] rest result) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem factorPairInit (word rest : List Bool) :
    factorMounted rest (initList FactorPair word) = factorCfg (some factorStart) word [] [] rest := by
  apply congrArg (fun tapes : Fin 7 → List Bool =>
    (⟨some factorStart,factorInitial,tapes⟩ : steinerUnaryFactorProductMachine.Cfg))
  exact factorMountedTapes word [] rest _ (by funext j; fin_cases j <;> rfl)

private theorem factorPairHalt (result rest : List Bool) :
    factorMounted rest (haltList FactorPair result) = factorCfg (some .read) [] result [] rest := by
  apply congrArg (fun tapes : Fin 7 → List Bool =>
    (⟨some .read,factorInitial,tapes⟩ : steinerUnaryFactorProductMachine.Cfg))
  exact factorMountedTapes [] result rest _ (by funext j; fin_cases j <;> rfl)

private theorem factorPairFrame (a b : ℕ) :
    encodeSteinerUnaryProductRequests [(a,b)] = factorTallies a++false::(factorTallies b++[false]) := by
  change (factorTallies a++false::(factorTallies b++[false]))++[] = _
  exact List.append_nil _

private noncomputable def factorPairRun (a b : ℕ) (rest : List Bool) :
    let Y := a+b+2
    FactorRun (factorCfg (some factorStart) (factorTallies a++false::(factorTallies b++[false])) [] [] rest)
      (factorCfg (some .read) [] (factorTallies (a*b)) [] rest) (Y^2+4*Y+1) := by
  let run := steinerUnaryProductMachine_run [(a,b)]
  let steps := run.steps
  have moved := iterate_map_some (factorMounted rest) (fun move => factorMountedStep rest move) steps run.evals_in_steps
  rw [factorPairInit,factorPairHalt,factorPairFrame] at moved
  have output (v : ℕ) : encodeSteinerUnaryProductCount v = factorTallies v := rfl
  simp only [steinerUnaryProductSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,output] at moved
  have cost := steinerUnaryProductSteps_le [(a,b)]
  rw [factorPairFrame] at cost
  have length : (factorTallies a++false::(factorTallies b++[false])).length = a+b+2 := by
    simp only [factorTallies,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  rw [length] at cost
  exact ⟨⟨steps,moved⟩,run.steps_le_m.trans cost⟩

private noncomputable def factorRound (a b : ℕ) (rest : List Bool) :
    let Y := a+b+2
    FactorRun (factorCfg (some .read) [] (factorTallies a) [] (factorTallies b++false::rest))
      (factorCfg (some .read) [] (factorTallies (a*b)) [] rest) (Y^2+6*Y) := by
  have read := factorRead b (factorTallies a) [] rest
  rw [List.append_nil] at read
  have right := factorRight b [false] (factorTallies a) rest
  have left := factorLeft a (false::(factorTallies b++[false])) rest
  have run := factorThen (factorThen (factorThen read right) left) (factorPairRun a b rest)
  change FactorRun _ _ ((a+b+2)^2+6*(a+b+2))
  exact factorRelax run (by omega)

private def factorOperandCap (arity X : ℕ) := (X+1)^arity+X+2

private noncomputable def factorFold (arity X : ℕ) (factors : List ℕ) (done acc : ℕ)
    (count : done+factors.length ≤ arity) (prior : acc ≤ (X+1)^done) (fits : ∀ j ∈ factors, j ≤ X) :
    let P := factorOperandCap arity X
    FactorRun (factorCfg (some .read) [] (factorTallies acc) [] (encodeSteinerUnaryFactorProduct factors))
      (factorCfg none [] (factorTallies (acc*factors.prod)) [] []) (factors.length*(P^2+6*P)+1) := by
  induction factors generalizing done acc with
  | nil =>
    simpa only [encodeSteinerUnaryFactorProduct,List.flatMap_nil,List.prod_nil,Nat.mul_one,List.length_nil,
      Nat.zero_mul,Nat.zero_add] using factorOne (factorRead_end (factorTallies acc))
  | cons v values ih =>
    let P := factorOperandCap arity X
    let tail := encodeSteinerUnaryFactorProduct values
    have vLe : v ≤ X := fits v (List.mem_cons_self)
    have accLe : acc ≤ (X+1)^arity := by
      refine prior.trans (Nat.pow_le_pow_right (by omega) ?_)
      simp only [List.length_cons] at count
      omega
    have frame : acc+v+2 ≤ P := by dsimp only [P,factorOperandCap]; omega
    have square := Nat.pow_le_pow_left frame 2
    have round := factorRound acc v tail
    have roundCost : (acc+v+2)^2+6*(acc+v+2) ≤ P^2+6*P := by omega
    have nextCount : done+1+values.length ≤ arity := by
      simp only [List.length_cons] at count
      omega
    have nextPrior : acc*v ≤ (X+1)^(done+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul prior (by omega)
    have next := ih (done+1) (acc*v) nextCount nextPrior (fun j h => fits j (List.mem_cons_of_mem _ h))
    have run := factorThen (factorRelax round roundCost) next
    have framing : encodeSteinerUnaryFactorProduct (v::values) = factorTallies v++false::tail := by
      simp only [encodeSteinerUnaryFactorProduct,List.flatMap_cons,List.append_assoc,List.singleton_append,tail]
    rw [framing,List.prod_cons,← Nat.mul_assoc]
    have cost : (P^2+6*P)+(values.length*(P^2+6*P)+1) = (values.length+1)*(P^2+6*P)+1 := by ring
    exact factorRelax run (by change (P^2+6*P)+(values.length*(P^2+6*P)+1) ≤ (values.length+1)*(P^2+6*P)+1; rw [cost])

private theorem factorValue_le_length (factors : List ℕ) {v : ℕ} (mem : v ∈ factors) :
    v ≤ (encodeSteinerUnaryFactorProduct factors).length := by
  induction factors with
  | nil => simp at mem
  | cons a rest ih =>
    change v ≤ ((factorTallies a++[false])++encodeSteinerUnaryFactorProduct rest).length
    simp only [List.length_append,factorTallies,List.length_replicate,List.length_singleton]
    rcases List.mem_cons.mp mem with same | later
    · omega
    · exact (ih later).trans (Nat.le_add_left _ _)

/-- At fixed arity the largest intermediate operand has a polynomial bound. -/
def steinerUnaryFactorProductTime (arity X : ℕ) : ℕ :=
  let P := factorOperandCap arity X
  2*X+3+arity*(P^2+6*P)

private theorem factorInit (word : List Bool) :
    initList steinerUnaryFactorProductMachine word = factorCfg (some .archive) word [] [] [] := by
  apply congrArg (fun tapes : Fin 7 → List Bool => (⟨some .archive,factorInitial,tapes⟩ : steinerUnaryFactorProductMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem factorHalt (word : List Bool) :
    haltList steinerUnaryFactorProductMachine word = factorCfg none [] word [] [] := by
  apply congrArg (fun tapes : Fin 7 → List Bool => (⟨none,factorInitial,tapes⟩ : steinerUnaryFactorProductMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The exact native fold computes the product of all the supplied factors. -/
noncomputable def steinerUnaryFactorProductMachine_run (factors : List ℕ) :
    let input := encodeSteinerUnaryFactorProduct factors
    TM2OutputsInTime steinerUnaryFactorProductMachine input (some (steinerUnaryFactorProductAnswer factors))
      (steinerUnaryFactorProductTime factors.length input.length) := by
  let input := encodeSteinerUnaryFactorProduct factors
  let X := input.length
  have archive := factorArchive input [] []
  rw [List.append_nil] at archive
  have restore := factorRestore input.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  have fold := factorFold factors.length X factors 0 1 (by simp only [Nat.zero_add]; exact le_rfl)
    (by rw [pow_zero]) (fun v member => factorValue_le_length factors member)
  rw [Nat.one_mul] at fold
  have run := factorThen (factorThen archive restore) fold
  change FactorRun (initList steinerUnaryFactorProductMachine input)
    (haltList steinerUnaryFactorProductMachine (steinerUnaryFactorProductAnswer factors)) (steinerUnaryFactorProductTime factors.length X)
  rw [factorInit,factorHalt]
  refine factorRelax run ?_
  change (X+1+(X+1))+(factors.length*((factorOperandCap factors.length X)^2+6*factorOperandCap factors.length X)+1) ≤ _
  dsimp only [steinerUnaryFactorProductTime]
  omega

/-- The exact same native machine is polynomial-time for any fixed number of factors. -/
noncomputable def steinerUnaryFactorProductMachine_polytime (arity : ℕ) :
    TM2ComputableInPolyTime (fun factors : Vector ℕ arity => encodeSteinerUnaryFactorProduct factors.toList)
      id (fun factors => steinerUnaryFactorProductAnswer factors.toList) where
  tm := steinerUnaryFactorProductMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let P := (X+Polynomial.C 1)^arity+X+Polynomial.C 2
    Polynomial.C 2*X+Polynomial.C 3+Polynomial.C arity*(P^2+Polynomial.C 6*P)
  outputsFun factors := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryFactorProductTime,factorOperandCap,Vector.length_toList] using
      steinerUnaryFactorProductMachine_run factors.toList

/-- Evaluation at an encoded length gives the explicit transition budget. -/
theorem steinerUnaryFactorProductTime_eval (arity X : ℕ) :
    (steinerUnaryFactorProductMachine_polytime arity).time.eval X = steinerUnaryFactorProductTime arity X := by
  simp only [steinerUnaryFactorProductMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryFactorProductTime,factorOperandCap]

/-- The early decoder uses these five factors for its coordinate count. -/
def steinerEarlySeedCoordinateFactors (n h width : ℕ) : List ℕ :=
  [16*(h+1)^2,n.size,n,width,2*heightLexBlockCount n h+1]

/-- This formula includes the empty population, whose coordinate count is zero. -/
theorem steinerEarlySeedCoordinateFactors_prod (V : Type*) [LinearOrder V] [Fintype V] (h width : ℕ) :
    (steinerEarlySeedCoordinateFactors (Fintype.card V) h width).prod = earlySeedCoordinateCountByWidth V h width := by
  have history := (heightLexBlockCount_card V h).trans (heightNode_card V h)
  unfold steinerEarlySeedCoordinateFactors earlySeedCoordinateCountByWidth earlyTrialCount
  rw [history]
  by_cases empty : Fintype.card V = 0
  · simp [empty]
  · have positive : 1 ≤ (Fintype.card V).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero empty)
    have exactWidth : (Fintype.card V).size = (Fintype.card V).log2+1 := by
      simpa only [max_eq_right positive] using max_size_eq_log2_add_one (Fintype.card V)
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one,exactWidth]
    ring

/-- On the five prepared operands, the native fold returns the early decoder's exact coordinate count. -/
noncomputable def steinerUnaryFactorProductMachine_earlyCoordinates (V : Type*) [LinearOrder V] [Fintype V] (h width : ℕ) :
    let input := encodeSteinerUnaryFactorProduct (steinerEarlySeedCoordinateFactors (Fintype.card V) h width)
    TM2OutputsInTime steinerUnaryFactorProductMachine input (some (factorTallies (earlySeedCoordinateCountByWidth V h width)))
      (steinerUnaryFactorProductTime 5 input.length) := by
  have exactCount := steinerEarlySeedCoordinateFactors_prod V h width
  have answer : steinerUnaryFactorProductAnswer (steinerEarlySeedCoordinateFactors (Fintype.card V) h width) =
      factorTallies (earlySeedCoordinateCountByWidth V h width) := congrArg factorTallies exactCount
  have arity : (steinerEarlySeedCoordinateFactors (Fintype.card V) h width).length = 5 := rfl
  rw [← answer,← arity]
  exact steinerUnaryFactorProductMachine_run _

/-- The transition budget is monotone in the input length at fixed arity. -/
theorem steinerUnaryFactorProductTime_mono (arity : ℕ) : Monotone (steinerUnaryFactorProductTime arity) := by
  intro a b bound
  dsimp only [steinerUnaryFactorProductTime,factorOperandCap]
  gcongr

end OnlineReachabilityPreservers
