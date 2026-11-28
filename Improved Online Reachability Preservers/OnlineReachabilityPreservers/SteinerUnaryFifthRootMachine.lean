import OnlineReachabilityPreservers.SteinerUnaryPowerMachine
import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Exact bounded fifth root by descending native unary power tests. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RootPower := steinerUnaryPowerMachine
private instance : Fintype RootPower.Λ := RootPower.ΛFin
private instance : Fintype RootPower.σ := RootPower.σFin

private inductive RootLabel where
  | value | cap | check | copy | restoreCandidate | power (label : RootPower.Λ)
  | compare | clearPower | restoreValue | decrease | clearValue | clearArchive | output
  deriving Fintype

private abbrev RootRegister := Option Bool × RootPower.σ
private abbrev RootProgram := StackMachineTag.Program (Fin 11) Bool RootLabel RootRegister

private def rootInitial : RootRegister := (none,RootPower.initialState)
private def rootNext (label : RootLabel) : RootProgram := load (fun _ => rootInitial) (goto fun _ => label)
private def rootPop (slot : Fin 11) (code : RootProgram) : RootProgram :=
  pop slot (fun _ seen => (seen,RootPower.initialState)) code
private def rootPush (slot : Fin 11) (code : RootProgram) : RootProgram := push slot (fun _ => true) code

private def rootTag : StackMachineTag Bool Bool RootPower.Λ RootLabel RootPower.σ RootRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .power
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rootSlots : Fin 8 ↪ Fin 11 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) h)

private def rootPowerCode : RootLabel → StackMachineTag.Program (Fin 8) Bool RootLabel RootRegister
  | .power label => rootTag.returningStatement .compare (RootPower.m label)
  | _ => halt

private def rootStart : RootLabel := .power RootPower.main

private def rootProgram : RootLabel → RootProgram
  | .value => rootPop 0 <| branch (fun r => r.1 == some true) (rootPush 9 (rootNext .value)) (rootNext .cap)
  | .cap => rootPop 0 <| branch (fun r => r.1.isSome) (rootPush 8 (rootNext .cap)) (rootNext .check)
  | .check => peek 8 (fun _ seen => (seen,RootPower.initialState)) <|
      branch (fun r => r.1.isSome) (rootNext .copy) (rootNext .clearValue)
  | .copy => rootPop 8 <| branch (fun r => r.1.isSome)
      (rootPush 0 <| rootPush 10 (rootNext .copy)) (rootNext .restoreCandidate)
  | .restoreCandidate => rootPop 10 <| branch (fun r => r.1.isSome)
      (rootPush 8 (rootNext .restoreCandidate))
      (push 0 (fun _ => false) <| rootPush 0 <| rootPush 0 <| rootPush 0 <| rootPush 0 <| rootPush 0 (rootNext rootStart))
  | .power label => StackIndexEmbedding.statement rootSlots (rootPowerCode (.power label))
  | .compare => rootPop 4 <| branch (fun r => r.1.isSome)
      (rootPop 9 <| branch (fun r => r.1.isSome) (rootPush 10 (rootNext .compare)) (rootNext .clearPower))
      (rootNext .clearValue)
  | .clearPower => rootPop 4 <| branch (fun r => r.1.isSome) (rootNext .clearPower) (rootNext .restoreValue)
  | .restoreValue => rootPop 10 <| branch (fun r => r.1.isSome)
      (rootPush 9 (rootNext .restoreValue)) (rootNext .decrease)
  | .decrease => rootPop 8 (rootNext .check)
  | .clearValue => rootPop 9 <| branch (fun r => r.1.isSome) (rootNext .clearValue) (rootNext .clearArchive)
  | .clearArchive => rootPop 10 <| branch (fun r => r.1.isSome) (rootNext .clearArchive) (rootNext .output)
  | .output => rootPop 8 <| branch (fun r => r.1.isSome)
      (rootPush 0 (rootNext .output)) (load (fun _ => rootInitial) halt)

/-- Try candidates in descending order, comparing their fifth powers
against a reusable unary value. -/
abbrev steinerUnaryFifthRootMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := RootLabel
  main := .value
  σ := RootRegister
  initialState := rootInitial
  m := rootProgram

private def rootTallies (n : ℕ) : List Bool := List.replicate n true

private theorem rootTallies_succ (n : ℕ) : rootTallies (n+1) = true::rootTallies n := rfl

private def rootTapes (word power candidate value archive : List Bool) : Fin 11 → List Bool :=
  ![word,[],[],[],power,[],[],[],candidate,value,archive]

private def rootCfg (label : Option RootLabel) (word : List Bool) (power candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.Cfg :=
  ⟨label,rootInitial,rootTapes word (rootTallies power) (rootTallies candidate) (rootTallies value) (rootTallies archive)⟩

private theorem rootUpdate0 (word power candidate value archive new : List Bool) :
    Function.update (rootTapes word power candidate value archive) 0 new = rootTapes new power candidate value archive := by
  funext i
  fin_cases i <;> simp [rootTapes,Function.update]

private theorem rootUpdate4 (word power candidate value archive new : List Bool) :
    Function.update (rootTapes word power candidate value archive) 4 new = rootTapes word new candidate value archive := by
  funext i
  fin_cases i <;> simp [rootTapes,Function.update]

private theorem rootUpdate8 (word power candidate value archive new : List Bool) :
    Function.update (rootTapes word power candidate value archive) 8 new = rootTapes word power new value archive := by
  funext i
  fin_cases i <;> simp [rootTapes,Function.update]

private theorem rootUpdate9 (word power candidate value archive new : List Bool) :
    Function.update (rootTapes word power candidate value archive) 9 new = rootTapes word power candidate new archive := by
  funext i
  fin_cases i <;> simp [rootTapes,Function.update]

private theorem rootUpdate10 (word power candidate value archive new : List Bool) :
    Function.update (rootTapes word power candidate value archive) 10 new = rootTapes word power candidate value new := by
  funext i
  fin_cases i <;> simp [rootTapes,Function.update]

private abbrev RootRun (a b : steinerUnaryFifthRootMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryFifthRootMachine.step a (some b) time

private def rootOne {a b : steinerUnaryFifthRootMachine.Cfg}
    (move : steinerUnaryFifthRootMachine.step a = some b) : RootRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def rootThen {a b c : steinerUnaryFifthRootMachine.Cfg} {x y : ℕ}
    (first : RootRun a b x) (second : RootRun b c y) : RootRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def rootRelax {a b : steinerUnaryFifthRootMachine.Cfg} {x y : ℕ}
    (run : RootRun a b x) (bound : x ≤ y) : RootRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem rootAppend_push (n : ℕ) (tail : List Bool) :
    rootTallies n++true::tail = rootTallies (n+1)++tail := by
  simp only [rootTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem rootValue_push (word : List Bool) (value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .value) (true::word) 0 0 value 0) =
      some (rootCfg (some .value) word 0 0 (value+1) 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootUpdate0,rootPush,rootNext,rootUpdate9]
  rfl

private theorem rootValue_end (word : List Bool) (value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .value) (false::word) 0 0 value 0) =
      some (rootCfg (some .cap) word 0 0 value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootUpdate0,rootPush,rootNext]
  rfl

private def rootReadValue (n value : ℕ) (word : List Bool) :
    RootRun (rootCfg (some .value) (rootTallies n++false::word) 0 0 value 0)
      (rootCfg (some .cap) word 0 0 (value+n) 0) (n+1) := by
  induction n generalizing value with
  | zero => exact rootOne (rootValue_end word value)
  | succ n ih =>
    have run := rootThen (rootOne (rootValue_push _ value)) (ih (value+1))
    simpa only [rootTallies_succ,List.cons_append,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem rootCap_push (word : List Bool) (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .cap) (true::word) 0 candidate value 0) =
      some (rootCfg (some .cap) word 0 (candidate+1) value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootUpdate0,rootPush,rootNext,rootUpdate8]
  rfl

private theorem rootCap_end (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .cap) [] 0 candidate value 0) =
      some (rootCfg (some .check) [] 0 candidate value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootUpdate0,rootPush,rootNext]
  rfl

private def rootReadCap (n candidate value : ℕ) :
    RootRun (rootCfg (some .cap) (rootTallies n) 0 candidate value 0)
      (rootCfg (some .check) [] 0 (candidate+n) value 0) (n+1) := by
  induction n generalizing candidate with
  | zero => exact rootOne (rootCap_end candidate value)
  | succ n ih =>
    have run := rootThen (rootOne (rootCap_push _ candidate value)) (ih (candidate+1))
    simpa only [rootTallies_succ,Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem rootCheck_more (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .check) [] 0 (candidate+1) value 0) =
      some (rootCfg (some .copy) [] 0 (candidate+1) value 0) := rfl

private theorem rootCheck_end (value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .check) [] 0 0 value 0) =
      some (rootCfg (some .clearValue) [] 0 0 value 0) := rfl

private theorem rootCopy_push (word : List Bool) (candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .copy) word 0 (candidate+1) value archive) =
      some (rootCfg (some .copy) (true::word) 0 candidate value (archive+1)) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate8,rootUpdate0,rootUpdate10]
  rfl

private theorem rootCopy_end (word : List Bool) (value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .copy) word 0 0 value archive) =
      some (rootCfg (some .restoreCandidate) word 0 0 value archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate8,rootUpdate0,rootUpdate10]
  rfl

private def rootCopy (n value archive : ℕ) (word : List Bool) :
    RootRun (rootCfg (some .copy) word 0 n value archive)
      (rootCfg (some .restoreCandidate) (rootTallies n++word) 0 0 value (archive+n)) (n+1) := by
  induction n generalizing archive word with
  | zero => exact rootOne (rootCopy_end word value archive)
  | succ n ih =>
    have run := rootThen (rootOne (rootCopy_push word n value archive)) (ih (archive+1) (true::word))
    rw [rootAppend_push] at run
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem rootRestoreCandidate_push (word : List Bool) (candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .restoreCandidate) word 0 candidate value (archive+1)) =
      some (rootCfg (some .restoreCandidate) word 0 (candidate+1) value archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate10,rootUpdate8,rootUpdate0]
  rfl

private theorem rootRestoreCandidate_end (word : List Bool) (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .restoreCandidate) word 0 candidate value 0) =
      some (rootCfg (some rootStart) (rootTallies 5++false::word) 0 candidate value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate10,rootUpdate8,rootUpdate0]
  rfl

private def rootRestoreCandidate (n candidate value : ℕ) (word : List Bool) :
    RootRun (rootCfg (some .restoreCandidate) word 0 candidate value n)
      (rootCfg (some rootStart) (rootTallies 5++false::word) 0 (candidate+n) value 0) (n+1) := by
  induction n generalizing candidate with
  | zero => exact rootOne (rootRestoreCandidate_end word candidate value)
  | succ n ih =>
    have run := rootThen (rootOne (rootRestoreCandidate_push word candidate value n)) (ih (candidate+1))
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using run

private noncomputable def rootPowerMounted (candidate value : ℕ) (c : RootPower.Cfg) :
    steinerUnaryFifthRootMachine.Cfg :=
  StackIndexEmbedding.configuration rootSlots (rootTapes [] [] (rootTallies candidate) (rootTallies value) [])
    (rootTag.returningConfiguration .compare c)

private theorem rootPowerStep (candidate value : ℕ) {a b : RootPower.Cfg}
    (move : RootPower.step a = some b) :
    steinerUnaryFifthRootMachine.step (rootPowerMounted candidate value a) =
      some (rootPowerMounted candidate value b) := by
  have tagged := rootTag.step_embedded_return .compare (base := RootPower.m)
    (host := rootPowerCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on rootSlots (base := rootPowerCode)
    (rootTapes [] [] (rootTallies candidate) (rootTallies value) []) (rootTag.returningConfiguration .compare a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem rootPowerTapes (word power : List Bool) (candidate value : ℕ) (c : RootPower.Cfg)
    (shape : c.stk = ![word,[],[],[],power,[],[],[]]) :
    (rootPowerMounted candidate value c).stk = rootTapes word power (rootTallies candidate) (rootTallies value) [] := by
  change StackIndexEmbedding.tapesAt rootSlots (fun k => (c.stk k).map id)
    (rootTapes [] [] (rootTallies candidate) (rootTallies value) []) = _
  funext j
  by_cases found : ∃ i, rootSlots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have absent : ∀ i, rootSlots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra rootSlots _ _ absent]
    have outside0 : j ≠ 0 := fun same => absent 0 same.symm
    have outside4 : j ≠ 4 := fun same => absent 4 same.symm
    have same0 := congrFun (rootUpdate0 [] [] (rootTallies candidate) (rootTallies value) [] word) j
    have same4 := congrFun (rootUpdate4 word [] (rootTallies candidate) (rootTallies value) [] power) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem rootPowerInit (candidate value : ℕ) :
    rootPowerMounted candidate value (initList RootPower (encodeSteinerUnaryPowerInput 5 candidate)) =
      rootCfg (some rootStart) (rootTallies 5++false::rootTallies candidate) 0 candidate value 0 := by
  apply congrArg (fun tapes : Fin 11 → List Bool =>
    (⟨some rootStart,rootInitial,tapes⟩ : steinerUnaryFifthRootMachine.Cfg))
  exact rootPowerTapes _ [] candidate value _ (by funext j; fin_cases j <;> rfl)

private theorem rootPowerHalt (candidate value : ℕ) :
    rootPowerMounted candidate value (haltList RootPower (steinerUnaryPowerAnswer 5 candidate)) =
      rootCfg (some .compare) [] (candidate^5) candidate value 0 := by
  apply congrArg (fun tapes : Fin 11 → List Bool =>
    (⟨some .compare,rootInitial,tapes⟩ : steinerUnaryFifthRootMachine.Cfg))
  exact rootPowerTapes [] _ candidate value _ (by funext j; fin_cases j <;> rfl)

private noncomputable def rootLiftPower (candidate value limit : ℕ)
    (run : EvalsToInTime RootPower.step (initList RootPower (encodeSteinerUnaryPowerInput 5 candidate))
      (some (haltList RootPower (steinerUnaryPowerAnswer 5 candidate))) limit) :
    RootRun (rootCfg (some rootStart) (rootTallies 5++false::rootTallies candidate) 0 candidate value 0)
      (rootCfg (some .compare) [] (candidate^5) candidate value 0) limit := by
  have moved := iterate_map_some (rootPowerMounted candidate value)
    (fun move => rootPowerStep candidate value move) run.steps run.evals_in_steps
  rw [rootPowerInit,rootPowerHalt] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def rootPowerRun (candidate value : ℕ) :
    RootRun (rootCfg (some rootStart) (rootTallies 5++false::rootTallies candidate) 0 candidate value 0)
      (rootCfg (some .compare) [] (candidate^5) candidate value 0) (steinerUnaryPowerTime 5 (candidate+6)) := by
  have size : (encodeSteinerUnaryPowerInput 5 candidate).length = candidate+6 := by
    change (rootTallies 5++false::rootTallies candidate).length = _
    simp only [rootTallies,List.length_append,List.length_replicate,List.length_cons]
    omega
  exact rootRelax (rootLiftPower candidate value _ (steinerUnaryPowerMachine_run 5 candidate))
    (congrArg (steinerUnaryPowerTime 5) size).le

private noncomputable def rootTest (candidate value : ℕ) :
    let j := candidate+1
    RootRun (rootCfg (some .check) [] 0 j value 0)
      (rootCfg (some .compare) [] (j^5) j value 0) (steinerUnaryPowerTime 5 (j+6)+2*j+3) := by
  let j := candidate+1
  have start := rootOne (rootCheck_more candidate value)
  have copy := rootCopy j value 0 []
  rw [Nat.zero_add,List.append_nil] at copy
  have restore := rootRestoreCandidate j 0 value (rootTallies j)
  rw [Nat.zero_add] at restore
  have run := rootThen (rootThen (rootThen start copy) restore) (rootPowerRun j value)
  exact rootRelax run (by dsimp only [j]; omega)

private theorem rootCompare_pair (power candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .compare) [] (power+1) candidate (value+1) archive) =
      some (rootCfg (some .compare) [] power candidate value (archive+1)) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate4,rootUpdate9,rootUpdate10]
  rfl

private theorem rootCompare_fits (candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .compare) [] 0 candidate value archive) =
      some (rootCfg (some .clearValue) [] 0 candidate value archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate4,rootUpdate9,rootUpdate10]
  rfl

private theorem rootCompare_wide (power candidate archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .compare) [] (power+1) candidate 0 archive) =
      some (rootCfg (some .clearPower) [] power candidate 0 archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootPush,rootNext,rootUpdate4,rootUpdate9,rootUpdate10]
  rfl

private def rootCompare (n power candidate value archive : ℕ) :
    RootRun (rootCfg (some .compare) [] (n+power) candidate (n+value) archive)
      (rootCfg (some .compare) [] power candidate value (archive+n)) n := by
  induction n generalizing archive with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ n ih =>
    have run := rootThen (rootOne (rootCompare_pair (n+power) candidate (n+value) archive)) (ih (archive+1))
    have inPower : n+1+power = n+power+1 := by omega
    have inValue : n+1+value = n+value+1 := by omega
    have out : archive+1+n = archive+(n+1) := by omega
    have time : 1+n = n+1 := by omega
    rw [inPower,inValue]
    rw [out,time] at run
    exact run

private theorem rootClearPower_push (power candidate archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearPower) [] (power+1) candidate 0 archive) =
      some (rootCfg (some .clearPower) [] power candidate 0 archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate4]
  rfl

private theorem rootClearPower_end (candidate archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearPower) [] 0 candidate 0 archive) =
      some (rootCfg (some .restoreValue) [] 0 candidate 0 archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate4]
  rfl

private def rootClearPower (power candidate archive : ℕ) :
    RootRun (rootCfg (some .clearPower) [] power candidate 0 archive)
      (rootCfg (some .restoreValue) [] 0 candidate 0 archive) (power+1) := by
  induction power with
  | zero => exact rootOne (rootClearPower_end candidate archive)
  | succ power ih => exact rootRelax (rootThen (rootOne (rootClearPower_push power candidate archive)) ih) (by omega)

private theorem rootRestoreValue_push (candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .restoreValue) [] 0 candidate value (archive+1)) =
      some (rootCfg (some .restoreValue) [] 0 candidate (value+1) archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootPush,rootUpdate10,rootUpdate9]
  rfl

private theorem rootRestoreValue_end (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .restoreValue) [] 0 candidate value 0) =
      some (rootCfg (some .decrease) [] 0 candidate value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootPush,rootUpdate10,rootUpdate9]
  rfl

private def rootRestoreValue (n candidate value : ℕ) :
    RootRun (rootCfg (some .restoreValue) [] 0 candidate value n)
      (rootCfg (some .decrease) [] 0 candidate (value+n) 0) (n+1) := by
  induction n generalizing value with
  | zero => exact rootOne (rootRestoreValue_end candidate value)
  | succ n ih =>
    have run := rootThen (rootOne (rootRestoreValue_push candidate value n)) (ih (value+1))
    simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm] using run

private theorem rootDecrease (candidate value : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .decrease) [] 0 (candidate+1) value 0) =
      some (rootCfg (some .check) [] 0 candidate value 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate8]
  rfl

private theorem rootClearValue_push (candidate value archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearValue) [] 0 candidate (value+1) archive) =
      some (rootCfg (some .clearValue) [] 0 candidate value archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate9]
  rfl

private theorem rootClearValue_end (candidate archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearValue) [] 0 candidate 0 archive) =
      some (rootCfg (some .clearArchive) [] 0 candidate 0 archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate9]
  rfl

private def rootClearValue (value candidate archive : ℕ) :
    RootRun (rootCfg (some .clearValue) [] 0 candidate value archive)
      (rootCfg (some .clearArchive) [] 0 candidate 0 archive) (value+1) := by
  induction value with
  | zero => exact rootOne (rootClearValue_end candidate archive)
  | succ value ih => exact rootRelax (rootThen (rootOne (rootClearValue_push candidate value archive)) ih) (by omega)

private theorem rootClearArchive_push (candidate archive : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearArchive) [] 0 candidate 0 (archive+1)) =
      some (rootCfg (some .clearArchive) [] 0 candidate 0 archive) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate10]
  rfl

private theorem rootClearArchive_end (candidate : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .clearArchive) [] 0 candidate 0 0) =
      some (rootCfg (some .output) [] 0 candidate 0 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootUpdate10]
  rfl

private def rootClearArchive (archive candidate : ℕ) :
    RootRun (rootCfg (some .clearArchive) [] 0 candidate 0 archive)
      (rootCfg (some .output) [] 0 candidate 0 0) (archive+1) := by
  induction archive with
  | zero => exact rootOne (rootClearArchive_end candidate)
  | succ archive ih => exact rootRelax (rootThen (rootOne (rootClearArchive_push candidate archive)) ih) (by omega)

private theorem rootOutput_push (word : List Bool) (candidate : ℕ) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .output) word 0 (candidate+1) 0 0) =
      some (rootCfg (some .output) (true::word) 0 candidate 0 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootPush,rootUpdate8,rootUpdate0]
  rfl

private theorem rootOutput_end (word : List Bool) :
    steinerUnaryFifthRootMachine.step (rootCfg (some .output) word 0 0 0 0) =
      some (rootCfg none word 0 0 0 0) := by
  simp only [FinTM2.step,steinerUnaryFifthRootMachine,rootCfg,TM2.step,TM2.stepAux,rootProgram,rootPop,
    rootNext,rootPush,rootUpdate8,rootUpdate0]
  rfl

private def rootOutput (n : ℕ) (word : List Bool) :
    RootRun (rootCfg (some .output) word 0 n 0 0)
      (rootCfg none (rootTallies n++word) 0 0 0 0) (n+1) := by
  induction n generalizing word with
  | zero => exact rootOne (rootOutput_end word)
  | succ n ih =>
    have run := rootThen (rootOne (rootOutput_push word n)) (ih (true::word))
    rw [rootAppend_push] at run
    exact rootRelax run (by omega)

private def rootFinish (candidate value archive : ℕ) :
    RootRun (rootCfg (some .clearValue) [] 0 candidate value archive)
      (rootCfg none (rootTallies candidate) 0 0 0 0) (value+archive+candidate+3) := by
  have out := rootOutput candidate []
  rw [List.append_nil] at out
  have run := rootThen (rootThen (rootClearValue value candidate archive) (rootClearArchive archive candidate)) out
  exact rootRelax run (by omega)

private def rootSuccess (power candidate value : ℕ) (fits : power ≤ value) :
    RootRun (rootCfg (some .compare) [] power candidate value 0)
      (rootCfg none (rootTallies candidate) 0 0 0 0) (power+candidate+value+4) := by
  have matched := rootCompare power 0 candidate (value-power) 0
  have values : power+(value-power) = value := by omega
  simp only [Nat.add_zero,Nat.zero_add,values] at matched
  have pass := rootOne (rootCompare_fits candidate (value-power) power)
  have run := rootThen (rootThen matched pass) (rootFinish candidate (value-power) power)
  exact rootRelax run (by omega)

private def rootFailure (power candidate value : ℕ) (wide : value < power) :
    RootRun (rootCfg (some .compare) [] power (candidate+1) value 0)
      (rootCfg (some .check) [] 0 candidate value 0) (power+value+3) := by
  have matched := rootCompare value (power-value) (candidate+1) 0 0
  have powers : value+(power-value) = power := by omega
  simp only [Nat.add_zero,Nat.zero_add,powers] at matched
  have stop := rootOne (rootCompare_wide (power-value-1) (candidate+1) value)
  have rest : power-value-1+1 = power-value := by omega
  rw [rest] at stop
  have clear := rootClearPower (power-value-1) (candidate+1) value
  have restore := rootRestoreValue value (candidate+1) 0
  rw [Nat.zero_add] at restore
  have run := rootThen (rootThen (rootThen (rootThen matched stop) clear) restore) (rootOne (rootDecrease candidate value))
  exact rootRelax run (by omega)

private def rootTrialTime (X : ℕ) : ℕ := steinerUnaryPowerTime 5 (X+6)+X^5+5*X+10

private noncomputable def rootSearch (X value cap : ℕ) (valueLe : value ≤ X) (capLe : cap ≤ X) :
    RootRun (rootCfg (some .check) [] 0 cap value 0)
      (rootCfg none (rootTallies (Nat.findGreatest (fun j => j^5 ≤ value) cap)) 0 0 0 0)
      (cap*rootTrialTime X+X+4) := by
  induction cap with
  | zero =>
    have run := rootThen (rootOne (rootCheck_end value)) (rootFinish 0 value 0)
    exact rootRelax run (by simp only [Nat.zero_mul,Nat.zero_add]; omega)
  | succ cap ih =>
    let j := cap+1
    let T := rootTrialTime X
    have test := rootTest cap value
    have child : steinerUnaryPowerTime 5 (j+6) ≤ steinerUnaryPowerTime 5 (X+6) :=
      steinerUnaryPowerTime_mono 5 (Nat.add_le_add_right capLe 6)
    have power := Nat.pow_le_pow_left capLe 5
    change j^5 ≤ X^5 at power
    change j ≤ X at capLe
    by_cases fits : j^5 ≤ value
    · have run := rootThen test (rootSuccess (j^5) j value fits)
      rw [Nat.findGreatest_eq (P := fun k : ℕ => k^5 ≤ value) (n := cap+1) fits]
      have trial : steinerUnaryPowerTime 5 (j+6)+2*j+3+(j^5+j+value+4) ≤ T := by
        dsimp only [T,rootTrialTime]
        omega
      have steps : T ≤ (cap+1)*T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T (by omega : 1 ≤ cap+1)
      exact rootRelax run (trial.trans (show T ≤ (cap+1)*T+X+4 by omega))
    · have fail := rootThen test (rootFailure (j^5) cap value (Nat.lt_of_not_ge fits))
      have trial : steinerUnaryPowerTime 5 (j+6)+2*j+3+(j^5+value+3) ≤ T := by
        dsimp only [T,rootTrialTime]
        omega
      have next := ih (by omega)
      have run := rootThen (rootRelax fail trial) next
      rw [Nat.findGreatest_of_not fits]
      change RootRun _ _ (T+(cap*T+X+4)) at run
      change RootRun _ _ ((cap+1)*T+X+4)
      have pay : T+(cap*T+X+4) = (cap+1)*T+X+4 := by ring
      simpa only [pay] using run

/-- The input is the unary fifth-power limit, a false delimiter, and the unary candidate cap. -/
def encodeSteinerUnaryFifthRoot (request : ℕ × ℕ) : List Bool :=
  rootTallies request.1++false::rootTallies request.2

/-- The largest admissible candidate in unary. -/
def steinerUnaryFifthRootAnswer (request : ℕ × ℕ) : List Bool :=
  rootTallies (Nat.findGreatest (fun j => j^5 ≤ request.1) request.2)

/-- A uniform bound in the framed length accounts for every tested candidate. -/
def steinerUnaryFifthRootTime (X : ℕ) : ℕ := X*rootTrialTime X+2*X+5

private theorem rootInit (word : List Bool) :
    initList steinerUnaryFifthRootMachine word = rootCfg (some .value) word 0 0 0 0 := by
  apply congrArg (fun tapes : Fin 11 → List Bool =>
    (⟨some .value,rootInitial,tapes⟩ : steinerUnaryFifthRootMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem rootHalt (word : List Bool) :
    haltList steinerUnaryFifthRootMachine word = rootCfg none word 0 0 0 0 := by
  apply congrArg (fun tapes : Fin 11 → List Bool =>
    (⟨none,rootInitial,tapes⟩ : steinerUnaryFifthRootMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The bounded fifth root is computed by native transitions on the supplied operands. -/
noncomputable def steinerUnaryFifthRootMachine_run (request : ℕ × ℕ) :
    let input := encodeSteinerUnaryFifthRoot request
    TM2OutputsInTime steinerUnaryFifthRootMachine input (some (steinerUnaryFifthRootAnswer request))
      (steinerUnaryFifthRootTime input.length) := by
  rcases request with ⟨value,cap⟩
  let input := encodeSteinerUnaryFifthRoot (value,cap)
  let X := input.length
  have size : X = value+cap+1 := by
    simp only [X,input,encodeSteinerUnaryFifthRoot,rootTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have readValue := rootReadValue value 0 (rootTallies cap)
  rw [Nat.zero_add] at readValue
  have readCap := rootReadCap cap 0 value
  rw [Nat.zero_add] at readCap
  have search := rootSearch X value cap (by omega) (by omega)
  have run := rootThen (rootThen readValue readCap) search
  change RootRun (initList steinerUnaryFifthRootMachine input)
    (haltList steinerUnaryFifthRootMachine (steinerUnaryFifthRootAnswer (value,cap))) (steinerUnaryFifthRootTime X)
  rw [rootInit,rootHalt]
  refine rootRelax run ?_
  have costs : cap*rootTrialTime X ≤ X*rootTrialTime X := Nat.mul_le_mul_right _ (by omega)
  unfold steinerUnaryFifthRootTime
  omega

/-- The uniform transition bound for bounded fifth roots is polynomial. -/
noncomputable def steinerUnaryFifthRootMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryFifthRoot id steinerUnaryFifthRootAnswer where
  tm := steinerUnaryFifthRootMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let trial := (steinerUnaryPowerMachine_polytime 5).time.comp (X+Polynomial.C 6)+X^5+Polynomial.C 5*X+Polynomial.C 10
    X*trial+Polynomial.C 2*X+Polynomial.C 5
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPowerTime_eval,steinerUnaryFifthRootTime,
      rootTrialTime] using steinerUnaryFifthRootMachine_run request

/-- Evaluation of the certificate gives the concrete native transition bound. -/
theorem steinerUnaryFifthRootTime_eval (X : ℕ) :
    steinerUnaryFifthRootMachine_polytime.time.eval X = steinerUnaryFifthRootTime X := by
  simp only [steinerUnaryFifthRootMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPowerTime_eval,steinerUnaryFifthRootTime,
    rootTrialTime]

end OnlineReachabilityPreservers
