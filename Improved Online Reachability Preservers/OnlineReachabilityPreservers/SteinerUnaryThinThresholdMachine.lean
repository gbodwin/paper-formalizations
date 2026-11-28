import OnlineReachabilityPreservers.SteinerRate
import OnlineReachabilityPreservers.SteinerUnaryFifthRootMachine

/-! Prepare the exact thin-route threshold in original vertex-count units. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPower := steinerUnaryPowerMachine
private abbrev ThinRoot := steinerUnaryFifthRootMachine
private instance : Fintype ThinPower.Λ := ThinPower.ΛFin
private instance : Fintype ThinPower.σ := ThinPower.σFin
private instance : Fintype ThinRoot.Λ := ThinRoot.ΛFin
private instance : Fintype ThinRoot.σ := ThinRoot.σFin

private inductive ThinThresholdLabel where
  | copy | stageBase | cube (label : ThinPower.Λ) | stageCap | stageCube | root (label : ThinRoot.Λ)
  deriving Fintype

private abbrev ThinThresholdRegister := Option Bool × ThinPower.σ × ThinRoot.σ
private abbrev ThinThresholdProgram := StackMachineTag.Program (Fin 12) Bool ThinThresholdLabel ThinThresholdRegister

private def thinThresholdInitial : ThinThresholdRegister := (none,ThinPower.initialState,ThinRoot.initialState)
private def thinThresholdNext (label : ThinThresholdLabel) : ThinThresholdProgram :=
  load (fun _ => thinThresholdInitial) (goto fun _ => label)
private def thinThresholdPop (slot : Fin 12) (code : ThinThresholdProgram) : ThinThresholdProgram :=
  pop slot (fun _ seen => (seen,ThinPower.initialState,ThinRoot.initialState)) code
private def thinThresholdPush (slot : Fin 12) (code : ThinThresholdProgram) : ThinThresholdProgram :=
  push slot (fun _ => true) code

private def thinThresholdCubeTag :
    StackMachineTag Bool Bool ThinPower.Λ ThinThresholdLabel ThinPower.σ ThinThresholdRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinRoot.initialState)
  readRegister r := r.2.1
  writeLabel := .cube
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinThresholdRootTag :
    StackMachineTag Bool Bool ThinRoot.Λ ThinThresholdLabel ThinRoot.σ ThinThresholdRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinPower.initialState,r)
  readRegister r := r.2.2
  writeLabel := .root
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinThresholdSlots (k : ℕ) (fits : k ≤ 12) : Fin k ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) h)

private abbrev thinThresholdCubeSlots := thinThresholdSlots 8 (by decide)
private abbrev thinThresholdRootSlots := thinThresholdSlots 11 (by decide)

private def thinThresholdCubeCode : ThinThresholdLabel → StackMachineTag.Program (Fin 8) Bool ThinThresholdLabel ThinThresholdRegister
  | .cube label => thinThresholdCubeTag.returningStatement .stageCap (ThinPower.m label)
  | _ => halt

private def thinThresholdRootCode : ThinThresholdLabel → StackMachineTag.Program (Fin 11) Bool ThinThresholdLabel ThinThresholdRegister
  | .root label => thinThresholdRootTag.statement (ThinRoot.m label)
  | _ => halt

private def thinThresholdCubeStart : ThinThresholdLabel := .cube ThinPower.main
private def thinThresholdRootStart : ThinThresholdLabel := .root ThinRoot.main

private def thinThresholdProgram : ThinThresholdLabel → ThinThresholdProgram
  | .copy => thinThresholdPop 0 <| branch (fun r => r.1.isSome)
      (thinThresholdPush 4 <| thinThresholdPush 11 (thinThresholdNext .copy)) (thinThresholdNext .stageBase)
  | .stageBase => thinThresholdPop 4 <| branch (fun r => r.1.isSome)
      (thinThresholdPush 0 (thinThresholdNext .stageBase))
      (push 0 (fun _ => false) <| thinThresholdPush 0 <| thinThresholdPush 0 <| thinThresholdPush 0
        (thinThresholdNext thinThresholdCubeStart))
  | .cube label => StackIndexEmbedding.statement thinThresholdCubeSlots (thinThresholdCubeCode (.cube label))
  | .stageCap => thinThresholdPop 11 <| branch (fun r => r.1.isSome)
      (thinThresholdPush 0 (thinThresholdNext .stageCap)) (push 0 (fun _ => false) (thinThresholdNext .stageCube))
  | .stageCube => thinThresholdPop 4 <| branch (fun r => r.1.isSome)
      (thinThresholdPush 0 (thinThresholdNext .stageCube)) (thinThresholdNext thinThresholdRootStart)
  | .root label => StackIndexEmbedding.statement thinThresholdRootSlots (thinThresholdRootCode (.root label))

/-- Cube the supplied vertex count and use it as the limit for the
bounded fifth root, with the original count as the candidate cap. -/
abbrev steinerUnaryThinThresholdMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := ThinThresholdLabel
  main := .copy
  σ := ThinThresholdRegister
  initialState := thinThresholdInitial
  m := thinThresholdProgram

private def thinThresholdTallies (n : ℕ) : List Bool := List.replicate n true

private def thinThresholdTapes (word power archive : List Bool) : Fin 12 → List Bool :=
  ![word,[],[],[],power,[],[],[],[],[],[],archive]

private def thinThresholdCfg (label : Option ThinThresholdLabel) (word power archive : List Bool) :
    steinerUnaryThinThresholdMachine.Cfg := ⟨label,thinThresholdInitial,thinThresholdTapes word power archive⟩

private theorem thinThresholdUpdate0 (word power archive new : List Bool) :
    Function.update (thinThresholdTapes word power archive) 0 new = thinThresholdTapes new power archive := by
  funext i
  fin_cases i <;> simp [thinThresholdTapes,Function.update]

private theorem thinThresholdUpdate4 (word power archive new : List Bool) :
    Function.update (thinThresholdTapes word power archive) 4 new = thinThresholdTapes word new archive := by
  funext i
  fin_cases i <;> simp [thinThresholdTapes,Function.update]

private theorem thinThresholdUpdate11 (word power archive new : List Bool) :
    Function.update (thinThresholdTapes word power archive) 11 new = thinThresholdTapes word power new := by
  funext i
  fin_cases i <;> simp [thinThresholdTapes,Function.update]

private abbrev ThinThresholdRun (a b : steinerUnaryThinThresholdMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinThresholdMachine.step a (some b) time

private def thinThresholdOne {a b : steinerUnaryThinThresholdMachine.Cfg}
    (move : steinerUnaryThinThresholdMachine.step a = some b) : ThinThresholdRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def thinThresholdThen {a b c : steinerUnaryThinThresholdMachine.Cfg} {x y : ℕ}
    (first : ThinThresholdRun a b x) (second : ThinThresholdRun b c y) : ThinThresholdRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinThresholdRelax {a b : steinerUnaryThinThresholdMachine.Cfg} {x y : ℕ}
    (run : ThinThresholdRun a b x) (bound : x ≤ y) : ThinThresholdRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem thinThresholdAppend_push (n : ℕ) (tail : List Bool) :
    thinThresholdTallies n++true::tail = thinThresholdTallies (n+1)++tail := by
  simp only [thinThresholdTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem thinThresholdCopy_push (word power archive : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .copy) (true::word) power archive) =
      some (thinThresholdCfg (some .copy) word (true::power) (true::archive)) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate0,thinThresholdUpdate4,thinThresholdUpdate11]
  rfl

private theorem thinThresholdCopy_end (power archive : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .copy) [] power archive) =
      some (thinThresholdCfg (some .stageBase) [] power archive) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate0,thinThresholdUpdate4,thinThresholdUpdate11]
  rfl

private def thinThresholdCopy (n : ℕ) (power archive : List Bool) :
    ThinThresholdRun (thinThresholdCfg (some .copy) (thinThresholdTallies n) power archive)
      (thinThresholdCfg (some .stageBase) [] (thinThresholdTallies n++power) (thinThresholdTallies n++archive)) (n+1) := by
  induction n generalizing power archive with
  | zero => exact thinThresholdOne (thinThresholdCopy_end power archive)
  | succ n ih =>
    have run := thinThresholdThen (thinThresholdOne (thinThresholdCopy_push _ power archive)) (ih (true::power) (true::archive))
    rw [thinThresholdAppend_push,thinThresholdAppend_push] at run
    exact thinThresholdRelax run (by omega)

private theorem thinThresholdStageBase_push (word power archive : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageBase) word (true::power) archive) =
      some (thinThresholdCfg (some .stageBase) (true::word) power archive) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate4,thinThresholdUpdate0]
  rfl

private theorem thinThresholdStageBase_end (word archive : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageBase) word [] archive) =
      some (thinThresholdCfg (some thinThresholdCubeStart) (thinThresholdTallies 3++false::word) [] archive) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate4,thinThresholdUpdate0]
  rfl

private def thinThresholdStageBase (n : ℕ) (word archive : List Bool) :
    ThinThresholdRun (thinThresholdCfg (some .stageBase) word (thinThresholdTallies n) archive)
      (thinThresholdCfg (some thinThresholdCubeStart) (thinThresholdTallies 3++false::(thinThresholdTallies n++word)) [] archive) (n+1) := by
  induction n generalizing word with
  | zero => exact thinThresholdOne (thinThresholdStageBase_end word archive)
  | succ n ih =>
    have run := thinThresholdThen (thinThresholdOne (thinThresholdStageBase_push word _ archive)) (ih (true::word))
    rw [thinThresholdAppend_push] at run
    exact thinThresholdRelax run (by omega)

private theorem thinThresholdStageCap_push (word power archive : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageCap) word power (true::archive)) =
      some (thinThresholdCfg (some .stageCap) (true::word) power archive) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate11,thinThresholdUpdate0]
  rfl

private theorem thinThresholdStageCap_end (word power : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageCap) word power []) =
      some (thinThresholdCfg (some .stageCube) (false::word) power []) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate11,thinThresholdUpdate0]
  rfl

private def thinThresholdStageCap (n : ℕ) (word power : List Bool) :
    ThinThresholdRun (thinThresholdCfg (some .stageCap) word power (thinThresholdTallies n))
      (thinThresholdCfg (some .stageCube) (false::(thinThresholdTallies n++word)) power []) (n+1) := by
  induction n generalizing word with
  | zero => exact thinThresholdOne (thinThresholdStageCap_end word power)
  | succ n ih =>
    have run := thinThresholdThen (thinThresholdOne (thinThresholdStageCap_push word power _)) (ih (true::word))
    rw [thinThresholdAppend_push] at run
    exact thinThresholdRelax run (by omega)

private theorem thinThresholdStageCube_push (word power : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageCube) word (true::power) []) =
      some (thinThresholdCfg (some .stageCube) (true::word) power []) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate4,thinThresholdUpdate0]
  rfl

private theorem thinThresholdStageCube_end (word : List Bool) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCfg (some .stageCube) word [] []) =
      some (thinThresholdCfg (some thinThresholdRootStart) word [] []) := by
  simp only [FinTM2.step,steinerUnaryThinThresholdMachine,thinThresholdCfg,TM2.step,TM2.stepAux,thinThresholdProgram,
    thinThresholdPop,thinThresholdPush,thinThresholdNext,thinThresholdUpdate4,thinThresholdUpdate0]
  rfl

private def thinThresholdStageCube (n : ℕ) (word : List Bool) :
    ThinThresholdRun (thinThresholdCfg (some .stageCube) word (thinThresholdTallies n) [])
      (thinThresholdCfg (some thinThresholdRootStart) (thinThresholdTallies n++word) [] []) (n+1) := by
  induction n generalizing word with
  | zero => exact thinThresholdOne (thinThresholdStageCube_end word)
  | succ n ih =>
    have run := thinThresholdThen (thinThresholdOne (thinThresholdStageCube_push word _)) (ih (true::word))
    rw [thinThresholdAppend_push] at run
    exact thinThresholdRelax run (by omega)

private theorem thinThresholdMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 12)
    (active : Fin k → List Bool) (extra expected : Fin 12 → List Bool)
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

private noncomputable def thinThresholdCubeMounted (archive : List Bool) (c : ThinPower.Cfg) :
    steinerUnaryThinThresholdMachine.Cfg :=
  StackIndexEmbedding.configuration thinThresholdCubeSlots (thinThresholdTapes [] [] archive)
    (thinThresholdCubeTag.returningConfiguration .stageCap c)

private theorem thinThresholdCubeStep (archive : List Bool) {a b : ThinPower.Cfg} (move : ThinPower.step a = some b) :
    steinerUnaryThinThresholdMachine.step (thinThresholdCubeMounted archive a) =
      some (thinThresholdCubeMounted archive b) := by
  have tagged := thinThresholdCubeTag.step_embedded_return .stageCap (base := ThinPower.m)
    (host := thinThresholdCubeCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on thinThresholdCubeSlots (base := thinThresholdCubeCode)
    (thinThresholdTapes [] [] archive) (thinThresholdCubeTag.returningConfiguration .stageCap a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem thinThresholdCubeTapes (word power archive : List Bool) (c : ThinPower.Cfg)
    (shape : c.stk = ![word,[],[],[],power,[],[],[]]) :
    (thinThresholdCubeMounted archive c).stk = thinThresholdTapes word power archive := by
  change StackIndexEmbedding.tapesAt thinThresholdCubeSlots (fun k => (c.stk k).map id)
    (thinThresholdTapes [] [] archive) = _
  apply thinThresholdMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outside4 : j ≠ 4 := fun same => outside 4 same.symm
    have same0 := congrFun (thinThresholdUpdate0 [] [] archive word) j
    have same4 := congrFun (thinThresholdUpdate4 word [] archive power) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem thinThresholdCubeInit (word archive : List Bool) :
    thinThresholdCubeMounted archive (initList ThinPower word) =
      thinThresholdCfg (some thinThresholdCubeStart) word [] archive := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨some thinThresholdCubeStart,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  exact thinThresholdCubeTapes word [] archive _ (by funext i; fin_cases i <;> rfl)

private theorem thinThresholdCubeHalt (power archive : List Bool) :
    thinThresholdCubeMounted archive (haltList ThinPower power) =
      thinThresholdCfg (some .stageCap) [] power archive := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨some .stageCap,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  exact thinThresholdCubeTapes [] power archive _ (by funext i; fin_cases i <;> rfl)

private noncomputable def thinThresholdLiftCube (n limit : ℕ)
    (run : EvalsToInTime ThinPower.step (initList ThinPower (encodeSteinerUnaryPowerInput 3 n))
      (some (haltList ThinPower (steinerUnaryPowerAnswer 3 n))) limit) :
    ThinThresholdRun (thinThresholdCfg (some thinThresholdCubeStart)
      (thinThresholdTallies 3++false::thinThresholdTallies n) [] (thinThresholdTallies n))
      (thinThresholdCfg (some .stageCap) [] (thinThresholdTallies (n^3)) (thinThresholdTallies n)) limit := by
  have moved := iterate_map_some (thinThresholdCubeMounted (thinThresholdTallies n))
    (fun move => thinThresholdCubeStep (thinThresholdTallies n) move) run.steps run.evals_in_steps
  rw [thinThresholdCubeInit,thinThresholdCubeHalt] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def thinThresholdCubeRun (n : ℕ) :
    ThinThresholdRun (thinThresholdCfg (some thinThresholdCubeStart)
      (thinThresholdTallies 3++false::thinThresholdTallies n) [] (thinThresholdTallies n))
      (thinThresholdCfg (some .stageCap) [] (thinThresholdTallies (n^3)) (thinThresholdTallies n))
      (steinerUnaryPowerTime 3 (n+4)) := by
  have size : (encodeSteinerUnaryPowerInput 3 n).length = n+4 := by
    change (thinThresholdTallies 3++false::thinThresholdTallies n).length = _
    simp only [thinThresholdTallies,List.length_append,List.length_replicate,List.length_cons]
    omega
  exact thinThresholdRelax (thinThresholdLiftCube n _ (steinerUnaryPowerMachine_run 3 n))
    (congrArg (steinerUnaryPowerTime 3) size).le

private noncomputable def thinThresholdRootMounted (c : ThinRoot.Cfg) : steinerUnaryThinThresholdMachine.Cfg :=
  StackIndexEmbedding.configuration thinThresholdRootSlots (thinThresholdTapes [] [] []) (thinThresholdRootTag.configuration c)

private theorem thinThresholdRootStep {a b : ThinRoot.Cfg} (move : ThinRoot.step a = some b) :
    steinerUnaryThinThresholdMachine.step (thinThresholdRootMounted a) = some (thinThresholdRootMounted b) := by
  have tagged := thinThresholdRootTag.step_embedded (base := ThinRoot.m) (host := thinThresholdRootCode) (fun _ => rfl) a
  change TM2.step ThinRoot.m a = some b at move
  rw [move] at tagged
  have mounted := StackIndexEmbedding.step_on thinThresholdRootSlots (base := thinThresholdRootCode)
    (thinThresholdTapes [] [] []) (thinThresholdRootTag.configuration a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem thinThresholdRootTapes (word : List Bool) (c : ThinRoot.Cfg)
    (shape : c.stk = ![word,[],[],[],[],[],[],[],[],[],[]]) :
    (thinThresholdRootMounted c).stk = thinThresholdTapes word [] [] := by
  change StackIndexEmbedding.tapesAt thinThresholdRootSlots (fun k => (c.stk k).map id)
    (thinThresholdTapes [] [] []) = _
  apply thinThresholdMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (thinThresholdUpdate0 [] [] [] word) j
    rw [Function.update_of_ne outside0] at same0
    exact same0

private theorem thinThresholdRootInit (word : List Bool) :
    thinThresholdRootMounted (initList ThinRoot word) = thinThresholdCfg (some thinThresholdRootStart) word [] [] := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨some thinThresholdRootStart,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  exact thinThresholdRootTapes word _ (by funext i; fin_cases i <;> rfl)

private theorem thinThresholdRootHalt (word : List Bool) :
    thinThresholdRootMounted (haltList ThinRoot word) = thinThresholdCfg none word [] [] := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨none,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  exact thinThresholdRootTapes word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def thinThresholdRootRun (n : ℕ) :
    ThinThresholdRun (thinThresholdCfg (some thinThresholdRootStart)
      (thinThresholdTallies (n^3)++false::thinThresholdTallies n) [] [])
      (thinThresholdCfg none (thinThresholdTallies (steinerThinThreshold n)) [] [])
      (steinerUnaryFifthRootTime (n^3+n+1)) := by
  let run := steinerUnaryFifthRootMachine_run (n^3,n)
  have moved := iterate_map_some thinThresholdRootMounted (fun move => thinThresholdRootStep move) run.steps run.evals_in_steps
  rw [thinThresholdRootInit,thinThresholdRootHalt] at moved
  have size : (encodeSteinerUnaryFifthRoot (n^3,n)).length = n^3+n+1 := by
    change (thinThresholdTallies (n^3)++false::thinThresholdTallies n).length = _
    simp only [thinThresholdTallies,List.length_append,List.length_replicate,List.length_cons]
    omega
  have input : encodeSteinerUnaryFifthRoot (n^3,n) = thinThresholdTallies (n^3)++false::thinThresholdTallies n := rfl
  have answer : steinerUnaryFifthRootAnswer (n^3,n) = thinThresholdTallies (steinerThinThreshold n) := rfl
  simpa only [input,answer] using
    (show EvalsToInTime steinerUnaryThinThresholdMachine.step _ _ (steinerUnaryFifthRootTime (n^3+n+1)) from
      ⟨⟨run.steps,moved⟩,size ▸ run.steps_le_m⟩)

/-- The unary input has one tally per original vertex. -/
def encodeSteinerUnaryThinThreshold (n : ℕ) : List Bool := thinThresholdTallies n

/-- The exact threshold used by the source algorithm, in unary. -/
def steinerUnaryThinThresholdAnswer (n : ℕ) : List Bool := thinThresholdTallies (steinerThinThreshold n)

/-- Count the two mounted calls and all operand-framing transitions. -/
def steinerUnaryThinThresholdTime (X : ℕ) : ℕ :=
  steinerUnaryPowerTime 3 (X+4)+steinerUnaryFifthRootTime (X^3+X+1)+X^3+3*X+4

private theorem thinThresholdInit (word : List Bool) :
    initList steinerUnaryThinThresholdMachine word = thinThresholdCfg (some .copy) word [] [] := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨some .copy,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem thinThresholdHalt (word : List Bool) :
    haltList steinerUnaryThinThresholdMachine word = thinThresholdCfg none word [] [] := by
  apply congrArg (fun tapes : Fin 12 → List Bool =>
    (⟨none,thinThresholdInitial,tapes⟩ : steinerUnaryThinThresholdMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The framed cube and bounded-root calls compute the exact thin threshold. -/
noncomputable def steinerUnaryThinThresholdMachine_run (n : ℕ) :
    let input := encodeSteinerUnaryThinThreshold n
    TM2OutputsInTime steinerUnaryThinThresholdMachine input (some (steinerUnaryThinThresholdAnswer n))
      (steinerUnaryThinThresholdTime input.length) := by
  have copy := thinThresholdCopy n [] []
  simp only [List.append_nil] at copy
  have base := thinThresholdStageBase n [] (thinThresholdTallies n)
  rw [List.append_nil] at base
  have cap := thinThresholdStageCap n [] (thinThresholdTallies (n^3))
  rw [List.append_nil] at cap
  have framed := thinThresholdStageCube (n^3) (false::thinThresholdTallies n)
  have run := thinThresholdThen
    (thinThresholdThen (thinThresholdThen (thinThresholdThen (thinThresholdThen copy base) (thinThresholdCubeRun n)) cap) framed)
    (thinThresholdRootRun n)
  change ThinThresholdRun (initList steinerUnaryThinThresholdMachine (encodeSteinerUnaryThinThreshold n))
    (haltList steinerUnaryThinThresholdMachine (steinerUnaryThinThresholdAnswer n))
    (steinerUnaryThinThresholdTime (encodeSteinerUnaryThinThreshold n).length)
  have size : (encodeSteinerUnaryThinThreshold n).length = n := List.length_replicate
  rw [thinThresholdInit,thinThresholdHalt,size]
  exact thinThresholdRelax run (by unfold steinerUnaryThinThresholdTime; omega)

/-- A native transition polynomial in the supplied vertex count. -/
noncomputable def steinerUnaryThinThresholdMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryThinThreshold id steinerUnaryThinThresholdAnswer where
  tm := steinerUnaryThinThresholdMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    (steinerUnaryPowerMachine_polytime 3).time.comp (X+Polynomial.C 4)+
      steinerUnaryFifthRootMachine_polytime.time.comp (X^3+X+Polynomial.C 1)+X^3+Polynomial.C 3*X+Polynomial.C 4
  outputsFun n := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPowerTime_eval,steinerUnaryFifthRootTime_eval,
      steinerUnaryThinThresholdTime] using steinerUnaryThinThresholdMachine_run n

/-- The unary threshold uses at most as many tallies as the input. -/
theorem steinerUnaryThinThresholdAnswer_length_le (n : ℕ) :
    (steinerUnaryThinThresholdAnswer n).length ≤ n := by
  simp only [steinerUnaryThinThresholdAnswer,thinThresholdTallies,List.length_replicate]
  change Nat.findGreatest (fun j : ℕ => j^5 ≤ n^3) n ≤ n
  exact Nat.findGreatest_le n

/-- The polynomial evaluates to the explicit composition bound. -/
theorem steinerUnaryThinThresholdTime_eval (X : ℕ) :
    steinerUnaryThinThresholdMachine_polytime.time.eval X = steinerUnaryThinThresholdTime X := by
  simp only [steinerUnaryThinThresholdMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryPowerTime_eval,steinerUnaryFifthRootTime_eval,
    steinerUnaryThinThresholdTime]

end OnlineReachabilityPreservers
