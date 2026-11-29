import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestHistoryWidths
import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryFactorProductMachine

/-! Evaluate one dyadic history update on the supplied significant bit lengths. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The numbers used by one step of the width recurrence. -/
structure SteinerForestHistoryWidthInput where
  sampleTier : ℕ
  tier : ℕ
  parent : ℕ
  unitWidth : ℕ
  seedWidth : ℕ

/-- Delimit the five unary numbers in evaluation order. -/
def encodeSteinerUnaryForestHistoryWidthStep (input : SteinerForestHistoryWidthInput) : List Bool :=
  encodeSteinerUnaryFactorProduct [input.sampleTier,input.tier,input.parent,input.unitWidth,input.seedWidth]

/-- The first output bit is the decision and the remaining tallies give the next minimum. -/
def steinerUnaryForestHistoryWidthStepAnswer (input : SteinerForestHistoryWidthInput) : List Bool :=
  let result := steinerForestHistoryWidthStep input.sampleTier input.tier input.parent input.unitWidth input.seedWidth
  result.2::List.replicate result.1 true

private inductive HistoryWidthInputField where
  | sample | tier | parent | units | seed
  deriving DecidableEq

private instance : Fintype HistoryWidthInputField where
  elems := {.sample,.tier,.parent,.units,.seed}
  complete := by intro part; cases part <;> simp

private inductive HistoryWidthStepLabel where
  | read (part : HistoryWidthInputField) | start | takeMin | compareParent | compareSeed | discard (pass : Bool) | emit
  deriving Fintype

private abbrev HistoryWidthStepRegister := Option Bool × Bool × Bool
private abbrev HistoryWidthStepCode := StackMachineTag.Program (Fin 7) Bool HistoryWidthStepLabel HistoryWidthStepRegister

private def historyWidthStepRecord (seen : Option Bool) : HistoryWidthStepRegister := (seen,false,false)
private def historyWidthStepInitial := historyWidthStepRecord none

private def historyWidthStepNext (label : HistoryWidthStepLabel) : HistoryWidthStepCode :=
  load (fun _ => historyWidthStepInitial) (goto fun _ => label)

private def historyWidthStepPop (slot : Fin 7) (after : HistoryWidthStepCode) : HistoryWidthStepCode :=
  pop slot (fun _ seen => historyWidthStepRecord seen) after

private def historyWidthStepPush (slot : Fin 7) (after : HistoryWidthStepCode) : HistoryWidthStepCode :=
  push slot (fun _ => true) after

private def historyWidthInputSlot : HistoryWidthInputField → Fin 7
  | .sample => 1
  | .tier => 2
  | .parent => 3
  | .units => 4
  | .seed => 5

private def historyWidthInputNext : HistoryWidthInputField → HistoryWidthStepLabel
  | .sample => .read .tier
  | .tier => .read .parent
  | .parent => .read .units
  | .units => .read .seed
  | .seed => .start

private def historyWidthStepRead (part : HistoryWidthInputField) :
    StackPrefixMove (Fin 7) Bool HistoryWidthStepLabel HistoryWidthStepRegister where
  source := 0
  destination := historyWidthInputSlot part
  apart := by cases part <;> decide
  delimiter := some false
  insert := []
  again := .read part
  after := some (historyWidthInputNext part)
  initial := historyWidthStepInitial
  record := historyWidthStepRecord
  read := Prod.fst
  read_record _ := rfl

private def historyWidthStepDrain (pass : Bool) : StackTapeDrain (Fin 6) Bool Unit (Option Bool) where
  ports := List.finRange 6
  complete := List.mem_finRange
  output := 0
  mark := pass
  again := ()
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def historyWidthStepDrainSlots : Fin 6 ↪ Fin 7 := Fin.castLEEmb (by decide)

private def historyWidthStepDrainTag (pass : Bool) :
    StackMachineTag Bool Bool Unit HistoryWidthStepLabel (Option Bool) HistoryWidthStepRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel _ := .discard pass
  writeRegister := historyWidthStepRecord
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyWidthStepRestore (present : HistoryWidthStepRegister → Bool) (slot : Fin 7)
    (after : HistoryWidthStepCode) : HistoryWidthStepCode :=
  branch present (historyWidthStepPush slot after) after

private def historyWidthStepRestoreMin : HistoryWidthStepCode :=
  historyWidthStepRestore (fun r => r.2.1) 2 <|
    historyWidthStepRestore (fun r => r.2.2) 4 <|
      historyWidthStepRestore (fun r => r.1.isSome) 3 (historyWidthStepNext .compareParent)

private def historyWidthStepCompare (slot : Fin 7) (again after : HistoryWidthStepLabel) : HistoryWidthStepCode :=
  historyWidthStepPop slot <| branch (fun r => r.1.isSome)
    (historyWidthStepPop 1 <| branch (fun r => r.1.isSome)
      (historyWidthStepNext again) (historyWidthStepNext (.discard false)))
    (historyWidthStepNext after)

private def historyWidthStepProgram : HistoryWidthStepLabel → HistoryWidthStepCode
  | .read part => (historyWidthStepRead part).code
  | .start => historyWidthStepPop 3 <| branch (fun r => r.1.isSome)
      (historyWidthStepPop 4 <| branch (fun r => r.1.isSome)
        (historyWidthStepPush 4 (historyWidthStepPush 6 (historyWidthStepNext .takeMin)))
        (historyWidthStepNext (.discard false)))
      (historyWidthStepNext (.discard false))
  | .takeMin =>
    pop 2 (fun _ seen => (none,seen.isSome,false)) <|
      pop 4 (fun r seen => (none,r.2.1,seen.isSome)) <|
        pop 3 (fun r seen => (seen,r.2)) <|
          branch (fun r => r.1.isSome && r.2.1 && r.2.2)
            (historyWidthStepPush 6 (historyWidthStepNext .takeMin)) historyWidthStepRestoreMin
  | .compareParent => historyWidthStepCompare 3 .compareParent .compareSeed
  | .compareSeed => historyWidthStepCompare 5 .compareSeed (.discard true)
  | .discard pass => StackIndexEmbedding.statement historyWidthStepDrainSlots
      ((historyWidthStepDrainTag pass).returningStatement .emit (historyWidthStepDrain pass).code)
  | .emit => historyWidthStepPop 0 <|
      push 6 (fun r => r.1.getD false) (load (fun _ => historyWidthStepInitial) halt)

/-- One reserve tally handles a positive capacity, and the simultaneous
scan returns the minimum without losing the unused parent tallies. -/
abbrev steinerUnaryForestHistoryWidthStepMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 6
  Γ _ := Bool
  Λ := HistoryWidthStepLabel
  σ := HistoryWidthStepRegister
  m := historyWidthStepProgram
  main := .read .sample
  initialState := historyWidthStepInitial

private structure HistoryWidthStepFrame where
  raw : List Bool := []
  sample : ℕ := 0
  tier : ℕ := 0
  parent : ℕ := 0
  units : ℕ := 0
  seed : ℕ := 0
  child : ℕ := 0

private abbrev historyWidthTallies (n : ℕ) := List.replicate n true

private def historyWidthStepTapes (frame : HistoryWidthStepFrame) : Fin 7 → List Bool :=
  ![frame.raw,historyWidthTallies frame.sample,historyWidthTallies frame.tier,historyWidthTallies frame.parent,
    historyWidthTallies frame.units,historyWidthTallies frame.seed,historyWidthTallies frame.child]

private def historyWidthStepCfg (label : Option HistoryWidthStepLabel) (frame : HistoryWidthStepFrame) :
    steinerUnaryForestHistoryWidthStepMachine.Cfg := ⟨label,historyWidthStepInitial,historyWidthStepTapes frame⟩

private abbrev HistoryWidthStepRun (a b : steinerUnaryForestHistoryWidthStepMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestHistoryWidthStepMachine.step a (some b) clock

private def historyWidthStepOne {a b : steinerUnaryForestHistoryWidthStepMachine.Cfg}
    (transition : steinerUnaryForestHistoryWidthStepMachine.step a = some b) : HistoryWidthStepRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def historyWidthStepThen {a b c : steinerUnaryForestHistoryWidthStepMachine.Cfg} {x y : ℕ}
    (first : HistoryWidthStepRun a b x) (next : HistoryWidthStepRun b c y) : HistoryWidthStepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def historyWidthStepWithin {a b : steinerUnaryForestHistoryWidthStepMachine.Cfg} {x y : ℕ}
    (run : HistoryWidthStepRun a b x) (fits : x ≤ y) : HistoryWidthStepRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem historyWidthStepMinTransition (frame : HistoryWidthStepFrame) :
    let take := frame.tier ≠ 0 ∧ frame.parent ≠ 0 ∧ frame.units ≠ 0
    let out := if take then {frame with tier := frame.tier-1, parent := frame.parent-1, units := frame.units-1, child := frame.child+1}
      else frame
    steinerUnaryForestHistoryWidthStepMachine.step (historyWidthStepCfg (some .takeMin) frame) =
      some (historyWidthStepCfg (some (if take then .takeMin else .compareParent)) out) := by
  rcases frame with ⟨raw,sample,tier,parent,units,seed,child⟩
  cases tier <;> cases parent <;> cases units
  all_goals
    simp only [ne_eq,not_true_eq_false,Nat.succ_ne_zero,not_false_eq_true,and_false,and_true,
      ite_true,ite_false,Nat.add_sub_cancel]
    change some (TM2.stepAux (historyWidthStepProgram .takeMin) historyWidthStepInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ historyWidthStepInitial)
    funext slot
    fin_cases slot <;> rfl

private def historyWidthStepMinRun (frame : HistoryWidthStepFrame) :
    let used := min frame.parent (min frame.tier frame.units)
    let next := {frame with
      tier := frame.tier-used
      parent := frame.parent-used
      units := frame.units-used
      child := frame.child+used}
    HistoryWidthStepRun (historyWidthStepCfg (some .takeMin) frame)
      (historyWidthStepCfg (some .compareParent) next) (used+1) := by
  rcases frame with ⟨raw,sample,tier,parent,units,seed,child⟩
  induction tier generalizing parent units child with
  | zero =>
    simpa only [ne_eq,not_true_eq_false,false_and,ite_false,Nat.zero_min,Nat.min_zero,Nat.sub_zero,Nat.add_zero]
      using historyWidthStepOne (historyWidthStepMinTransition ⟨raw,sample,0,parent,units,seed,child⟩)
  | succ tier ih =>
    cases parent with
    | zero =>
      apply historyWidthStepOne
      simpa only [ne_eq,not_true_eq_false,false_and,and_false,ite_false,Nat.zero_min,Nat.sub_zero,Nat.add_zero]
        using historyWidthStepMinTransition ⟨raw,sample,tier+1,0,units,seed,child⟩
    | succ parent =>
      cases units with
      | zero =>
        apply historyWidthStepOne
        simpa only [ne_eq,not_true_eq_false,and_false,ite_false,Nat.min_zero,Nat.sub_zero,Nat.add_zero]
          using historyWidthStepMinTransition ⟨raw,sample,tier+1,parent+1,0,seed,child⟩
      | succ units =>
        have transition := historyWidthStepMinTransition ⟨raw,sample,tier+1,parent+1,units+1,seed,child⟩
        have one : HistoryWidthStepRun (historyWidthStepCfg (some .takeMin) ⟨raw,sample,tier+1,parent+1,units+1,seed,child⟩)
            (historyWidthStepCfg (some .takeMin) ⟨raw,sample,tier,parent,units,seed,child+1⟩) 1 := by
          apply historyWidthStepOne
          have active : tier+1 ≠ 0 ∧ parent+1 ≠ 0 ∧ units+1 ≠ 0 := by omega
          dsimp only at transition
          rw [ite_eq_left active,ite_eq_left active] at transition
          simpa only [Nat.add_sub_cancel] using transition
        have run := historyWidthStepThen one (ih parent units (child+1))
        simpa only [Nat.succ_min_succ,Nat.succ_sub_succ_eq_sub,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

private def historyWidthInputStore (part : HistoryWidthInputField) (frame : HistoryWidthStepFrame) (n : ℕ) :
    HistoryWidthStepFrame :=
  match part with
  | .sample => {frame with sample := n}
  | .tier => {frame with tier := n}
  | .parent => {frame with parent := n}
  | .units => {frame with units := n}
  | .seed => {frame with seed := n}

private def historyWidthReadRun (part : HistoryWidthInputField) (frame : HistoryWidthStepFrame) (n : ℕ)
    (rest : List Bool) (vacant : historyWidthStepTapes frame (historyWidthInputSlot part) = []) :
    HistoryWidthStepRun (historyWidthStepCfg (some (.read part)) {frame with raw := historyWidthTallies n++false::rest})
      (historyWidthStepCfg (some (historyWidthInputNext part)) (historyWidthInputStore part {frame with raw := rest} n)) (n+1) := by
  let move := historyWidthStepRead part
  let before := historyWidthStepTapes {frame with raw := historyWidthTallies n++false::rest}
  let after := historyWidthStepTapes (historyWidthInputStore part {frame with raw := rest} n)
  have empty : before (historyWidthInputSlot part) = [] := by cases part <;> exact vacant
  have shape : move.afterTapes (historyWidthTallies n) (false::rest) before = after := by
    change Function.update (Function.update before (historyWidthInputSlot part)
      ([]++(historyWidthTallies n).reverse++before (historyWidthInputSlot part))) 0 rest = after
    rw [empty,List.reverse_replicate,List.nil_append,List.append_nil]
    cases part <;> funext slot <;> fin_cases slot <;> rfl
  have tick := move.runUnary (host := historyWidthStepProgram) rfl true n (false::rest) before rfl
    (by cases part <;> rfl) (by cases part <;> rfl)
  rw [shape] at tick
  exact tick

private def historyWidthStepEmitRun (pass : Bool) (child : ℕ) :
    HistoryWidthStepRun (historyWidthStepCfg (some .emit) {raw := [pass], child := child})
      (haltList steinerUnaryForestHistoryWidthStepMachine (pass::historyWidthTallies child)) 1 := by
  apply historyWidthStepOne
  change some (TM2.stepAux (historyWidthStepProgram .emit) historyWidthStepInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none historyWidthStepInitial)
  funext slot
  fin_cases slot <;> rfl

private theorem historyWidthStepDrainOutside (j : Fin 7) (outside : ¬ ∃ i, historyWidthStepDrainSlots i = j) :
    j = 6 := by
  apply Fin.ext
  change j.val = 6
  have upper := j.isLt
  by_contra different
  have active : j.val < 6 := by omega
  exact outside ⟨⟨j.val,active⟩,Fin.ext rfl⟩

private noncomputable def historyWidthStepFinish (pass : Bool) (sample tier parent units seed child : ℕ) :
    HistoryWidthStepRun (historyWidthStepCfg (some (.discard pass)) ⟨[],sample,tier,parent,units,seed,child⟩)
      (haltList steinerUnaryForestHistoryWidthStepMachine (pass::historyWidthTallies child))
      (sample+tier+parent+units+seed+2) := by
  let frame : HistoryWidthStepFrame := ⟨[],sample,tier,parent,units,seed,child⟩
  let active := fun i : Fin 6 => historyWidthStepTapes frame (historyWidthStepDrainSlots i)
  let extra : Fin 7 → List Bool := Function.update (fun _ => []) 6 (historyWidthTallies child)
  let alone : Fin 6 → List Bool := Function.update (fun _ => []) 0 [pass]
  let initial : TM2.Cfg (fun _ : Fin 6 => Bool) Unit (Option Bool) := ⟨some (),none,active⟩
  let final : TM2.Cfg (fun _ : Fin 6 => Bool) Unit (Option Bool) := ⟨none,none,alone⟩
  let tag := historyWidthStepDrainTag pass
  have first : StackIndexEmbedding.mountedReturn historyWidthStepDrainSlots tag .emit extra initial =
      historyWidthStepCfg (some (.discard pass)) frame := by
    apply congrArg (TM2.Cfg.mk (some (HistoryWidthStepLabel.discard pass)) historyWidthStepInitial)
    funext slot
    change StackIndexEmbedding.tapesAt historyWidthStepDrainSlots (fun i => (active i).map id) extra slot =
      historyWidthStepTapes frame slot
    by_cases used : ∃ i, historyWidthStepDrainSlots i = slot
    · obtain ⟨i,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
    · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => used ⟨i,equal⟩),historyWidthStepDrainOutside slot used]
      rfl
  have last : StackIndexEmbedding.mountedReturn historyWidthStepDrainSlots tag .emit extra final =
      historyWidthStepCfg (some .emit) {raw := [pass],child := child} := by
    apply congrArg (TM2.Cfg.mk (some HistoryWidthStepLabel.emit) historyWidthStepInitial)
    funext slot
    change StackIndexEmbedding.tapesAt historyWidthStepDrainSlots (fun i => (alone i).map id) extra slot =
      historyWidthStepTapes {raw := [pass],child := child} slot
    by_cases used : ∃ i, historyWidthStepDrainSlots i = slot
    · obtain ⟨i,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
      fin_cases i <;> rfl
    · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => used ⟨i,equal⟩),historyWidthStepDrainOutside slot used]
      rfl
  let base : Unit → StackMachineTag.Program (Fin 6) Bool Unit (Option Bool) := fun _ => (historyWidthStepDrain pass).code
  have childRun : EvalsToInTime (TM2.step base) initial (some final) (StackTapeDrain.mass active+1) :=
    (historyWidthStepDrain pass).run (host := base) rfl active
  have drained := StackIndexEmbedding.mountedReturn_run historyWidthStepDrainSlots tag .emit extra
    (base := base) (host := historyWidthStepProgram) (fun _ => rfl) childRun
  rw [first,last] at drained
  have mass : StackTapeDrain.mass active = sample+tier+parent+units+seed := by
    simp only [StackTapeDrain.mass,Fin.sum_univ_succ,Fin.sum_univ_zero]
    change [].length+((historyWidthTallies sample).length+((historyWidthTallies tier).length+
      ((historyWidthTallies parent).length+((historyWidthTallies units).length+((historyWidthTallies seed).length+0))))) = _
    simp only [List.length_replicate,List.length_nil,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  rw [mass] at drained
  have run := historyWidthStepThen (x := sample+tier+parent+units+seed+1) drained (historyWidthStepEmitRun pass child)
  simpa only [Nat.add_assoc] using run

private theorem historyWidthStepParentTransition (frame : HistoryWidthStepFrame) :
    let debit := frame.parent
    let pending := {frame with parent := debit-1}
    let label := if debit = 0 then .compareSeed else if frame.sample = 0 then .discard false else .compareParent
    let next := if debit = 0 then frame else {pending with sample := frame.sample-1}
    steinerUnaryForestHistoryWidthStepMachine.step (historyWidthStepCfg (some .compareParent) frame) =
      some (historyWidthStepCfg (some label) next) := by
  rcases frame with ⟨raw,sample,tier,parent,units,seed,child⟩
  cases sample <;> cases parent
  all_goals
    simp only [Nat.succ_ne_zero,ite_true,ite_false,Nat.add_sub_cancel,Nat.zero_sub]
    change some (TM2.stepAux (historyWidthStepProgram .compareParent) historyWidthStepInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ historyWidthStepInitial)
    funext slot
    fin_cases slot <;> rfl

private theorem historyWidthStepSeedTransition (frame : HistoryWidthStepFrame) :
    let debit := frame.seed
    let pending := {frame with seed := debit-1}
    let label := if debit = 0 then .discard true else if frame.sample = 0 then .discard false else .compareSeed
    let next := if debit = 0 then frame else {pending with sample := frame.sample-1}
    steinerUnaryForestHistoryWidthStepMachine.step (historyWidthStepCfg (some .compareSeed) frame) =
      some (historyWidthStepCfg (some label) next) := by
  rcases frame with ⟨raw,sample,tier,parent,units,seed,child⟩
  cases sample <;> cases seed
  all_goals
    simp only [Nat.succ_ne_zero,ite_true,ite_false,Nat.add_sub_cancel,Nat.zero_sub]
    change some (TM2.stepAux (historyWidthStepProgram .compareSeed) historyWidthStepInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ historyWidthStepInitial)
    funext slot
    fin_cases slot <;> rfl

private noncomputable def historyWidthStepCompareSeedRun (sample tier parent units seed child : ℕ) :
    HistoryWidthStepRun (historyWidthStepCfg (some .compareSeed) ⟨[],sample,tier,parent,units,seed,child⟩)
      (haltList steinerUnaryForestHistoryWidthStepMachine ((decide (seed ≤ sample))::historyWidthTallies child))
      (sample+tier+parent+units+seed+3) := by
  induction seed generalizing sample with
  | zero =>
    have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareSeed) ⟨[],sample,tier,parent,units,0,child⟩)
        (historyWidthStepCfg (some (.discard true)) ⟨[],sample,tier,parent,units,0,child⟩) 1 :=
      historyWidthStepOne (historyWidthStepSeedTransition ⟨[],sample,tier,parent,units,0,child⟩)
    have run := historyWidthStepThen step (historyWidthStepFinish true sample tier parent units 0 child)
    rw [show decide (0 ≤ sample) = true from decide_eq_true (Nat.zero_le sample)]
    exact historyWidthStepWithin run (by omega)
  | succ seed ih =>
    cases sample with
    | zero =>
      have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareSeed) ⟨[],0,tier,parent,units,seed+1,child⟩)
          (historyWidthStepCfg (some (.discard false)) ⟨[],0,tier,parent,units,seed,child⟩) 1 :=
        historyWidthStepOne (by simpa only [Nat.succ_ne_zero,ite_true,ite_false,Nat.add_sub_cancel] using
          historyWidthStepSeedTransition ⟨[],0,tier,parent,units,seed+1,child⟩)
      have run := historyWidthStepThen step (historyWidthStepFinish false 0 tier parent units seed child)
      rw [show decide (seed+1 ≤ 0) = false from decide_eq_false (by omega)]
      exact historyWidthStepWithin run (by omega)
    | succ sample =>
      have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareSeed) ⟨[],sample+1,tier,parent,units,seed+1,child⟩)
          (historyWidthStepCfg (some .compareSeed) ⟨[],sample,tier,parent,units,seed,child⟩) 1 :=
        historyWidthStepOne (by simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using
          historyWidthStepSeedTransition ⟨[],sample+1,tier,parent,units,seed+1,child⟩)
      have run := historyWidthStepThen step (ih sample)
      have order : (seed+1 ≤ sample+1) ↔ seed ≤ sample := by omega
      simp only [order]
      exact historyWidthStepWithin run (by omega)

private noncomputable def historyWidthStepCompareParentRun (sample tier parent units seed child : ℕ) :
    HistoryWidthStepRun (historyWidthStepCfg (some .compareParent) ⟨[],sample,tier,parent,units,seed,child⟩)
      (haltList steinerUnaryForestHistoryWidthStepMachine ((decide (parent+seed ≤ sample))::historyWidthTallies child))
      (sample+tier+parent+units+seed+4) := by
  induction parent generalizing sample with
  | zero =>
    have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareParent) ⟨[],sample,tier,0,units,seed,child⟩)
        (historyWidthStepCfg (some .compareSeed) ⟨[],sample,tier,0,units,seed,child⟩) 1 :=
      historyWidthStepOne (historyWidthStepParentTransition ⟨[],sample,tier,0,units,seed,child⟩)
    have run := historyWidthStepThen step (historyWidthStepCompareSeedRun sample tier 0 units seed child)
    rw [Nat.zero_add]
    exact historyWidthStepWithin run (by omega)
  | succ parent ih =>
    cases sample with
    | zero =>
      have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareParent) ⟨[],0,tier,parent+1,units,seed,child⟩)
          (historyWidthStepCfg (some (.discard false)) ⟨[],0,tier,parent,units,seed,child⟩) 1 :=
        historyWidthStepOne (by simpa only [Nat.succ_ne_zero,ite_true,ite_false,Nat.add_sub_cancel] using
          historyWidthStepParentTransition ⟨[],0,tier,parent+1,units,seed,child⟩)
      have run := historyWidthStepThen step (historyWidthStepFinish false 0 tier parent units seed child)
      rw [show decide (parent+1+seed ≤ 0) = false from decide_eq_false (by omega)]
      exact historyWidthStepWithin run (by omega)
    | succ sample =>
      have step : HistoryWidthStepRun (historyWidthStepCfg (some .compareParent) ⟨[],sample+1,tier,parent+1,units,seed,child⟩)
          (historyWidthStepCfg (some .compareParent) ⟨[],sample,tier,parent,units,seed,child⟩) 1 :=
        historyWidthStepOne (by simpa only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] using
          historyWidthStepParentTransition ⟨[],sample+1,tier,parent+1,units,seed,child⟩)
      have run := historyWidthStepThen step (ih sample)
      have order : (parent+1+seed ≤ sample+1) ↔ parent+seed ≤ sample := by omega
      simp only [order]
      exact historyWidthStepWithin run (by omega)

private theorem historyWidthStepStartTransition (frame : HistoryWidthStepFrame) :
    let active := frame.parent ≠ 0 ∧ frame.units ≠ 0
    let next := {frame with parent := frame.parent-1, child := if active then frame.child+1 else frame.child}
    steinerUnaryForestHistoryWidthStepMachine.step (historyWidthStepCfg (some .start) frame) =
      some (historyWidthStepCfg (some (if active then .takeMin else .discard false)) next) := by
  rcases frame with ⟨raw,sample,tier,parent,units,seed,child⟩
  cases parent <;> cases units
  all_goals
    simp only [ne_eq,not_true_eq_false,Nat.succ_ne_zero,not_false_eq_true,and_false,and_true,
      ite_true,ite_false,Nat.add_sub_cancel,Nat.zero_sub]
    change some (TM2.stepAux (historyWidthStepProgram .start) historyWidthStepInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ historyWidthStepInitial)
    funext slot
    fin_cases slot <;> rfl

private def historyWidthStepCounts (input : SteinerForestHistoryWidthInput) : ℕ :=
  input.sampleTier+input.tier+input.parent+input.unitWidth+input.seedWidth

private def historyWidthStepInputFrame (input : SteinerForestHistoryWidthInput) : HistoryWidthStepFrame :=
  ⟨[],input.sampleTier,input.tier,input.parent,input.unitWidth,input.seedWidth,0⟩

private theorem historyWidthStepInputLength (input : SteinerForestHistoryWidthInput) :
    (encodeSteinerUnaryForestHistoryWidthStep input).length = historyWidthStepCounts input+5 := by
  change ([input.sampleTier,input.tier,input.parent,input.unitWidth,input.seedWidth].flatMap
    (fun n => List.replicate n true++[false])).length = _
  simp only [List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_cons,List.length_replicate,List.length_nil,historyWidthStepCounts]
  omega

private def historyWidthStepPrepare (input : SteinerForestHistoryWidthInput) :
    let raw := encodeSteinerUnaryForestHistoryWidthStep input
    HistoryWidthStepRun (historyWidthStepCfg (some (.read .sample)) {raw := raw})
      (historyWidthStepCfg (some .start) (historyWidthStepInputFrame input)) raw.length := by
  rcases input with ⟨sample,tier,parent,units,seed⟩
  let rawSeed := historyWidthTallies seed++[false]
  let rawUnits := historyWidthTallies units++false::rawSeed
  let rawParent := historyWidthTallies parent++false::rawUnits
  let rawTier := historyWidthTallies tier++false::rawParent
  let raw := historyWidthTallies sample++false::rawTier
  have shape : encodeSteinerUnaryForestHistoryWidthStep ⟨sample,tier,parent,units,seed⟩ = raw := by
    simp only [encodeSteinerUnaryForestHistoryWidthStep,encodeSteinerUnaryFactorProduct,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.singleton_append,raw,rawTier,rawParent,rawUnits,rawSeed]
    rfl
  have first := historyWidthReadRun .sample {} sample rawTier rfl
  have second := historyWidthReadRun .tier {sample := sample} tier rawParent rfl
  have third := historyWidthReadRun .parent {sample := sample,tier := tier} parent rawUnits rfl
  have fourth := historyWidthReadRun .units {sample := sample,tier := tier,parent := parent} units rawSeed rfl
  have fifth := historyWidthReadRun .seed {sample := sample,tier := tier,parent := parent,units := units} seed [] rfl
  have run := historyWidthStepThen (historyWidthStepThen (historyWidthStepThen (historyWidthStepThen first second) third) fourth) fifth
  have time : sample+1+(tier+1)+(parent+1)+(units+1)+(seed+1) =
      (encodeSteinerUnaryForestHistoryWidthStep ⟨sample,tier,parent,units,seed⟩).length := by
    rw [historyWidthStepInputLength]
    dsimp only [historyWidthStepCounts]
    omega
  rw [time,shape] at run
  rw [shape]
  exact run

private noncomputable def historyWidthStepCompute (input : SteinerForestHistoryWidthInput) :
    HistoryWidthStepRun (historyWidthStepCfg (some .start) (historyWidthStepInputFrame input))
      (haltList steinerUnaryForestHistoryWidthStepMachine (steinerUnaryForestHistoryWidthStepAnswer input))
      (2*historyWidthStepCounts input+6) := by
  rcases input with ⟨sample,tier,parent,units,seed⟩
  cases parent with
  | zero =>
    have first : HistoryWidthStepRun (historyWidthStepCfg (some .start) ⟨[],sample,tier,0,units,seed,0⟩)
        (historyWidthStepCfg (some (.discard false)) ⟨[],sample,tier,0,units,seed,0⟩) 1 :=
      historyWidthStepOne (by simpa only [ne_eq,not_true_eq_false,false_and,ite_false,Nat.zero_sub] using
        historyWidthStepStartTransition ⟨[],sample,tier,0,units,seed,0⟩)
    have run := historyWidthStepThen first (historyWidthStepFinish false sample tier 0 units seed 0)
    have answer : steinerUnaryForestHistoryWidthStepAnswer ⟨sample,tier,0,units,seed⟩ = [false] := by
      simp [steinerUnaryForestHistoryWidthStepAnswer,steinerForestHistoryWidthStep,steinerDyadicWidthAccept]
    rw [answer]
    apply historyWidthStepWithin run
    dsimp only [historyWidthStepCounts]
    omega
  | succ parent =>
    cases units with
    | zero =>
      have first : HistoryWidthStepRun (historyWidthStepCfg (some .start) ⟨[],sample,tier,parent+1,0,seed,0⟩)
          (historyWidthStepCfg (some (.discard false)) ⟨[],sample,tier,parent,0,seed,0⟩) 1 :=
        historyWidthStepOne (by simpa only [ne_eq,not_true_eq_false,and_false,ite_false,Nat.add_sub_cancel] using
          historyWidthStepStartTransition ⟨[],sample,tier,parent+1,0,seed,0⟩)
      have run := historyWidthStepThen first (historyWidthStepFinish false sample tier parent 0 seed 0)
      have answer : steinerUnaryForestHistoryWidthStepAnswer ⟨sample,tier,parent+1,0,seed⟩ = [false] := by
        simp [steinerUnaryForestHistoryWidthStepAnswer,steinerForestHistoryWidthStep,steinerDyadicWidthAccept,steinerDyadicCapacityWidth]
      rw [answer]
      apply historyWidthStepWithin run
      dsimp only [historyWidthStepCounts]
      omega
    | succ units =>
      let used := min parent (min tier (units+1))
      have first : HistoryWidthStepRun (historyWidthStepCfg (some .start) ⟨[],sample,tier,parent+1,units+1,seed,0⟩)
          (historyWidthStepCfg (some .takeMin) ⟨[],sample,tier,parent,units+1,seed,1⟩) 1 := by
        apply historyWidthStepOne
        have active : parent+1 ≠ 0 ∧ units+1 ≠ 0 := by omega
        have transition := historyWidthStepStartTransition ⟨[],sample,tier,parent+1,units+1,seed,0⟩
        dsimp only at transition
        rw [ite_eq_left active,ite_eq_left active] at transition
        simpa only [Nat.add_sub_cancel] using transition
      have scanned : HistoryWidthStepRun (historyWidthStepCfg (some .takeMin) ⟨[],sample,tier,parent,units+1,seed,1⟩)
          (historyWidthStepCfg (some .compareParent) ⟨[],sample,tier-used,parent-used,units+1-used,seed,1+used⟩) (used+1) :=
        historyWidthStepMinRun ⟨[],sample,tier,parent,units+1,seed,1⟩
      have compared := historyWidthStepCompareParentRun sample (tier-used) (parent-used) (units+1-used) seed (1+used)
      have run := historyWidthStepThen (historyWidthStepThen first scanned) compared
      have width : min (parent+1) (steinerDyadicCapacityWidth tier (units+1)) = used+1 := by
        simp only [steinerDyadicCapacityWidth,Nat.succ_ne_zero,ite_false,Nat.succ_min_succ,used]
      have accepted : steinerDyadicWidthAccept sample (parent+1) (used+1) seed = decide (parent-used+seed ≤ sample) := by
        have fit : used ≤ parent := min_le_left ..
        have order : (used+1 ≠ 0 ∧ seed+(parent+1) ≤ sample+(used+1)) ↔ parent-used+seed ≤ sample := by omega
        simp only [steinerDyadicWidthAccept,order]
      have answer : steinerUnaryForestHistoryWidthStepAnswer ⟨sample,tier,parent+1,units+1,seed⟩ =
          decide (parent-used+seed ≤ sample)::historyWidthTallies (1+used) := by
        simp only [steinerUnaryForestHistoryWidthStepAnswer,steinerForestHistoryWidthStep,width,accepted,Nat.one_add]
      rw [answer]
      apply historyWidthStepWithin run
      dsimp only [historyWidthStepCounts]
      have fit : used ≤ parent := min_le_left ..
      have tierLeft := Nat.sub_le tier used
      have parentLeft := Nat.sub_le parent used
      have unitsLeft := Nat.sub_le (units+1) used
      omega

/-- The next code never exceeds the supplied parent code. -/
theorem steinerUnaryForestHistoryWidthStepAnswer_length_le (input : SteinerForestHistoryWidthInput) :
    (steinerUnaryForestHistoryWidthStepAnswer input).length ≤ (encodeSteinerUnaryForestHistoryWidthStep input).length := by
  rw [historyWidthStepInputLength]
  simp only [steinerUnaryForestHistoryWidthStepAnswer,steinerForestHistoryWidthStep,List.length_cons,List.length_replicate,
    historyWidthStepCounts]
  have bound := min_le_left input.parent (steinerDyadicCapacityWidth input.tier input.unitWidth)
  omega

/-- Compute the exact next width and decision with a linear bound in the input lengths. -/
noncomputable def steinerUnaryForestHistoryWidthStepMachine_run (input : SteinerForestHistoryWidthInput) :
    let raw := encodeSteinerUnaryForestHistoryWidthStep input
    TM2OutputsInTime steinerUnaryForestHistoryWidthStepMachine raw (some (steinerUnaryForestHistoryWidthStepAnswer input))
      (3*raw.length+6) := by
  let raw := encodeSteinerUnaryForestHistoryWidthStep input
  have run := historyWidthStepThen (historyWidthStepPrepare input) (historyWidthStepCompute input)
  have initial : initList steinerUnaryForestHistoryWidthStepMachine raw =
      historyWidthStepCfg (some (.read .sample)) {raw := raw} := by
    apply congrArg (TM2.Cfg.mk (some (HistoryWidthStepLabel.read .sample)) historyWidthStepInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestHistoryWidthStepMachine raw)
    (some (haltList _ (steinerUnaryForestHistoryWidthStepAnswer input))) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change raw.length+(2*historyWidthStepCounts input+6) ≤ 3*raw.length+6
  rw [show raw.length = historyWidthStepCounts input+5 from historyWidthStepInputLength input]
  omega

noncomputable def steinerUnaryForestHistoryWidthStepMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestHistoryWidthStep id steinerUnaryForestHistoryWidthStepAnswer where
  tm := steinerUnaryForestHistoryWidthStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 6
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestHistoryWidthStepMachine_run input

end OnlineReachabilityPreservers
