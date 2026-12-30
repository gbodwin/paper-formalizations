import OnlineReachabilityPreservers.SteinerUnaryHopTargetMachine

/-! Run one initialized hop computation for each target in vertex order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopTableTarget := steinerUnaryHopTargetMachine
private abbrev HopTableSymbol := SteinerUnaryCappedRowsSymbol
private instance : Fintype HopTableTarget.Λ := HopTableTarget.ΛFin

private inductive HopTablePart where
  | matrix | target
  deriving DecidableEq

private instance : Fintype HopTablePart where
  elems := {.matrix,.target}
  complete part := by cases part <;> decide

private inductive HopTableLabel where
  | count | save | next | copy (part : HopTablePart) | restore (part : HopTablePart)
  | target (label : HopTableTarget.Λ) | collect | clearTarget | clearMatrix | finish
  deriving Fintype

private abbrev HopTableRegister := Option HopTableSymbol × HopTableTarget.σ
private abbrev HopTableProgram := StackMachineTag.Program (Fin 17) HopTableSymbol HopTableLabel HopTableRegister

private def hopTableTally : HopTableSymbol := Sum.inr (some true)
private def hopTableBound : HopTableSymbol := Sum.inl false
private def hopTableRow : HopTableSymbol := Sum.inl true
private def hopTableField : HopTableSymbol := Sum.inr none
private def hopTableTallies (n : ℕ) : List HopTableSymbol := List.replicate n hopTableTally

private def hopTableRegister (seen : Option HopTableSymbol) : HopTableRegister := (seen,HopTableTarget.initialState)
private def hopTableNext (label : HopTableLabel) : HopTableProgram := load (fun _ => hopTableRegister none) (goto fun _ => label)
private def hopTablePop (slot : Fin 17) (code : HopTableProgram) : HopTableProgram :=
  pop slot (fun _ seen => hopTableRegister seen) code
private def hopTableSeen (r : HopTableRegister) : HopTableSymbol := r.1.getD hopTableBound

private def hopTableToField : HopTableSymbol → HopTableSymbol
  | Sum.inl true => hopTableField
  | symbol => symbol

private def hopTableSlot : HopTablePart → Fin 17
  | .matrix => 15
  | .target => 14

private def hopTableTag :
    StackMachineTag HopTableSymbol HopTableSymbol HopTableTarget.Λ HopTableLabel HopTableTarget.σ HopTableRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (none,r)
  readRegister := Prod.snd
  writeLabel := .target
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopTableSlots : Fin 13 ↪ Fin 17 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) eq)

private def hopTableStart : HopTableLabel := .target HopTableTarget.main

private def hopTableTargetCode : HopTableLabel → StackMachineTag.Program (Fin 13) HopTableSymbol HopTableLabel HopTableRegister
  | .target label => hopTableTag.returningStatement .collect (HopTableTarget.m label)
  | _ => halt

private def hopTableResume : HopTablePart → HopTableProgram
  | .matrix => push 6 (fun _ => hopTableBound) (hopTableNext (.copy .target))
  | .target => hopTableNext hopTableStart

/- Slot 6 is the live input and output. Slots 13 through 16 store the
remaining count, current target, reversed input frame and reversed answer. -/
private def hopTableProgram : HopTableLabel → HopTableProgram
  | .count => hopTablePop 6 <| branch (fun r => r.1 == some hopTableTally)
      (push 13 (fun _ => hopTableTally) <| push 15 (fun _ => hopTableTally) <|
        push 16 (fun _ => hopTableTally) (hopTableNext .count))
      (push 15 (fun _ => hopTableBound) <| push 16 (fun _ => hopTableBound) (hopTableNext .save))
  | .save => hopTablePop 6 <| branch (fun r => r.1.isSome)
      (push 15 hopTableSeen (hopTableNext .save)) (hopTableNext .next)
  | .next => hopTablePop 13 <| branch (fun r => r.1.isSome)
      (hopTableNext (.copy .matrix)) (hopTableNext .clearTarget)
  | .copy part => hopTablePop (hopTableSlot part) <| branch (fun r => r.1.isSome)
      (push 0 hopTableSeen <| push 6 hopTableSeen (hopTableNext (.copy part))) (hopTableNext (.restore part))
  | .restore part => hopTablePop 0 <| branch (fun r => r.1.isSome)
      (push (hopTableSlot part) hopTableSeen (hopTableNext (.restore part))) (hopTableResume part)
  | .target label => StackIndexEmbedding.statement hopTableSlots (hopTableTargetCode (.target label))
  | .collect => hopTablePop 6 <| branch (fun r => r.1.isSome)
      (push 16 (fun r => hopTableToField (hopTableSeen r)) (hopTableNext .collect))
      (push 16 (fun _ => hopTableRow) <| push 14 (fun _ => hopTableTally) (hopTableNext .next))
  | .clearTarget => hopTablePop 14 <| branch (fun r => r.1.isSome) (hopTableNext .clearTarget) (hopTableNext .clearMatrix)
  | .clearMatrix => hopTablePop 15 <| branch (fun r => r.1.isSome) (hopTableNext .clearMatrix) (hopTableNext .finish)
  | .finish => hopTablePop 16 <| branch (fun r => r.1.isSome)
      (push 6 hopTableSeen (hopTableNext .finish)) (load (fun _ => hopTableRegister none) halt)

/-- Keep one transfer matrix and evaluate every target in increasing
order. The output uses a field for each distance and one row per target. -/
abbrev steinerUnaryHopTableMachine : FinTM2 where
  K := Fin 17
  k₀ := 6
  k₁ := 6
  Γ _ := HopTableSymbol
  Λ := HopTableLabel
  main := .count
  σ := HopTableRegister
  initialState := hopTableRegister none
  m := hopTableProgram

private def hopTableTapes (work frame count target matrix out : List HopTableSymbol) : Fin 17 → List HopTableSymbol :=
  ![work,[],[],[],[],[],frame,[],[],[],[],[],[],count,target,matrix,out]

private def hopTableCfg (label : Option HopTableLabel) (work frame count target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.Cfg := ⟨label,hopTableRegister none,hopTableTapes work frame count target matrix out⟩

private theorem hopTableUpdate0 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 0 word =
      hopTableTapes word frame count target matrix out := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private theorem hopTableUpdate6 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 6 word =
      hopTableTapes work word count target matrix out := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private theorem hopTableUpdate13 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 13 word =
      hopTableTapes work frame word target matrix out := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private theorem hopTableUpdate14 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 14 word =
      hopTableTapes work frame count word matrix out := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private theorem hopTableUpdate15 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 15 word =
      hopTableTapes work frame count target word out := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private theorem hopTableUpdate16 (work frame count target matrix out word : List HopTableSymbol) :
    Function.update (hopTableTapes work frame count target matrix out) 16 word =
      hopTableTapes work frame count target matrix word := by
  funext i
  fin_cases i <;> simp [hopTableTapes,Function.update]

private abbrev HopTableRun (a b : steinerUnaryHopTableMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryHopTableMachine.step a (some b) time

private def hopTableOne {a b : steinerUnaryHopTableMachine.Cfg}
    (move : steinerUnaryHopTableMachine.step a = some b) : HopTableRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hopTableThen {a b c : steinerUnaryHopTableMachine.Cfg} {x y : ℕ}
    (first : HopTableRun a b x) (second : HopTableRun b c y) : HopTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def hopTableRelax {a b : steinerUnaryHopTableMachine.Cfg} {x y : ℕ}
    (run : HopTableRun a b x) (bound : x ≤ y) : HopTableRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem hopTableReplicate_push (n : ℕ) (word : List HopTableSymbol) :
    hopTableTallies n++hopTableTally::word = hopTableTallies (n+1)++word := by
  simp only [hopTableTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem hopTableCount_push (word count matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .count) [] (hopTableTally::word) count [] matrix out) =
      some (hopTableCfg (some .count) [] word (hopTableTally::count) [] (hopTableTally::matrix) (hopTableTally::out)) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate6,hopTableUpdate13,hopTableUpdate15,hopTableUpdate16]
  rfl

private theorem hopTableCount_end (word count matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .count) [] (hopTableBound::word) count [] matrix out) =
      some (hopTableCfg (some .save) [] word count [] (hopTableBound::matrix) (hopTableBound::out)) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate6,hopTableUpdate15,hopTableUpdate16]
  rfl

private def hopTableCount (n : ℕ) (word count matrix out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .count) [] (hopTableTallies n++hopTableBound::word) count [] matrix out)
      (hopTableCfg (some .save) [] word (hopTableTallies n++count) [] (hopTableBound::(hopTableTallies n++matrix))
        (hopTableBound::(hopTableTallies n++out))) (n+1) := by
  induction n generalizing count matrix out with
  | zero => exact hopTableOne (hopTableCount_end word count matrix out)
  | succ n ih =>
    have run := hopTableThen (hopTableOne (hopTableCount_push _ count matrix out))
      (ih (hopTableTally::count) (hopTableTally::matrix) (hopTableTally::out))
    rw [hopTableReplicate_push,hopTableReplicate_push,hopTableReplicate_push] at run
    exact hopTableRelax run (by omega)

private theorem hopTableSave_push (symbol : HopTableSymbol) (word count matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .save) [] (symbol::word) count [] matrix out) =
      some (hopTableCfg (some .save) [] word count [] (symbol::matrix) out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableSeen,hopTableUpdate6,hopTableUpdate15]
  rfl

private theorem hopTableSave_end (count matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .save) [] [] count [] matrix out) =
      some (hopTableCfg (some .next) [] [] count [] matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate6]
  rfl

private def hopTableSave (word count matrix out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .save) [] word count [] matrix out)
      (hopTableCfg (some .next) [] [] count [] (word.reverse++matrix) out) (word.length+1) := by
  induction word generalizing matrix with
  | nil => exact hopTableOne (hopTableSave_end count matrix out)
  | cons symbol word ih =>
    have run := hopTableThen (hopTableOne (hopTableSave_push symbol word count matrix out)) (ih (symbol::matrix))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem hopTableNext_push (count target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .next) [] [] (hopTableTally::count) target matrix out) =
      some (hopTableCfg (some (.copy .matrix)) [] [] count target matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate13]
  rfl

private theorem hopTableNext_end (target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .next) [] [] [] target matrix out) =
      some (hopTableCfg (some .clearTarget) [] [] [] target matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate13]
  rfl

private def hopTablePartCfg (part : HopTablePart) (label : HopTableLabel)
    (work frame count source other out : List HopTableSymbol) : steinerUnaryHopTableMachine.Cfg :=
  match part with
  | .matrix => hopTableCfg (some label) work frame count other source out
  | .target => hopTableCfg (some label) work frame count source other out

private def hopTableReturn : HopTablePart → HopTableLabel
  | .matrix => .copy .target
  | .target => hopTableStart

private def hopTableRestoredFrame : HopTablePart → List HopTableSymbol → List HopTableSymbol
  | .matrix, frame => hopTableBound::frame
  | .target, frame => frame

private theorem hopTableCopy_push (part : HopTablePart) (symbol : HopTableSymbol) (w f c source other out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTablePartCfg part (.copy part) w f c (symbol::source) other out) =
      some (hopTablePartCfg part (.copy part) (symbol::w) (symbol::f) c source other out) := by
  cases part <;> simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTablePartCfg,hopTableCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopTableProgram,hopTableSlot,hopTablePop,hopTableSeen,hopTableNext,hopTableUpdate0,
    hopTableUpdate6,hopTableUpdate14,hopTableUpdate15] <;> rfl

private theorem hopTableCopy_end (part : HopTablePart) (w f c other out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTablePartCfg part (.copy part) w f c [] other out) =
      some (hopTablePartCfg part (.restore part) w f c [] other out) := by
  cases part <;> simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTablePartCfg,hopTableCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopTableProgram,hopTableSlot,hopTablePop,hopTableNext,hopTableUpdate14,hopTableUpdate15] <;> rfl

private def hopTableCopy (part : HopTablePart) (source work frame count other out : List HopTableSymbol) :
    HopTableRun (hopTablePartCfg part (.copy part) work frame count source other out)
      (hopTablePartCfg part (.restore part) (source.reverse++work) (source.reverse++frame) count [] other out)
      (source.length+1) := by
  induction source generalizing work frame with
  | nil => exact hopTableOne (hopTableCopy_end part work frame count other out)
  | cons symbol source ih =>
    have run := hopTableThen (hopTableOne (hopTableCopy_push part symbol work frame count source other out))
      (ih (symbol::work) (symbol::frame))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem hopTableRestore_push (part : HopTablePart) (symbol : HopTableSymbol)
    (w f c source other out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTablePartCfg part (.restore part) (symbol::w) f c source other out) =
      some (hopTablePartCfg part (.restore part) w f c (symbol::source) other out) := by
  cases part <;> simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTablePartCfg,hopTableCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopTableProgram,hopTableSlot,hopTablePop,hopTableSeen,hopTableNext,hopTableUpdate0,
    hopTableUpdate14,hopTableUpdate15] <;> rfl

private theorem hopTableRestore_end (part : HopTablePart) (f c source other out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTablePartCfg part (.restore part) [] f c source other out) =
      some (hopTablePartCfg part (hopTableReturn part) [] (hopTableRestoredFrame part f) c source other out) := by
  cases part <;> simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTablePartCfg,hopTableCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopTableProgram,hopTablePop,hopTableResume,hopTableNext,hopTableUpdate0,hopTableUpdate6] <;> rfl

private def hopTableRestore (part : HopTablePart) (work frame count source other out : List HopTableSymbol) :
    HopTableRun (hopTablePartCfg part (.restore part) work frame count source other out)
      (hopTablePartCfg part (hopTableReturn part) [] (hopTableRestoredFrame part frame) count (work.reverse++source) other out)
      (work.length+1) := by
  induction work generalizing source with
  | nil => exact hopTableOne (hopTableRestore_end part frame count source other out)
  | cons symbol work ih =>
    have run := hopTableThen (hopTableOne (hopTableRestore_push part symbol work frame count source other out)) (ih (symbol::source))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def hopTableFetch (part : HopTablePart) (base frame count other out : List HopTableSymbol) :
    HopTableRun (hopTablePartCfg part (.copy part) [] frame count base.reverse other out)
      (hopTablePartCfg part (hopTableReturn part) [] (hopTableRestoredFrame part (base++frame)) count base.reverse other out)
      (2*base.length+2) := by
  have copy := hopTableCopy part base.reverse [] frame count other out
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at copy
  have restore := hopTableRestore part base (base++frame) count [] other out
  rw [List.append_nil] at restore
  exact hopTableRelax (hopTableThen copy restore) (by omega)

private noncomputable def hopTableHosted (count target matrix out : List HopTableSymbol) (c : HopTableTarget.Cfg) :
    steinerUnaryHopTableMachine.Cfg :=
  StackIndexEmbedding.configuration hopTableSlots (hopTableTapes [] [] count target matrix out)
    (hopTableTag.returningConfiguration .collect c)

private theorem hopTableHosted_step (count target matrix out : List HopTableSymbol)
    {a b : HopTableTarget.Cfg} (move : HopTableTarget.step a = some b) :
    steinerUnaryHopTableMachine.step (hopTableHosted count target matrix out a) =
      some (hopTableHosted count target matrix out b) := by
  have tagged := hopTableTag.step_embedded_return HopTableLabel.collect
    (base := HopTableTarget.m) (host := hopTableTargetCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on hopTableSlots (base := hopTableTargetCode)
    (hopTableTapes [] [] count target matrix out) (hopTableTag.returningConfiguration .collect a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem hopTableHosted_tapes (count target matrix out word : List HopTableSymbol) (c : HopTableTarget.Cfg)
    (shape : c.stk = fun i => if i = 6 then word else []) :
    (hopTableHosted count target matrix out c).stk = hopTableTapes [] word count target matrix out := by
  funext i
  by_cases present : ∃ j, hopTableSlots j = i
  · obtain ⟨j,rfl⟩ := present
    change StackIndexEmbedding.tapesAt hopTableSlots (fun k => (c.stk k).map id)
      (hopTableTapes [] [] count target matrix out) (hopTableSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases j <;> rfl
  · have other : ∀ j, hopTableSlots j ≠ i := fun j same => present ⟨j,same⟩
    change StackIndexEmbedding.tapesAt hopTableSlots (fun k => (c.stk k).map id)
      (hopTableTapes [] [] count target matrix out) i = _
    rw [StackIndexEmbedding.tapesAt_extra hopTableSlots _ _ other]
    have beyond : i ≠ 6 := fun same => other 6 same.symm
    have updated := congrFun (hopTableUpdate6 [] [] count target matrix out word) i
    rw [Function.update_of_ne beyond] at updated
    exact updated

private theorem hopTableHosted_init (count target matrix out word : List HopTableSymbol) :
    hopTableHosted count target matrix out (initList HopTableTarget word) =
      hopTableCfg (some hopTableStart) [] word count target matrix out := by
  apply congrArg (fun tapes : Fin 17 → List HopTableSymbol =>
    (⟨some hopTableStart,hopTableRegister none,tapes⟩ : steinerUnaryHopTableMachine.Cfg))
  exact hopTableHosted_tapes count target matrix out word _ (by funext i; fin_cases i <;> rfl)

private theorem hopTableHosted_halt (count target matrix out word : List HopTableSymbol) :
    hopTableHosted count target matrix out (haltList HopTableTarget word) =
      hopTableCfg (some .collect) [] word count target matrix out := by
  apply congrArg (fun tapes : Fin 17 → List HopTableSymbol =>
    (⟨some .collect,hopTableRegister none,tapes⟩ : steinerUnaryHopTableMachine.Cfg))
  exact hopTableHosted_tapes count target matrix out word _ (by funext i; fin_cases i <;> rfl)

private def hopTableColumn {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) : List ℕ :=
  List.ofFn fun source => hops G source target

private noncomputable def hopTableTargetRun {n : ℕ} (G : Arcs (Fin n)) (target : Fin n)
    (count index matrix out : List HopTableSymbol) :
    let input := encodeSteinerUnaryHopTargetRequest G target
    let output := encodeSteinerUnaryCappedRowTallies (hopTableColumn G target)
    HopTableRun (hopTableCfg (some hopTableStart) [] input count index matrix out)
      (hopTableCfg (some .collect) [] output count index matrix out) (steinerUnaryHopTargetTime input.length) := by
  let run := steinerUnaryHopTargetMachine_run G target
  have moved := iterate_map_some (hopTableHosted count index matrix out)
    (fun move => hopTableHosted_step count index matrix out move) run.steps run.evals_in_steps
  rw [hopTableHosted_init,hopTableHosted_halt] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private theorem hopTableCollect_push (symbol : HopTableSymbol) (word count target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .collect) [] (symbol::word) count target matrix out) =
      some (hopTableCfg (some .collect) [] word count target matrix (hopTableToField symbol::out)) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableSeen,hopTableUpdate6,hopTableUpdate16]
  rfl

private theorem hopTableCollect_end (count target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .collect) [] [] count target matrix out) =
      some (hopTableCfg (some .next) [] [] count (hopTableTally::target) matrix (hopTableRow::out)) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate6,hopTableUpdate14,hopTableUpdate16]
  rfl

private def hopTableCollect (word count target matrix out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .collect) [] word count target matrix out)
      (hopTableCfg (some .next) [] [] count (hopTableTally::target) matrix
        (((word.map hopTableToField)++[hopTableRow]).reverse++out)) (word.length+1) := by
  induction word generalizing out with
  | nil => exact hopTableOne (hopTableCollect_end count target matrix out)
  | cons symbol word ih =>
    have run := hopTableThen (hopTableOne (hopTableCollect_push symbol word count target matrix out))
      (ih (hopTableToField symbol::out))
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons,Nat.add_assoc,Nat.add_left_comm] using run

private theorem hopTableCollectWord (values : List ℕ) :
    (encodeSteinerUnaryCappedRowTallies values).map hopTableToField = encodeSteinerUnaryRoundPriorVector values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    change ((hopTableTallies value++[hopTableRow])++encodeSteinerUnaryCappedRowTallies values).map hopTableToField =
      (hopTableTallies value++[hopTableField])++encodeSteinerUnaryRoundPriorVector values
    simp only [List.map_append,hopTableTallies,List.map_replicate,List.map_singleton,ih,
      hopTableToField,hopTableTally,hopTableRow]

/-- One vertex count and the ordered transfer-code rows. -/
def encodeSteinerUnaryHopTableInput {n : ℕ} (G : Arcs (Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++encodeSteinerUnaryHopTargetCodeRows G

private def hopTableRows {n : ℕ} (G : Arcs (Fin n)) (targets : List (Fin n)) : List HopTableSymbol :=
  encodeSteinerUnaryRoundDistances (targets.map (hopTableColumn G))

/-- A count followed by exact hop rows in target-then-source order. -/
def steinerUnaryHopTableAnswer {n : ℕ} (G : Arcs (Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++hopTableRows G (List.finRange n)

theorem steinerUnaryHopTableAnswer_columns {n : ℕ} (G : Arcs (Fin n)) :
    steinerUnaryHopTableAnswer G =
      encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances
        (List.ofFn fun target => List.ofFn fun source => hops G source target) := by
  simp only [steinerUnaryHopTableAnswer,hopTableRows,hopTableColumn,List.finRange,List.map_ofFn,Function.comp_def]

private theorem hopTableColumn_size {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    (encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)).length ≤ n*(n+2) := by
  let vector := Vector.ofFn fun source => hops G source target
  have fits (source : Fin n) : vector[source.val] ≤ n+1 := by
    simpa only [vector,Vector.getElem_ofFn,Fintype.card_fin] using steinerHops_le_cap G source target
  have size := encodeSteinerUnaryRoundPriorVector_length_le vector fits
  simpa only [vector,Vector.toList_ofFn,hopTableColumn] using size

private theorem hopTableRows_size {n : ℕ} (G : Arcs (Fin n)) (targets : List (Fin n)) :
    (hopTableRows G targets).length ≤ (n*(n+2)+1)*targets.length := by
  induction targets with
  | nil => exact le_rfl
  | cons target targets ih =>
    change ((encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)++[hopTableRow])++
      hopTableRows G targets).length ≤ (n*(n+2)+1)*(targets.length+1)
    simp only [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one]
    have first := hopTableColumn_size G target
    simp only [Nat.mul_add] at first ih
    omega

private theorem hopTableTargetTime_mono : Monotone steinerUnaryHopTargetTime := by
  intro x y le
  simp only [steinerUnaryHopTargetTime,steinerUnaryHopRoundLoopTime_eq]
  gcongr

private theorem hopTableTargetRequest_eq {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    encodeSteinerUnaryHopTargetRequest G target =
      hopTableTallies target.val++hopTableBound::encodeSteinerUnaryHopTableInput G := by
  simp only [encodeSteinerUnaryHopTargetRequest,encodeSteinerUnaryHopTargetFrame,encodeSteinerUnaryHopTableInput,
    encodeSteinerUnaryRoundCap,hopTableTallies,hopTableTally,hopTableBound,List.append_assoc,List.cons_append,
    List.nil_append]

private noncomputable def hopTableCycle {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (count out : List HopTableSymbol) :
    let saved := encodeSteinerUnaryHopTableInput G
    let col := encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)
    let N := (encodeSteinerUnaryHopTargetRequest G target).length
    HopTableRun (hopTableCfg (some .next) [] [] (hopTableTally::count) (hopTableTallies target.val) saved.reverse out)
      (hopTableCfg (some .next) [] [] count (hopTableTallies (target.val+1)) saved.reverse
        ((col++[hopTableRow]).reverse++out)) (2*saved.length+2*target.val+steinerUnaryHopTargetTime N+col.length+6) := by
  let saved := encodeSteinerUnaryHopTableInput G
  let index := hopTableTallies target.val
  let col := encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)
  have start := hopTableOne (hopTableNext_push count index saved.reverse out)
  have fetch := hopTableFetch .matrix saved [] count index out
  simp only [hopTablePartCfg,hopTableReturn,hopTableRestoredFrame,List.append_nil] at fetch
  have rev : index.reverse = index := by simp [index,hopTableTallies]
  have targetFetch := hopTableFetch .target index (hopTableBound::saved) count saved.reverse out
  simp only [hopTablePartCfg,hopTableReturn,hopTableRestoredFrame,rev] at targetFetch
  rw [← hopTableTargetRequest_eq] at targetFetch
  have evaluate := hopTableTargetRun G target count index saved.reverse out
  have collect := hopTableCollect (encodeSteinerUnaryCappedRowTallies (hopTableColumn G target)) count index saved.reverse out
  have colEq := hopTableCollectWord (hopTableColumn G target)
  have size := congrArg List.length colEq
  rw [List.length_map] at size
  rw [colEq,size] at collect
  have run := hopTableThen (hopTableThen (hopTableThen (hopTableThen start fetch) targetFetch) evaluate) collect
  refine hopTableRelax run ?_
  simp only [index,hopTableTallies,List.length_replicate,saved]
  omega

private def hopTableCycleBudget (X : ℕ) : ℕ :=
  X^2+6*X+steinerUnaryHopTargetTime (2*X)+6

private theorem hopTableInput_count {n : ℕ} (G : Arcs (Fin n)) :
    n ≤ (encodeSteinerUnaryHopTableInput G).length := by
  simp only [encodeSteinerUnaryHopTableInput,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,List.length_singleton]
  omega

private noncomputable def hopTableRunRows {n : ℕ} (G : Arcs (Fin n)) (index : ℕ) (targets : List (Fin n))
    (ordered : targets.map Fin.val = List.range' index targets.length) (out : List HopTableSymbol) :
    let saved := encodeSteinerUnaryHopTableInput G
    HopTableRun (hopTableCfg (some .next) [] [] (hopTableTallies targets.length) (hopTableTallies index) saved.reverse out)
      (hopTableCfg (some .clearTarget) [] [] [] (hopTableTallies (index+targets.length)) saved.reverse
        ((hopTableRows G targets).reverse++out)) (targets.length*hopTableCycleBudget saved.length+1) := by
  let saved := encodeSteinerUnaryHopTableInput G
  let X := saved.length
  have width : n ≤ X := hopTableInput_count G
  induction targets generalizing index out with
  | nil =>
    simpa only [hopTableRows,List.map_nil,encodeSteinerUnaryRoundDistances,List.flatMap_nil,List.reverse_nil,List.nil_append,
      List.length_nil,Nat.add_zero,Nat.zero_mul,Nat.zero_add,hopTableTallies,List.replicate_zero] using
      hopTableOne (hopTableNext_end (hopTableTallies index) saved.reverse out)
  | cons target targets ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ordered
    let word := encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)++[hopTableRow]
    have first := hopTableCycle G target (hopTableTallies targets.length) out
    have rest := ih (index+1) ordered.2 (word.reverse++out)
    rw [ordered.1] at first
    have run := hopTableThen first rest
    have lastIndex : index+1+targets.length = index+(target::targets).length := by simp; omega
    rw [lastIndex] at run
    change HopTableRun _ (hopTableCfg (some .clearTarget) [] [] [] _ saved.reverse
      ((word++hopTableRows G targets).reverse++out)) _
    rw [List.reverse_append,List.append_assoc]
    refine hopTableRelax run ?_
    have targetLt := target.isLt
    have requestSize : (encodeSteinerUnaryHopTargetRequest G target).length ≤ 2*X := by
      rw [hopTableTargetRequest_eq,List.length_append,List.length_cons,hopTableTallies,List.length_replicate]
      change target.val+(X+1) ≤ 2*X
      omega
    have cost := hopTableTargetTime_mono requestSize
    have outputSize := hopTableColumn_size G target
    have multiply := Nat.mul_le_mul width (show n+2 ≤ X+2 by omega)
    have bound : n*(n+2) ≤ X^2+2*X := multiply.trans (by ring_nf; rfl)
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ ≤ targets.length*hopTableCycleBudget X+hopTableCycleBudget X+1
    have paid : 2*X+2*index+steinerUnaryHopTargetTime (encodeSteinerUnaryHopTargetRequest G target).length+
        (encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)).length+6 ≤ hopTableCycleBudget X := by
      unfold hopTableCycleBudget
      omega
    change 2*X+2*index+steinerUnaryHopTargetTime (encodeSteinerUnaryHopTargetRequest G target).length+
      (encodeSteinerUnaryRoundPriorVector (hopTableColumn G target)).length+6+
      (targets.length*hopTableCycleBudget X+1) ≤ _
    omega

private theorem hopTableClearTarget_push (symbol : HopTableSymbol) (target matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .clearTarget) [] [] [] (symbol::target) matrix out) =
      some (hopTableCfg (some .clearTarget) [] [] [] target matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate14]
  rfl

private theorem hopTableClearTarget_end (matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .clearTarget) [] [] [] [] matrix out) =
      some (hopTableCfg (some .clearMatrix) [] [] [] [] matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate14]
  rfl

private def hopTableClearTarget (target matrix out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .clearTarget) [] [] [] target matrix out)
      (hopTableCfg (some .clearMatrix) [] [] [] [] matrix out) (target.length+1) := by
  induction target with
  | nil => exact hopTableOne (hopTableClearTarget_end matrix out)
  | cons symbol target ih =>
    refine hopTableRelax (hopTableThen (hopTableOne (hopTableClearTarget_push symbol target matrix out)) ih) ?_
    simp only [List.length_cons]
    omega

private theorem hopTableClearMatrix_push (symbol : HopTableSymbol) (matrix out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .clearMatrix) [] [] [] [] (symbol::matrix) out) =
      some (hopTableCfg (some .clearMatrix) [] [] [] [] matrix out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate15]
  rfl

private theorem hopTableClearMatrix_end (out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .clearMatrix) [] [] [] [] [] out) =
      some (hopTableCfg (some .finish) [] [] [] [] [] out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableUpdate15]
  rfl

private def hopTableClearMatrix (matrix out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .clearMatrix) [] [] [] [] matrix out)
      (hopTableCfg (some .finish) [] [] [] [] [] out) (matrix.length+1) := by
  induction matrix with
  | nil => exact hopTableOne (hopTableClearMatrix_end out)
  | cons symbol matrix ih =>
    refine hopTableRelax (hopTableThen (hopTableOne (hopTableClearMatrix_push symbol matrix out)) ih) ?_
    simp only [List.length_cons]
    omega

private theorem hopTableFinish_push (symbol : HopTableSymbol) (word out : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .finish) [] word [] [] [] (symbol::out)) =
      some (hopTableCfg (some .finish) [] (symbol::word) [] [] [] out) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableNext,hopTableSeen,hopTableUpdate6,hopTableUpdate16]
  rfl

private theorem hopTableFinish_end (word : List HopTableSymbol) :
    steinerUnaryHopTableMachine.step (hopTableCfg (some .finish) [] word [] [] [] []) =
      some (hopTableCfg none [] word [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopTableMachine,hopTableCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopTableProgram,hopTablePop,hopTableUpdate16]
  rfl

private def hopTableFinish (word out : List HopTableSymbol) :
    HopTableRun (hopTableCfg (some .finish) [] word [] [] [] out)
      (hopTableCfg none [] (out.reverse++word) [] [] [] []) (out.length+1) := by
  induction out generalizing word with
  | nil => exact hopTableOne (hopTableFinish_end word)
  | cons symbol out ih =>
    have run := hopTableThen (hopTableOne (hopTableFinish_push symbol word out)) (ih (symbol::word))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem hopTable_init (word : List HopTableSymbol) :
    initList steinerUnaryHopTableMachine word = hopTableCfg (some .count) [] word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 17 → List HopTableSymbol =>
    (⟨some .count,hopTableRegister none,tapes⟩ : steinerUnaryHopTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopTable_halt (word : List HopTableSymbol) :
    haltList steinerUnaryHopTableMachine word = hopTableCfg none [] word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 17 → List HopTableSymbol =>
    (⟨none,hopTableRegister none,tapes⟩ : steinerUnaryHopTableMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopTableTargets_order (n : ℕ) :
    (List.finRange n).map Fin.val = List.range' 0 n := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getElem_range']

private def hopTableSetup {n : ℕ} (G : Arcs (Fin n)) :
    let input := encodeSteinerUnaryHopTableInput G
    HopTableRun (initList steinerUnaryHopTableMachine input)
      (hopTableCfg (some .next) [] [] (hopTableTallies n) [] input.reverse (encodeSteinerUnaryRoundCap n).reverse)
      (input.length+1) := by
  let matrix := encodeSteinerUnaryHopTargetCodeRows G
  let pref := encodeSteinerUnaryRoundCap n
  have begin := hopTableCount n matrix [] [] []
  simp only [List.append_nil] at begin
  have prefRev : hopTableBound::hopTableTallies n = pref.reverse := by
    simp [pref,encodeSteinerUnaryRoundCap,hopTableBound,hopTableTallies,hopTableTally]
  rw [prefRev] at begin
  have save := hopTableSave matrix (hopTableTallies n) pref.reverse pref.reverse
  have start := hopTableThen begin save
  rw [← List.reverse_append] at start
  have prefixMatch : pref++matrix = hopTableTallies n++hopTableBound::matrix := by
    simp only [pref,encodeSteinerUnaryRoundCap,hopTableTallies,hopTableTally,hopTableBound,List.append_assoc,List.singleton_append]
  dsimp only
  rw [hopTable_init]
  change HopTableRun (hopTableCfg (some .count) [] (pref++matrix) [] [] [] [])
    (hopTableCfg (some .next) [] [] (hopTableTallies n) [] (pref++matrix).reverse pref.reverse) ((pref++matrix).length+1)
  refine hopTableRelax (by rwa [← prefixMatch] at start) ?_
  simp only [pref,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,List.length_singleton]
  omega

/-- The exact framed table fits in a cubic function of its code input. -/
theorem steinerUnaryHopTableAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) :
    let X := (encodeSteinerUnaryHopTableInput G).length
    (steinerUnaryHopTableAnswer G).length ≤ X^3+2*X^2+2*X+1 := by
  let X := (encodeSteinerUnaryHopTableInput G).length
  have width : n ≤ X := hopTableInput_count G
  have prior := Nat.mul_le_mul width (show n+2 ≤ X+2 by omega)
  have count := Nat.mul_le_mul (Nat.add_le_add_right prior 1) width
  have length := hopTableRows_size G (List.finRange n)
  rw [List.length_finRange] at length
  have expression : (X*(X+2)+1)*X = X^3+2*X^2+X := by ring
  rw [expression] at count
  change (encodeSteinerUnaryRoundCap n++hopTableRows G (List.finRange n)).length ≤ _
  simp only [List.length_append,encodeSteinerUnaryRoundCap,List.length_replicate,List.length_singleton]
  change n+1+(hopTableRows G (List.finRange n)).length ≤ X^3+2*X^2+2*X+1
  omega

/-- A uniform transition bound for the entire ordered table. -/
def steinerUnaryHopTableTime (X : ℕ) : ℕ :=
  X*hopTableCycleBudget X+X^3+2*X^2+5*X+10

theorem steinerUnaryHopTableTime_monotone : Monotone steinerUnaryHopTableTime := by
  intro x y le
  simp only [steinerUnaryHopTableTime,hopTableCycleBudget,steinerUnaryHopTargetTime,steinerUnaryHopRoundLoopTime_eq]
  gcongr

/-- The full exact hop table is computed natively from the supplied
code rows and vertex count. This includes the empty table. -/
noncomputable def steinerUnaryHopTableMachine_run {n : ℕ} (G : Arcs (Fin n)) :
    let input := encodeSteinerUnaryHopTableInput G
    TM2OutputsInTime steinerUnaryHopTableMachine input (some (steinerUnaryHopTableAnswer G))
      (steinerUnaryHopTableTime input.length) := by
  let input := encodeSteinerUnaryHopTableInput G
  let answer := steinerUnaryHopTableAnswer G
  let count := encodeSteinerUnaryRoundCap n
  let X := input.length
  have start := hopTableSetup G
  have loop := hopTableRunRows G 0 (List.finRange n) (by simpa only [List.length_finRange] using hopTableTargets_order n) count.reverse
  rw [List.length_finRange,Nat.zero_add,← List.reverse_append] at loop
  have firstClear := hopTableClearTarget (hopTableTallies n) input.reverse answer.reverse
  rw [hopTableTallies,List.length_replicate] at firstClear
  have secondClear := hopTableClearMatrix input.reverse answer.reverse
  rw [List.length_reverse] at secondClear
  have finish := hopTableFinish [] answer.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at finish
  have run := hopTableThen (hopTableThen (hopTableThen (hopTableThen start loop) firstClear) secondClear) finish
  change HopTableRun (initList steinerUnaryHopTableMachine input) (haltList steinerUnaryHopTableMachine answer) _
  rw [hopTable_halt]
  refine hopTableRelax run ?_
  have width : n ≤ X := hopTableInput_count G
  have steps := Nat.mul_le_mul_right (hopTableCycleBudget X) width
  have size : answer.length ≤ X^3+2*X^2+2*X+1 := steinerUnaryHopTableAnswer_length_le G
  change (X+1)+(n*hopTableCycleBudget X+1)+(n+1)+(X+1)+(answer.length+1) ≤
    X*hopTableCycleBudget X+X^3+2*X^2+5*X+10
  omega

/-- The full encoded table has a native transition polynomial. -/
noncomputable def steinerUnaryHopTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, Arcs (Fin n) => encodeSteinerUnaryHopTableInput request.2)
      id (fun request => steinerUnaryHopTableAnswer request.2) where
  tm := steinerUnaryHopTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let A := Polynomial.C 2*X
    let P := A^2+Polynomial.C 5*A+Polynomial.C 4
    let T := Polynomial.C 5*A^2+Polynomial.C 20*A+Polynomial.C 20+
      (Polynomial.C 240*P^5+Polynomial.C 240*P^4+Polynomial.C 256*P^3+
        Polynomial.C 108*P^2+Polynomial.C 21*P+Polynomial.C 5)
    X*(X^2+Polynomial.C 6*X+T+Polynomial.C 6)+X^3+Polynomial.C 2*X^2+Polynomial.C 5*X+Polynomial.C 10
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_pow,steinerUnaryHopTableTime,hopTableCycleBudget,steinerUnaryHopTargetTime,
      steinerUnaryHopRoundLoopTime_eq] using steinerUnaryHopTableMachine_run request.2

/-- The certificate evaluates to the uniform transition bound. -/
theorem steinerUnaryHopTableTime_eval (X : ℕ) :
    steinerUnaryHopTableMachine_polytime.time.eval X = steinerUnaryHopTableTime X := by
  simp only [steinerUnaryHopTableMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,steinerUnaryHopTableTime,hopTableCycleBudget,steinerUnaryHopTargetTime,
    steinerUnaryHopRoundLoopTime_eq]

end OnlineReachabilityPreservers
