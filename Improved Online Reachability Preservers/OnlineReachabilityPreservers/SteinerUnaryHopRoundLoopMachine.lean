import OnlineReachabilityPreservers.SteinerUnaryHopRoundMachine
import OnlineReachabilityPreservers.SteinerUnaryRoundPriorArchiveMachine

/-! Reuse one stored transfer matrix across all native hop rounds at a fixed target. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopLoopSymbol := SteinerUnaryCappedRowsSymbol
private abbrev HopLoopRoundLabel := steinerUnaryHopRoundMachine.Λ
private abbrev HopLoopArchiveLabel := steinerUnaryRoundPriorArchiveMachine.Λ
private instance : Fintype HopLoopRoundLabel := steinerUnaryHopRoundMachine.ΛFin
private instance : Fintype HopLoopArchiveLabel := steinerUnaryRoundPriorArchiveMachine.ΛFin

private inductive HopLoopPart where
  | cap | matrix
  deriving DecidableEq

private instance : Fintype HopLoopPart where
  elems := {.cap,.matrix}
  complete part := by cases part <;> decide

private inductive HopLoopLabel where
  | count | cap | savePrior | distances | next
  | copy (part : HopLoopPart) | restore (part : HopLoopPart) | loadPrior
  | round (label : HopLoopRoundLabel) | archive (label : HopLoopArchiveLabel)
  | finishPrior | clear (part : HopLoopPart)
  deriving Fintype

private abbrev HopLoopRegister := Option HopLoopSymbol ×
  steinerUnaryHopRoundMachine.σ × steinerUnaryRoundPriorArchiveMachine.σ
private abbrev HopLoopProgram := StackMachineTag.Program (Fin 13) HopLoopSymbol HopLoopLabel HopLoopRegister

private def hopLoopRegister (symbol : Option HopLoopSymbol) : HopLoopRegister :=
  (symbol,steinerUnaryHopRoundMachine.initialState,steinerUnaryRoundPriorArchiveMachine.initialState)

private def hopLoopTally : HopLoopSymbol := .inr (some true)
private def hopLoopBound : HopLoopSymbol := .inl false

private def hopLoopPartSlot : HopLoopPart → Fin 13
  | .cap => 10
  | .matrix => 11

private def hopLoopRoundTag :
    StackMachineTag HopLoopSymbol HopLoopSymbol HopLoopRoundLabel HopLoopLabel
      steinerUnaryHopRoundMachine.σ HopLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,steinerUnaryRoundPriorArchiveMachine.initialState)
  readRegister r := r.2.1
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopLoopArchiveTag :
    StackMachineTag HopLoopSymbol HopLoopSymbol HopLoopArchiveLabel HopLoopLabel
      steinerUnaryRoundPriorArchiveMachine.σ HopLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,steinerUnaryHopRoundMachine.initialState,r)
  readRegister r := r.2.2
  writeLabel := .archive
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopLoopRoundSlots : Fin 9 ↪ Fin 13 where
  toFun j := ⟨j.val,j.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) h)

private def hopLoopArchiveSlots : Fin 2 ↪ Fin 13 where
  toFun := ![6,12]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def hopLoopArchiveStart : HopLoopLabel := .archive steinerUnaryRoundPriorArchiveMachine.main
private def hopLoopRoundStart : HopLoopLabel := .round steinerUnaryHopRoundMachine.main

private def hopLoopRoundCode : HopLoopLabel → StackMachineTag.Program (Fin 9) HopLoopSymbol HopLoopLabel HopLoopRegister
  | .round label => hopLoopRoundTag.returningStatement hopLoopArchiveStart (steinerUnaryHopRoundMachine.m label)
  | _ => halt

private def hopLoopArchiveCode : HopLoopLabel → StackMachineTag.Program (Fin 2) HopLoopSymbol HopLoopLabel HopLoopRegister
  | .archive label => hopLoopArchiveTag.returningStatement .next (steinerUnaryRoundPriorArchiveMachine.m label)
  | _ => halt

private def hopLoopContinue (label : HopLoopLabel) : HopLoopProgram :=
  load (fun _ => hopLoopRegister none) (goto fun _ => label)

private def hopLoopStop : HopLoopProgram := load (fun _ => hopLoopRegister none) halt

private def hopLoopRead (slot : Fin 13) (code : HopLoopProgram) : HopLoopProgram :=
  pop slot (fun _ symbol => hopLoopRegister symbol) code

private def hopLoopSeen (r : HopLoopRegister) : HopLoopSymbol := r.1.getD hopLoopBound

/- The round occupies slots 0 through 8. Between calls slot 0 is a
copy buffer. Slots 9 through 12 store the remaining rounds and the
reversed cap, code matrix, and previous column. -/
private def hopLoopProgram : HopLoopLabel → HopLoopProgram
  | .count => hopLoopRead 6 <| branch (fun r => r.1 == some hopLoopTally)
      (push 9 (fun _ => hopLoopTally) (hopLoopContinue .count))
      (hopLoopContinue .cap)
  | .cap => hopLoopRead 6 <| branch (fun r => r.1 == some hopLoopTally)
      (push 10 (fun _ => hopLoopTally) (hopLoopContinue .cap))
      (push 10 (fun _ => hopLoopBound) (hopLoopContinue .savePrior))
  | .savePrior => hopLoopRead 6 <| branch (fun r => r.1 == some hopLoopBound)
      (hopLoopContinue .distances) (push 12 hopLoopSeen (hopLoopContinue .savePrior))
  | .distances => hopLoopRead 6 <| branch (fun r => r.1.isSome)
      (push 11 hopLoopSeen (hopLoopContinue .distances))
      (hopLoopContinue .next)
  | .next => hopLoopRead 9 <| branch (fun r => r.1.isSome)
      (hopLoopContinue (.copy .matrix))
      (hopLoopContinue .finishPrior)
  | .copy part => hopLoopRead (hopLoopPartSlot part) <| branch (fun r => r.1.isSome)
      (push 0 hopLoopSeen <| push 6 hopLoopSeen (hopLoopContinue (.copy part)))
      (hopLoopContinue (.restore part))
  | .restore part => hopLoopRead 0 <| branch (fun r => r.1.isSome)
      (push (hopLoopPartSlot part) hopLoopSeen (hopLoopContinue (.restore part)))
      (match part with
       | .cap => hopLoopContinue hopLoopRoundStart
       | .matrix => push 6 (fun _ => hopLoopBound) (hopLoopContinue .loadPrior))
  | .loadPrior => hopLoopRead 12 <| branch (fun r => r.1.isSome)
      (push 6 hopLoopSeen (hopLoopContinue .loadPrior))
      (hopLoopContinue (.copy .cap))
  | .round label => StackIndexEmbedding.statement hopLoopRoundSlots (hopLoopRoundCode (.round label))
  | .archive label => StackIndexEmbedding.statement hopLoopArchiveSlots (hopLoopArchiveCode (.archive label))
  | .finishPrior => hopLoopRead 12 <| branch (fun r => r.1.isSome)
      (push 6 (fun r => steinerUnaryRoundPriorToRow (hopLoopSeen r)) (hopLoopContinue .finishPrior))
      (hopLoopContinue (.clear .cap))
  | .clear part => hopLoopRead (hopLoopPartSlot part) <| branch (fun r => r.1.isSome)
      (hopLoopContinue (.clear part))
      (match part with
       | .cap => hopLoopContinue (.clear .matrix)
       | .matrix => hopLoopStop)

/-- One code matrix and one cap support all the rounds at a fixed
target. The supplied previous column is replaced after each round. -/
abbrev steinerUnaryHopRoundLoopMachine : FinTM2 where
  K := Fin 13
  k₀ := 6
  k₁ := 6
  Γ _ := HopLoopSymbol
  Λ := HopLoopLabel
  main := .count
  σ := HopLoopRegister
  initialState := hopLoopRegister none
  m := hopLoopProgram

private def hopLoopTapes (work frame ticks cap matrix prior : List HopLoopSymbol) : Fin 13 → List HopLoopSymbol :=
  ![work,[],[],[],[],[],frame,[],[],ticks,cap,matrix,prior]

private def hopLoopCfg (label : Option HopLoopLabel) (work frame ticks cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.Cfg :=
  ⟨label,hopLoopRegister none,hopLoopTapes work frame ticks cap matrix prior⟩

private theorem hopLoopUpdate0 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 0 word =
      hopLoopTapes word frame ticks cap matrix prior := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private theorem hopLoopUpdate6 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 6 word =
      hopLoopTapes work word ticks cap matrix prior := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private theorem hopLoopUpdate9 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 9 word =
      hopLoopTapes work frame word cap matrix prior := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private theorem hopLoopUpdate10 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 10 word =
      hopLoopTapes work frame ticks word matrix prior := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private theorem hopLoopUpdate11 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 11 word =
      hopLoopTapes work frame ticks cap word prior := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private theorem hopLoopUpdate12 (work frame ticks cap matrix prior word : List HopLoopSymbol) :
    Function.update (hopLoopTapes work frame ticks cap matrix prior) 12 word =
      hopLoopTapes work frame ticks cap matrix word := by
  funext i
  fin_cases i <;> simp [hopLoopTapes,Function.update]

private abbrev HopLoopRun (before after : steinerUnaryHopRoundLoopMachine.Cfg) (bound : ℕ) :=
  EvalsToInTime steinerUnaryHopRoundLoopMachine.step before (some after) bound

private def hopLoopOne {before after : steinerUnaryHopRoundLoopMachine.Cfg}
    (step : steinerUnaryHopRoundLoopMachine.step before = some after) : HopLoopRun before after 1 where
  steps := 1
  steps_le_m := le_rfl
  evals_in_steps := step

private def hopLoopThen {a b c : steinerUnaryHopRoundLoopMachine.Cfg} {x y : ℕ}
    (left : HopLoopRun a b x) (right : HopLoopRun b c y) : HopLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private def hopLoopRelax {a b : steinerUnaryHopRoundLoopMachine.Cfg} {x y : ℕ}
    (run : HopLoopRun a b x) (le : x ≤ y) : HopLoopRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans le⟩

private theorem hopLoopReadCount_push (word remaining : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .count) [] (hopLoopTally::word) remaining [] [] []) =
      some (hopLoopCfg (some .count) [] word (hopLoopTally::remaining) [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopUpdate9,hopLoopContinue]
  rfl

private theorem hopLoopReadCount_end (word remaining : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .count) [] (hopLoopBound::word) remaining [] [] []) =
      some (hopLoopCfg (some .cap) [] word remaining [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopContinue]
  rfl

private theorem hopLoopReplicate_push (n : ℕ) (symbol : HopLoopSymbol) (word : List HopLoopSymbol) :
    List.replicate n symbol++symbol::word = List.replicate (n+1) symbol++word := by
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

private def hopLoopReadCount (h : ℕ) (word remaining : List HopLoopSymbol) :
    HopLoopRun (hopLoopCfg (some .count) [] (List.replicate h hopLoopTally++hopLoopBound::word) remaining [] [] [])
      (hopLoopCfg (some .cap) [] word (List.replicate h hopLoopTally++remaining) [] [] []) (h+1) := by
  induction h generalizing remaining with
  | zero => exact hopLoopOne (hopLoopReadCount_end word remaining)
  | succ h ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopReadCount_push _ remaining)) (ih (hopLoopTally::remaining))
    rw [hopLoopReplicate_push] at run
    exact hopLoopRelax run (by omega)

private theorem hopLoopReadCap_push (word ticks cap : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .cap) [] (hopLoopTally::word) ticks cap [] []) =
      some (hopLoopCfg (some .cap) [] word ticks (hopLoopTally::cap) [] []) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopUpdate10,hopLoopContinue]
  rfl

private theorem hopLoopReadCap_end (word ticks cap : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .cap) [] (hopLoopBound::word) ticks cap [] []) =
      some (hopLoopCfg (some .savePrior) [] word ticks (hopLoopBound::cap) [] []) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopUpdate10,hopLoopContinue]
  rfl

private def hopLoopReadCap (cap : ℕ) (word ticks archived : List HopLoopSymbol) :
    HopLoopRun (hopLoopCfg (some .cap) [] (List.replicate cap hopLoopTally++hopLoopBound::word) ticks archived [] [])
      (hopLoopCfg (some .savePrior) [] word ticks (hopLoopBound::(List.replicate cap hopLoopTally++archived)) [] [])
      (cap+1) := by
  induction cap generalizing archived with
  | zero => exact hopLoopOne (hopLoopReadCap_end word ticks archived)
  | succ cap ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopReadCap_push _ ticks archived)) (ih (hopLoopTally::archived))
    rw [hopLoopReplicate_push] at run
    exact hopLoopRelax run (by omega)

private theorem hopLoopSavePrior_push (symbol : HopLoopSymbol) (legal : symbol ≠ hopLoopBound)
    (word ticks cap prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .savePrior) [] (symbol::word) ticks cap [] prior) =
      some (hopLoopCfg (some .savePrior) [] word ticks cap [] (symbol::prior)) := by
  have check : ((some symbol : Option HopLoopSymbol) == some hopLoopBound) = false := by
    rcases symbol with b | b
    · cases b
      · exact (legal rfl).elim
      · rfl
    · rfl
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopSeen,hopLoopUpdate6,hopLoopUpdate12,hopLoopContinue]
  change some (bif some symbol == some hopLoopBound then hopLoopCfg (some .distances) [] word ticks cap [] prior
    else hopLoopCfg (some .savePrior) [] word ticks cap [] (symbol::prior)) = _
  rw [check]
  rfl

private theorem hopLoopSavePrior_end (word ticks cap prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .savePrior) [] (hopLoopBound::word) ticks cap [] prior) =
      some (hopLoopCfg (some .distances) [] word ticks cap [] prior) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopContinue]
  rfl

private def hopLoopSavePrior (word rest ticks cap prior : List HopLoopSymbol) (legal : hopLoopBound ∉ word) :
    HopLoopRun (hopLoopCfg (some .savePrior) [] (word++hopLoopBound::rest) ticks cap [] prior)
      (hopLoopCfg (some .distances) [] rest ticks cap [] (word.reverse++prior)) (word.length+1) := by
  induction word generalizing prior with
  | nil => exact hopLoopOne (hopLoopSavePrior_end _ _ _ _)
  | cons symbol word ih =>
    rw [List.mem_cons,not_or] at legal
    have run := hopLoopThen (hopLoopOne (hopLoopSavePrior_push symbol (Ne.symm legal.1) _ _ _ _))
      (ih (symbol::prior) legal.2)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_assoc,Nat.add_left_comm] using run

private theorem hopLoopReadMatrix_push (symbol : HopLoopSymbol) (word ticks cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .distances) [] (symbol::word) ticks cap matrix prior) =
      some (hopLoopCfg (some .distances) [] word ticks cap (symbol::matrix) prior) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopUpdate11,hopLoopContinue,hopLoopSeen]
  rfl

private theorem hopLoopReadMatrix_end (ticks cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .distances) [] [] ticks cap matrix prior) =
      some (hopLoopCfg (some .next) [] [] ticks cap matrix prior) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate6,hopLoopContinue,hopLoopRegister]
  rfl

private def hopLoopReadMatrix (word ticks cap matrix prior : List HopLoopSymbol) :
    HopLoopRun (hopLoopCfg (some .distances) [] word ticks cap matrix prior)
      (hopLoopCfg (some .next) [] [] ticks cap (word.reverse++matrix) prior) (word.length+1) := by
  induction word generalizing matrix with
  | nil => exact hopLoopOne (hopLoopReadMatrix_end ticks cap matrix prior)
  | cons symbol word ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopReadMatrix_push symbol word ticks cap matrix prior))
      (ih (symbol::matrix))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem hopLoopNext_more (remaining cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .next) [] [] (hopLoopTally::remaining) cap matrix prior) =
      some (hopLoopCfg (some (.copy .matrix)) [] [] remaining cap matrix prior) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate9,hopLoopContinue]
  rfl

private theorem hopLoopNext_done (cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some .next) [] [] [] cap matrix prior) =
      some (hopLoopCfg (some .finishPrior) [] [] [] cap matrix prior) := by
  simp only [FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopLoopProgram,hopLoopRead,hopLoopUpdate9,hopLoopContinue]
  rfl

private def hopLoopPartCfg (label : Option HopLoopLabel) (part : HopLoopPart)
    (work frame ticks source other prior : List HopLoopSymbol) : steinerUnaryHopRoundLoopMachine.Cfg :=
  match part with
  | .cap => hopLoopCfg label work frame ticks source other prior
  | .matrix => hopLoopCfg label work frame ticks other source prior

private theorem hopLoopCopy_push (part : HopLoopPart) (symbol : HopLoopSymbol)
    (work frame ticks source other prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.copy part)) part work frame ticks
      (symbol::source) other prior) =
      some (hopLoopPartCfg (some (.copy part)) part (symbol::work) (symbol::frame) ticks source other prior) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate10,hopLoopUpdate11,hopLoopUpdate0,
    hopLoopUpdate6,hopLoopContinue,hopLoopSeen] <;> rfl

private theorem hopLoopCopy_end (part : HopLoopPart) (work frame ticks other prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.copy part)) part work frame ticks [] other prior) =
      some (hopLoopPartCfg (some (.restore part)) part work frame ticks [] other prior) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate10,hopLoopUpdate11,hopLoopContinue] <;> rfl

private def hopLoopCopyPart (part : HopLoopPart) (source work frame ticks other prior : List HopLoopSymbol) :
    HopLoopRun (hopLoopPartCfg (some (.copy part)) part work frame ticks source other prior)
      (hopLoopPartCfg (some (.restore part)) part (source.reverse++work) (source.reverse++frame) ticks [] other prior)
      (source.length+1) := by
  induction source generalizing work frame with
  | nil => exact hopLoopOne (hopLoopCopy_end part work frame ticks other prior)
  | cons symbol source ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopCopy_push part symbol work frame ticks source other prior))
      (ih (symbol::work) (symbol::frame))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def hopLoopRestoreLabel : HopLoopPart → HopLoopLabel
  | .cap => hopLoopRoundStart
  | .matrix => .loadPrior

private def hopLoopRestoredFrame (part : HopLoopPart) (frame : List HopLoopSymbol) : List HopLoopSymbol :=
  match part with
  | .cap => frame
  | .matrix => hopLoopBound::frame

private theorem hopLoopRestore_push (part : HopLoopPart) (symbol : HopLoopSymbol)
    (work frame ticks source other prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.restore part)) part (symbol::work) frame ticks
      source other prior) =
      some (hopLoopPartCfg (some (.restore part)) part work frame ticks (symbol::source) other prior) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate10,hopLoopUpdate11,hopLoopUpdate0,
    hopLoopContinue,hopLoopSeen] <;> rfl

private theorem hopLoopRestore_end (part : HopLoopPart) (frame ticks source other prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.restore part)) part [] frame ticks source other prior) =
      some (hopLoopPartCfg (some (hopLoopRestoreLabel part)) part [] (hopLoopRestoredFrame part frame)
        ticks source other prior) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate0,hopLoopUpdate6,hopLoopContinue,
    hopLoopRestoreLabel,hopLoopRestoredFrame] <;> rfl

private def hopLoopRestore (part : HopLoopPart) (work frame ticks source other prior : List HopLoopSymbol) :
    HopLoopRun (hopLoopPartCfg (some (.restore part)) part work frame ticks source other prior)
      (hopLoopPartCfg (some (hopLoopRestoreLabel part)) part [] (hopLoopRestoredFrame part frame) ticks
        (work.reverse++source) other prior) (work.length+1) := by
  induction work generalizing source with
  | nil => exact hopLoopOne (hopLoopRestore_end part frame ticks source other prior)
  | cons symbol work ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopRestore_push part symbol work frame ticks source other prior))
      (ih (symbol::source))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def hopLoopFetch (part : HopLoopPart) (base frame ticks other prior : List HopLoopSymbol) :
    HopLoopRun (hopLoopPartCfg (some (.copy part)) part [] frame ticks base.reverse other prior)
      (hopLoopPartCfg (some (hopLoopRestoreLabel part)) part [] (hopLoopRestoredFrame part (base++frame)) ticks
        base.reverse other prior) (2*base.length+2) := by
  have copy := hopLoopCopyPart part base.reverse [] frame ticks other prior
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at copy
  have restore := hopLoopRestore part base (base++frame) ticks [] other prior
  rw [List.append_nil] at restore
  exact hopLoopRelax (hopLoopThen copy restore) (by omega)

private def hopLoopPriorLabel (finish : Bool) : HopLoopLabel :=
  if finish then .finishPrior else .loadPrior

private def hopLoopPriorReturn (finish : Bool) : HopLoopLabel :=
  if finish then .clear .cap else .copy .cap

private def hopLoopPriorSymbol (finish : Bool) (symbol : HopLoopSymbol) : HopLoopSymbol :=
  if finish then steinerUnaryRoundPriorToRow symbol else symbol

private theorem hopLoopPrior_push (finish : Bool) (symbol : HopLoopSymbol)
    (frame ticks cap matrix prior : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some (hopLoopPriorLabel finish)) [] frame ticks cap matrix
      (symbol::prior)) =
      some (hopLoopCfg (some (hopLoopPriorLabel finish)) [] (hopLoopPriorSymbol finish symbol::frame)
        ticks cap matrix prior) := by
  cases finish <;> simp only [hopLoopPriorLabel,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopUpdate12,hopLoopUpdate6,hopLoopContinue,hopLoopSeen,hopLoopPriorSymbol,
    Bool.false_eq_true,ite_false,ite_true] <;> rfl

private theorem hopLoopPrior_end (finish : Bool) (frame ticks cap matrix : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopCfg (some (hopLoopPriorLabel finish)) [] frame ticks cap matrix []) =
      some (hopLoopCfg (some (hopLoopPriorReturn finish)) [] frame ticks cap matrix []) := by
  cases finish <;> simp only [hopLoopPriorLabel,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopUpdate12,hopLoopContinue,hopLoopPriorReturn,
    Bool.false_eq_true,ite_false,ite_true] <;> rfl

private def hopLoopPrior (finish : Bool) (prior frame ticks cap matrix : List HopLoopSymbol) :
    HopLoopRun (hopLoopCfg (some (hopLoopPriorLabel finish)) [] frame ticks cap matrix prior)
      (hopLoopCfg (some (hopLoopPriorReturn finish)) [] ((prior.map (hopLoopPriorSymbol finish)).reverse++frame)
        ticks cap matrix []) (prior.length+1) := by
  induction prior generalizing frame with
  | nil => exact hopLoopOne (hopLoopPrior_end finish frame ticks cap matrix)
  | cons symbol prior ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopPrior_push finish symbol frame ticks cap matrix prior))
      (ih (hopLoopPriorSymbol finish symbol::frame))
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_left_comm] using run

private def hopLoopClearReturn : HopLoopPart → Option HopLoopLabel
  | .cap => some (.clear .matrix)
  | .matrix => none

private theorem hopLoopClear_pop (part : HopLoopPart) (symbol : HopLoopSymbol) (frame source other : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.clear part)) part [] frame [] (symbol::source) other []) =
      some (hopLoopPartCfg (some (.clear part)) part [] frame [] source other []) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate10,hopLoopUpdate11,hopLoopContinue] <;> rfl

private theorem hopLoopClear_end (part : HopLoopPart) (frame other : List HopLoopSymbol) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopPartCfg (some (.clear part)) part [] frame [] [] other []) =
      some (hopLoopPartCfg (hopLoopClearReturn part) part [] frame [] [] other []) := by
  cases part <;> simp only [hopLoopPartCfg,FinTM2.step,steinerUnaryHopRoundLoopMachine,hopLoopCfg,Turing.TM2.step,
    Turing.TM2.stepAux,hopLoopProgram,hopLoopRead,hopLoopPartSlot,hopLoopUpdate10,hopLoopUpdate11,hopLoopContinue,hopLoopStop,
    hopLoopClearReturn] <;> rfl

private def hopLoopClear (part : HopLoopPart) (source frame other : List HopLoopSymbol) :
    HopLoopRun (hopLoopPartCfg (some (.clear part)) part [] frame [] source other [])
      (hopLoopPartCfg (hopLoopClearReturn part) part [] frame [] [] other []) (source.length+1) := by
  induction source with
  | nil => exact hopLoopOne (hopLoopClear_end part frame other)
  | cons symbol source ih =>
    have run := hopLoopThen (hopLoopOne (hopLoopClear_pop part symbol frame source other)) ih
    simpa only [List.length_cons,Nat.add_left_comm] using run

private theorem hopLoopHostedTapes {k : ℕ} (slots : Fin k ↪ Fin 13)
    (active : Fin k → List HopLoopSymbol) (extra expected : Fin 13 → List HopLoopSymbol)
    (live : ∀ i, active i = expected (slots i)) (passive : ∀ i, (∀ j, slots j ≠ i) → extra i = expected i) :
    StackIndexEmbedding.tapesAt slots active extra = expected := by
  classical
  funext i
  by_cases found : ∃ j, slots j = i
  · obtain ⟨j,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    exact live j
  · have outside (j) : slots j ≠ i := fun equal => found ⟨j,equal⟩
    rw [StackIndexEmbedding.tapesAt_extra slots _ _ outside]
    exact passive i outside

private noncomputable def hopLoopRoundHosted (ticks cap matrix : List HopLoopSymbol)
    (c : steinerUnaryHopRoundMachine.Cfg) : steinerUnaryHopRoundLoopMachine.Cfg :=
  StackIndexEmbedding.configuration hopLoopRoundSlots (hopLoopTapes [] [] ticks cap matrix [])
    (hopLoopRoundTag.returningConfiguration hopLoopArchiveStart c)

private theorem hopLoopRoundHosted_step (ticks cap matrix : List HopLoopSymbol)
    {c after : steinerUnaryHopRoundMachine.Cfg} (move : steinerUnaryHopRoundMachine.step c = some after) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopRoundHosted ticks cap matrix c) =
      some (hopLoopRoundHosted ticks cap matrix after) := by
  have tagged := hopLoopRoundTag.step_embedded_return hopLoopArchiveStart
    (base := steinerUnaryHopRoundMachine.m) (host := hopLoopRoundCode) (fun _ => rfl) move
  have hosted := StackIndexEmbedding.step_on hopLoopRoundSlots (base := hopLoopRoundCode)
    (hopLoopTapes [] [] ticks cap matrix []) (hopLoopRoundTag.returningConfiguration hopLoopArchiveStart c)
  rw [tagged] at hosted
  rcases c with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact hosted

private theorem hopLoopRoundHosted_tapes (ticks cap matrix word : List HopLoopSymbol)
    (c : steinerUnaryHopRoundMachine.Cfg) (tapes : c.stk = ![[],[],[],[],[],[],word,[],[]]) :
    (hopLoopRoundHosted ticks cap matrix c).stk = hopLoopTapes [] word ticks cap matrix [] := by
  change StackIndexEmbedding.tapesAt hopLoopRoundSlots (fun i => (c.stk i).map id)
    (hopLoopTapes [] [] ticks cap matrix []) = _
  apply hopLoopHostedTapes
  · intro i
    rw [List.map_id,tapes]
    fin_cases i <;> rfl
  · intro i outside
    have other : i ≠ 6 := fun equal => outside 6 equal.symm
    have same := congrFun (hopLoopUpdate6 [] [] ticks cap matrix [] word) i
    rw [Function.update_of_ne other] at same
    exact same

private theorem hopLoopRoundHosted_init (ticks cap matrix word : List HopLoopSymbol) :
    hopLoopRoundHosted ticks cap matrix (initList steinerUnaryHopRoundMachine word) =
      hopLoopCfg (some hopLoopRoundStart) [] word ticks cap matrix [] := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨some hopLoopRoundStart,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  apply hopLoopRoundHosted_tapes
  funext i
  fin_cases i <;> rfl

private theorem hopLoopRoundHosted_halt (ticks cap matrix word : List HopLoopSymbol) :
    hopLoopRoundHosted ticks cap matrix (haltList steinerUnaryHopRoundMachine word) =
      hopLoopCfg (some hopLoopArchiveStart) [] word ticks cap matrix [] := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨some hopLoopArchiveStart,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  apply hopLoopRoundHosted_tapes
  funext i
  fin_cases i <;> rfl

private def hopLoopRoundCost (X : ℕ) : ℕ :=
  let C := X^2+X
  15*C^2+45*C+4*X^2+7*X+11

private theorem hopLoopRoundCost_mono : Monotone hopLoopRoundCost := by
  intro x y le
  have sq : x^2 ≤ y^2 := Nat.pow_le_pow_left le 2
  have both : x^2+x ≤ y^2+y := by omega
  have fourth := Nat.pow_le_pow_left both 2
  change 15*(x^2+x)^2+45*(x^2+x)+4*x^2+7*x+11 ≤ 15*(y^2+y)^2+45*(y^2+y)+4*y^2+7*y+11
  omega

private noncomputable def hopLoopRoundRun {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past : ℕ)
    (ticks cap matrix : List HopLoopSymbol) :
    let input := encodeSteinerUnaryDistanceRound (steinerHopTransferRoundRequest G past target)
    let output := encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => steinerDistanceHopRounds G (past+1) (source,target))
    HopLoopRun (hopLoopCfg (some hopLoopRoundStart) [] input ticks cap matrix [])
      (hopLoopCfg (some hopLoopArchiveStart) [] output ticks cap matrix []) (hopLoopRoundCost input.length) := by
  let run := steinerUnaryHopRoundMachine_hopRound G past target
  have hosted := iterate_map_some (hopLoopRoundHosted ticks cap matrix)
    (fun move => hopLoopRoundHosted_step ticks cap matrix move) run.steps run.evals_in_steps
  rw [hopLoopRoundHosted_init,hopLoopRoundHosted_halt] at hosted
  exact ⟨⟨run.steps,hosted⟩,run.steps_le_m⟩

private noncomputable def hopLoopArchiveHosted (ticks cap matrix : List HopLoopSymbol)
    (c : steinerUnaryRoundPriorArchiveMachine.Cfg) : steinerUnaryHopRoundLoopMachine.Cfg :=
  StackIndexEmbedding.configuration hopLoopArchiveSlots (hopLoopTapes [] [] ticks cap matrix [])
    (hopLoopArchiveTag.returningConfiguration .next c)

private theorem hopLoopArchiveHosted_step (ticks cap matrix : List HopLoopSymbol)
    {c after : steinerUnaryRoundPriorArchiveMachine.Cfg}
    (move : steinerUnaryRoundPriorArchiveMachine.step c = some after) :
    steinerUnaryHopRoundLoopMachine.step (hopLoopArchiveHosted ticks cap matrix c) =
      some (hopLoopArchiveHosted ticks cap matrix after) := by
  have tagged := hopLoopArchiveTag.step_embedded_return HopLoopLabel.next
    (base := steinerUnaryRoundPriorArchiveMachine.m) (host := hopLoopArchiveCode) (fun _ => rfl) move
  have hosted := StackIndexEmbedding.step_on hopLoopArchiveSlots (base := hopLoopArchiveCode)
    (hopLoopTapes [] [] ticks cap matrix []) (hopLoopArchiveTag.returningConfiguration .next c)
  rw [tagged] at hosted
  rcases c with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact hosted

private theorem hopLoopArchiveHosted_tapes (ticks cap matrix word prior : List HopLoopSymbol)
    (c : steinerUnaryRoundPriorArchiveMachine.Cfg) (tapes : c.stk = ![word,prior]) :
    (hopLoopArchiveHosted ticks cap matrix c).stk = hopLoopTapes [] word ticks cap matrix prior := by
  change StackIndexEmbedding.tapesAt hopLoopArchiveSlots (fun i => (c.stk i).map id)
    (hopLoopTapes [] [] ticks cap matrix []) = _
  apply hopLoopHostedTapes
  · intro i
    rw [List.map_id,tapes]
    fin_cases i <;> rfl
  · intro i outside
    have other6 : i ≠ 6 := fun equal => outside 0 equal.symm
    have other12 : i ≠ 12 := fun equal => outside 1 equal.symm
    have same5 := congrFun (hopLoopUpdate6 [] [] ticks cap matrix [] word) i
    have same10 := congrFun (hopLoopUpdate12 [] word ticks cap matrix [] prior) i
    rw [Function.update_of_ne other6] at same5
    rw [Function.update_of_ne other12] at same10
    exact same5.trans same10

private theorem hopLoopArchiveHosted_init (ticks cap matrix word : List HopLoopSymbol) :
    hopLoopArchiveHosted ticks cap matrix (initList steinerUnaryRoundPriorArchiveMachine word) =
      hopLoopCfg (some hopLoopArchiveStart) [] word ticks cap matrix [] := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨some hopLoopArchiveStart,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  apply hopLoopArchiveHosted_tapes
  funext i
  fin_cases i <;> rfl

private theorem hopLoopArchiveHosted_halt (ticks cap matrix prior : List HopLoopSymbol) :
    hopLoopArchiveHosted ticks cap matrix (haltList steinerUnaryRoundPriorArchiveMachine prior) =
      hopLoopCfg (some .next) [] [] ticks cap matrix prior := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨some .next,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  apply hopLoopArchiveHosted_tapes
  funext i
  fin_cases i <;> rfl

private noncomputable def hopLoopArchiveRun (ticks cap matrix : List HopLoopSymbol) (values : List ℕ) :
    let input := encodeSteinerUnaryCappedRowTallies values
    let prior := encodeSteinerUnaryRoundPriorVector values
    HopLoopRun (hopLoopCfg (some hopLoopArchiveStart) [] input ticks cap matrix [])
      (hopLoopCfg (some .next) [] [] ticks cap matrix prior.reverse) (prior.length+1) := by
  let run := steinerUnaryRoundPriorArchiveMachine_run values
  have hosted := iterate_map_some (hopLoopArchiveHosted ticks cap matrix)
    (fun move => hopLoopArchiveHosted_step ticks cap matrix move) run.steps run.evals_in_steps
  rw [hopLoopArchiveHosted_init,hopLoopArchiveHosted_halt] at hosted
  have same := congrArg List.length (encodeSteinerUnaryRoundPriorVector_map_toRows values)
  rw [List.length_map] at same
  refine ⟨⟨run.steps,hosted⟩,?_⟩
  change run.steps ≤ (encodeSteinerUnaryRoundPriorVector values).length+1
  rw [same]
  exact run.steps_le_m

private def hopLoopCodeFrame {n : ℕ} (G : Arcs (Fin n)) : List HopLoopSymbol :=
  encodeSteinerUnaryRoundDistances (List.ofFn fun source => List.ofFn fun next => steinerHopTransferCode G (source,next))

private def hopLoopPriorFrame {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (depth : ℕ) : List HopLoopSymbol :=
  encodeSteinerUnaryRoundPriorVector (List.ofFn fun source => steinerDistanceHopRounds G depth (source,target))

private theorem hopLoopRound_components {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past : ℕ) :
    encodeSteinerUnaryDistanceRound (steinerHopTransferRoundRequest G past target) =
      encodeSteinerUnaryRoundCap (n+1)++hopLoopPriorFrame G target past++hopLoopBound::hopLoopCodeFrame G := by
  rw [encodeSteinerUnaryDistanceRound_components]
  simp only [steinerHopTransferRoundRequest,hopLoopPriorFrame,hopLoopCodeFrame,hopLoopBound,
    List.map_ofFn,Function.comp_def,Vector.toList_ofFn]

private theorem hopLoopInput_roundLength {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past : ℕ) :
    (encodeSteinerUnaryDistanceRound (steinerHopTransferRoundRequest G past target)).length =
      (encodeSteinerUnaryRoundCap (n+1)).length+(hopLoopPriorFrame G target past).length+1+(hopLoopCodeFrame G).length := by
  rw [hopLoopRound_components]
  simp only [List.length_append,List.length_cons]
  omega

private noncomputable def hopLoopCycle {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past : ℕ)
    (remaining : List HopLoopSymbol) :
    let cap := encodeSteinerUnaryRoundCap (n+1)
    let matrix := hopLoopCodeFrame G
    let prior := hopLoopPriorFrame G target past
    let next := hopLoopPriorFrame G target (past+1)
    let X := cap.length+prior.length+1+matrix.length
    HopLoopRun (hopLoopCfg (some .next) [] [] (hopLoopTally::remaining) cap.reverse matrix.reverse prior.reverse)
      (hopLoopCfg (some .next) [] [] remaining cap.reverse matrix.reverse next.reverse)
      (2*matrix.length+2*cap.length+prior.length+next.length+hopLoopRoundCost X+7) := by
  let cap := encodeSteinerUnaryRoundCap (n+1)
  let matrix := hopLoopCodeFrame G
  let prior := hopLoopPriorFrame G target past
  let next := hopLoopPriorFrame G target (past+1)
  have start := hopLoopOne (hopLoopNext_more remaining cap.reverse matrix.reverse prior.reverse)
  have matrixRun := hopLoopFetch .matrix matrix [] remaining cap.reverse prior.reverse
  simp only [hopLoopPartCfg,hopLoopRestoreLabel,hopLoopRestoredFrame,List.append_nil] at matrixRun
  have priorRun := hopLoopPrior false prior.reverse (hopLoopBound::matrix) remaining cap.reverse matrix.reverse
  have identity : hopLoopPriorSymbol false = id := rfl
  simp only [hopLoopPriorLabel,hopLoopPriorReturn,Bool.false_eq_true,ite_false,identity,List.map_id_fun,id_eq,
    List.reverse_reverse,List.length_reverse] at priorRun
  have capRun := hopLoopFetch .cap cap (prior++hopLoopBound::matrix) remaining matrix.reverse []
  simp only [hopLoopPartCfg,hopLoopRestoreLabel,hopLoopRestoredFrame] at capRun
  have round := hopLoopRoundRun G target past remaining cap.reverse matrix.reverse
  dsimp only at round
  rw [hopLoopInput_roundLength,hopLoopRound_components,List.append_assoc] at round
  have nextRun := hopLoopArchiveRun remaining cap.reverse matrix.reverse (List.ofFn fun source => steinerDistanceHopRounds G (past+1) (source,target))
  have run := hopLoopThen (hopLoopThen (hopLoopThen (hopLoopThen (hopLoopThen start matrixRun) priorRun) capRun) round) nextRun
  exact hopLoopRelax run (by dsimp only [cap,matrix,prior,next,hopLoopPriorFrame]; omega)

private noncomputable def hopLoopFinish (cap matrix : List HopLoopSymbol) (values : List ℕ) :
    let prior := encodeSteinerUnaryRoundPriorVector values
    let output := encodeSteinerUnaryCappedRowTallies values
    HopLoopRun (hopLoopCfg (some .next) [] [] [] cap.reverse matrix.reverse prior.reverse)
      (hopLoopCfg none [] output [] [] [] []) (prior.length+cap.length+matrix.length+4) := by
  let prior := encodeSteinerUnaryRoundPriorVector values
  let output := encodeSteinerUnaryCappedRowTallies values
  have start := hopLoopOne (hopLoopNext_done cap.reverse matrix.reverse prior.reverse)
  have restore := hopLoopPrior true prior.reverse [] [] cap.reverse matrix.reverse
  have mapper : hopLoopPriorSymbol true = steinerUnaryRoundPriorToRow := rfl
  simp only [hopLoopPriorLabel,hopLoopPriorReturn,mapper,ite_true,List.map_reverse,List.reverse_reverse,
    List.length_reverse,List.append_nil] at restore
  have same : prior.map steinerUnaryRoundPriorToRow = output := encodeSteinerUnaryRoundPriorVector_map_toRows values
  rw [same] at restore
  have clearCap := hopLoopClear .cap cap.reverse output matrix.reverse
  have clearMatrix := hopLoopClear .matrix matrix.reverse output []
  simp only [hopLoopPartCfg,hopLoopClearReturn,List.length_reverse] at clearCap clearMatrix
  refine hopLoopRelax (hopLoopThen (hopLoopThen (hopLoopThen start restore) clearCap) clearMatrix) ?_
  change _ ≤ prior.length+cap.length+matrix.length+4
  omega

/-- The unary round count precedes one compact code matrix and the
supplied exact hop column at the selected starting depth. -/
def encodeSteinerUnaryHopRoundLoop {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past rounds : ℕ) :
    List SteinerUnaryCappedRowsSymbol :=
  List.replicate rounds hopLoopTally++hopLoopBound::encodeSteinerUnaryDistanceRound (steinerHopTransferRoundRequest G past target)

private theorem hopLoopInput_length {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past rounds : ℕ) :
    (encodeSteinerUnaryHopRoundLoop G target past rounds).length =
      rounds+1+(encodeSteinerUnaryRoundCap (n+1)).length+(hopLoopPriorFrame G target past).length+1+(hopLoopCodeFrame G).length := by
  rw [encodeSteinerUnaryHopRoundLoop,List.length_append,List.length_replicate,List.length_cons,hopLoopInput_roundLength]
  omega

private theorem hopLoopCap_length (n : ℕ) : (encodeSteinerUnaryRoundCap (n+1)).length = n+2 := by
  simp [encodeSteinerUnaryRoundCap,Nat.add_assoc]

private theorem hopLoopPrior_legal {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (depth : ℕ) :
    hopLoopBound ∉ hopLoopPriorFrame G target depth := by
  simp [hopLoopPriorFrame,encodeSteinerUnaryRoundPriorVector,hopLoopBound,List.mem_flatMap,List.mem_replicate]

private theorem hopLoopInit (word : List HopLoopSymbol) :
    initList steinerUnaryHopRoundLoopMachine word = hopLoopCfg (some .count) [] word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨some .count,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopLoopHalt (word : List HopLoopSymbol) :
    haltList steinerUnaryHopRoundLoopMachine word = hopLoopCfg none [] word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List HopLoopSymbol =>
    (⟨none,hopLoopRegister none,tapes⟩ : steinerUnaryHopRoundLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def hopLoopSetup {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past rounds : ℕ) :
    let input := encodeSteinerUnaryHopRoundLoop G target past rounds
    let cap := encodeSteinerUnaryRoundCap (n+1)
    let matrix := hopLoopCodeFrame G
    let prior := hopLoopPriorFrame G target past
    HopLoopRun (initList steinerUnaryHopRoundLoopMachine input)
      (hopLoopCfg (some .next) [] [] (List.replicate rounds hopLoopTally) cap.reverse matrix.reverse prior.reverse)
      (input.length+1) := by
  let cap := encodeSteinerUnaryRoundCap (n+1)
  let matrix := hopLoopCodeFrame G
  let prior := hopLoopPriorFrame G target past
  let ticks := List.replicate rounds hopLoopTally
  have roundFrame : encodeSteinerUnaryDistanceRound (steinerHopTransferRoundRequest G past target) =
      List.replicate (n+1) hopLoopTally++hopLoopBound::(prior++hopLoopBound::matrix) := by
    rw [hopLoopRound_components]
    simp only [encodeSteinerUnaryRoundCap,hopLoopBound,hopLoopTally,List.append_assoc,List.cons_append,List.nil_append,
      prior,matrix]
  have loadCount := hopLoopReadCount rounds
    (List.replicate (n+1) hopLoopTally++hopLoopBound::(prior++hopLoopBound::matrix)) []
  rw [List.append_nil] at loadCount
  have loadCap := hopLoopReadCap (n+1) (prior++hopLoopBound::matrix) ticks []
  have capOrder : hopLoopBound::(List.replicate (n+1) hopLoopTally++[]) = cap.reverse := by
    simp [cap,encodeSteinerUnaryRoundCap,hopLoopBound,hopLoopTally]
  rw [capOrder] at loadCap
  have loadPrior := hopLoopSavePrior prior matrix ticks cap.reverse [] (hopLoopPrior_legal G target past)
  rw [List.append_nil] at loadPrior
  have loadMatrix := hopLoopReadMatrix matrix ticks cap.reverse [] prior.reverse
  rw [List.append_nil] at loadMatrix
  have run := hopLoopThen (hopLoopThen (hopLoopThen loadCount loadCap) loadPrior) loadMatrix
  dsimp only
  rw [hopLoopInput_length,hopLoopCap_length,hopLoopInit,encodeSteinerUnaryHopRoundLoop,roundFrame]
  refine hopLoopRelax run ?_
  change (rounds+1)+(n+1+1)+(prior.length+1)+(matrix.length+1) ≤
    rounds+1+(n+2)+prior.length+1+matrix.length+1
  omega

private def hopLoopCycleLimit (X : ℕ) : ℕ :=
  4*X+hopLoopRoundCost (2*X)+7

private def hopLoopFinishLimit (X : ℕ) : ℕ := 2*X+4

private theorem hopLoopCodeFrame_length_ge {n : ℕ} (G : Arcs (Fin n)) :
    n*(n+1) ≤ (hopLoopCodeFrame G).length := by
  simp only [hopLoopCodeFrame,encodeSteinerUnaryRoundDistances,List.length_flatMap,List.map_ofFn,Function.comp_def,
    List.length_append,List.length_singleton,List.sum_ofFn,encodeSteinerUnaryRoundPriorVector_length,List.length_ofFn]
  calc
    _ = ∑ _ : Fin n, (n+1) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by omega

private theorem hopLoopPrior_bounded {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (depth X : ℕ)
    (available : (encodeSteinerUnaryRoundCap (n+1)).length+1+(hopLoopCodeFrame G).length ≤ X) :
    (hopLoopPriorFrame G target depth).length ≤ X := by
  let column := Vector.ofFn fun source => steinerDistanceHopRounds G depth (source,target)
  have fits (i : Fin n) : column[i.val] ≤ n+1 := by
    simpa only [column,Vector.getElem_ofFn,Fintype.card_fin] using steinerDistanceHopRounds_cap G depth (i,target)
  have length := encodeSteinerUnaryRoundPriorVector_length_le column fits
  simp only [column,Vector.toList_ofFn] at length
  have matrix := hopLoopCodeFrame_length_ge G
  rw [hopLoopCap_length] at available
  have widths : n*(n+1+1) = n*(n+1)+n := by ring
  change (hopLoopPriorFrame G target depth).length ≤ n*(n+1+1) at length
  omega

private noncomputable def hopLoopRunFrom {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (X past remaining : ℕ)
    (available : (encodeSteinerUnaryRoundCap (n+1)).length+1+(hopLoopCodeFrame G).length ≤ X) :
    let cap := encodeSteinerUnaryRoundCap (n+1)
    let matrix := hopLoopCodeFrame G
    let prior := hopLoopPriorFrame G target past
    let output := encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => steinerDistanceHopRounds G (past+remaining) (source,target))
    HopLoopRun (hopLoopCfg (some .next) [] [] (List.replicate remaining hopLoopTally) cap.reverse matrix.reverse prior.reverse)
      (hopLoopCfg none [] output [] [] [] []) (remaining*hopLoopCycleLimit X+hopLoopFinishLimit X) := by
  let cap := encodeSteinerUnaryRoundCap (n+1)
  let matrix := hopLoopCodeFrame G
  induction remaining generalizing past with
  | zero =>
    have len := hopLoopPrior_bounded G target past X available
    have run := hopLoopFinish cap matrix (List.ofFn fun source => steinerDistanceHopRounds G past (source,target))
    change HopLoopRun _ _ ((hopLoopPriorFrame G target past).length+cap.length+matrix.length+4) at run
    simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add]
    refine hopLoopRelax run ?_
    unfold hopLoopFinishLimit
    change cap.length+1+matrix.length ≤ X at available
    omega
  | succ remaining ih =>
    have len := hopLoopPrior_bounded G target past X available
    have nextLen := hopLoopPrior_bounded G target (past+1) X available
    have roundLen : cap.length+(hopLoopPriorFrame G target past).length+1+matrix.length ≤ 2*X := by
      change cap.length+1+matrix.length ≤ X at available
      omega
    have roundCost := hopLoopRoundCost_mono roundLen
    have one := hopLoopCycle G target past (List.replicate remaining hopLoopTally)
    have stepCost : 2*matrix.length+2*cap.length+(hopLoopPriorFrame G target past).length+
        (hopLoopPriorFrame G target (past+1)).length+
        hopLoopRoundCost (cap.length+(hopLoopPriorFrame G target past).length+1+matrix.length)+7 ≤ hopLoopCycleLimit X := by
      change cap.length+1+matrix.length ≤ X at available
      change _ ≤ 4*X+hopLoopRoundCost (2*X)+7
      omega
    have later := ih (past+1)
    have same : past+1+remaining = past+(remaining+1) := by omega
    rw [same] at later
    refine hopLoopRelax (hopLoopThen (hopLoopRelax one stepCost) later) ?_
    rw [show (remaining+1)*hopLoopCycleLimit X =
      remaining*hopLoopCycleLimit X+hopLoopCycleLimit X from Nat.succ_mul _ _]
    omega

/-- An input-length bound uniform in the number of unary rounds. -/
def steinerUnaryHopRoundLoopTime (X : ℕ) : ℕ :=
  X+1+X*hopLoopCycleLimit X+hopLoopFinishLimit X

/-- From a supplied exact previous column, perform all the requested
rounds with a single stored transfer matrix. -/
noncomputable def steinerUnaryHopRoundLoopMachine_run {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) (past rounds : ℕ) :
    let input := encodeSteinerUnaryHopRoundLoop G target past rounds
    TM2OutputsInTime steinerUnaryHopRoundLoopMachine input
      (some (encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => steinerDistanceHopRounds G (past+rounds) (source,target))))
      (steinerUnaryHopRoundLoopTime input.length) := by
  let input := encodeSteinerUnaryHopRoundLoop G target past rounds
  have size := hopLoopInput_length G target past rounds
  change input.length = _ at size
  have enough : (encodeSteinerUnaryRoundCap (n+1)).length+1+(hopLoopCodeFrame G).length ≤ input.length := by omega
  have count : rounds ≤ input.length := by omega
  have setup := hopLoopSetup G target past rounds
  have iterate := hopLoopRunFrom G target input.length past rounds enough
  change HopLoopRun (initList steinerUnaryHopRoundLoopMachine input) (haltList steinerUnaryHopRoundLoopMachine _) _
  rw [hopLoopHalt]
  refine hopLoopRelax (hopLoopThen setup iterate) ?_
  have loops := Nat.mul_le_mul_right (hopLoopCycleLimit input.length) count
  change input.length+1+(rounds*hopLoopCycleLimit input.length+hopLoopFinishLimit input.length) ≤
    steinerUnaryHopRoundLoopTime input.length
  unfold steinerUnaryHopRoundLoopTime
  omega

/-- With the diagonal-zero initialization, one pass per vertex gives
the exact column of the graph's hop table. -/
noncomputable def steinerUnaryHopRoundLoopMachine_hops {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    let input := encodeSteinerUnaryHopRoundLoop G target 0 n
    TM2OutputsInTime steinerUnaryHopRoundLoopMachine input
      (some (encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => hops G source target)))
      (steinerUnaryHopRoundLoopTime input.length) := by
  have exactColumn (source : Fin n) : steinerDistanceHopRounds G n (source,target) = hops G source target := by
    simpa only [Fintype.card_fin] using steinerDistanceHopRounds_exact G (source,target)
  simpa only [Nat.zero_add,exactColumn] using steinerUnaryHopRoundLoopMachine_run G target 0 n

/-- The exact target column runs in a polynomial in the supplied
compact code matrix, initialized column, and unary round count. -/
noncomputable def steinerUnaryHopRoundLoopMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, Arcs (Fin n) × Fin n => encodeSteinerUnaryHopRoundLoop request.2.1 request.2.2 0 request.1)
      id (fun request => encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => hops request.2.1 source request.2.2)) where
  tm := steinerUnaryHopRoundLoopMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let T := Polynomial.C 2*X
    let C := T^2+T
    X+Polynomial.C 1+X*(Polynomial.C 4*X+
      (Polynomial.C 15*C^2+Polynomial.C 45*C+Polynomial.C 4*T^2+Polynomial.C 7*T+Polynomial.C 11)+Polynomial.C 7)+
      (Polynomial.C 2*X+Polynomial.C 4)
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_pow,steinerUnaryHopRoundLoopTime,hopLoopCycleLimit,hopLoopRoundCost,hopLoopFinishLimit]
      using steinerUnaryHopRoundLoopMachine_hops request.2.1 request.2.2

end OnlineReachabilityPreservers
