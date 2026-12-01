import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Copy a complete word without reversing its order or changing the source. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private inductive WordCloneLabel where
  | copy | restore | forward
  deriving DecidableEq

private instance : Fintype WordCloneLabel where
  elems := {.copy,.restore,.forward}
  complete stage := by cases stage <;> decide

variable {A : Type} [DecidableEq A] [Inhabited A]

private def wordCloneCopy : StackWordCopy (Fin 4) A WordCloneLabel (Option A) where
  source := 0
  scratch := 1
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .forward
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def wordCloneSend : StackPrefixMove (Fin 4) A WordCloneLabel (Option A) where
  source := 2
  destination := 3
  apart := by decide
  delimiter := none
  insert := []
  again := .forward
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def wordCloneProgram : WordCloneLabel → StackMachineTag.Program (Fin 4) A WordCloneLabel (Option A)
  | .copy => wordCloneCopy.scanCode
  | .restore => wordCloneCopy.restorePart.code
  | .forward => wordCloneSend.code

/-- Clone a native stack word in its original order and prepend it to the destination. -/
abbrev steinerStackWordClone (A : Type) [DecidableEq A] [Inhabited A] [Fintype A] : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := A
  Λ := WordCloneLabel
  σ := Option A
  main := .copy
  initialState := none
  m := wordCloneProgram

variable [Fintype A]

private def wordCloneTapes (word temporary tail : List A) : Fin 4 → List A := ![word,[],temporary,tail]
private def wordCloneCfg (stage : Option WordCloneLabel) (word temporary tail : List A) : (steinerStackWordClone A).Cfg :=
  ⟨stage,none,wordCloneTapes word temporary tail⟩

/-- Start with the source and any existing destination suffix, leaving both scratch tapes empty. -/
def steinerStackWordCloneStart (word tail : List A) : (steinerStackWordClone A).Cfg :=
  wordCloneCfg (some .copy) word [] tail

/-- The destination contains the source followed by its old contents. -/
def steinerStackWordCloneHalted (word tail : List A) : (steinerStackWordClone A).Cfg :=
  wordCloneCfg none word [] (word++tail)

omit [DecidableEq A] [Inhabited A] [Fintype A] in
private theorem wordCloneSetTemporary (word temporary tail x : List A) :
    Function.update (wordCloneTapes word temporary tail) 2 x=wordCloneTapes word x tail := by
  funext i
  fin_cases i <;> rfl

omit [DecidableEq A] [Inhabited A] [Fintype A] in
private theorem wordCloneSetDestination (word temporary tail x : List A) :
    Function.update (wordCloneTapes word temporary tail) 3 x=wordCloneTapes word temporary x := by
  funext i
  fin_cases i <;> rfl

/-- Copy, restore, and reverse the native word in three linear scans. -/
def steinerStackWordClone_run (word tail : List A) :
    EvalsToInTime (steinerStackWordClone A).step (steinerStackWordCloneStart word tail)
      (some (steinerStackWordCloneHalted word tail)) (3*word.length+3) := by
  let start := wordCloneTapes word [] tail
  have copy := wordCloneCopy.run (host := wordCloneProgram) rfl rfl word start rfl rfl
  change EvalsToInTime (steinerStackWordClone A).step (steinerStackWordCloneStart word tail)
    (some ⟨some .forward,none,Function.update (wordCloneTapes word [] tail) 2 (word.reverse++[])⟩) _ at copy
  rw [List.append_nil,wordCloneSetTemporary] at copy
  let transfer := wordCloneTapes word word.reverse tail
  have sent := wordCloneSend.runAll (host := wordCloneProgram) rfl word.reverse transfer rfl rfl
  change EvalsToInTime (steinerStackWordClone A).step
    (wordCloneCfg (some .forward) word word.reverse tail)
    (some ⟨none,none,Function.update (Function.update (wordCloneTapes word word.reverse tail) 3 (word.reverse.reverse++tail)) 2 []⟩)
    (word.reverse.length+1) at sent
  rw [List.reverse_reverse,wordCloneSetDestination,wordCloneSetTemporary,List.length_reverse] at sent
  have ready := EvalsToInTime.trans _ _ _ _ _ _ copy sent
  exact ⟨ready.toEvalsTo,ready.steps_le_m.trans (by omega)⟩

end OnlineReachabilityPreservers
