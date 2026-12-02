import OnlineReachabilityPreservers.SteinerUnaryThinModuloBlock
import OnlineReachabilityPreservers.SteinerUnaryThinSeedNextBlock

/-! Run the residue decoder directly on the next marked word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinSeedResidueRow := steinerUnaryThinSeedNextBlockMachine
private abbrev ThinSeedResidueMod := steinerUnaryThinModuloBlockMachine
private abbrev ThinSeedResiduePort := Fin 18
private abbrev ThinSeedResidueSymbol := SteinerSeedWordsSymbol
private abbrev ThinSeedResidueWord := List ThinSeedResidueSymbol

private instance : Fintype ThinSeedResidueRow.Λ := ThinSeedResidueRow.ΛFin
private instance : Fintype ThinSeedResidueMod.Λ := ThinSeedResidueMod.ΛFin
private instance : Fintype ThinSeedResidueMod.σ := ThinSeedResidueMod.σFin

private inductive ThinSeedResidueLabel where
  | row (state : ThinSeedResidueRow.Λ)
  | modulo (state : ThinSeedResidueMod.Λ)
  | finish
  deriving Fintype

private abbrev ThinSeedResidueRegister := Option ThinSeedResidueSymbol × ThinSeedResidueMod.σ
private abbrev ThinSeedResidueCode := StackMachineTag.Program ThinSeedResiduePort ThinSeedResidueSymbol
  ThinSeedResidueLabel ThinSeedResidueRegister

private def thinSeedResidueInitial : ThinSeedResidueRegister := (none,ThinSeedResidueMod.initialState)
private def thinSeedResidueRowSlots : Fin 3 ↪ ThinSeedResiduePort := ⟨![16,17,12],by decide⟩
private def thinSeedResidueModSlots : Fin 16 ↪ ThinSeedResiduePort := Fin.castAddEmb 2
private def thinSeedResidueModEntry : ThinSeedResidueLabel := .modulo ThinSeedResidueMod.main

private def thinSeedResidueRowTag :
    StackMachineTag ThinSeedResidueSymbol ThinSeedResidueSymbol ThinSeedResidueRow.Λ ThinSeedResidueLabel
      (Option ThinSeedResidueSymbol) ThinSeedResidueRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun token => (token,ThinSeedResidueMod.initialState)
  readRegister := Prod.fst
  writeLabel := .row
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedResidueModTag :
    StackMachineTag (Option Bool) ThinSeedResidueSymbol ThinSeedResidueMod.Λ ThinSeedResidueLabel
      ThinSeedResidueMod.σ ThinSeedResidueRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister := fun state => (none,state)
  readRegister := Prod.snd
  writeLabel := .modulo
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinSeedResidueProgram : ThinSeedResidueLabel → ThinSeedResidueCode
  | .row state => StackIndexEmbedding.statement thinSeedResidueRowSlots
      (thinSeedResidueRowTag.returningStatement thinSeedResidueModEntry (ThinSeedResidueRow.m state))
  | .modulo state => StackIndexEmbedding.statement thinSeedResidueModSlots
      (thinSeedResidueModTag.returningStatement .finish (ThinSeedResidueMod.m state))
  | .finish => halt

/-- Copy the next marked word directly to the modulo worker and leave the unread tape in place. -/
abbrev steinerUnaryThinSeedBlockResidueMachine : FinTM2 where
  K := ThinSeedResiduePort
  k₀ := 16
  k₁ := 15
  Γ _ := ThinSeedResidueSymbol
  Λ := ThinSeedResidueLabel
  σ := ThinSeedResidueRegister
  main := .row ThinSeedResidueRow.main
  initialState := thinSeedResidueInitial
  m := thinSeedResidueProgram

private abbrev ThinSeedResidueHost := steinerUnaryThinSeedBlockResidueMachine
private abbrev ThinSeedResidueRun (first last : ThinSeedResidueHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinSeedResidueHost.step first (some last) time

private def thinSeedResidueTapes (low : Fin 16 → List (Option Bool)) (queue work : ThinSeedResidueWord) :
    ThinSeedResiduePort → ThinSeedResidueWord :=
  Fin.addCases (m := 16) (n := 2) (motive := fun _ => ThinSeedResidueWord)
    (fun i => (low i).map Sum.inr) ![queue,work]

private def thinSeedResidueCfg (phase : Option ThinSeedResidueLabel) (low : Fin 16 → List (Option Bool))
    (queue : ThinSeedResidueWord) : ThinSeedResidueHost.Cfg :=
  ⟨phase,thinSeedResidueInitial,thinSeedResidueTapes low queue []⟩

/-- The residue worker's entry frame uses the live marked queue and restored divisor. -/
def steinerUnaryThinSeedBlockResidueReady (m : ℕ) (queue : ThinSeedResidueWord) : ThinSeedResidueHost.Cfg :=
  thinSeedResidueCfg (some ThinSeedResidueHost.main) (steinerUnaryThinModuloBlockStart [] m).stk queue

def steinerUnaryThinSeedBlockResidueStart (bits : List Bool) (m : ℕ) (suffix : ThinSeedResidueWord) :
    ThinSeedResidueHost.Cfg :=
  steinerUnaryThinSeedBlockResidueReady m (bits.map (Sum.inr ∘ some)++Sum.inr none::suffix)

def steinerUnaryThinSeedBlockResidueHalted (value m : ℕ) (suffix : ThinSeedResidueWord) :
    ThinSeedResidueHost.Cfg :=
  thinSeedResidueCfg none (steinerUnaryThinModuloBlockHalted value m).stk suffix

private theorem thinSeedResidueMountRow (bits : List Bool) (m : ℕ) (queue work : ThinSeedResidueWord) :
    StackIndexEmbedding.tapesAt thinSeedResidueRowSlots ![queue,work,bits.map (Sum.inr ∘ some)]
      (thinSeedResidueTapes (steinerUnaryThinModuloBlockStart [] m).stk [] []) =
      thinSeedResidueTapes (steinerUnaryThinModuloBlockStart bits m).stk queue work := by
  funext port
  by_cases mounted : ∃ i, thinSeedResidueRowSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i
    · rfl
    · rfl
    · change bits.map (Sum.inr ∘ some)=((steinerUnaryThinModuloBlockStart bits m).stk 12).map Sum.inr
      rw [steinerUnaryThinModuloBlockStart_tapes,Function.update_self,List.map_map]
  · have off (i : Fin 3) : thinSeedResidueRowSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    revert off
    refine Fin.addCases (m := 16) (n := 2) ?_ ?_ port
    · intro i outside
      have bitPort : i≠(12 : Fin 16) := fun eq => outside 2 (by rw [eq]; rfl)
      simp only [thinSeedResidueTapes,Fin.addCases_left]
      rw [steinerUnaryThinModuloBlockStart_tapes bits m,Function.update_of_ne bitPort]
    · intro i outside
      fin_cases i
      · exact (outside 0 rfl).elim
      · exact (outside 1 rfl).elim

private theorem thinSeedResidueMountMod (low : Fin 16 → List (Option Bool)) (tail : ThinSeedResidueWord) :
    StackIndexEmbedding.tapesAt thinSeedResidueModSlots (fun i => (low i).map Sum.inr)
      (thinSeedResidueTapes (fun _ => []) tail []) = thinSeedResidueTapes low tail [] := by
  funext port
  refine Fin.addCases (m := 16) (n := 2) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinSeedResidueModSlots _ _ (thinSeedResidueModSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinSeedResidueTapes,Fin.addCases_left]
  · intro i
    have off (j : Fin 16) : thinSeedResidueModSlots j≠Fin.natAdd 16 i := by
      intro eq
      have h := congrArg Fin.val eq
      change j.val=16+i.val at h
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinSeedResidueTapes,Fin.addCases_right]

private def thinSeedResidueThen {first middle last : ThinSeedResidueHost.Cfg} {x y : ℕ}
    (before : ThinSeedResidueRun first middle x) (after : ThinSeedResidueRun middle last y) : ThinSeedResidueRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinSeedResidueReadRun (bits : List Bool) (m : ℕ) (tail : ThinSeedResidueWord) :
    ThinSeedResidueRun (steinerUnaryThinSeedBlockResidueStart bits m tail)
      (thinSeedResidueCfg (some thinSeedResidueModEntry) (steinerUnaryThinModuloBlockStart bits m).stk tail)
      (2*bits.length+2) := by
  let word : ThinSeedResidueWord := bits.map (Sum.inr ∘ some)
  let frame := word++Sum.inr none::tail
  let base := thinSeedResidueTapes (steinerUnaryThinModuloBlockStart [] m).stk [] []
  have read := steinerUnaryThinSeedNextBlockMachine_run bits tail
  have mounted := StackIndexEmbedding.mountedReturn_run thinSeedResidueRowSlots thinSeedResidueRowTag
    thinSeedResidueModEntry base (base := ThinSeedResidueRow.m) (host := thinSeedResidueProgram) (fun _ => rfl) read
  change ThinSeedResidueRun
    ⟨some ThinSeedResidueHost.main,thinSeedResidueInitial,StackIndexEmbedding.tapesAt thinSeedResidueRowSlots
      (fun i => ((steinerUnaryThinSeedNextBlockStart bits tail).stk i).map id) base⟩
    ⟨some thinSeedResidueModEntry,thinSeedResidueInitial,StackIndexEmbedding.tapesAt thinSeedResidueRowSlots
      (fun i => ((steinerUnaryThinSeedNextBlockHalted bits tail).stk i).map id) base⟩ _ at mounted
  have first : (steinerUnaryThinSeedNextBlockStart bits tail).stk = ![frame,[],[]] := by
    funext i
    fin_cases i <;> rfl
  have last : (steinerUnaryThinSeedNextBlockHalted bits tail).stk = ![tail,[],word] := by
    funext i
    fin_cases i <;> rfl
  simp only [List.map_id,first,last] at mounted
  have begin := thinSeedResidueMountRow [] m frame []
  change StackIndexEmbedding.tapesAt thinSeedResidueRowSlots ![frame,[],[]] base = _ at begin
  have close := thinSeedResidueMountRow bits m tail []
  change StackIndexEmbedding.tapesAt thinSeedResidueRowSlots ![tail,[],word] base = _ at close
  rw [begin,close] at mounted
  exact mounted

private noncomputable def thinSeedResidueRunWithClock (bits : List Bool) (m : ℕ) (tail : ThinSeedResidueWord) (clock : ℕ)
    (modulo : EvalsToInTime ThinSeedResidueMod.step (steinerUnaryThinModuloBlockStart bits m)
      (some (steinerUnaryThinModuloBlockHalted (binaryWordValue bits.reverse) m)) clock) :
    ThinSeedResidueRun (steinerUnaryThinSeedBlockResidueStart bits m tail)
      (steinerUnaryThinSeedBlockResidueHalted (binaryWordValue bits.reverse) m tail) (2*bits.length+2+clock+1) := by
  let value := binaryWordValue bits.reverse
  let base := thinSeedResidueTapes (fun _ => []) tail []
  let initial := steinerUnaryThinModuloBlockStart bits m
  let result := steinerUnaryThinModuloBlockHalted value m
  have lifted := StackIndexEmbedding.mountedReturn_run thinSeedResidueModSlots thinSeedResidueModTag .finish base
    (base := ThinSeedResidueMod.m) (host := thinSeedResidueProgram) (fun _ => rfl) modulo
  change ThinSeedResidueRun
    ⟨some thinSeedResidueModEntry,thinSeedResidueInitial,StackIndexEmbedding.tapesAt thinSeedResidueModSlots
      (fun i => (initial.stk i).map Sum.inr) base⟩
    ⟨some .finish,thinSeedResidueInitial,StackIndexEmbedding.tapesAt thinSeedResidueModSlots
      (fun i => (result.stk i).map Sum.inr) base⟩ clock at lifted
  simp only [base,thinSeedResidueMountMod] at lifted
  have finish : ThinSeedResidueRun (thinSeedResidueCfg (some .finish) result.stk tail)
      (steinerUnaryThinSeedBlockResidueHalted value m tail) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinSeedResidueThen (thinSeedResidueThen (thinSeedResidueReadRun bits m tail) lifted) finish

/-- Decode one marked big-endian block and return its exact residue and unread suffix. -/
noncomputable def steinerUnaryThinSeedBlockResidueMachine_run (bits : List Bool) (m : ℕ) (tail : ThinSeedResidueWord) :
    let value := binaryWordValue bits.reverse
    let clock := 3*bits.length+19*value+18*m+value/m+4*(value%m)+36
    ThinSeedResidueRun (steinerUnaryThinSeedBlockResidueStart bits m tail)
      (steinerUnaryThinSeedBlockResidueHalted value m tail) (2*bits.length+2+clock+1) :=
  thinSeedResidueRunWithClock bits m tail _ (steinerUnaryThinModuloBlockMachine_run bits m)

/-- At the sampling width this entire transfer and decode uses a polynomial number of transitions. -/
noncomputable def steinerUnaryThinSeedBlockResidueMachine_fair (bits : List Bool) (m : ℕ) (tail : ThinSeedResidueWord)
    (hasArcs : 0<m) (width : bits.length=thinModuloWidth m) :
    ThinSeedResidueRun (steinerUnaryThinSeedBlockResidueStart bits m tail)
      (steinerUnaryThinSeedBlockResidueHalted (binaryWordValue bits.reverse) m tail)
      (80*m^2+22*m+5*thinModuloWidth m+39) := by
  have run := thinSeedResidueRunWithClock bits m tail _ (steinerUnaryThinModuloBlockMachine_fair bits m hasArcs width)
  rw [show 2*bits.length+2+(80*m^2+22*m+3*thinModuloWidth m+36)+1 =
    80*m^2+22*m+5*thinModuloWidth m+39 by rw [width]; omega] at run
  exact run

private theorem thinSeedResidueUpdateLow (low : Fin 16 → List (Option Bool)) (queue work : ThinSeedResidueWord)
    (slot : Fin 16) (word : List (Option Bool)) :
    Function.update (thinSeedResidueTapes low queue work) (Fin.castAdd 2 slot) (word.map Sum.inr) =
      thinSeedResidueTapes (Function.update low slot word) queue work := by
  funext port
  refine Fin.addCases (m := 16) (n := 2) ?_ ?_ port
  · intro i
    by_cases same : i=slot
    · subst i
      rw [Function.update_self]
      simp only [thinSeedResidueTapes,Fin.addCases_left,Function.update_self]
    · have apart : Fin.castAdd 2 i ≠ Fin.castAdd 2 slot := by
        intro eq
        have vals := congrArg (fun j : Fin 18 => j.val) eq
        exact same (Fin.ext vals)
      rw [Function.update_of_ne apart]
      simp only [thinSeedResidueTapes,Fin.addCases_left,Function.update_of_ne same]
  · intro i
    have apart : Fin.natAdd 16 i ≠ Fin.castAdd 2 slot := by
      intro eq
      have h := congrArg Fin.val eq
      change 16+i.val=slot.val at h
      omega
    rw [Function.update_of_ne apart]
    simp only [thinSeedResidueTapes,Fin.addCases_right]

/-- Clearing the quotient and residue tapes restores the ready frame with the unread queue. -/
theorem steinerUnaryThinSeedBlockResidueHalted_tapes (value m : ℕ) (tail : ThinSeedResidueWord) :
    (steinerUnaryThinSeedBlockResidueHalted value m tail).stk =
      Function.update (Function.update (steinerUnaryThinSeedBlockResidueReady m tail).stk 13
        (List.replicate (value/m) (Sum.inr (some true)))) 15 ((value%m).bits.map (Sum.inr ∘ some)) := by
  change thinSeedResidueTapes (steinerUnaryThinModuloBlockHalted value m).stk tail []=_
  rw [steinerUnaryThinModuloBlockHalted_tapes,← thinSeedResidueUpdateLow,← thinSeedResidueUpdateLow]
  simp only [List.map_replicate,List.map_map]
  rfl

end OnlineReachabilityPreservers
