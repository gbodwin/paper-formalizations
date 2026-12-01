import OnlineReachabilityPreservers.SteinerUnaryThinTraceLayout
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Prepare the reversed shared banks and initial table while preserving the live cache. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinStartupArchiveSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinStartupArchiveWord := List ThinStartupArchiveSymbol
private abbrev ThinStartupArchivePorts := Fin (63+6)
private abbrev ThinStartupArchiveIndex := Fin 5
private abbrev ThinStartupArchiveRegister := Option ThinStartupArchiveSymbol
private instance : Fintype ThinStartupArchiveSymbol := by infer_instance
private instance : DecidableEq ThinStartupArchiveSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Inhabited ThinStartupArchiveSymbol := ⟨Sum.inl ()⟩

private inductive ThinStartupArchiveLabel where
  | scan (field : ThinStartupArchiveIndex) | restore (field : ThinStartupArchiveIndex)
  deriving Fintype

private abbrev ThinStartupArchiveCode := StackMachineTag.Program ThinStartupArchivePorts ThinStartupArchiveSymbol
  ThinStartupArchiveLabel ThinStartupArchiveRegister

private def thinStartupArchiveSource : ThinStartupArchiveIndex → Fin 63 := ![12,58,39,37,53]
private def thinStartupArchiveDestination (i : ThinStartupArchiveIndex) : ThinStartupArchivePorts :=
  Fin.natAdd 63 i.castSucc
private def thinStartupArchiveAfter (i : ThinStartupArchiveIndex) : Option ThinStartupArchiveLabel :=
  if more : i.val+1<5 then some (.scan ⟨i.val+1,more⟩) else none

private def thinStartupArchiveCopy (i : ThinStartupArchiveIndex) :
    StackWordCopy ThinStartupArchivePorts ThinStartupArchiveSymbol ThinStartupArchiveLabel ThinStartupArchiveRegister where
  source := Fin.castAdd 6 (thinStartupArchiveSource i)
  scratch := 68
  destination := thinStartupArchiveDestination i
  source_scratch := by
    intro same
    have values := congrArg (Fin.val : ThinStartupArchivePorts→ℕ) same
    change (thinStartupArchiveSource i).val=68 at values
    omega
  source_destination := by
    intro same
    have values := congrArg (Fin.val : ThinStartupArchivePorts→ℕ) same
    change (thinStartupArchiveSource i).val=63+i.val at values
    omega
  scratch_destination := by
    intro same
    have values := congrArg (Fin.val : ThinStartupArchivePorts→ℕ) same
    change 68=63+i.val at values
    omega
  scan := .scan i
  restore := .restore i
  after := thinStartupArchiveAfter i
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinStartupArchiveProgram : ThinStartupArchiveLabel → ThinStartupArchiveCode
  | .scan i => (thinStartupArchiveCopy i).scanCode
  | .restore i => (thinStartupArchiveCopy i).restorePart.code

/-- Archive the forward arc keys, ordered table keys, two numeric fields and initial cell table. -/
abbrev steinerUnaryThinStartupArchiveMachine : FinTM2 where
  K := ThinStartupArchivePorts
  k₀ := 12
  k₁ := 67
  Γ _ := ThinStartupArchiveSymbol
  Λ := ThinStartupArchiveLabel
  σ := ThinStartupArchiveRegister
  main := .scan 0
  initialState := none
  m := thinStartupArchiveProgram

private abbrev ThinStartupArchiveHost := steinerUnaryThinStartupArchiveMachine
private abbrev ThinStartupArchiveCache := Fin 63 → ThinStartupArchiveWord
private def thinStartupArchiveTapes (cache : ThinStartupArchiveCache) (done : ℕ) :
    ThinStartupArchivePorts → ThinStartupArchiveWord :=
  Fin.addCases cache fun i : Fin 6 =>
    if ready : i.val<5 ∧ i.val<done then (cache (thinStartupArchiveSource ⟨i.val,ready.1⟩)).reverse else []

/-- Start with the cache and parameters on their original tapes and empty archive banks. -/
def steinerUnaryThinStartupArchiveStart (cache : ThinStartupArchiveCache) : ThinStartupArchiveHost.Cfg :=
  ⟨some ThinStartupArchiveHost.main,none,thinStartupArchiveTapes cache 0⟩

/-- All five archives are reversed copies and the cache remains available. -/
def steinerUnaryThinStartupArchiveHalted (cache : ThinStartupArchiveCache) : ThinStartupArchiveHost.Cfg :=
  ⟨none,none,thinStartupArchiveTapes cache 5⟩

theorem steinerUnaryThinStartupArchiveStart_tapes (cache : ThinStartupArchiveCache) :
    (steinerUnaryThinStartupArchiveStart cache).stk=Fin.addCases cache (fun _ : Fin 6 => []) := by
  unfold steinerUnaryThinStartupArchiveStart thinStartupArchiveTapes
  funext i
  simp

theorem steinerUnaryThinStartupArchiveHalted_tapes (cache : ThinStartupArchiveCache) :
    (steinerUnaryThinStartupArchiveHalted cache).stk=Fin.addCases cache
      (![ (cache 12).reverse,(cache 58).reverse,(cache 39).reverse,(cache 37).reverse,(cache 53).reverse,[] ] :
        Fin 6 → ThinStartupArchiveWord) := by
  unfold steinerUnaryThinStartupArchiveHalted thinStartupArchiveTapes
  funext i
  fin_cases i <;> rfl

private theorem thinStartupArchiveNext (cache : ThinStartupArchiveCache) (field : ThinStartupArchiveIndex) :
    let tapes := thinStartupArchiveTapes cache field.val
    let dest := thinStartupArchiveDestination field
    Function.update tapes dest ((cache (thinStartupArchiveSource field)).reverse++tapes dest)=
      thinStartupArchiveTapes cache (field.val+1) := by
  intro tapes dest
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    have other : Fin.castAdd 6 i≠dest := by
      intro same
      have values := congrArg (Fin.val : ThinStartupArchivePorts→ℕ) same
      change i.val=63+field.val at values
      omega
    rw [Function.update_of_ne other]
    simp only [tapes,thinStartupArchiveTapes,Fin.addCases_left]
  · intro i
    fin_cases field <;> fin_cases i <;> first | rfl | (change _ ++ [] = _; exact List.append_nil _)

private abbrev ThinStartupArchiveRun (first last : ThinStartupArchiveHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinStartupArchiveHost.step first (some last) ticks

private def thinStartupArchiveOne (cache : ThinStartupArchiveCache) (field : ThinStartupArchiveIndex) :
    ThinStartupArchiveRun ⟨some (.scan field),none,thinStartupArchiveTapes cache field.val⟩
      ⟨thinStartupArchiveAfter field,none,thinStartupArchiveTapes cache (field.val+1)⟩
      (2*(cache (thinStartupArchiveSource field)).length+2) := by
  let part := thinStartupArchiveCopy field
  let tapes := thinStartupArchiveTapes cache field.val
  have source : tapes part.source=cache (thinStartupArchiveSource field) := by
    change Fin.addCases (motive := fun _ : ThinStartupArchivePorts => ThinStartupArchiveWord) cache _
      (Fin.castAdd 6 (thinStartupArchiveSource field))=_
    rw [Fin.addCases_left]
  have vacant : tapes part.scratch=[] := by
    change Fin.addCases (motive := fun _ : ThinStartupArchivePorts => ThinStartupArchiveWord) cache _
      (Fin.natAdd 63 (5 : Fin 6))=[]
    rw [Fin.addCases_right]
    rfl
  have run := part.run (host := thinStartupArchiveProgram) rfl rfl (cache (thinStartupArchiveSource field)) tapes source vacant
  change ThinStartupArchiveRun _ ⟨thinStartupArchiveAfter field,none,Function.update tapes
    (thinStartupArchiveDestination field) ((cache (thinStartupArchiveSource field)).reverse++tapes (thinStartupArchiveDestination field))⟩ _ at run
  rw [thinStartupArchiveNext cache field] at run
  exact run

private def thinStartupArchiveThen {first middle last : ThinStartupArchiveHost.Cfg} {x y : ℕ}
    (before : ThinStartupArchiveRun first middle x) (after : ThinStartupArchiveRun middle last y) :
    ThinStartupArchiveRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The transition count is linear in the five source words and independent of other tape lengths. -/
def steinerUnaryThinStartupArchiveTime (cache : ThinStartupArchiveCache) : ℕ :=
  2*((cache 12).length+(cache 58).length+(cache 39).length+(cache 37).length+(cache 53).length)+10

/-- Copy the exact five parameter archives in one run while preserving all original tapes. -/
def steinerUnaryThinStartupArchiveMachine_run (cache : ThinStartupArchiveCache) :
    ThinStartupArchiveRun (steinerUnaryThinStartupArchiveStart cache) (steinerUnaryThinStartupArchiveHalted cache)
      (steinerUnaryThinStartupArchiveTime cache) := by
  have first := thinStartupArchiveOne cache 0
  have second := thinStartupArchiveOne cache 1
  have third := thinStartupArchiveOne cache 2
  have fourth := thinStartupArchiveOne cache 3
  have fifth := thinStartupArchiveOne cache 4
  have all := thinStartupArchiveThen (thinStartupArchiveThen (thinStartupArchiveThen
    (thinStartupArchiveThen first second) third) fourth) fifth
  have time : (2*(cache (thinStartupArchiveSource 0)).length+2)+(2*(cache (thinStartupArchiveSource 1)).length+2)+
      (2*(cache (thinStartupArchiveSource 2)).length+2)+(2*(cache (thinStartupArchiveSource 3)).length+2)+
      (2*(cache (thinStartupArchiveSource 4)).length+2)=steinerUnaryThinStartupArchiveTime cache := by
    change (2*(cache 12).length+2)+(2*(cache 58).length+2)+(2*(cache 39).length+2)+(2*(cache 37).length+2)+
      (2*(cache 53).length+2)=_
    unfold steinerUnaryThinStartupArchiveTime
    omega
  change ThinStartupArchiveRun (steinerUnaryThinStartupArchiveStart cache) (steinerUnaryThinStartupArchiveHalted cache) _ at all
  rw [time] at all
  exact all

end OnlineReachabilityPreservers
