import OnlineReachabilityPreservers.SteinerUnaryThinServiceRecordMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Select the exact rounded purchases or the whole graph when any thin reveal missed. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinChoiceSymbol := SteinerThinTraceSymbol
private abbrev ThinChoiceWord := List ThinChoiceSymbol
private abbrev ThinChoicePorts := Fin 5
private instance : Fintype ThinChoiceSymbol := steinerUnaryThinServiceRecordMachine.Γk₀Fin

private inductive ThinChoiceLabel where
  | choose | clear | copy | restore
  deriving DecidableEq

private instance : Fintype ThinChoiceLabel where
  elems := {.choose,.clear,.copy,.restore}
  complete stage := by cases stage <;> decide

private abbrev ThinChoiceRegister := Option ThinChoiceSymbol
private abbrev ThinChoiceCode :=
  StackMachineTag.Program ThinChoicePorts ThinChoiceSymbol ThinChoiceLabel ThinChoiceRegister

private def thinChoiceCopy : StackWordCopy ThinChoicePorts ThinChoiceSymbol ThinChoiceLabel ThinChoiceRegister where
  source := 1
  scratch := 3
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinChoiceGoto (stage : ThinChoiceLabel) : ThinChoiceCode :=
  load (fun _ => none) (goto fun _ => stage)

private def thinChoiceProgram : ThinChoiceLabel → ThinChoiceCode
  | .choose => peek 0 (fun _ seen => seen) <|
      branch Option.isSome (thinChoiceGoto .clear) (load (fun _ => none) halt)
  | .clear => pop 2 (fun _ seen => seen) <|
      branch Option.isSome (thinChoiceGoto .clear) (thinChoiceGoto .copy)
  | .copy => thinChoiceCopy.scanCode
  | .restore => thinChoiceCopy.restorePart.code

/-- On a miss, replace the tentative arc stream by a restored copy of the original graph. -/
abbrev steinerUnaryThinReplyChooseGraphMachine : FinTM2 where
  K := ThinChoicePorts
  k₀ := 0
  k₁ := 2
  Γ _ := ThinChoiceSymbol
  Λ := ThinChoiceLabel
  σ := ThinChoiceRegister
  main := .choose
  initialState := none
  m := thinChoiceProgram

private abbrev ThinChoiceHost := steinerUnaryThinReplyChooseGraphMachine
private def thinChoiceTapes (misses original output carry : ThinChoiceWord) : ThinChoicePorts → ThinChoiceWord :=
  ![misses,original,output,[],carry]
private def thinChoiceCfg (stage : Option ThinChoiceLabel) (misses original output carry : ThinChoiceWord) :
    ThinChoiceHost.Cfg :=
  ⟨stage,none,thinChoiceTapes misses original output carry⟩
private abbrev ThinChoiceRun (first last : ThinChoiceHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinChoiceHost.step first (some last) ticks

/-- The original arc word is archived byte-reversed before selection. -/
def steinerUnaryThinReplyChooseGraphStart (misses original rounded carry : ThinChoiceWord) : ThinChoiceHost.Cfg :=
  thinChoiceCfg (some .choose) misses original.reverse rounded carry

/-- The current arc stream is the rounded output on success and the original graph on any miss. -/
def steinerUnaryThinReplyChooseGraphHalted (misses original rounded carry : ThinChoiceWord) : ThinChoiceHost.Cfg :=
  thinChoiceCfg none misses original.reverse (if misses.isEmpty then rounded else original) carry

private def thinChoiceThen {first middle last : ThinChoiceHost.Cfg} {x y : ℕ}
    (before : ThinChoiceRun first middle x) (after : ThinChoiceRun middle last y) :
    ThinChoiceRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinChoiceSetOutput (misses original output carry value : ThinChoiceWord) :
    Function.update (thinChoiceTapes misses original output carry) 2 value=
      thinChoiceTapes misses original value carry := by
  funext p
  fin_cases p <;> rfl

private def thinChoiceClear (misses original rounded carry : ThinChoiceWord) :
    ThinChoiceRun (thinChoiceCfg (some .clear) misses original rounded carry)
      (thinChoiceCfg (some .copy) misses original [] carry) (rounded.length+1) := by
  induction rounded with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinChoiceProgram .clear) none (thinChoiceTapes misses original [] carry))=_
    change (some ⟨some ThinChoiceLabel.copy,none,Function.update (thinChoiceTapes misses original [] carry) 2 []⟩ :
      Option ThinChoiceHost.Cfg)=_
    rw [thinChoiceSetOutput]
    rfl
  | cons head tail ih =>
    have step : ThinChoiceRun (thinChoiceCfg (some .clear) misses original (head::tail) carry)
        (thinChoiceCfg (some .clear) misses original tail carry) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change (some ⟨some ThinChoiceLabel.clear,none,
        Function.update (thinChoiceTapes misses original (head::tail) carry) 2 tail⟩ : Option ThinChoiceHost.Cfg)=_
      rw [thinChoiceSetOutput]
      rfl
    simpa only [List.length_cons,show 1+(tail.length+1)=tail.length+1+1 by omega] using thinChoiceThen step ih

private def thinChoiceRestoreGraph (misses original carry : ThinChoiceWord) :
    ThinChoiceRun (thinChoiceCfg (some .copy) misses original.reverse [] carry)
      (thinChoiceCfg none misses original.reverse original carry) (2*original.length+2) := by
  let tapes := thinChoiceTapes misses original.reverse [] carry
  have copied := thinChoiceCopy.run (host := thinChoiceProgram) rfl rfl original.reverse tapes rfl rfl
  change ThinChoiceRun (thinChoiceCfg (some .copy) misses original.reverse [] carry)
    ⟨none,none,Function.update tapes 2 (original.reverse.reverse++[])⟩ _ at copied
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,thinChoiceSetOutput] at copied
  exact copied

/-- Test the marker stream for emptiness and charge the original archive copy only on a miss. -/
def steinerUnaryThinReplyChooseGraphTime (misses original rounded : ThinChoiceWord) : ℕ :=
  if misses.isEmpty then 1 else 1+(rounded.length+1)+(2*original.length+2)

/-- Replay the fallback decision on the actual native miss stream. -/
def steinerUnaryThinReplyChooseGraphMachine_run (misses original rounded carry : ThinChoiceWord) :
    ThinChoiceRun (steinerUnaryThinReplyChooseGraphStart misses original rounded carry)
      (steinerUnaryThinReplyChooseGraphHalted misses original rounded carry)
      (steinerUnaryThinReplyChooseGraphTime misses original rounded) := by
  cases misses with
  | nil => exact ⟨⟨1,rfl⟩,le_rfl⟩
  | cons flag rest =>
    have inspected : ThinChoiceRun (steinerUnaryThinReplyChooseGraphStart (flag::rest) original rounded carry)
        (thinChoiceCfg (some .clear) (flag::rest) original.reverse rounded carry) 1 :=
      ⟨⟨1,rfl⟩,le_rfl⟩
    exact thinChoiceThen (thinChoiceThen inspected (thinChoiceClear (flag::rest) original.reverse rounded carry))
      (thinChoiceRestoreGraph (flag::rest) original carry)

end OnlineReachabilityPreservers
