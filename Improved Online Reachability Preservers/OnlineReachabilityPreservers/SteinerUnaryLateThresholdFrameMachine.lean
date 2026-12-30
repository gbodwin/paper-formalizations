import OnlineReachabilityPreservers.SteinerUnaryThinThresholdMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Compute the paper's thickness cutoff and frame it in the native late alphabet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateThresholdFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev LateThresholdFrameWord := List LateThresholdFrameSymbol
private abbrev LateThresholdCore := steinerUnaryThinThresholdMachine
private def lateThresholdFrameBoundary : LateThresholdFrameSymbol := steinerGraphSeedEarlyDivider
private def lateThresholdFrameEnd : LateThresholdFrameSymbol := steinerGraphSeedWordSymbol none
private def lateThresholdFrameDigit (value : Bool) : LateThresholdFrameSymbol := steinerGraphSeedWordSymbol (some value)

/-- Use the original unary dimension followed by whatever contents should follow the threshold. -/
def encodeSteinerUnaryLateThresholdFrame (n : ℕ) (suffix : LateThresholdFrameWord) : LateThresholdFrameWord :=
  encodeSteinerUnaryAllVertexCandidates n ++ lateThresholdFrameBoundary :: suffix

/-- Replace the original dimension with the graph's native thickness threshold field. -/
def steinerUnaryLateThresholdFrameAnswer (n : ℕ) (suffix : LateThresholdFrameWord) : LateThresholdFrameWord :=
  encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n) ++ lateThresholdFrameEnd :: lateThresholdFrameBoundary :: suffix

private instance : DecidableEq LateThresholdFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateThresholdFrameSymbol := steinerUnaryAllVertexCandidatesMachine.Γk₀Fin
private instance : Fintype LateThresholdCore.Λ := LateThresholdCore.ΛFin
private instance : Fintype LateThresholdCore.σ := LateThresholdCore.σFin

private inductive LateThresholdFrameLabel where
  | source
  | compute (state : LateThresholdCore.Λ)
  | delimiters
  | output
  deriving Fintype

private abbrev LateThresholdFrameReg := Option LateThresholdFrameSymbol × LateThresholdCore.σ
private abbrev LateThresholdFrameCode := StackMachineTag.Program (Fin 13) LateThresholdFrameSymbol LateThresholdFrameLabel LateThresholdFrameReg
private def lateThresholdFrameInitial : LateThresholdFrameReg := (none,LateThresholdCore.initialState)
private def lateThresholdFrameSlots : Fin 12 ↪ Fin 13 := Fin.castLEEmb (by decide)
private def lateThresholdFrameRead : LateThresholdFrameSymbol → Option Bool
  | .inr (.inr (.inr (some value))) => some value
  | _ => none

private def lateThresholdFrameTag : StackMachineTag Bool LateThresholdFrameSymbol
    LateThresholdCore.Λ LateThresholdFrameLabel LateThresholdCore.σ LateThresholdFrameReg where
  writeSymbol := lateThresholdFrameDigit
  readSymbol := lateThresholdFrameRead
  writeLabel := .compute
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThresholdFrameMove (source destination : Fin 13) (apart : source ≠ destination) (delimiter : Option LateThresholdFrameSymbol)
    (again : LateThresholdFrameLabel) (after : Option LateThresholdFrameLabel) :
    StackPrefixMove (Fin 13) LateThresholdFrameSymbol LateThresholdFrameLabel LateThresholdFrameReg where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := after
  initial := lateThresholdFrameInitial
  record symbol := (symbol,LateThresholdCore.initialState)
  read := Prod.fst
  read_record _ := rfl

private def lateThresholdFrameLoad := lateThresholdFrameMove 12 0 (by decide) (some lateThresholdFrameBoundary)
  .source (some (.compute LateThresholdCore.main))
private def lateThresholdFrameOutput := lateThresholdFrameMove 0 12 (by decide) none .output none

private def lateThresholdFrameProgram : LateThresholdFrameLabel → LateThresholdFrameCode
  | .source => lateThresholdFrameLoad.code
  | .compute state => StackIndexEmbedding.statement lateThresholdFrameSlots
      (lateThresholdFrameTag.returningStatement .delimiters (LateThresholdCore.m state))
  | .delimiters => push 12 (fun _ => lateThresholdFrameBoundary)
      (push 12 (fun _ => lateThresholdFrameEnd) (goto fun _ => .output))
  | .output => lateThresholdFrameOutput.code

/-- Run the actual threshold machine and place its result ahead of the preserved suffix. -/
abbrev steinerUnaryLateThresholdFrameMachine : FinTM2 where
  K := Fin 13
  k₀ := 12
  k₁ := 12
  Γ _ := LateThresholdFrameSymbol
  Λ := LateThresholdFrameLabel
  main := .source
  σ := LateThresholdFrameReg
  initialState := lateThresholdFrameInitial
  m := lateThresholdFrameProgram

private abbrev LateThresholdFrameHost := steinerUnaryLateThresholdFrameMachine
private def lateThresholdFrameTapes (live field : LateThresholdFrameWord) : Fin 13 → LateThresholdFrameWord :=
  fun port => if port=12 then live else if port=0 then field else []
private def lateThresholdFrameCfg (label : Option LateThresholdFrameLabel) (live field : LateThresholdFrameWord) : LateThresholdFrameHost.Cfg :=
  ⟨label,lateThresholdFrameInitial,lateThresholdFrameTapes live field⟩
private abbrev LateThresholdFrameRun (first last : LateThresholdFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime LateThresholdFrameHost.step first (some last) ticks

private def lateThresholdFrameOne {first last : LateThresholdFrameHost.Cfg} (step : LateThresholdFrameHost.step first = some last) :
    LateThresholdFrameRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def lateThresholdFrameThen {first middle last : LateThresholdFrameHost.Cfg} {x y : ℕ}
    (before : LateThresholdFrameRun first middle x) (after : LateThresholdFrameRun middle last y) :
    LateThresholdFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem lateThresholdFrameSetLive (live field new : LateThresholdFrameWord) :
    Function.update (lateThresholdFrameTapes live field) 12 new = lateThresholdFrameTapes new field := by
  funext port
  fin_cases port <;> rfl
private theorem lateThresholdFrameSetField (live field new : LateThresholdFrameWord) :
    Function.update (lateThresholdFrameTapes live field) 0 new = lateThresholdFrameTapes live new := by
  funext port
  fin_cases port <;> rfl

private theorem lateThresholdFrameCount (n : ℕ) :
    encodeSteinerUnaryAllVertexCandidates n = List.replicate n (lateThresholdFrameDigit true) := rfl

private def lateThresholdFrameReadCount (n : ℕ) (suffix : LateThresholdFrameWord) :
    let input := encodeSteinerUnaryLateThresholdFrame n suffix
    let count := encodeSteinerUnaryAllVertexCandidates n
    LateThresholdFrameRun (lateThresholdFrameCfg (some .source) input [])
      (lateThresholdFrameCfg (some (.compute LateThresholdCore.main)) suffix count) (n+1) := by
  intro input count
  let tapes := lateThresholdFrameTapes input []
  have run := lateThresholdFrameLoad.runUnary (host := lateThresholdFrameProgram) rfl (lateThresholdFrameDigit true) n
    (lateThresholdFrameBoundary :: suffix) tapes rfl rfl rfl
  change LateThresholdFrameRun (lateThresholdFrameCfg (some .source) input [])
    (⟨some (.compute LateThresholdCore.main),lateThresholdFrameInitial,Function.update (Function.update tapes 0
      ((List.replicate n (lateThresholdFrameDigit true)).reverse ++ [])) 12 suffix⟩ : LateThresholdFrameHost.Cfg) _ at run
  have equal : List.replicate n (lateThresholdFrameDigit true) = count := rfl
  simp only [tapes,lateThresholdFrameSetField,lateThresholdFrameSetLive,List.reverse_replicate,List.append_nil] at run
  rwa [equal] at run

private noncomputable def lateThresholdFrameCompute (n : ℕ) (suffix : LateThresholdFrameWord) :
    LateThresholdFrameRun (lateThresholdFrameCfg (some (.compute LateThresholdCore.main)) suffix (encodeSteinerUnaryAllVertexCandidates n))
      (lateThresholdFrameCfg (some .delimiters) suffix (encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n)))
      (steinerUnaryThinThresholdMachine_polytime.time.eval n) := by
  let extra := lateThresholdFrameTapes suffix []
  let input := encodeSteinerUnaryThinThreshold n
  let output := steinerUnaryThinThresholdAnswer n
  have blank (port : Fin 12) : extra (lateThresholdFrameSlots port) = [] := by
    have small : (lateThresholdFrameSlots port).val < 12 := port.isLt
    have outside : lateThresholdFrameSlots port ≠ 12 := fun same => by rw [same] at small; omega
    simp only [extra,lateThresholdFrameTapes,outside,ite_false,ite_self]
  have loaded := StackIndexEmbedding.mountedReturn_mappedSingleton lateThresholdFrameSlots lateThresholdFrameTag .delimiters
    extra blank (initList LateThresholdCore input) LateThresholdCore.k₀ input (.compute LateThresholdCore.main)
    lateThresholdFrameInitial rfl rfl (fun _ => rfl)
  have halted := StackIndexEmbedding.mountedReturn_mappedSingleton lateThresholdFrameSlots lateThresholdFrameTag .delimiters
    extra blank (haltList LateThresholdCore output) LateThresholdCore.k₁ output .delimiters lateThresholdFrameInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run lateThresholdFrameSlots lateThresholdFrameTag .delimiters extra
    (base := LateThresholdCore.m) (host := lateThresholdFrameProgram) (fun _ => rfl) (steinerUnaryThinThresholdMachine_run n)
  rw [loaded,halted] at run
  have rawIn : input.map lateThresholdFrameDigit = encodeSteinerUnaryAllVertexCandidates n := by
    change (List.replicate n true).map lateThresholdFrameDigit = List.replicate n (lateThresholdFrameDigit true)
    simp only [List.map_replicate]
  have rawOut : output.map lateThresholdFrameDigit = encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n) := by
    change (List.replicate (steinerThinThreshold n) true).map lateThresholdFrameDigit =
      List.replicate (steinerThinThreshold n) (lateThresholdFrameDigit true)
    simp only [List.map_replicate]
  have length : input.length = n := List.length_replicate
  change EvalsToInTime LateThresholdFrameHost.step
    ⟨some (.compute LateThresholdCore.main),lateThresholdFrameInitial,Function.update extra 0 (input.map lateThresholdFrameDigit)⟩
    (some ⟨some .delimiters,lateThresholdFrameInitial,Function.update extra 0 (output.map lateThresholdFrameDigit)⟩)
    (steinerUnaryThinThresholdTime input.length) at run
  simpa only [rawIn,rawOut,length,extra,lateThresholdFrameSetField,lateThresholdFrameCfg,LateThresholdFrameRun,
    steinerUnaryThinThresholdTime_eval] using run

private def lateThresholdFrameFinish (n : ℕ) (suffix : LateThresholdFrameWord) :
    let output := steinerUnaryLateThresholdFrameAnswer n suffix
    let count := encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n)
    LateThresholdFrameRun (lateThresholdFrameCfg (some .delimiters) suffix count)
      (lateThresholdFrameCfg none output []) (count.length+2) := by
  intro output count
  let tail := lateThresholdFrameEnd :: lateThresholdFrameBoundary :: suffix
  have marked : LateThresholdFrameRun (lateThresholdFrameCfg (some .delimiters) suffix count)
      (lateThresholdFrameCfg (some .output) tail count) 1 := by
    apply lateThresholdFrameOne
    change some (⟨some .output,lateThresholdFrameInitial,Function.update (Function.update (lateThresholdFrameTapes suffix count) 12
      (lateThresholdFrameBoundary :: suffix)) 12 tail⟩ : LateThresholdFrameHost.Cfg) = _
    simp only [lateThresholdFrameSetLive,lateThresholdFrameCfg]
    rfl
  let ready := lateThresholdFrameTapes tail count
  have insert := lateThresholdFrameOutput.runAll (host := lateThresholdFrameProgram) rfl count ready rfl rfl
  change EvalsToInTime LateThresholdFrameHost.step (lateThresholdFrameCfg (some .output) tail count)
    (some ⟨none,lateThresholdFrameInitial,Function.update (Function.update ready 12 (count.reverse++tail)) 0 []⟩) _ at insert
  have reversed : count.reverse = count := by simp only [count,lateThresholdFrameCount,List.reverse_replicate]
  have outputShape : count++tail = output := rfl
  have readyOutput : LateThresholdFrameRun (lateThresholdFrameCfg (some .output) tail count)
      (lateThresholdFrameCfg none output []) (count.length+1) := by
    simpa only [reversed,ready,lateThresholdFrameSetLive,lateThresholdFrameSetField,lateThresholdFrameCfg,LateThresholdFrameRun,outputShape] using insert
  simpa only [show 1+(count.length+1)=count.length+2 by omega] using lateThresholdFrameThen marked readyOutput

private theorem lateThresholdFrameOutputCount_le (n : ℕ) :
    (encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n)).length ≤ n := by
  have core := steinerUnaryThinThresholdAnswer_length_le n
  change (List.replicate (steinerThinThreshold n) true).length ≤ n at core
  simpa only [lateThresholdFrameCount,List.length_replicate] using core

/-- The framed threshold uses at most the original unary count and its two markers. -/
theorem steinerUnaryLateThresholdFrameAnswer_length_le (n : ℕ) : (steinerUnaryLateThresholdFrameAnswer n []).length ≤ n+2 := by
  have count := lateThresholdFrameOutputCount_le n
  change (encodeSteinerUnaryAllVertexCandidates (steinerThinThreshold n) ++
    [lateThresholdFrameEnd,lateThresholdFrameBoundary]).length ≤ n+2
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

/-- Compute the fixed cutoff and write the exact late-request threshold field at a polynomial transition bound. -/
noncomputable def steinerUnaryLateThresholdFrameMachine_run (n : ℕ) (suffix : LateThresholdFrameWord) :
    let input := encodeSteinerUnaryLateThresholdFrame n suffix
    let output := steinerUnaryLateThresholdFrameAnswer n suffix
    TM2OutputsInTime steinerUnaryLateThresholdFrameMachine input (some output)
      (steinerUnaryThinThresholdMachine_polytime.time.eval n+2*n+3) := by
  intro input output
  have run := lateThresholdFrameThen (lateThresholdFrameThen (lateThresholdFrameReadCount n suffix)
    (lateThresholdFrameCompute n suffix)) (lateThresholdFrameFinish n suffix)
  have singleton (word : LateThresholdFrameWord) : lateThresholdFrameTapes word [] = fun port => if port=12 then word else [] := by
    funext port
    simp only [lateThresholdFrameTapes,ite_self]
  have start : lateThresholdFrameCfg (some .source) input [] = initList LateThresholdFrameHost input :=
    congrArg (TM2.Cfg.mk (some LateThresholdFrameLabel.source) lateThresholdFrameInitial) (singleton input)
  have stop : lateThresholdFrameCfg none output [] = haltList LateThresholdFrameHost output :=
    congrArg (TM2.Cfg.mk none lateThresholdFrameInitial) (singleton output)
  rw [start,stop] at run
  have countFits := lateThresholdFrameOutputCount_le n
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

end OnlineReachabilityPreservers
