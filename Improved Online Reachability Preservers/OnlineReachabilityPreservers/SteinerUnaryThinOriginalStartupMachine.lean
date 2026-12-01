import OnlineReachabilityPreservers.SteinerUnaryThinOriginalParametersMachine
import OnlineReachabilityPreservers.SteinerUnaryThinStartupArchiveMachine

/-! Initialize the thin reveal worker from the original graph and finite seed. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOriginalStartupSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinOriginalStartupWord := List ThinOriginalStartupSymbol
private abbrev ThinOriginalStartupPorts := Fin (63+6)
private abbrev ThinOriginalStartupParams (height : ℕ) := steinerUnaryThinOriginalParametersMachine height
private abbrev ThinOriginalStartupCopies := steinerUnaryThinStartupArchiveMachine
private instance : Fintype ThinOriginalStartupSymbol := ThinOriginalStartupCopies.Γk₀Fin
private instance : DecidableEq ThinOriginalStartupSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (ThinOriginalStartupParams 0).Λ := (ThinOriginalStartupParams 0).ΛFin
private instance : Fintype (ThinOriginalStartupParams 0).σ := (ThinOriginalStartupParams 0).σFin
private instance : Fintype ThinOriginalStartupCopies.Λ := ThinOriginalStartupCopies.ΛFin
private instance : Fintype ThinOriginalStartupCopies.σ := ThinOriginalStartupCopies.σFin

private inductive ThinOriginalStartupLabel where
  | parameters (state : (ThinOriginalStartupParams 0).Λ) | gate | archive (state : ThinOriginalStartupCopies.Λ)
  deriving Fintype

private abbrev ThinOriginalStartupRegister :=
  Option ThinOriginalStartupSymbol × (ThinOriginalStartupParams 0).σ × ThinOriginalStartupCopies.σ
private abbrev ThinOriginalStartupCode :=
  StackMachineTag.Program ThinOriginalStartupPorts ThinOriginalStartupSymbol ThinOriginalStartupLabel ThinOriginalStartupRegister
private def thinOriginalStartupInitial : ThinOriginalStartupRegister :=
  (none,(ThinOriginalStartupParams 0).initialState,ThinOriginalStartupCopies.initialState)
private def thinOriginalStartupParamSlots : Fin 63 ↪ ThinOriginalStartupPorts := Fin.castAddEmb 6

private def thinOriginalStartupParamTag : StackMachineTag ThinOriginalStartupSymbol ThinOriginalStartupSymbol
    (ThinOriginalStartupParams 0).Λ ThinOriginalStartupLabel (ThinOriginalStartupParams 0).σ ThinOriginalStartupRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister param := (none,param,ThinOriginalStartupCopies.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .parameters
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalStartupArchiveTag : StackMachineTag ThinOriginalStartupSymbol ThinOriginalStartupSymbol
    ThinOriginalStartupCopies.Λ ThinOriginalStartupLabel ThinOriginalStartupCopies.σ ThinOriginalStartupRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister archive := (none,(ThinOriginalStartupParams 0).initialState,archive)
  readRegister := fun r => r.2.2
  writeLabel := .archive
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginalStartupArchiveEntry : ThinOriginalStartupLabel := .archive ThinOriginalStartupCopies.main
private def thinOriginalStartupProgram (height : ℕ) : ThinOriginalStartupLabel → ThinOriginalStartupCode
  | .parameters state => StackIndexEmbedding.statement thinOriginalStartupParamSlots
      (thinOriginalStartupParamTag.returningStatement .gate ((ThinOriginalStartupParams height).m state))
  | .gate => peek 4 (fun _ current => (current,(ThinOriginalStartupParams 0).initialState,ThinOriginalStartupCopies.initialState)) <|
      branch (fun r => decide (r.1=some (steinerLateSeedStatusTag .ready)))
        (load (fun _ => thinOriginalStartupInitial) (goto fun _ => thinOriginalStartupArchiveEntry))
        (load (fun _ => thinOriginalStartupInitial) halt)
  | .archive state => thinOriginalStartupArchiveTag.statement (ThinOriginalStartupCopies.m state)

/-- Mount the reverse-copy pass directly on the live output of original parameter preparation. -/
abbrev steinerUnaryThinOriginalStartupMachine (height : ℕ) : FinTM2 where
  K := ThinOriginalStartupPorts
  k₀ := 5
  k₁ := 67
  Γ _ := ThinOriginalStartupSymbol
  Λ := ThinOriginalStartupLabel
  σ := ThinOriginalStartupRegister
  main := .parameters (ThinOriginalStartupParams height).main
  initialState := thinOriginalStartupInitial
  m := thinOriginalStartupProgram height

private abbrev ThinOriginalStartupHost := steinerUnaryThinOriginalStartupMachine
private abbrev ThinOriginalStartupRun {height : ℕ} (first last : (ThinOriginalStartupHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinOriginalStartupHost height).step first (some last) ticks
private def thinOriginalStartupExtend (tapes : Fin 63 → ThinOriginalStartupWord) : ThinOriginalStartupPorts → ThinOriginalStartupWord :=
  Fin.addCases tapes (fun _ : Fin 6 => [])

/-- Start with the original graph and finite tape on the single input bank. -/
def steinerUnaryThinOriginalStartupStart (height : ℕ) (input : ThinOriginalStartupWord) : (ThinOriginalStartupHost height).Cfg :=
  ⟨some (ThinOriginalStartupHost height).main,thinOriginalStartupInitial,
    thinOriginalStartupExtend (steinerUnaryThinOriginalParametersStart height input).stk⟩

/-- A failed seed reply preserves all original fields and keeps archive banks vacant. -/
def steinerUnaryThinOriginalStartupFailed (height : ℕ) (param : (ThinOriginalStartupParams height).Cfg) :
    (ThinOriginalStartupHost height).Cfg :=
  ⟨none,thinOriginalStartupInitial,thinOriginalStartupExtend param.stk⟩

/-- The ready reply adds the five reverse archives to the original parameters and cache. -/
def steinerUnaryThinOriginalStartupReady (height : ℕ) (param : (ThinOriginalStartupParams height).Cfg) :
    (ThinOriginalStartupHost height).Cfg :=
  ⟨none,thinOriginalStartupInitial,(steinerUnaryThinStartupArchiveHalted param.stk).stk⟩

private def thinOriginalStartupThen {height : ℕ} {first middle last : (ThinOriginalStartupHost height).Cfg} {x y : ℕ}
    (before : ThinOriginalStartupRun first middle x) (after : ThinOriginalStartupRun middle last y) :
    ThinOriginalStartupRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinOriginalStartupParamMounted (height : ℕ) (state : (ThinOriginalStartupParams height).Cfg) :
    (ThinOriginalStartupHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinOriginalStartupParamSlots thinOriginalStartupParamTag .gate (fun _ => []) state

private theorem thinOriginalStartupParamMounted_tapes (height : ℕ) (state : (ThinOriginalStartupParams height).Cfg) :
    (thinOriginalStartupParamMounted height state).stk=thinOriginalStartupExtend state.stk := by
  change StackIndexEmbedding.tapesAt thinOriginalStartupParamSlots (fun i => (state.stk i).map id) (fun _ => [])=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    simp only [thinOriginalStartupExtend,Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinOriginalStartupParamSlots state.stk (fun _ => []) (thinOriginalStartupParamSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinOriginalStartupExtend,Fin.addCases_right]
    · intro child same
      have values := congrArg (Fin.val : ThinOriginalStartupPorts→ℕ) same
      change child.val=63+i.val at values
      omega

private def thinOriginalStartupArchiveMounted (height : ℕ) (state : ThinOriginalStartupCopies.Cfg) :
    (ThinOriginalStartupHost height).Cfg := thinOriginalStartupArchiveTag.configuration state

private theorem thinOriginalStartupArchiveMounted_tapes (height : ℕ) (state : ThinOriginalStartupCopies.Cfg) :
    (thinOriginalStartupArchiveMounted height state).stk=state.stk := by
  change (fun i => (state.stk i).map id)=state.stk
  simp

private noncomputable def thinOriginalStartupParamRun (height : ℕ) (input : ThinOriginalStartupWord)
    {param : (ThinOriginalStartupParams height).Cfg}
    (run : EvalsToInTime (ThinOriginalStartupParams height).step (steinerUnaryThinOriginalParametersStart height input)
      (some param) ((steinerUnaryThinOriginalParametersClock height).eval input.length)) :
    ThinOriginalStartupRun (steinerUnaryThinOriginalStartupStart height input) (thinOriginalStartupParamMounted height param)
      ((steinerUnaryThinOriginalParametersClock height).eval input.length) := by
  have child := StackIndexEmbedding.mountedReturn_run thinOriginalStartupParamSlots thinOriginalStartupParamTag .gate
    (fun _ => []) (base := (ThinOriginalStartupParams height).m) (host := thinOriginalStartupProgram height) (fun _ => rfl) run
  let initial := steinerUnaryThinOriginalParametersStart height input
  change ThinOriginalStartupRun (thinOriginalStartupParamMounted height initial) (thinOriginalStartupParamMounted height param) _ at child
  have start : thinOriginalStartupParamMounted height initial=steinerUnaryThinOriginalStartupStart height input :=
    congrArg (TM2.Cfg.mk (some (ThinOriginalStartupHost height).main) thinOriginalStartupInitial)
      (thinOriginalStartupParamMounted_tapes height initial)
  rw [start] at child
  exact child

private def thinOriginalStartupGate (height : ℕ) (param : (ThinOriginalStartupParams height).Cfg) (ended : param.l=none) :
    ThinOriginalStartupRun (thinOriginalStartupParamMounted height param)
      ⟨if (param.stk 4).head?=some (steinerLateSeedStatusTag .ready) then some thinOriginalStartupArchiveEntry else none,
        thinOriginalStartupInitial,thinOriginalStartupExtend param.stk⟩ 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have gate : (thinOriginalStartupParamMounted height param).l=some ThinOriginalStartupLabel.gate :=
    thinOriginalStartupParamTag.returningConfiguration_label_of_halt .gate param ended
  have status : thinOriginalStartupExtend param.stk 4=param.stk 4 := rfl
  change ((thinOriginalStartupParamMounted height param).l.map fun l => TM2.stepAux (thinOriginalStartupProgram height l)
    (thinOriginalStartupParamMounted height param).var (thinOriginalStartupParamMounted height param).stk) = _
  rw [gate,thinOriginalStartupParamMounted_tapes]
  simp only [Option.map_some,thinOriginalStartupProgram,TM2.stepAux,status]
  split_ifs with ready
  · simp only [ready,decide_true,Bool.cond_true]
    rfl
  · simp only [ready,decide_false,Bool.cond_false]
    rfl

/-- The extra five linear scans keep original initialization polynomial at fixed height. -/
noncomputable def steinerUnaryThinOriginalStartupClock (height : ℕ) : Polynomial ℕ :=
  let params := steinerUnaryThinOriginalParametersClock height
  params+Polynomial.C 10*(Polynomial.X+Polynomial.C (steinerFinTM2PushBound (ThinOriginalStartupParams height))*params)+Polynomial.C 11

/-- The ready parameter return transfers its live five forward words to the archive worker. -/
noncomputable def steinerUnaryThinOriginalStartupMachine_accept (height : ℕ) (input : ThinOriginalStartupWord)
    (param : (ThinOriginalStartupParams height).Cfg) (ended : param.l=none)
    (status : (param.stk 4).head?=some (steinerLateSeedStatusTag .ready))
    (run : EvalsToInTime (ThinOriginalStartupParams height).step (steinerUnaryThinOriginalParametersStart height input)
      (some param) ((steinerUnaryThinOriginalParametersClock height).eval input.length)) :
    ThinOriginalStartupRun (steinerUnaryThinOriginalStartupStart height input) (steinerUnaryThinOriginalStartupReady height param)
      ((steinerUnaryThinOriginalStartupClock height).eval input.length) := by
  let first := steinerUnaryThinStartupArchiveStart param.stk
  let last := steinerUnaryThinStartupArchiveHalted param.stk
  have init := thinOriginalStartupParamRun height input run
  have start : thinOriginalStartupArchiveMounted height first=
      ⟨some thinOriginalStartupArchiveEntry,thinOriginalStartupInitial,thinOriginalStartupExtend param.stk⟩ :=
    congrArg (TM2.Cfg.mk (some thinOriginalStartupArchiveEntry) thinOriginalStartupInitial)
      ((thinOriginalStartupArchiveMounted_tapes height first).trans (steinerUnaryThinStartupArchiveStart_tapes param.stk))
  have gate : ThinOriginalStartupRun (thinOriginalStartupParamMounted height param)
      (thinOriginalStartupArchiveMounted height first) 1 := by
    have step := thinOriginalStartupGate height param ended
    simp only [ite_eq_left status] at step
    rw [start]
    exact step
  have copies := thinOriginalStartupArchiveTag.evaluation (base := ThinOriginalStartupCopies.m)
    (host := thinOriginalStartupProgram height) (fun _ => rfl) (steinerUnaryThinStartupArchiveMachine_run param.stk)
  change ThinOriginalStartupRun (thinOriginalStartupArchiveMounted height first) (thinOriginalStartupArchiveMounted height last)
    (steinerUnaryThinStartupArchiveTime param.stk) at copies
  have finish : thinOriginalStartupArchiveMounted height last=steinerUnaryThinOriginalStartupReady height param :=
    congrArg (TM2.Cfg.mk none thinOriginalStartupInitial) (thinOriginalStartupArchiveMounted_tapes height last)
  rw [finish] at copies
  have all := thinOriginalStartupThen (thinOriginalStartupThen init gate) copies
  let work := (steinerUnaryThinOriginalParametersClock height).eval input.length
  let growth := steinerFinTM2PushBound (ThinOriginalStartupParams height)
  have a := steinerFinTM2FrameLength_le (ThinOriginalStartupParams height) run 12
  have b := steinerFinTM2FrameLength_le (ThinOriginalStartupParams height) run 58
  have c := steinerFinTM2FrameLength_le (ThinOriginalStartupParams height) run 39
  have d := steinerFinTM2FrameLength_le (ThinOriginalStartupParams height) run 37
  have e := steinerFinTM2FrameLength_le (ThinOriginalStartupParams height) run 53
  change (param.stk 12).length≤0+growth*work at a
  change (param.stk 58).length≤0+growth*work at b
  change (param.stk 39).length≤0+growth*work at c
  change (param.stk 37).length≤0+growth*work at d
  change (param.stk 53).length≤0+growth*work at e
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinOriginalStartupClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  change work+1+steinerUnaryThinStartupArchiveTime param.stk≤work+10*(input.length+growth*work)+11
  unfold steinerUnaryThinStartupArchiveTime
  omega

/-- Rejected seed replies leave the reverse-copy stage dormant. -/
noncomputable def steinerUnaryThinOriginalStartupMachine_reject (height : ℕ) (input : ThinOriginalStartupWord)
    (param : (ThinOriginalStartupParams height).Cfg) (ended : param.l=none)
    (reject : (param.stk 4).head?≠some (steinerLateSeedStatusTag .ready))
    (run : EvalsToInTime (ThinOriginalStartupParams height).step (steinerUnaryThinOriginalParametersStart height input)
      (some param) ((steinerUnaryThinOriginalParametersClock height).eval input.length)) :
    ThinOriginalStartupRun (steinerUnaryThinOriginalStartupStart height input) (steinerUnaryThinOriginalStartupFailed height param)
      ((steinerUnaryThinOriginalStartupClock height).eval input.length) := by
  have gate := thinOriginalStartupGate height param ended
  simp only [ite_eq_right reject] at gate
  change ThinOriginalStartupRun _ (steinerUnaryThinOriginalStartupFailed height param) _ at gate
  have all := thinOriginalStartupThen (thinOriginalStartupParamRun height input run) gate
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinOriginalStartupClock,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- The live tape layout for the ready reply, with the original parameters occupying the lower bank. -/
theorem steinerUnaryThinOriginalStartupReady_tapes (height : ℕ) (param : (ThinOriginalStartupParams height).Cfg) :
    (steinerUnaryThinOriginalStartupReady height param).stk=Fin.addCases param.stk
      (![ (param.stk 12).reverse,(param.stk 58).reverse,(param.stk 39).reverse,
          (param.stk 37).reverse,(param.stk 53).reverse,[] ] : Fin 6 → ThinOriginalStartupWord) :=
  steinerUnaryThinStartupArchiveHalted_tapes param.stk

end OnlineReachabilityPreservers
