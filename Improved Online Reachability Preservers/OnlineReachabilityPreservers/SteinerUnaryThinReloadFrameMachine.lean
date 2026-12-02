import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine

/-! Restore the three read-only words for the next native admission. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinReloadSymbol := SteinerThinAdmissionSymbol
private abbrev ThinReloadWord := List ThinReloadSymbol
private abbrev ThinReloadPorts := Fin 87

private instance : Inhabited ThinReloadSymbol := ⟨Sum.inl (Sum.inl ())⟩
private instance : Fintype ThinReloadSymbol := steinerUnaryThinAdmissionMachine.Γk₀Fin
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : DecidableEq SteinerForestScheduledLegEndpointSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledJobChoiceSymbol)))
private instance : DecidableEq ThinReloadSymbol :=
  inferInstanceAs (DecidableEq (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledLegEndpointSymbol))

private abbrev ThinReloadClone := steinerStackWordClone ThinReloadSymbol
private instance : Fintype ThinReloadClone.Λ := ThinReloadClone.ΛFin

private inductive ThinReloadLabel where
  | copy (field : Fin 3) (phase : ThinReloadClone.Λ)
  | finish
  deriving Fintype

private abbrev ThinReloadProgram :=
  StackMachineTag.Program ThinReloadPorts ThinReloadSymbol ThinReloadLabel ThinReloadClone.σ

private def thinReloadSlots (field : Fin 3) : Fin 4 ↪ ThinReloadPorts :=
  ⟨![(![82,83,84] : Fin 3 → ThinReloadPorts) field,85,86,
    (![62,68,71] : Fin 3 → ThinReloadPorts) field],by fin_cases field <;> decide⟩

private def thinReloadNext (field : Fin 3) : ThinReloadLabel :=
  (![.copy 1 ThinReloadClone.main,.copy 2 ThinReloadClone.main,.finish] : Fin 3 → ThinReloadLabel) field

private def thinReloadTag (field : Fin 3) :
    StackMachineTag ThinReloadSymbol ThinReloadSymbol ThinReloadClone.Λ
      ThinReloadLabel ThinReloadClone.σ ThinReloadClone.σ where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .copy field
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinReloadProgram : ThinReloadLabel → ThinReloadProgram
  | .copy field phase => StackIndexEmbedding.statement (thinReloadSlots field)
      ((thinReloadTag field).returningStatement (thinReloadNext field) (ThinReloadClone.m phase))
  | .finish => halt

/-- Reload the graph, cutoff bits and vertex count from distinct saved tapes. -/
abbrev steinerUnaryThinReloadFrameMachine : FinTM2 where
  K := ThinReloadPorts
  k₀ := 82
  k₁ := 62
  Γ _ := ThinReloadSymbol
  Λ := ThinReloadLabel
  σ := ThinReloadClone.σ
  main := .copy 0 ThinReloadClone.main
  initialState := ThinReloadClone.initialState
  m := thinReloadProgram

private abbrev ThinReloadHost := steinerUnaryThinReloadFrameMachine
private abbrev ThinReloadTapes := ThinReloadPorts → ThinReloadWord
private abbrev ThinReloadRun (first last : ThinReloadHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinReloadHost.step first (some last) time

private def thinReloadCfg (phase : Option ThinReloadLabel) (tapes : ThinReloadTapes) : ThinReloadHost.Cfg :=
  ⟨phase,ThinReloadClone.initialState,tapes⟩

def steinerUnaryThinReloadFrameStart (tapes : ThinReloadTapes) : ThinReloadHost.Cfg :=
  thinReloadCfg (some ThinReloadHost.main) tapes

/-- Only the three designated admission input tapes change. -/
def steinerUnaryThinReloadFrameTapes (tapes : ThinReloadTapes) : ThinReloadTapes :=
  Function.update
    (Function.update (Function.update tapes 62 (tapes 82++tapes 62)) 68 (tapes 83++tapes 68))
    71 (tapes 84++tapes 71)

def steinerUnaryThinReloadFrameHalted (tapes : ThinReloadTapes) : ThinReloadHost.Cfg :=
  thinReloadCfg none (steinerUnaryThinReloadFrameTapes tapes)

private theorem thinReloadOutside {field : Fin 3} (tapes : ThinReloadTapes) (active : Fin 4 → ThinReloadWord)
    (target : ThinReloadTapes) (within : ∀ i, active i=target (thinReloadSlots field i))
    (outside : ∀ i, (∀ j, thinReloadSlots field j≠i) → tapes i=target i) :
    StackIndexEmbedding.tapesAt (thinReloadSlots field) active tapes=target := by
  funext i
  by_cases used : ∃ j, thinReloadSlots field j=i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,within]
  · have other (j : Fin 4) : thinReloadSlots field j≠i := fun eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ other,outside _ other]

private noncomputable def thinReloadStage (field : Fin 3) (tapes : ThinReloadTapes)
    (scratch₁ : tapes 85 = []) (scratch₂ : tapes 86 = []) :
    let source := thinReloadSlots field 0
    let destination := thinReloadSlots field 3
    let next := Function.update tapes destination (tapes source++tapes destination)
    ThinReloadRun (thinReloadCfg (some (.copy field ThinReloadClone.main)) tapes)
      (thinReloadCfg (some (thinReloadNext field)) next) (3*(tapes source).length+3) := by
  intro source destination next
  let first := steinerStackWordCloneStart (tapes source) (tapes destination)
  let last := steinerStackWordCloneHalted (tapes source) (tapes destination)
  have computed := steinerStackWordClone_run (tapes source) (tapes destination)
  have mounted := StackIndexEmbedding.mountedReturn_run (thinReloadSlots field) (thinReloadTag field)
    (thinReloadNext field) tapes (base := ThinReloadClone.m) (host := thinReloadProgram) (fun _ => rfl) computed
  have begin : StackIndexEmbedding.mountedReturn (thinReloadSlots field) (thinReloadTag field)
      (thinReloadNext field) tapes first = thinReloadCfg (some (.copy field ThinReloadClone.main)) tapes := by
    change (⟨some (.copy field ThinReloadClone.main),ThinReloadClone.initialState,
      StackIndexEmbedding.tapesAt (thinReloadSlots field) (fun i => (first.stk i).map id) tapes⟩ : ThinReloadHost.Cfg)=_
    simp only [List.map_id]
    have align : StackIndexEmbedding.tapesAt (thinReloadSlots field) first.stk tapes=tapes := by
      apply thinReloadOutside
      · intro i
        fin_cases i
        · rfl
        · exact scratch₁.symm
        · exact scratch₂.symm
        · rfl
      · intro _ _
        rfl
    rw [align]
    rfl
  have endChart : StackIndexEmbedding.mountedReturn (thinReloadSlots field) (thinReloadTag field)
      (thinReloadNext field) tapes last = thinReloadCfg (some (thinReloadNext field)) next := by
    change (⟨some (thinReloadNext field),ThinReloadClone.initialState,
      StackIndexEmbedding.tapesAt (thinReloadSlots field) (fun i => (last.stk i).map id) tapes⟩ : ThinReloadHost.Cfg)=_
    simp only [List.map_id]
    have align : StackIndexEmbedding.tapesAt (thinReloadSlots field) last.stk tapes=next := by
      apply thinReloadOutside
      · intro i
        by_cases written : i=(3 : Fin 4)
        · subst i
          change tapes source++tapes destination = Function.update tapes destination
            (tapes source++tapes destination) destination
          rw [Function.update_self]
        · have distinct : thinReloadSlots field i≠destination := fun eq => written ((thinReloadSlots field).injective eq)
          change last.stk i = Function.update tapes destination (tapes source++tapes destination) (thinReloadSlots field i)
          rw [Function.update_of_ne distinct]
          fin_cases i
          · rfl
          · exact scratch₁.symm
          · exact scratch₂.symm
          · exact (written rfl).elim
      · intro i off
        change tapes i=Function.update tapes destination (tapes source++tapes destination) i
        rw [Function.update_of_ne (Ne.symm (off 3))]
    rw [align]
    rfl
  rw [begin,endChart] at mounted
  exact mounted

private def thinReloadThen {first middle last : ThinReloadHost.Cfg} {m n : ℕ}
    (before : ThinReloadRun first middle m) (after : ThinReloadRun middle last n) : ThinReloadRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Clone the read-only words in order, preserving their sources, the arrival
queue held elsewhere, and the saved admitted history. -/
noncomputable def steinerUnaryThinReloadFrameMachine_run (tapes : ThinReloadTapes)
    (scratch₁ : tapes 85 = []) (scratch₂ : tapes 86 = []) :
    ThinReloadRun (steinerUnaryThinReloadFrameStart tapes) (steinerUnaryThinReloadFrameHalted tapes)
      (3*((tapes 82).length+(tapes 83).length+(tapes 84).length)+10) := by
  let graph := Function.update tapes 62 (tapes 82++tapes 62)
  let bits := Function.update graph 68 (tapes 83++tapes 68)
  let cap := Function.update bits 71 (tapes 84++tapes 71)
  have graphScratch₁ : graph 85=[] := by
    simpa only [graph,Function.update_of_ne (by decide : (85 : ThinReloadPorts)≠62)] using scratch₁
  have graphScratch₂ : graph 86=[] := by
    simpa only [graph,Function.update_of_ne (by decide : (86 : ThinReloadPorts)≠62)] using scratch₂
  have bitsScratch₁ : bits 85=[] := by
    simpa only [bits,Function.update_of_ne (by decide : (85 : ThinReloadPorts)≠68)] using graphScratch₁
  have bitsScratch₂ : bits 86=[] := by
    simpa only [bits,Function.update_of_ne (by decide : (86 : ThinReloadPorts)≠68)] using graphScratch₂
  have graphSrc : graph 83=tapes 83 := by
    simp only [graph,Function.update_of_ne (by decide : (83 : ThinReloadPorts)≠62)]
  have graphDst : graph 68=tapes 68 := by
    simp only [graph,Function.update_of_ne (by decide : (68 : ThinReloadPorts)≠62)]
  have bitsSrc : bits 84=tapes 84 := by
    simp only [bits,graph,Function.update_of_ne (by decide : (84 : ThinReloadPorts)≠68),
      Function.update_of_ne (by decide : (84 : ThinReloadPorts)≠62)]
  have bitsDst : bits 71=tapes 71 := by
    simp only [bits,graph,Function.update_of_ne (by decide : (71 : ThinReloadPorts)≠68),
      Function.update_of_ne (by decide : (71 : ThinReloadPorts)≠62)]
  have first := thinReloadStage 0 tapes scratch₁ scratch₂
  change ThinReloadRun (steinerUnaryThinReloadFrameStart tapes)
    (thinReloadCfg (some (.copy 1 ThinReloadClone.main)) graph) (3*(tapes 82).length+3) at first
  have second := thinReloadStage 1 graph graphScratch₁ graphScratch₂
  change ThinReloadRun (thinReloadCfg (some (.copy 1 ThinReloadClone.main)) graph)
    (thinReloadCfg (some (.copy 2 ThinReloadClone.main)) (Function.update graph 68 (graph 83++graph 68)))
    (3*(graph 83).length+3) at second
  rw [graphSrc,graphDst] at second
  have third := thinReloadStage 2 bits bitsScratch₁ bitsScratch₂
  change ThinReloadRun (thinReloadCfg (some (.copy 2 ThinReloadClone.main)) bits)
    (thinReloadCfg (some .finish) (Function.update bits 71 (bits 84++bits 71)))
    (3*(bits 84).length+3) at third
  rw [bitsSrc,bitsDst] at third
  have stop : ThinReloadRun (thinReloadCfg (some .finish) cap) (steinerUnaryThinReloadFrameHalted tapes) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  have joined := thinReloadThen (thinReloadThen (thinReloadThen first second) third) stop
  have clock : (3*(tapes 82).length+3)+(3*(tapes 83).length+3)+(3*(tapes 84).length+3)+1 =
      3*((tapes 82).length+(tapes 83).length+(tapes 84).length)+10 := by omega
  simpa only [clock] using joined

end OnlineReachabilityPreservers
