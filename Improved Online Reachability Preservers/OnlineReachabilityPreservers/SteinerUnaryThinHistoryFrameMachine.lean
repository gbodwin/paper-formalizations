import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine
import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Assemble the novelty query directly from the arriving pair and saved history. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinHistorySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev ThinHistoryWord := List ThinHistorySymbol
private instance : Inhabited ThinHistorySymbol := ⟨Sum.inl ()⟩
private instance : Fintype ThinHistorySymbol := steinerUnaryForestOriginalDemandFreshMachine.Γk₀Fin
private abbrev ThinHistoryClone := steinerStackWordClone ThinHistorySymbol
private instance : Fintype ThinHistoryClone.Λ := ThinHistoryClone.ΛFin

private inductive ThinHistoryField where
  | seen | demand
  deriving DecidableEq

private instance : Fintype ThinHistoryField where
  elems := {.seen,.demand}
  complete := by intro part; cases part <;> decide

private inductive ThinHistoryLabel where
  | initialize
  | clone (field : ThinHistoryField) (phase : ThinHistoryClone.Λ)
  | finish
  deriving Fintype

private abbrev ThinHistoryProgram :=
  StackMachineTag.Program (Fin 5) ThinHistorySymbol ThinHistoryLabel (Option ThinHistorySymbol)

private def thinHistorySource (part : ThinHistoryField) (demand seen : ThinHistoryWord) : ThinHistoryWord :=
  match part with
  | .seen => seen
  | .demand => demand

private def thinHistorySlots (part : ThinHistoryField) : Fin 4 ↪ Fin 5 :=
  match part with
  | .seen => ⟨![1,2,3,4],by decide⟩
  | .demand => ⟨![0,2,3,4],by decide⟩

private def thinHistoryReturn (part : ThinHistoryField) : ThinHistoryLabel :=
  match part with
  | .seen => .clone .demand ThinHistoryClone.main
  | .demand => .finish

private def thinHistoryTag (part : ThinHistoryField) :
    StackMachineTag ThinHistorySymbol ThinHistorySymbol ThinHistoryClone.Λ ThinHistoryLabel
      ThinHistoryClone.σ (Option ThinHistorySymbol) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .clone part
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinHistoryDivider : ThinHistorySymbol := Sum.inl ()

private def thinHistoryProgram : ThinHistoryLabel → ThinHistoryProgram
  | .initialize => push 4 (fun _ => thinHistoryDivider) (goto fun _ => .clone .seen ThinHistoryClone.main)
  | .clone part phase => StackIndexEmbedding.statement (thinHistorySlots part)
      ((thinHistoryTag part).returningStatement (thinHistoryReturn part) (ThinHistoryClone.m phase))
  | .finish => halt

/-- Prepend the candidate and its chronological admitted history to the novelty-query suffix. -/
abbrev steinerUnaryThinHistoryFrameMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := ThinHistorySymbol
  Λ := ThinHistoryLabel
  σ := Option ThinHistorySymbol
  main := .initialize
  initialState := none
  m := thinHistoryProgram

private abbrev ThinHistoryHost := steinerUnaryThinHistoryFrameMachine

private def thinHistoryTapes (demand seen output : ThinHistoryWord) : Fin 5 → ThinHistoryWord :=
  ![demand,seen,[],[],output]

private def thinHistoryCfg (stage : Option ThinHistoryLabel) (demand seen output : ThinHistoryWord) :
    ThinHistoryHost.Cfg := ⟨stage,none,thinHistoryTapes demand seen output⟩

/-- The candidate, chronological history and opaque suffix are supplied on separate tapes. -/
def steinerUnaryThinHistoryFrameStart (demand seen suffix : List SteinerForestScheduledLegEndpointSymbol) :
    ThinHistoryHost.Cfg := thinHistoryCfg (some ThinHistoryHost.main) demand seen suffix

/-- The source tapes are restored and tape four contains the combined frame. -/
def steinerUnaryThinHistoryFrameHalted (demand seen output : List SteinerForestScheduledLegEndpointSymbol) :
    ThinHistoryHost.Cfg := thinHistoryCfg none demand seen output

private abbrev ThinHistoryRun (beginning finished : ThinHistoryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinHistoryHost.step beginning (some finished) ticks

private def thinHistoryThen {first middle last : ThinHistoryHost.Cfg} {x y : ℕ}
    (left : ThinHistoryRun first middle x) (right : ThinHistoryRun middle last y) :
    ThinHistoryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private theorem thinHistoryMount (part : ThinHistoryField) (demand seen old new : ThinHistoryWord) :
    StackIndexEmbedding.tapesAt (thinHistorySlots part) ![thinHistorySource part demand seen,[],[],new]
      (thinHistoryTapes demand seen old) = thinHistoryTapes demand seen new := by
  funext port
  by_cases found : ∃ j, thinHistorySlots part j=port
  · obtain ⟨j,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    cases part <;> fin_cases j <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j same => found ⟨j,same⟩)]
    have outside : port≠4 := fun same => found ⟨3,by cases part <;> exact same.symm⟩
    fin_cases port <;> first | rfl | exact (outside rfl).elim

private theorem thinHistoryMounted (part : ThinHistoryField) (demand seen old new : ThinHistoryWord)
    (cfg : ThinHistoryClone.Cfg) (stage : ThinHistoryLabel)
    (label : ((thinHistoryTag part).returningConfiguration (thinHistoryReturn part) cfg).l=some stage)
    (reg : cfg.var=none) (chart : cfg.stk=![thinHistorySource part demand seen,[],[],new]) :
    StackIndexEmbedding.mountedReturn (thinHistorySlots part) (thinHistoryTag part) (thinHistoryReturn part)
      (thinHistoryTapes demand seen old) cfg = thinHistoryCfg (some stage) demand seen new := by
  change (⟨((thinHistoryTag part).returningConfiguration (thinHistoryReturn part) cfg).l,cfg.var,
    StackIndexEmbedding.tapesAt (thinHistorySlots part) (fun j => (cfg.stk j).map id)
      (thinHistoryTapes demand seen old)⟩ : ThinHistoryHost.Cfg)=_
  simp only [List.map_id]
  rw [label,reg,chart,thinHistoryMount]
  rfl

private noncomputable def thinHistoryCloneRun (part : ThinHistoryField) (demand seen tail : ThinHistoryWord) :
    let word := thinHistorySource part demand seen
    ThinHistoryRun (thinHistoryCfg (some (.clone part ThinHistoryClone.main)) demand seen tail)
      (thinHistoryCfg (some (thinHistoryReturn part)) demand seen (word++tail)) (3*word.length+3) := by
  intro word
  let first := steinerStackWordCloneStart word tail
  let last := steinerStackWordCloneHalted word tail
  have run := StackIndexEmbedding.mountedReturn_run (thinHistorySlots part) (thinHistoryTag part)
    (thinHistoryReturn part) (thinHistoryTapes demand seen tail) (base := ThinHistoryClone.m)
    (host := thinHistoryProgram) (fun _ => rfl) (steinerStackWordClone_run word tail)
  rw [thinHistoryMounted part demand seen tail tail first (.clone part ThinHistoryClone.main) rfl rfl rfl,
      thinHistoryMounted part demand seen tail (word++tail) last (thinHistoryReturn part) rfl rfl rfl] at run
  exact run

/-- Two three-pass word clones form the exact frame in linear time. -/
noncomputable def steinerUnaryThinHistoryFrameMachine_run
    (demand seen suffix : List SteinerForestScheduledLegEndpointSymbol) :
    ThinHistoryRun (steinerUnaryThinHistoryFrameStart demand seen suffix)
      (steinerUnaryThinHistoryFrameHalted demand seen ((demand++seen)++thinHistoryDivider::suffix))
      (3*(demand.length+seen.length)+8) := by
  let first := thinHistoryDivider::suffix
  let second := seen++first
  let final := demand++second
  have divider : ThinHistoryRun (steinerUnaryThinHistoryFrameStart demand seen suffix)
      (thinHistoryCfg (some (.clone .seen ThinHistoryClone.main)) demand seen first) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinHistoryProgram .initialize) none (thinHistoryTapes demand seen suffix))=_
    simp only [thinHistoryProgram,TM2.stepAux]
    congr 2
    funext port
    fin_cases port <;> rfl
  have a := thinHistoryCloneRun .seen demand seen first
  have b := thinHistoryCloneRun .demand demand seen second
  have finish : ThinHistoryRun (thinHistoryCfg (some .finish) demand seen final)
      (thinHistoryCfg none demand seen final) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  simp only [thinHistorySource,thinHistoryReturn] at a b
  have combined := thinHistoryThen (thinHistoryThen (thinHistoryThen divider a) b) finish
  have time : 1+(3*seen.length+3)+(3*demand.length+3)+1=3*(demand.length+seen.length)+8 := by omega
  simpa only [steinerUnaryThinHistoryFrameHalted,final,second,first,List.append_assoc,time] using combined

/-- The frame is exactly the novelty input used by the binary admission machine. -/
noncomputable def steinerUnaryThinHistoryFrameOriginal_run {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let word := steinerForestOriginalRoundArrivalWord demand
    let history := seen.flatMap steinerForestOriginalRoundArrivalWord
    ThinHistoryRun (steinerUnaryThinHistoryFrameStart word history suffix)
      (steinerUnaryThinHistoryFrameHalted word history (encodeSteinerForestOriginalDemandFresh demand seen suffix))
      (6*n*(seen.length+1)+8) := by
  intro word history
  have executed := steinerUnaryThinHistoryFrameMachine_run word history suffix
  have frame : (word++history)++thinHistoryDivider::suffix = encodeSteinerForestOriginalDemandFresh demand seen suffix := rfl
  rw [frame] at executed
  have length := steinerUnaryThinAdmission_history_length demand seen
  change ((word++history)++[thinHistoryDivider]).length≤2*n*(seen.length+1)+1 at length
  simp only [List.length_append,List.length_singleton] at length
  have time : 3*(word.length+history.length)+8≤6*n*(seen.length+1)+8 := by
    calc
      _ ≤ 3*(2*n*(seen.length+1))+8 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (by omega)) 8
      _ = _ := by ring
  exact ⟨executed.toEvalsTo,executed.steps_le_m.trans time⟩

end OnlineReachabilityPreservers
