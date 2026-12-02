import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerUnaryThinProbeArrivalMachine

/-! Clear the reused admission frame while retaining the admitted history. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinResetSymbol := SteinerThinAdmissionSymbol
private abbrev ThinResetWord := List ThinResetSymbol
private abbrev ThinResetPorts := Fin (81+1)

private instance : Fintype ThinResetSymbol := steinerUnaryThinProbeArrivalMachine.Γk₀Fin

private def thinResetMark : ThinResetSymbol := Sum.inl (Sum.inl ())
private def thinResetSlots : Fin 81 ↪ ThinResetPorts := (73 : ThinResetPorts).succAboveEmb

private def thinResetDrain : StackTapeDrain (Fin 81) ThinResetSymbol Unit (Option ThinResetSymbol) where
  ports := List.finRange 81
  complete := List.mem_finRange
  output := 0
  mark := thinResetMark
  again := ()
  initial := none
  record := id
  read := id
  read_record _ := rfl

private inductive ThinResetLabel where
  | drain | finish
  deriving DecidableEq

private instance : Fintype ThinResetLabel where
  elems := {.drain,.finish}
  complete stage := by cases stage <;> decide

private abbrev ThinResetProgram :=
  StackMachineTag.Program ThinResetPorts ThinResetSymbol ThinResetLabel (Option ThinResetSymbol)

private def thinResetTag :
    StackMachineTag ThinResetSymbol ThinResetSymbol Unit ThinResetLabel
      (Option ThinResetSymbol) (Option ThinResetSymbol) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := fun _ => .drain
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinResetProgram : ThinResetLabel → ThinResetProgram
  | .drain => StackIndexEmbedding.statement thinResetSlots (thinResetTag.returningStatement .finish thinResetDrain.code)
  | .finish => pop 0 (fun _ _ => none) halt

/-- Clear every admission tape except the newest-first history on tape 73. -/
abbrev steinerUnaryThinHistoryResetMachine : FinTM2 where
  K := ThinResetPorts
  k₀ := 73
  k₁ := 73
  Γ _ := ThinResetSymbol
  Λ := ThinResetLabel
  σ := Option ThinResetSymbol
  main := .drain
  initialState := none
  m := thinResetProgram

private abbrev ThinResetHost := steinerUnaryThinHistoryResetMachine
private abbrev ThinResetRun (first last : ThinResetHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinResetHost.step first (some last) time

/-- Start the reset with an arbitrary admission frame. -/
def steinerUnaryThinHistoryResetStart (tapes : ThinResetPorts → ThinResetWord) : ThinResetHost.Cfg :=
  ⟨some .drain,none,tapes⟩

/-- The saved history does not contribute to the reset clock. -/
def steinerUnaryThinHistoryResetTime (tapes : ThinResetPorts → ThinResetWord) : ℕ :=
  StackTapeDrain.mass (fun i => tapes (thinResetSlots i))+2

/-- The retained history can have any suffix, and every other tape is empty. -/
def steinerUnaryThinHistoryResetHalted (history : ThinResetWord) : ThinResetHost.Cfg :=
  ⟨none,none,fun i => if i=73 then history else []⟩

private theorem thinResetInputMounted (tapes : ThinResetPorts → ThinResetWord) :
    StackIndexEmbedding.tapesAt thinResetSlots (fun i => tapes (thinResetSlots i)) tapes = tapes := by
  funext slot
  by_cases history : slot=73
  · subst slot
    exact StackIndexEmbedding.tapesAt_extra _ _ _ (Fin.succAbove_ne _)
  · obtain ⟨i,same⟩ := Fin.exists_succAbove_eq history
    change thinResetSlots i=slot at same
    rw [← same,StackIndexEmbedding.tapesAt_image]

private theorem thinResetOutputMounted (tapes : ThinResetPorts → ThinResetWord) :
    StackIndexEmbedding.tapesAt thinResetSlots
      (Function.update (fun _ => []) 0 [thinResetMark]) tapes =
    Function.update (steinerUnaryThinHistoryResetHalted (tapes 73)).stk 0 [thinResetMark] := by
  funext slot
  by_cases history : slot=73
  · subst slot
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ (Fin.succAbove_ne _)]
    rfl
  · obtain ⟨i,same⟩ := Fin.exists_succAbove_eq history
    change thinResetSlots i=slot at same
    rw [← same,StackIndexEmbedding.tapesAt_image]
    by_cases zero : i=0
    · subst i
      rfl
    · have distinct : thinResetSlots i≠0 := by
        intro eq
        exact zero (thinResetSlots.injective (eq.trans (show thinResetSlots 0=0 from rfl).symm))
      rw [Function.update_of_ne zero,Function.update_of_ne distinct]
      simp only [steinerUnaryThinHistoryResetHalted,thinResetSlots,Fin.coe_succAboveEmb,Fin.succAbove_ne,ite_false]

/-- Erase every nondesignated tape in one pass over its words, then remove
the drain marker. No transition reads the history tape. -/
noncomputable def steinerUnaryThinHistoryResetMachine_run (tapes : ThinResetPorts → ThinResetWord) :
    ThinResetRun (steinerUnaryThinHistoryResetStart tapes)
      (steinerUnaryThinHistoryResetHalted (tapes 73)) (steinerUnaryThinHistoryResetTime tapes) := by
  let low := fun i => tapes (thinResetSlots i)
  let code : Unit → StackMachineTag.Program (Fin 81) ThinResetSymbol Unit (Option ThinResetSymbol) :=
    fun _ => thinResetDrain.code
  let first : TM2.Cfg (fun _ : Fin 81 => ThinResetSymbol) Unit (Option ThinResetSymbol) :=
    ⟨some (),none,low⟩
  let stop : TM2.Cfg (fun _ : Fin 81 => ThinResetSymbol) Unit (Option ThinResetSymbol) :=
    ⟨none,none,Function.update (fun _ => []) 0 [thinResetMark]⟩
  let final := steinerUnaryThinHistoryResetHalted (tapes 73)
  let marked := Function.update final.stk 0 [thinResetMark]
  have erase := thinResetDrain.run (host := code) rfl low
  change EvalsToInTime (TM2.step code) first (some stop) (StackTapeDrain.mass low+1) at erase
  have mounted := StackIndexEmbedding.mountedReturn_run thinResetSlots thinResetTag .finish tapes
    (base := code) (host := thinResetProgram) (fun j => by cases j; rfl) erase
  have firstExact : StackIndexEmbedding.mountedReturn thinResetSlots thinResetTag .finish tapes first =
      steinerUnaryThinHistoryResetStart tapes := by
    change (⟨some .drain,none,StackIndexEmbedding.tapesAt thinResetSlots (fun i => (low i).map id) tapes⟩
      : ThinResetHost.Cfg) = _
    simp only [List.map_id,thinResetInputMounted,low]
    rfl
  have stopExact : StackIndexEmbedding.mountedReturn thinResetSlots thinResetTag .finish tapes stop =
      (⟨some .finish,none,marked⟩ : ThinResetHost.Cfg) := by
    change (⟨some .finish,none,StackIndexEmbedding.tapesAt thinResetSlots
      (fun i => ((Function.update (fun _ => []) 0 [thinResetMark]) i).map id) tapes⟩
      : ThinResetHost.Cfg)=_
    simp only [List.map_id,thinResetOutputMounted,marked,final]
  rw [firstExact,stopExact] at mounted
  have removeMark : ThinResetRun ⟨some .finish,none,marked⟩ final 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinResetProgram .finish) none marked) = some final
    have atZero : marked 0 = [thinResetMark] := Function.update_self ..
    have empty : Function.update marked 0 [] = final.stk :=
      (Function.update_idem _ _ _).trans (Function.update_eq_self_iff.mpr rfl)
    simp only [thinResetProgram,TM2.stepAux,atZero,List.tail_cons,empty]
    rfl
  have joined := EvalsToInTime.trans _ _ _ _ _ _ mounted removeMark
  change ThinResetRun (steinerUnaryThinHistoryResetStart tapes) final _ at joined
  simpa only [steinerUnaryThinHistoryResetTime,Nat.add_comm 1,Nat.add_assoc,Nat.reduceAdd,low,final] using joined

theorem steinerUnaryThinHistoryResetTime_le (tapes : ThinResetPorts → ThinResetWord) (width : ℕ)
    (bounded : ∀ slot, (tapes slot).length≤width) :
    steinerUnaryThinHistoryResetTime tapes≤81*width+2 := by
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 81))) (g := fun _ => width)
    (fun i _ => bounded (thinResetSlots i))
  unfold steinerUnaryThinHistoryResetTime StackTapeDrain.mass
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    using Nat.add_le_add_right total 2

/-- A proved admission run supplies a polynomial-sized reset frame. -/
theorem steinerUnaryThinHistoryReset_afterArrival
    {before after : steinerUnaryThinProbeArrivalMachine.Cfg} {time width : ℕ}
    (run : EvalsToInTime steinerUnaryThinProbeArrivalMachine.step before (some after) time)
    (bounded : ∀ slot, (before.stk slot).length≤width) :
    steinerUnaryThinHistoryResetTime after.stk≤
      81*(width+steinerFinTM2PushBound steinerUnaryThinProbeArrivalMachine*time)+2 := by
  apply steinerUnaryThinHistoryResetTime_le
  intro i
  exact (steinerFinTM2FrameLength_le _ run i).trans (Nat.add_le_add_right (bounded i) _)

end OnlineReachabilityPreservers
