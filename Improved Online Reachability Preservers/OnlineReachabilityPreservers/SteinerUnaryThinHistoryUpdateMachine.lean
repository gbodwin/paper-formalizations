import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine
import OnlineReachabilityPreservers.SteinerStackWordClone
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Update the saved admitted-history word on the live native admission flag. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinHistoryUpdateSymbol := SteinerThinAdmissionSymbol
private abbrev ThinHistoryUpdateWord := List ThinHistoryUpdateSymbol
private instance : Inhabited ThinHistoryUpdateSymbol := ⟨Sum.inl (Sum.inl ())⟩
private instance : Fintype ThinHistoryUpdateSymbol := steinerUnaryThinAdmissionMachine.Γk₀Fin

private abbrev ThinHistoryUpdateClone := steinerStackWordClone ThinHistoryUpdateSymbol
private instance : Fintype ThinHistoryUpdateClone.Λ := ThinHistoryUpdateClone.ΛFin

private inductive ThinHistoryUpdateLabel where
  | choose
  | copy (stage : ThinHistoryUpdateClone.Λ)
  | finish
  deriving Fintype

private abbrev ThinHistoryUpdateProgram :=
  StackMachineTag.Program (Fin 5) ThinHistoryUpdateSymbol ThinHistoryUpdateLabel (Option ThinHistoryUpdateSymbol)

private def thinHistoryUpdateSlots : Fin 4 ↪ Fin 5 := ⟨![1,2,3,4],by decide⟩

private def thinHistoryUpdateTag :
    StackMachineTag ThinHistoryUpdateSymbol ThinHistoryUpdateSymbol ThinHistoryUpdateClone.Λ ThinHistoryUpdateLabel
      ThinHistoryUpdateClone.σ (Option ThinHistoryUpdateSymbol) where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .copy
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinHistoryUpdateAccept : Option ThinHistoryUpdateSymbol → Bool
  | some (.inr (.inr (.inr (.inl (some (.decided true)))))) => true
  | _ => false

private def thinHistoryUpdateProgram : ThinHistoryUpdateLabel → ThinHistoryUpdateProgram
  | .choose => peek 0 (fun _ symbol => symbol) <|
      branch thinHistoryUpdateAccept
        (load (fun _ => none) (goto fun _ => .copy ThinHistoryUpdateClone.main))
        (load (fun _ => none) (goto fun _ => .finish))
  | .copy phase => StackIndexEmbedding.statement thinHistoryUpdateSlots
      (thinHistoryUpdateTag.returningStatement .finish (ThinHistoryUpdateClone.m phase))
  | .finish => halt

/-- Read the admission flag and prepend one encoded row when the flag is true. -/
abbrev steinerUnaryThinHistoryUpdateMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := ThinHistoryUpdateSymbol
  Λ := ThinHistoryUpdateLabel
  σ := Option ThinHistoryUpdateSymbol
  main := .choose
  initialState := none
  m := thinHistoryUpdateProgram

private abbrev ThinHistoryUpdateHost := steinerUnaryThinHistoryUpdateMachine

private def thinHistoryUpdateTapes (keep : Bool) (candidate history : ThinHistoryUpdateWord) :
    Fin 5 → ThinHistoryUpdateWord :=
  ![[steinerUnaryThinAdmissionFlag keep],candidate,[],[],history]

private def thinHistoryUpdateCfg (stage : Option ThinHistoryUpdateLabel) (keep : Bool)
    (candidate history : ThinHistoryUpdateWord) : ThinHistoryUpdateHost.Cfg :=
  ⟨stage,none,thinHistoryUpdateTapes keep candidate history⟩

/-- The decision flag, candidate and previously admitted history are supplied separately. -/
def steinerUnaryThinHistoryUpdateStart (keep : Bool) (candidate history : List SteinerThinAdmissionSymbol) :
    ThinHistoryUpdateHost.Cfg := thinHistoryUpdateCfg (some .choose) keep candidate history

/-- The flag and candidate are preserved on both branches. -/
def steinerUnaryThinHistoryUpdateHalted (keep : Bool) (candidate history : List SteinerThinAdmissionSymbol) :
    ThinHistoryUpdateHost.Cfg := thinHistoryUpdateCfg none keep candidate history

private abbrev ThinHistoryUpdateRun (first last : ThinHistoryUpdateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinHistoryUpdateHost.step first (some last) ticks

private def thinHistoryUpdateThen {first middle last : ThinHistoryUpdateHost.Cfg} {a b : ℕ}
    (before : ThinHistoryUpdateRun first middle a) (after : ThinHistoryUpdateRun middle last b) :
    ThinHistoryUpdateRun first last (a+b) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinHistoryUpdateMount (candidate history changed : ThinHistoryUpdateWord) :
    StackIndexEmbedding.tapesAt thinHistoryUpdateSlots ![candidate,[],[],changed]
      (thinHistoryUpdateTapes true candidate history) = thinHistoryUpdateTapes true candidate changed := by
  funext port
  by_cases mapped : ∃ j, thinHistoryUpdateSlots j=port
  · obtain ⟨j,rfl⟩ := mapped
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j same => mapped ⟨j,same⟩)]
    have apart : port≠4 := fun same => mapped ⟨3,same.symm⟩
    fin_cases port <;> first | rfl | exact (apart rfl).elim

private theorem thinHistoryUpdateMounted (candidate history changed : ThinHistoryUpdateWord)
    (cfg : ThinHistoryUpdateClone.Cfg) (phase : ThinHistoryUpdateLabel)
    (label : (thinHistoryUpdateTag.returningConfiguration .finish cfg).l=some phase)
    (reg : cfg.var=none) (chart : cfg.stk=![candidate,[],[],changed]) :
    StackIndexEmbedding.mountedReturn thinHistoryUpdateSlots thinHistoryUpdateTag .finish
      (thinHistoryUpdateTapes true candidate history) cfg =
      thinHistoryUpdateCfg (some phase) true candidate changed := by
  change (⟨(thinHistoryUpdateTag.returningConfiguration .finish cfg).l,cfg.var,
    StackIndexEmbedding.tapesAt thinHistoryUpdateSlots (fun j => (cfg.stk j).map id)
      (thinHistoryUpdateTapes true candidate history)⟩ : ThinHistoryUpdateHost.Cfg)=_
  simp only [List.map_id]
  rw [label,reg,chart,thinHistoryUpdateMount]
  rfl

/-- The negative branch takes two steps. The positive branch makes three
linear scans of the new row and leaves the old history as the suffix. -/
noncomputable def steinerUnaryThinHistoryUpdateMachine_run (keep : Bool) (candidate history : List SteinerThinAdmissionSymbol) :
    ThinHistoryUpdateRun (steinerUnaryThinHistoryUpdateStart keep candidate history)
      (steinerUnaryThinHistoryUpdateHalted keep candidate (if keep then candidate++history else history))
      ((if keep then 3*candidate.length+3 else 0)+2) := by
  cases keep
  · exact ⟨⟨2,rfl⟩,le_rfl⟩
  · let first := steinerStackWordCloneStart candidate history
    let last := steinerStackWordCloneHalted candidate history
    have start : ThinHistoryUpdateRun (steinerUnaryThinHistoryUpdateStart true candidate history)
        (thinHistoryUpdateCfg (some (.copy ThinHistoryUpdateClone.main)) true candidate history) 1 :=
      ⟨⟨1,rfl⟩,le_rfl⟩
    have copy := StackIndexEmbedding.mountedReturn_run thinHistoryUpdateSlots thinHistoryUpdateTag .finish
      (thinHistoryUpdateTapes true candidate history) (base := ThinHistoryUpdateClone.m) (host := thinHistoryUpdateProgram)
      (fun _ => rfl) (steinerStackWordClone_run candidate history)
    rw [thinHistoryUpdateMounted candidate history history first (.copy ThinHistoryUpdateClone.main) rfl rfl rfl,
      thinHistoryUpdateMounted candidate history (candidate++history) last .finish rfl rfl rfl] at copy
    have stop : ThinHistoryUpdateRun (thinHistoryUpdateCfg (some .finish) true candidate (candidate++history))
        (steinerUnaryThinHistoryUpdateHalted true candidate (candidate++history)) 1 :=
      ⟨⟨1,rfl⟩,le_rfl⟩
    have steps := thinHistoryUpdateThen (thinHistoryUpdateThen start copy) stop
    have clock : 1+(3*candidate.length+3)+1=3*candidate.length+3+2 := by omega
    change ThinHistoryUpdateRun (steinerUnaryThinHistoryUpdateStart true candidate history)
      (steinerUnaryThinHistoryUpdateHalted true candidate (candidate++history)) (3*candidate.length+3+2)
    simpa only [clock] using steps

/-- The native update holds the newest-first word for the next admitted prefix. -/
noncomputable def steinerUnaryThinHistoryUpdateOriginal_run {n : ℕ} (G : Arcs (Fin n))
    (threshold : ℕ) (past : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    let before := thinStandaloneArrivals G threshold past
    let after := thinStandaloneArrivals G threshold (past++[demand])
    let keep := decide ((reachInterval G demand).card≤threshold) && steinerForestOriginalDemandFresh demand before.reverse
    let row := (steinerForestOriginalRoundArrivalWord demand).map Sum.inr
    let seen := (before.reverse.flatMap steinerForestOriginalRoundArrivalWord).map Sum.inr
    let updated := (after.reverse.flatMap steinerForestOriginalRoundArrivalWord).map Sum.inr
    ThinHistoryUpdateRun (steinerUnaryThinHistoryUpdateStart keep row seen)
      (steinerUnaryThinHistoryUpdateHalted keep row updated) (6*n+5) := by
  intro before after keep row seen updated
  have fresh : steinerForestOriginalDemandFresh demand before.reverse = steinerForestOriginalDemandFresh demand before := by
    simp [steinerForestOriginalDemandFresh]
  have growth : after = if keep then before++[demand] else before := by
    simpa only [after,keep,fresh] using thinStandaloneArrivals_snoc_fresh G threshold past demand
  have updatedWord : (if keep then row++seen else seen)=updated := by
    dsimp only [updated]
    rw [growth]
    cases keep <;> simp [row,seen,List.reverse_append]
  have executed := steinerUnaryThinHistoryUpdateMachine_run keep row seen
  rw [updatedWord] at executed
  have dims : row.length≤2*n := by
    dsimp only [row]
    rw [List.length_map,steinerForestOriginalRoundArrivalWord_length]
    have s := demand.1.isLt
    have t := demand.2.isLt
    omega
  exact ⟨executed.toEvalsTo,executed.steps_le_m.trans (by split <;> omega)⟩

end OnlineReachabilityPreservers
