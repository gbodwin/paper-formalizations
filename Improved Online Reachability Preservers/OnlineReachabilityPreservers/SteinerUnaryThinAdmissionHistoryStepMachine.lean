import OnlineReachabilityPreservers.SteinerUnaryThinBinaryHistoryAdmissionMachine
import OnlineReachabilityPreservers.SteinerUnaryThinHistoryUpdateMachine

/-! Test one thin arrival and update its saved native history in the same run. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinHistoryStepAdmission := steinerUnaryThinBinaryHistoryAdmissionMachine
private abbrev ThinHistoryStepUpdate := steinerUnaryThinHistoryUpdateMachine
private abbrev ThinHistoryStepSymbol := SteinerThinAdmissionSymbol
private abbrev ThinHistoryStepWord := List ThinHistoryStepSymbol
private abbrev ThinHistoryStepPorts := Fin (76+2)

private instance : Fintype ThinHistoryStepAdmission.Λ := ThinHistoryStepAdmission.ΛFin
private instance : Fintype ThinHistoryStepUpdate.Λ := ThinHistoryStepUpdate.ΛFin
private instance : Fintype ThinHistoryStepAdmission.σ := ThinHistoryStepAdmission.σFin
private instance : Fintype ThinHistoryStepUpdate.σ := ThinHistoryStepUpdate.σFin
private instance : Fintype ThinHistoryStepSymbol := ThinHistoryStepAdmission.Γk₀Fin

private inductive ThinHistoryStepLabel where
  | admit (stage : ThinHistoryStepAdmission.Λ)
  | startUpdate
  | update (stage : ThinHistoryStepUpdate.Λ)
  | finish
  deriving Fintype

private abbrev ThinHistoryStepRegister := ThinHistoryStepAdmission.σ × ThinHistoryStepUpdate.σ
private abbrev ThinHistoryStepProgram :=
  StackMachineTag.Program ThinHistoryStepPorts ThinHistoryStepSymbol ThinHistoryStepLabel ThinHistoryStepRegister

private def thinHistoryStepAdmitSlots : Fin 76 ↪ ThinHistoryStepPorts := Fin.castAddEmb 2
private def thinHistoryStepUpdateSlots : Fin 5 ↪ ThinHistoryStepPorts :=
  ⟨![61,72,76,77,73],by decide⟩

private def thinHistoryStepEntry : ThinHistoryStepLabel := .update ThinHistoryStepUpdate.main
private def thinHistoryStepInitial : ThinHistoryStepRegister :=
  (ThinHistoryStepAdmission.initialState,ThinHistoryStepUpdate.initialState)

private def thinHistoryStepAdmitTag :
    StackMachineTag ThinHistoryStepSymbol ThinHistoryStepSymbol ThinHistoryStepAdmission.Λ
      ThinHistoryStepLabel ThinHistoryStepAdmission.σ ThinHistoryStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,ThinHistoryStepUpdate.initialState)
  readRegister := Prod.fst
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinHistoryStepUpdateTag :
    StackMachineTag ThinHistoryStepSymbol ThinHistoryStepSymbol ThinHistoryStepUpdate.Λ
      ThinHistoryStepLabel ThinHistoryStepUpdate.σ ThinHistoryStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (ThinHistoryStepAdmission.initialState,r)
  readRegister := Prod.snd
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinHistoryStepProgram : ThinHistoryStepLabel → ThinHistoryStepProgram
  | .admit stage => StackIndexEmbedding.statement thinHistoryStepAdmitSlots
      (thinHistoryStepAdmitTag.returningStatement .startUpdate (ThinHistoryStepAdmission.m stage))
  | .startUpdate => load (fun _ => thinHistoryStepInitial) (goto fun _ => thinHistoryStepEntry)
  | .update stage => StackIndexEmbedding.statement thinHistoryStepUpdateSlots
      (thinHistoryStepUpdateTag.returningStatement .finish (ThinHistoryStepUpdate.m stage))
  | .finish => halt

/-- One native reveal uses the live admission flag and saved history tapes. -/
abbrev steinerUnaryThinAdmissionHistoryStepMachine : FinTM2 where
  K := ThinHistoryStepPorts
  k₀ := 72
  k₁ := 73
  Γ _ := ThinHistoryStepSymbol
  Λ := ThinHistoryStepLabel
  σ := ThinHistoryStepRegister
  main := .admit ThinHistoryStepAdmission.main
  initialState := thinHistoryStepInitial
  m := thinHistoryStepProgram

private abbrev ThinHistoryStepHost := steinerUnaryThinAdmissionHistoryStepMachine
private abbrev ThinHistoryStepRun (first last : ThinHistoryStepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinHistoryStepHost.step first (some last) ticks

private def thinHistoryStepTapes (low : Fin 76 → ThinHistoryStepWord) : ThinHistoryStepPorts → ThinHistoryStepWord :=
  Fin.addCases (m := 76) (n := 2) (motive := fun _ => ThinHistoryStepWord) low (fun _ => [])

private def thinHistoryStepAdmitCfg (phase : ThinHistoryStepLabel) (core : ThinHistoryStepAdmission.Cfg) :
    ThinHistoryStepHost.Cfg :=
  ⟨some phase,(core.var,ThinHistoryStepUpdate.initialState),thinHistoryStepTapes core.stk⟩

/-- The graph query fields, cutoff bits and encoded request and prior history
are supplied as separate words to the original admission program. -/
def steinerUnaryThinAdmissionHistoryStepStart (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (cap : ℕ) (carry : List SteinerGraphSeedStartSymbol)
    (candidate seen suffix : List SteinerForestScheduledLegEndpointSymbol) : ThinHistoryStepHost.Cfg :=
  thinHistoryStepAdmitCfg ThinHistoryStepHost.main
    (steinerUnaryThinBinaryHistoryAdmissionStart fields bits cap carry candidate seen suffix)

private theorem thinHistoryStepAdmitMount (tapes : Fin 76 → ThinHistoryStepWord) :
    StackIndexEmbedding.tapesAt thinHistoryStepAdmitSlots tapes (fun _ => []) = thinHistoryStepTapes tapes := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change (StackIndexEmbedding.tapesAt thinHistoryStepAdmitSlots tapes _) (thinHistoryStepAdmitSlots j)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp [thinHistoryStepTapes]
  · intro j
    have outside (k : Fin 76) : thinHistoryStepAdmitSlots k≠Fin.natAdd 76 j := by
      intro eq
      have values := congrArg Fin.val eq
      change k.val=76+j.val at values
      exact (Nat.not_lt_of_ge (by omega)) k.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [thinHistoryStepTapes,Fin.addCases_right]

private theorem thinHistoryStepAdmitMounted (core : ThinHistoryStepAdmission.Cfg) (phase : ThinHistoryStepLabel)
    (chart : (thinHistoryStepAdmitTag.returningConfiguration .startUpdate core).l=some phase) :
    StackIndexEmbedding.mountedReturn thinHistoryStepAdmitSlots thinHistoryStepAdmitTag .startUpdate (fun _ => []) core =
      thinHistoryStepAdmitCfg phase core := by
  change (⟨(thinHistoryStepAdmitTag.returningConfiguration .startUpdate core).l,
    (core.var,ThinHistoryStepUpdate.initialState),
    StackIndexEmbedding.tapesAt thinHistoryStepAdmitSlots (fun j => (core.stk j).map id) (fun _ => [])⟩ :
    ThinHistoryStepHost.Cfg)=_
  simp only [List.map_id]
  rw [chart,thinHistoryStepAdmitMount]
  rfl

private noncomputable def thinHistoryStepMountedUpdate (core : ThinHistoryStepAdmission.Cfg) (update : ThinHistoryStepUpdate.Cfg) :
    ThinHistoryStepHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinHistoryStepUpdateSlots thinHistoryStepUpdateTag .finish
    (thinHistoryStepTapes core.stk) update

private theorem thinHistoryStepUpdateInput (core : ThinHistoryStepAdmission.Cfg) (keep : Bool)
    (candidate history : ThinHistoryStepWord)
    (flag : core.stk 61=[steinerUnaryThinAdmissionFlag keep])
    (request : core.stk 72=candidate) (prior : core.stk 73=history) :
    thinHistoryStepMountedUpdate core (steinerUnaryThinHistoryUpdateStart keep candidate history) =
      ⟨some thinHistoryStepEntry,thinHistoryStepInitial,thinHistoryStepTapes core.stk⟩ := by
  let update := steinerUnaryThinHistoryUpdateStart keep candidate history
  change (⟨some thinHistoryStepEntry,thinHistoryStepInitial,
    StackIndexEmbedding.tapesAt thinHistoryStepUpdateSlots (fun j => (update.stk j).map id)
      (thinHistoryStepTapes core.stk)⟩ : ThinHistoryStepHost.Cfg)=_
  simp only [List.map_id]
  congr 1
  funext i
  by_cases mounted : ∃ j, thinHistoryStepUpdateSlots j=i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j
    · exact flag.symm
    · exact request.symm
    · rfl
    · rfl
    · exact prior.symm
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => mounted ⟨j,eq⟩)

private theorem thinHistoryStepUpdatedTape (core : ThinHistoryStepAdmission.Cfg) (update : ThinHistoryStepUpdate.Cfg)
    (i : Fin 5) : (thinHistoryStepMountedUpdate core update).stk (thinHistoryStepUpdateSlots i)=update.stk i := by
  change StackIndexEmbedding.tapesAt thinHistoryStepUpdateSlots (fun j => (update.stk j).map id)
    (thinHistoryStepTapes core.stk) (thinHistoryStepUpdateSlots i)=_
  rw [StackIndexEmbedding.tapesAt_image,List.map_id]

private theorem thinHistoryStepOutsideTape (core : ThinHistoryStepAdmission.Cfg) (update : ThinHistoryStepUpdate.Cfg)
    (i : Fin 76) (outside : ∀ j, thinHistoryStepUpdateSlots j≠thinHistoryStepAdmitSlots i) :
    (thinHistoryStepMountedUpdate core update).stk (thinHistoryStepAdmitSlots i)=core.stk i := by
  change StackIndexEmbedding.tapesAt thinHistoryStepUpdateSlots (fun j => (update.stk j).map id)
    (thinHistoryStepTapes core.stk) (thinHistoryStepAdmitSlots i)=_
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
  simp only [thinHistoryStepAdmitSlots,thinHistoryStepTapes,Fin.castAddEmb_apply,Fin.addCases_left]

private def thinHistoryStepThen {first middle last : ThinHistoryStepHost.Cfg} {x y : ℕ}
    (before : ThinHistoryStepRun first middle x) (after : ThinHistoryStepRun middle last y) :
    ThinHistoryStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The flag goes directly to the update worker, whose stored history is
the exact newest-first word for the extended admitted prefix. -/
noncomputable def steinerUnaryThinAdmissionHistoryStepMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (past : List (Fin n × Fin n)) (demand : Fin n × Fin n) (bits : List Bool)
    (carry : List SteinerGraphSeedStartSymbol) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let threshold := binaryWordValue bits
    let prior := (thinStandaloneArrivals graph.toFinset threshold past).reverse
    let next := (thinStandaloneArrivals graph.toFinset threshold (past++[demand])).reverse
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let saved := prior.flatMap steinerForestOriginalRoundArrivalWord
    let changed := next.flatMap steinerForestOriginalRoundArrivalWord
    let fields := steinerUnaryThinClassifierFrameFields graph demand 0
    let ready := steinerUnaryThinClassifierFrameFields graph demand threshold
    let fits := (reachInterval graph.toFinset demand).card≤threshold
    let mode : SteinerLateIntervalRoute n := if fits then .thin else .missedThick
    let keep := decide fits && steinerForestOriginalDemandFresh demand prior
    let oneArrival := (6*n*(prior.length+1)+8)+((2*n+4)*bits.length+2+
      (3*(2*n*(graph.length+n)+4*n+8)+17)+1+
      steinerUnaryThinAdmissionClock.eval (n+graph.length+prior.length)+1)+1
    let time := oneArrival+1+(6*n+5)+1
    Σ state : ThinHistoryStepHost.Cfg, Subtype
      (fun _ : ThinHistoryStepRun (steinerUnaryThinAdmissionHistoryStepStart fields bits n carry candidate saved suffix)
        state time => state.l=none ∧
        state.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        state.stk 54=(steinerForestOriginalDemandFreshAnswer demand prior suffix).map Sum.inr ∧
        state.stk 61=[steinerUnaryThinAdmissionFlag keep] ∧ state.stk 65=(ready 3).map Sum.inl ∧
        state.stk 71=(List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl ∧
        state.stk 72=candidate.map Sum.inr ∧ state.stk 73=changed.map Sum.inr) := by
  intro threshold prior next candidate saved changed fields ready fits mode keep oneArrival time
  let coreStart := steinerUnaryThinBinaryHistoryAdmissionStart fields bits n carry candidate saved suffix
  obtain ⟨core,run,halted,classReply,historyReply,flag,clipped,cap,request,history⟩ :=
    steinerUnaryThinBinaryHistoryAdmissionMachine_run graph demand bits prior carry suffix
  have admitted := StackIndexEmbedding.mountedReturn_run thinHistoryStepAdmitSlots thinHistoryStepAdmitTag .startUpdate
    (fun _ => []) (base := ThinHistoryStepAdmission.m) (host := thinHistoryStepProgram) (fun _ => rfl) run
  have done := thinHistoryStepAdmitTag.returningConfiguration_label_of_halt .startUpdate core halted
  rw [thinHistoryStepAdmitMounted coreStart ThinHistoryStepHost.main rfl,
    thinHistoryStepAdmitMounted core .startUpdate done] at admitted
  let updateStart := steinerUnaryThinHistoryUpdateStart keep (candidate.map Sum.inr) (saved.map Sum.inr)
  let updateStop := steinerUnaryThinHistoryUpdateHalted keep (candidate.map Sum.inr) (changed.map Sum.inr)
  have startUpdate : ThinHistoryStepRun (thinHistoryStepAdmitCfg .startUpdate core)
      (thinHistoryStepMountedUpdate core updateStart) 1 := by
    rw [thinHistoryStepUpdateInput core keep _ _ flag request history]
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  have updated := StackIndexEmbedding.mountedReturn_run thinHistoryStepUpdateSlots thinHistoryStepUpdateTag .finish
    (thinHistoryStepTapes core.stk) (base := ThinHistoryStepUpdate.m) (host := thinHistoryStepProgram) (fun _ => rfl)
    (steinerUnaryThinHistoryUpdateOriginal_run graph.toFinset threshold past demand)
  change ThinHistoryStepRun (thinHistoryStepMountedUpdate core updateStart) (thinHistoryStepMountedUpdate core updateStop) _ at updated
  let closed := thinHistoryStepMountedUpdate core updateStop
  let last : ThinHistoryStepHost.Cfg := { closed with l := none }
  have finish : ThinHistoryStepRun closed last 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  refine ⟨last,thinHistoryStepThen (thinHistoryStepThen (thinHistoryStepThen admitted startUpdate) updated) finish,
    rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (thinHistoryStepOutsideTape core updateStop 48 (by decide)).trans classReply
  · exact (thinHistoryStepOutsideTape core updateStop 54 (by decide)).trans historyReply
  · exact thinHistoryStepUpdatedTape core updateStop 0
  · exact (thinHistoryStepOutsideTape core updateStop 65 (by decide)).trans clipped
  · exact (thinHistoryStepOutsideTape core updateStop 71 (by decide)).trans cap
  · exact thinHistoryStepUpdatedTape core updateStop 1
  · exact thinHistoryStepUpdatedTape core updateStop 4

end OnlineReachabilityPreservers
