import OnlineReachabilityPreservers.SteinerUnaryThinBinaryAdmissionMachine
import OnlineReachabilityPreservers.SteinerUnaryThinHistoryFrameMachine

/-! The live novelty query and classifier frame feed the same native admission run. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev BinaryHistoryFramer := steinerUnaryThinHistoryFrameMachine
private abbrev BinaryHistoryWorker := steinerUnaryThinBinaryAdmissionMachine
private abbrev BinaryHistorySymbol := SteinerThinAdmissionSymbol
private abbrev BinaryHistoryWord := List BinaryHistorySymbol
private abbrev BinaryHistoryInput := List SteinerForestScheduledLegEndpointSymbol
private abbrev BinaryHistoryPorts := Fin (72+4)

private instance : Fintype BinaryHistoryFramer.Λ := BinaryHistoryFramer.ΛFin
private instance : Fintype BinaryHistoryWorker.Λ := BinaryHistoryWorker.ΛFin
private instance : Fintype BinaryHistoryFramer.σ := BinaryHistoryFramer.σFin
private instance : Fintype BinaryHistoryWorker.σ := BinaryHistoryWorker.σFin
private instance : Fintype BinaryHistorySymbol := BinaryHistoryWorker.Γk₀Fin

private inductive BinaryHistoryLabel where
  | history (stage : BinaryHistoryFramer.Λ)
  | admission (stage : BinaryHistoryWorker.Λ)
  | finish
  deriving Fintype

private abbrev BinaryHistoryRegister := BinaryHistoryFramer.σ × BinaryHistoryWorker.σ
private abbrev BinaryHistoryProgram :=
  StackMachineTag.Program BinaryHistoryPorts BinaryHistorySymbol BinaryHistoryLabel BinaryHistoryRegister

private def binaryHistoryFrameSlots : Fin 5 ↪ BinaryHistoryPorts :=
  ⟨![72,73,74,75,54],by decide⟩

private def binaryHistoryWorkerSlots : Fin 72 ↪ BinaryHistoryPorts := Fin.castAddEmb 4
private def binaryHistoryEntry : BinaryHistoryLabel := .admission BinaryHistoryWorker.main

private def binaryHistoryFrameTag :
    StackMachineTag SteinerForestScheduledLegEndpointSymbol BinaryHistorySymbol BinaryHistoryFramer.Λ
      BinaryHistoryLabel BinaryHistoryFramer.σ BinaryHistoryRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister := fun r => (r,BinaryHistoryWorker.initialState)
  readRegister := Prod.fst
  writeLabel := .history
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def binaryHistoryWorkerTag :
    StackMachineTag BinaryHistorySymbol BinaryHistorySymbol BinaryHistoryWorker.Λ
      BinaryHistoryLabel BinaryHistoryWorker.σ BinaryHistoryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (BinaryHistoryFramer.initialState,r)
  readRegister := Prod.snd
  writeLabel := .admission
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def binaryHistoryProgram : BinaryHistoryLabel → BinaryHistoryProgram
  | .history stage => StackIndexEmbedding.statement binaryHistoryFrameSlots
      (binaryHistoryFrameTag.returningStatement binaryHistoryEntry (BinaryHistoryFramer.m stage))
  | .admission stage => StackIndexEmbedding.statement binaryHistoryWorkerSlots
      (binaryHistoryWorkerTag.returningStatement .finish (BinaryHistoryWorker.m stage))
  | .finish => halt

/-- Assemble the history on the novelty query's own tape and run admission. -/
abbrev steinerUnaryThinBinaryHistoryAdmissionMachine : FinTM2 where
  K := BinaryHistoryPorts
  k₀ := 72
  k₁ := 61
  Γ _ := BinaryHistorySymbol
  Λ := BinaryHistoryLabel
  σ := BinaryHistoryRegister
  main := .history BinaryHistoryFramer.main
  initialState := (BinaryHistoryFramer.initialState,BinaryHistoryWorker.initialState)
  m := binaryHistoryProgram

private abbrev BinaryHistoryHost := steinerUnaryThinBinaryHistoryAdmissionMachine
private abbrev BinaryHistoryArchive := Fin 4 → BinaryHistoryWord
private abbrev BinaryHistoryRun (first last : BinaryHistoryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime BinaryHistoryHost.step first (some last) ticks

private def binaryHistoryTapes (core : Fin 72 → BinaryHistoryWord) (archive : BinaryHistoryArchive) :
    BinaryHistoryPorts → BinaryHistoryWord :=
  Fin.addCases (m := 72) (n := 4) (motive := fun _ => BinaryHistoryWord) core archive

private def binaryHistoryArchiveOf (frame : BinaryHistoryFramer.Cfg) : BinaryHistoryArchive :=
  fun i => (frame.stk (Fin.castAdd 1 i)).map Sum.inr

private def binaryHistoryFrameCfg (phase : BinaryHistoryLabel) (frame : BinaryHistoryFramer.Cfg)
    (core : Fin 72 → BinaryHistoryWord) : BinaryHistoryHost.Cfg :=
  ⟨some phase,(frame.var,BinaryHistoryWorker.initialState),
    binaryHistoryTapes (Function.update core 54 ((frame.stk 4).map Sum.inr)) (binaryHistoryArchiveOf frame)⟩

private def binaryHistoryWorkerCfg (phase : Option BinaryHistoryLabel) (core : BinaryHistoryWorker.Cfg)
    (archive : BinaryHistoryArchive) : BinaryHistoryHost.Cfg :=
  ⟨phase,(BinaryHistoryFramer.initialState,core.var),binaryHistoryTapes core.stk archive⟩

/-- Start with encoded graph-query fields, raw cutoff bits, a candidate word,
a chronological history word and the two carried suffixes. -/
def steinerUnaryThinBinaryHistoryAdmissionStart (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (cap : ℕ) (carry : List SteinerGraphSeedStartSymbol)
    (candidate seen suffix : List SteinerForestScheduledLegEndpointSymbol) : BinaryHistoryHost.Cfg :=
  binaryHistoryFrameCfg BinaryHistoryHost.main (steinerUnaryThinHistoryFrameStart candidate seen suffix)
    (steinerUnaryThinBinaryAdmissionStart fields bits cap carry []).stk

private theorem binaryHistoryFrameMount (frame : BinaryHistoryFramer.Cfg)
    (core : Fin 72 → BinaryHistoryWord) :
    StackIndexEmbedding.tapesAt binaryHistoryFrameSlots (fun j => (frame.stk j).map Sum.inr)
      (binaryHistoryTapes core (fun _ => [])) =
      binaryHistoryTapes (Function.update core 54 ((frame.stk 4).map Sum.inr)) (binaryHistoryArchiveOf frame) := by
  funext port
  by_cases used : ∃ j, binaryHistoryFrameSlots j=port
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => used ⟨j,eq⟩)]
    revert used
    refine Fin.addCases ?_ ?_ port
    · intro i outside
      have apart : i≠54 := by
        intro r
        subst i
        exact outside ⟨4,rfl⟩
      simp [binaryHistoryTapes,Function.update_of_ne apart]
    · intro i outside
      exfalso
      fin_cases i
      · exact outside ⟨0,rfl⟩
      · exact outside ⟨1,rfl⟩
      · exact outside ⟨2,rfl⟩
      · exact outside ⟨3,rfl⟩

private theorem binaryHistoryFrameMounted (frame : BinaryHistoryFramer.Cfg)
    (core : Fin 72 → BinaryHistoryWord) (phase : BinaryHistoryLabel)
    (chart : (binaryHistoryFrameTag.returningConfiguration binaryHistoryEntry frame).l=some phase) :
    StackIndexEmbedding.mountedReturn binaryHistoryFrameSlots binaryHistoryFrameTag binaryHistoryEntry
      (binaryHistoryTapes core (fun _ => [])) frame =
      binaryHistoryFrameCfg phase frame core := by
  change (⟨(binaryHistoryFrameTag.returningConfiguration binaryHistoryEntry frame).l,
    (frame.var,BinaryHistoryWorker.initialState),
    StackIndexEmbedding.tapesAt binaryHistoryFrameSlots (fun j => (frame.stk j).map Sum.inr)
      (binaryHistoryTapes core (fun _ => []))⟩ : BinaryHistoryHost.Cfg)=_
  rw [chart,binaryHistoryFrameMount]
  rfl

private theorem binaryHistoryWorkerMount (core : Fin 72 → BinaryHistoryWord) (archive : BinaryHistoryArchive) :
    StackIndexEmbedding.tapesAt binaryHistoryWorkerSlots core (binaryHistoryTapes (fun _ => []) archive) =
      binaryHistoryTapes core archive := by
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro j
    change (StackIndexEmbedding.tapesAt binaryHistoryWorkerSlots core _) (binaryHistoryWorkerSlots j)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp [binaryHistoryTapes]
  · intro j
    have outside (i : Fin 72) : binaryHistoryWorkerSlots i≠Fin.natAdd 72 j := by
      intro eq
      have values := congrArg Fin.val eq
      change i.val=72+j.val at values
      exact (Nat.not_lt_of_ge (by omega)) i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [binaryHistoryTapes,Fin.addCases_right]

private theorem binaryHistoryWorkerMounted (core : BinaryHistoryWorker.Cfg) (archive : BinaryHistoryArchive)
    (phase : BinaryHistoryLabel) (chart : (binaryHistoryWorkerTag.returningConfiguration .finish core).l=some phase) :
    StackIndexEmbedding.mountedReturn binaryHistoryWorkerSlots binaryHistoryWorkerTag .finish
      (binaryHistoryTapes (fun _ => []) archive) core =
      binaryHistoryWorkerCfg (some phase) core archive := by
  change (⟨(binaryHistoryWorkerTag.returningConfiguration .finish core).l,
    (BinaryHistoryFramer.initialState,core.var),
    StackIndexEmbedding.tapesAt binaryHistoryWorkerSlots (fun j => (core.stk j).map id)
      (binaryHistoryTapes (fun _ => []) archive)⟩ : BinaryHistoryHost.Cfg)=_
  simp only [List.map_id]
  rw [chart,binaryHistoryWorkerMount]
  rfl

set_option maxHeartbeats 1200000 in
private theorem binaryHistoryWorkerInput (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (n : ℕ) (carry : List SteinerGraphSeedStartSymbol) (frame : BinaryHistoryInput) :
    Function.update (steinerUnaryThinBinaryAdmissionStart fields bits n carry []).stk 54 (frame.map Sum.inr) =
      (steinerUnaryThinBinaryAdmissionStart fields bits n carry frame).stk := by
  funext port
  fin_cases port <;> rfl

private def binaryHistoryThen {first middle last : BinaryHistoryHost.Cfg} {a b : ℕ}
    (before : BinaryHistoryRun first middle a) (after : BinaryHistoryRun middle last b) :
    BinaryHistoryRun first last (a+b) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The supplied history word becomes the live history query. A single program
then runs both original admission tests and returns their replies. -/
noncomputable def steinerUnaryThinBinaryHistoryAdmissionMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (bits : List Bool) (seen : List (Fin n × Fin n))
    (carry : List SteinerGraphSeedStartSymbol) (suffix : List SteinerForestScheduledLegEndpointSymbol) :
    let threshold := binaryWordValue bits
    let fields := steinerUnaryThinClassifierFrameFields graph demand 0
    let ready := steinerUnaryThinClassifierFrameFields graph demand threshold
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let saved := seen.flatMap steinerForestOriginalRoundArrivalWord
    let fits := (reachInterval graph.toFinset demand).card≤threshold
    let mode : SteinerLateIntervalRoute n := if fits then .thin else .missedThick
    let keep := decide fits && steinerForestOriginalDemandFresh demand seen
    let workerClock := (2*n+4)*bits.length+2+(3*(2*n*(graph.length+n)+4*n+8)+17)+1+
      steinerUnaryThinAdmissionClock.eval (n+graph.length+seen.length)+1
    let time := (6*n*(seen.length+1)+8)+workerClock+1
    Σ state : BinaryHistoryHost.Cfg, Subtype
      (fun _ : BinaryHistoryRun (steinerUnaryThinBinaryHistoryAdmissionStart fields bits n carry candidate saved suffix)
        state time => state.l=none ∧
        state.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        state.stk 54=(steinerForestOriginalDemandFreshAnswer demand seen suffix).map Sum.inr ∧
        state.stk 61=[steinerUnaryThinAdmissionFlag keep] ∧ state.stk 65=(ready 3).map Sum.inl ∧
        state.stk 71=(List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl ∧
        state.stk 72=candidate.map Sum.inr ∧ state.stk 73=saved.map Sum.inr) := by
  intro threshold fields ready candidate saved fits mode keep workerClock time
  let history := encodeSteinerForestOriginalDemandFresh demand seen suffix
  let frameStart := steinerUnaryThinHistoryFrameStart candidate saved suffix
  let frameStop := steinerUnaryThinHistoryFrameHalted candidate saved history
  let bare := (steinerUnaryThinBinaryAdmissionStart fields bits n carry []).stk
  let prepared := steinerUnaryThinBinaryAdmissionStart fields bits n carry history
  let archive := binaryHistoryArchiveOf frameStop
  have built := StackIndexEmbedding.mountedReturn_run binaryHistoryFrameSlots binaryHistoryFrameTag binaryHistoryEntry
    (binaryHistoryTapes bare (fun _ => [])) (base := BinaryHistoryFramer.m) (host := binaryHistoryProgram)
    (fun _ => rfl) (steinerUnaryThinHistoryFrameOriginal_run demand seen suffix)
  rw [binaryHistoryFrameMounted frameStart bare BinaryHistoryHost.main rfl,
    binaryHistoryFrameMounted frameStop bare binaryHistoryEntry rfl] at built
  have connect : binaryHistoryFrameCfg binaryHistoryEntry frameStop bare =
      binaryHistoryWorkerCfg (some binaryHistoryEntry) prepared archive := by
    unfold binaryHistoryFrameCfg binaryHistoryWorkerCfg
    change (⟨some binaryHistoryEntry, BinaryHistoryHost.initialState,
      binaryHistoryTapes (Function.update bare 54 (history.map Sum.inr)) archive⟩ : BinaryHistoryHost.Cfg)=_
    rw [binaryHistoryWorkerInput fields bits n carry history]
    rfl
  rw [connect] at built
  obtain ⟨core,step,halted,classReply,historyReply,flag,clipped,cap⟩ :=
    steinerUnaryThinBinaryAdmissionMachine_run graph demand bits seen carry suffix
  have execution := StackIndexEmbedding.mountedReturn_run binaryHistoryWorkerSlots binaryHistoryWorkerTag .finish
    (binaryHistoryTapes (fun _ => []) archive) (base := BinaryHistoryWorker.m) (host := binaryHistoryProgram)
    (fun _ => rfl) step
  have done := binaryHistoryWorkerTag.returningConfiguration_label_of_halt .finish core halted
  rw [binaryHistoryWorkerMounted prepared archive binaryHistoryEntry rfl,
    binaryHistoryWorkerMounted core archive .finish done] at execution
  let last := binaryHistoryWorkerCfg none core archive
  have finish : BinaryHistoryRun (binaryHistoryWorkerCfg (some .finish) core archive) last 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact ⟨last,binaryHistoryThen (binaryHistoryThen built execution) finish,rfl,classReply,historyReply,flag,
    clipped,cap,rfl,rfl⟩

end OnlineReachabilityPreservers
