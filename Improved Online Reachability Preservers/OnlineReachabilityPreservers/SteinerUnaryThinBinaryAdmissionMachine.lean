import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine
import OnlineReachabilityPreservers.SteinerUnaryThinClassifierBinaryFrameMachine

/-! Pass the native query assembled from raw cutoff bits to the native admission test. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinBinaryAdmissionFrame := steinerUnaryThinClassifierBinaryFrameMachine
private abbrev ThinBinaryAdmissionWorker := steinerUnaryThinAdmissionMachine
private abbrev ThinBinaryAdmissionSymbol := SteinerThinAdmissionSymbol
private abbrev ThinBinaryAdmissionWord := List ThinBinaryAdmissionSymbol
private abbrev ThinBinaryAdmissionGraphWord := List SteinerGraphSeedStartSymbol
private abbrev ThinBinaryAdmissionHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinBinaryAdmissionPorts := Fin (62+10)

private instance : Fintype ThinBinaryAdmissionSymbol := ThinBinaryAdmissionWorker.Γk₀Fin
private instance : Fintype ThinBinaryAdmissionFrame.Λ := ThinBinaryAdmissionFrame.ΛFin
private instance : Fintype ThinBinaryAdmissionWorker.Λ := ThinBinaryAdmissionWorker.ΛFin
private instance : Fintype ThinBinaryAdmissionFrame.σ := ThinBinaryAdmissionFrame.σFin
private instance : Fintype ThinBinaryAdmissionWorker.σ := ThinBinaryAdmissionWorker.σFin

private inductive ThinBinaryAdmissionLabel where
  | frame (phase : ThinBinaryAdmissionFrame.Λ)
  | admit (phase : ThinBinaryAdmissionWorker.Λ)
  | finish
  deriving Fintype

private abbrev ThinBinaryAdmissionRegister := ThinBinaryAdmissionFrame.σ × ThinBinaryAdmissionWorker.σ
private abbrev ThinBinaryAdmissionCode := StackMachineTag.Program ThinBinaryAdmissionPorts
  ThinBinaryAdmissionSymbol ThinBinaryAdmissionLabel ThinBinaryAdmissionRegister

private def thinBinaryAdmissionFrameSlots : Fin 11 ↪ ThinBinaryAdmissionPorts :=
  ⟨![62,63,64,65,66,67,48,68,69,70,71],by decide⟩

private def thinBinaryAdmissionWorkerSlots : Fin 62 ↪ ThinBinaryAdmissionPorts := Fin.castAddEmb 10

private def thinBinaryAdmissionEntry : ThinBinaryAdmissionLabel := .admit ThinBinaryAdmissionWorker.main

private def thinBinaryAdmissionFrameTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinBinaryAdmissionSymbol ThinBinaryAdmissionFrame.Λ
      ThinBinaryAdmissionLabel ThinBinaryAdmissionFrame.σ ThinBinaryAdmissionRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun reg => (reg,ThinBinaryAdmissionWorker.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinBinaryAdmissionWorkerTag :
    StackMachineTag ThinBinaryAdmissionSymbol ThinBinaryAdmissionSymbol ThinBinaryAdmissionWorker.Λ
      ThinBinaryAdmissionLabel ThinBinaryAdmissionWorker.σ ThinBinaryAdmissionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun reg => (ThinBinaryAdmissionFrame.initialState,reg)
  readRegister := Prod.snd
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinBinaryAdmissionProgram : ThinBinaryAdmissionLabel → ThinBinaryAdmissionCode
  | .frame phase => StackIndexEmbedding.statement thinBinaryAdmissionFrameSlots
      (thinBinaryAdmissionFrameTag.returningStatement thinBinaryAdmissionEntry (ThinBinaryAdmissionFrame.m phase))
  | .admit phase => StackIndexEmbedding.statement thinBinaryAdmissionWorkerSlots
      (thinBinaryAdmissionWorkerTag.returningStatement .finish (ThinBinaryAdmissionWorker.m phase))
  | .finish => halt

/-- The assembled query stays on the shared classifier input tape. -/
abbrev steinerUnaryThinBinaryAdmissionMachine : FinTM2 where
  K := ThinBinaryAdmissionPorts
  k₀ := 68
  k₁ := 61
  Γ _ := ThinBinaryAdmissionSymbol
  Λ := ThinBinaryAdmissionLabel
  σ := ThinBinaryAdmissionRegister
  main := .frame ThinBinaryAdmissionFrame.main
  initialState := (ThinBinaryAdmissionFrame.initialState,ThinBinaryAdmissionWorker.initialState)
  m := thinBinaryAdmissionProgram

private abbrev ThinBinaryAdmissionHost := steinerUnaryThinBinaryAdmissionMachine
private abbrev ThinBinaryAdmissionRun (first last : ThinBinaryAdmissionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinBinaryAdmissionHost.step first (some last) ticks

private def thinBinaryAdmissionTapes (low : Fin 62 → ThinBinaryAdmissionWord)
    (high : Fin 10 → ThinBinaryAdmissionWord) (port : ThinBinaryAdmissionPorts) : ThinBinaryAdmissionWord :=
  Fin.addCases (m := 62) (n := 10) (motive := fun _ => ThinBinaryAdmissionWord) low high port

private def thinBinaryAdmissionFrameElsewhere (frame : Fin 11 → ThinBinaryAdmissionGraphWord) (i : Fin 10) :
    ThinBinaryAdmissionWord :=
  (frame (if i.val<6 then Fin.castAdd 1 i else i.succ)).map Sum.inl

private def thinBinaryAdmissionFrameCfg (phase : ThinBinaryAdmissionLabel) (state : ThinBinaryAdmissionFrame.Cfg)
    (history : ThinBinaryAdmissionHistory) : ThinBinaryAdmissionHost.Cfg :=
  ⟨some phase,(state.var,ThinBinaryAdmissionWorker.initialState),
    thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart (state.stk 6) history).stk
      (thinBinaryAdmissionFrameElsewhere state.stk)⟩

/-- Start with cached graph query fields, a raw cutoff and a previously admitted history frame. -/
def steinerUnaryThinBinaryAdmissionStart (fields : Fin 4 → List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (cap : ℕ) (carry : List SteinerGraphSeedStartSymbol)
    (history : List SteinerForestScheduledLegEndpointSymbol) : ThinBinaryAdmissionHost.Cfg :=
  thinBinaryAdmissionFrameCfg ThinBinaryAdmissionHost.main
    (steinerUnaryThinClassifierBinaryFrameStart fields bits cap carry) history

private theorem thinBinaryAdmissionStartTapeShape (graph : ThinBinaryAdmissionGraphWord)
    (history : ThinBinaryAdmissionHistory) :
    (steinerUnaryThinAdmissionStart graph history).stk = fun i =>
      if i=48 then graph.map Sum.inl else if i=54 then history.map Sum.inr else [] := by
  funext i
  fin_cases i <;> rfl

private theorem thinBinaryAdmissionFrameMount (state : ThinBinaryAdmissionFrame.Cfg)
    (history : ThinBinaryAdmissionHistory) :
    StackIndexEmbedding.tapesAt thinBinaryAdmissionFrameSlots (fun i => (state.stk i).map Sum.inl)
      (thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart [] history).stk (fun _ => [])) =
    thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart (state.stk 6) history).stk
      (thinBinaryAdmissionFrameElsewhere state.stk) := by
  funext port
  refine Fin.addCases (m := 62) (n := 10) ?_ ?_ port
  · intro i
    by_cases found : i=48
    · subst i
      exact StackIndexEmbedding.tapesAt_image _ _ _ 6
    · rw [StackIndexEmbedding.tapesAt_extra]
      · rw [thinBinaryAdmissionTapes,Fin.addCases_left,thinBinaryAdmissionTapes,Fin.addCases_left,
          thinBinaryAdmissionStartTapeShape,thinBinaryAdmissionStartTapeShape]
        simp only [ite_eq_right found]
      · intro j equal
        fin_cases j <;> have vals := congrArg Fin.val equal
        all_goals
          dsimp [thinBinaryAdmissionFrameSlots] at vals
          omega
  · intro i
    fin_cases i
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 0
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 1
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 2
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 3
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 4
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 5
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 7
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 8
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 9
    · exact StackIndexEmbedding.tapesAt_image _ _ _ 10


private theorem thinBinaryAdmissionFrameMounted (state : ThinBinaryAdmissionFrame.Cfg)
    (history : ThinBinaryAdmissionHistory) (label : ThinBinaryAdmissionLabel)
    (phase : (thinBinaryAdmissionFrameTag.returningConfiguration thinBinaryAdmissionEntry state).l=some label) :
    StackIndexEmbedding.mountedReturn thinBinaryAdmissionFrameSlots thinBinaryAdmissionFrameTag
      thinBinaryAdmissionEntry
      (thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart [] history).stk (fun _ => [])) state =
      thinBinaryAdmissionFrameCfg label state history := by
  change (⟨(thinBinaryAdmissionFrameTag.returningConfiguration thinBinaryAdmissionEntry state).l,
    (state.var,ThinBinaryAdmissionWorker.initialState),
    StackIndexEmbedding.tapesAt thinBinaryAdmissionFrameSlots (fun i => (state.stk i).map Sum.inl)
      (thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart [] history).stk (fun _ => []))⟩ :
      ThinBinaryAdmissionHost.Cfg) = _
  rw [phase,thinBinaryAdmissionFrameMount]
  rfl

private noncomputable def thinBinaryAdmissionFrameRun (fields ready : Fin 4 → ThinBinaryAdmissionGraphWord)
    (bits : List Bool) (cap : ℕ) (carry output : ThinBinaryAdmissionGraphWord) (history : ThinBinaryAdmissionHistory)
    (ticks : ℕ)
    (run : EvalsToInTime ThinBinaryAdmissionFrame.step (steinerUnaryThinClassifierBinaryFrameStart fields bits cap carry)
      (some (steinerUnaryThinClassifierBinaryFrameHalted ready cap output)) ticks) :
    ThinBinaryAdmissionRun (steinerUnaryThinBinaryAdmissionStart fields bits cap carry history)
      (thinBinaryAdmissionFrameCfg thinBinaryAdmissionEntry (steinerUnaryThinClassifierBinaryFrameHalted ready cap output)
        history) ticks := by
  let first := steinerUnaryThinClassifierBinaryFrameStart fields bits cap carry
  let last := steinerUnaryThinClassifierBinaryFrameHalted ready cap output
  have mounted := StackIndexEmbedding.mountedReturn_run thinBinaryAdmissionFrameSlots thinBinaryAdmissionFrameTag
    thinBinaryAdmissionEntry (thinBinaryAdmissionTapes (steinerUnaryThinAdmissionStart [] history).stk (fun _ => []))
    (base := ThinBinaryAdmissionFrame.m) (host := thinBinaryAdmissionProgram) (fun _ => rfl) run
  rw [thinBinaryAdmissionFrameMounted first history ThinBinaryAdmissionHost.main rfl,
    thinBinaryAdmissionFrameMounted last history thinBinaryAdmissionEntry rfl] at mounted
  exact mounted

private def thinBinaryAdmissionWorkerCfg (label : Option ThinBinaryAdmissionLabel)
    (state : ThinBinaryAdmissionWorker.Cfg) (archive : Fin 10 → ThinBinaryAdmissionWord) :
    ThinBinaryAdmissionHost.Cfg :=
  ⟨label,(ThinBinaryAdmissionFrame.initialState,state.var),thinBinaryAdmissionTapes state.stk archive⟩

private theorem thinBinaryAdmissionWorkerMount (active : Fin 62 → ThinBinaryAdmissionWord)
    (archive : Fin 10 → ThinBinaryAdmissionWord) :
    StackIndexEmbedding.tapesAt thinBinaryAdmissionWorkerSlots active
        (thinBinaryAdmissionTapes (fun _ => []) archive) = thinBinaryAdmissionTapes active archive := by
  funext port
  refine Fin.addCases (m := 62) (n := 10) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinBinaryAdmissionWorkerSlots active
      (thinBinaryAdmissionTapes (fun _ => []) archive) (thinBinaryAdmissionWorkerSlots i) = _
    simp only [StackIndexEmbedding.tapesAt_image,thinBinaryAdmissionTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinBinaryAdmissionTapes,Fin.addCases_right]
    · intro j same
      have values := congrArg Fin.val same
      change j.val=62+i.val at values
      omega

private theorem thinBinaryAdmissionWorkerMounted (state : ThinBinaryAdmissionWorker.Cfg)
    (archive : Fin 10 → ThinBinaryAdmissionWord) (label : ThinBinaryAdmissionLabel)
    (phase : (thinBinaryAdmissionWorkerTag.returningConfiguration .finish state).l=some label) :
    StackIndexEmbedding.mountedReturn thinBinaryAdmissionWorkerSlots thinBinaryAdmissionWorkerTag .finish
      (thinBinaryAdmissionTapes (fun _ => []) archive) state =
    thinBinaryAdmissionWorkerCfg (some label) state archive := by
  change (⟨(thinBinaryAdmissionWorkerTag.returningConfiguration .finish state).l,
    (ThinBinaryAdmissionFrame.initialState,state.var),
    StackIndexEmbedding.tapesAt thinBinaryAdmissionWorkerSlots (fun i => (state.stk i).map id)
      (thinBinaryAdmissionTapes (fun _ => []) archive)⟩ : ThinBinaryAdmissionHost.Cfg) = _
  simp only [List.map_id]
  rw [phase,thinBinaryAdmissionWorkerMount]
  rfl

private noncomputable def thinBinaryAdmissionWorkerRun (input : ThinBinaryAdmissionGraphWord)
    (history : ThinBinaryAdmissionHistory) (archive : Fin 10 → ThinBinaryAdmissionWord)
    (last : ThinBinaryAdmissionWorker.Cfg) (ticks : ℕ)
    (halted : last.l=none)
    (run : EvalsToInTime ThinBinaryAdmissionWorker.step (steinerUnaryThinAdmissionStart input history) (some last) ticks) :
    ThinBinaryAdmissionRun
      (thinBinaryAdmissionWorkerCfg (some thinBinaryAdmissionEntry) (steinerUnaryThinAdmissionStart input history) archive)
      (thinBinaryAdmissionWorkerCfg (some .finish) last archive) ticks := by
  let first := steinerUnaryThinAdmissionStart input history
  have mounted := StackIndexEmbedding.mountedReturn_run thinBinaryAdmissionWorkerSlots thinBinaryAdmissionWorkerTag
    .finish (thinBinaryAdmissionTapes (fun _ => []) archive) (base := ThinBinaryAdmissionWorker.m)
    (host := thinBinaryAdmissionProgram) (fun _ => rfl) run
  have phase := thinBinaryAdmissionWorkerTag.returningConfiguration_label_of_halt .finish last halted
  rw [thinBinaryAdmissionWorkerMounted first archive thinBinaryAdmissionEntry rfl,
    thinBinaryAdmissionWorkerMounted last archive .finish phase] at mounted
  exact mounted

private def thinBinaryAdmissionThen {first middle last : ThinBinaryAdmissionHost.Cfg} {x y : ℕ}
    (before : ThinBinaryAdmissionRun first middle x) (after : ThinBinaryAdmissionRun middle last y) :
    ThinBinaryAdmissionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- A single program reads the supplied binary cutoff and exact graph query
fields, then tests the next request against the supplied admitted history. -/
noncomputable def steinerUnaryThinBinaryAdmissionMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (bits : List Bool) (seen : List (Fin n × Fin n))
    (carry : List SteinerGraphSeedStartSymbol) (rest : List SteinerForestScheduledLegEndpointSymbol) :
    let threshold := binaryWordValue bits
    let fields := steinerUnaryThinClassifierFrameFields graph demand 0
    let ready := steinerUnaryThinClassifierFrameFields graph demand threshold
    let history := encodeSteinerForestOriginalDemandFresh demand seen rest
    let fits := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if fits then .thin else .missedThick
    let admitted := decide fits && steinerForestOriginalDemandFresh demand seen
    let time := (2*n+4)*bits.length+2+(3*(2*n*(graph.length+n)+4*n+8)+17)+1+
      steinerUnaryThinAdmissionClock.eval (n+graph.length+seen.length)+1
    Σ state : ThinBinaryAdmissionHost.Cfg, Subtype
      (fun _ : ThinBinaryAdmissionRun (steinerUnaryThinBinaryAdmissionStart fields bits n carry history) state time =>
        state.l=none ∧ state.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        state.stk 54=(steinerForestOriginalDemandFreshAnswer demand seen rest).map Sum.inr ∧
        state.stk 61=[steinerUnaryThinAdmissionFlag admitted] ∧ state.stk 65=(ready 3).map Sum.inl ∧
        state.stk 71=(List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl) := by
  intro threshold fields ready history fits mode admitted time
  let input := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry
  let framed := steinerUnaryThinClassifierBinaryFrameHalted ready n input
  let archives := thinBinaryAdmissionFrameElsewhere framed.stk
  have framing := thinBinaryAdmissionFrameRun fields ready bits n carry input history _
    (steinerUnaryThinClassifierBinaryFrameOriginal_run graph demand bits carry)
  have frameAt : framed.stk 6 = input :=
    (steinerUnaryThinClassifierBinaryFrameHalted_fields ready n input).2.1
  have connect : thinBinaryAdmissionFrameCfg thinBinaryAdmissionEntry framed history =
    thinBinaryAdmissionWorkerCfg (some thinBinaryAdmissionEntry) (steinerUnaryThinAdmissionStart input history) archives := by
    unfold thinBinaryAdmissionFrameCfg thinBinaryAdmissionWorkerCfg
    rw [frameAt]
    rfl
  rw [connect] at framing
  obtain ⟨st,test,halted,classReply,historyReply,flag⟩ :=
    steinerUnaryThinAdmissionMachine_run graph demand threshold seen carry rest
  let run := thinBinaryAdmissionWorkerRun input history archives st _ halted test
  let last := thinBinaryAdmissionWorkerCfg none st archives
  have finish : ThinBinaryAdmissionRun (thinBinaryAdmissionWorkerCfg (some .finish) st archives) last 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  let result := thinBinaryAdmissionThen (thinBinaryAdmissionThen framing run) finish
  have bound := steinerUnaryThinAdmission_time_le graph demand threshold seen
  have useBudget : result.steps ≤ time := by
    apply result.steps_le_m.trans
    dsimp only [time]
    exact Nat.add_le_add_right (Nat.add_le_add_left bound _) _
  refine ⟨last,⟨result.toEvalsTo,useBudget⟩,rfl,classReply,historyReply,flag,?_,?_⟩
  · change (framed.stk 3).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinBinaryAdmissionSymbol) =
      (ready 3).map Sum.inl
    rw [(steinerUnaryThinClassifierBinaryFrameHalted_fields ready n input).1]
  · change (framed.stk 10).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinBinaryAdmissionSymbol) =
      (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl
    rw [(steinerUnaryThinClassifierBinaryFrameHalted_fields ready n input).2.2]

end OnlineReachabilityPreservers
