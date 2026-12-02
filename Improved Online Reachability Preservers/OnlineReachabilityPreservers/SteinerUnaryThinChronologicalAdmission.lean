import OnlineReachabilityPreservers.SteinerUnaryThinArchivedInput
import OnlineReachabilityPreservers.SteinerUnaryThinHistoryResetMachine
import OnlineReachabilityPreservers.SteinerUnaryThinNextArrivalMachine

/-! Process raw arrivals in order using one reusable admission frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinChronReader := steinerUnaryThinNextArrivalMachine
private abbrev ThinChronLoader := steinerUnaryThinReloadFrameMachine
private abbrev ThinChronAdmit := steinerUnaryThinProbeArrivalMachine
private abbrev ThinChronReset := steinerUnaryThinHistoryResetMachine
private abbrev ThinChronSymbol := SteinerThinAdmissionSymbol
private abbrev ThinChronWord := List ThinChronSymbol
private abbrev ThinChronGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinChronHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinChronPorts := Fin 88
private abbrev ThinChronTapes := ThinChronPorts → ThinChronWord

private instance : Fintype ThinChronReader.Λ := ThinChronReader.ΛFin
private instance : Fintype ThinChronLoader.Λ := ThinChronLoader.ΛFin
private instance : Fintype ThinChronAdmit.Λ := ThinChronAdmit.ΛFin
private instance : Fintype ThinChronReset.Λ := ThinChronReset.ΛFin
private instance : Fintype ThinChronAdmit.σ := ThinChronAdmit.σFin
private instance : Fintype ThinChronSymbol := ThinChronAdmit.Γk₀Fin

private inductive ThinChronLabel where
  | inspect
  | read (phase : ThinChronReader.Λ)
  | restore (phase : ThinChronLoader.Λ)
  | admit (phase : ThinChronAdmit.Λ)
  | prepareReset
  | reset (phase : ThinChronReset.Λ)
  deriving Fintype

private abbrev ThinChronRegister := Option ThinChronSymbol × ThinChronAdmit.σ
private abbrev ThinChronProgram :=
  StackMachineTag.Program ThinChronPorts ThinChronSymbol ThinChronLabel ThinChronRegister

private def thinChronInitial : ThinChronRegister := (none,ThinChronAdmit.initialState)
private def thinChronReadSlots : Fin 3 ↪ ThinChronPorts := ⟨![87,85,72],by decide⟩
private def thinChronLoadSlots : Fin 87 ↪ ThinChronPorts := Fin.castAddEmb 1
private def thinChronWorkSlots : Fin 82 ↪ ThinChronPorts := Fin.castAddEmb 6

private def thinChronLocalTag {L : Type} (label : L → ThinChronLabel) :
    StackMachineTag ThinChronSymbol ThinChronSymbol L ThinChronLabel (Option ThinChronSymbol) ThinChronRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,ThinChronAdmit.initialState)
  readRegister := Prod.fst
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinChronAdmitTag :
    StackMachineTag ThinChronSymbol ThinChronSymbol ThinChronAdmit.Λ ThinChronLabel
      ThinChronAdmit.σ ThinChronRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (none,r)
  readRegister := Prod.snd
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinChronReadEntry : ThinChronLabel := .read ThinChronReader.main
private def thinChronLoadEntry : ThinChronLabel := .restore ThinChronLoader.main
private def thinChronAdmitEntry : ThinChronLabel := .admit ThinChronAdmit.main
private def thinChronResetEntry : ThinChronLabel := .reset ThinChronReset.main

private def thinChronProgram : ThinChronLabel → ThinChronProgram
  | .inspect => peek 87 (fun _ symbol => (symbol,ThinChronAdmit.initialState)) <|
      branch (fun reg => reg.1.isSome)
        (load (fun _ => thinChronInitial) (goto fun _ => thinChronReadEntry))
        (load (fun _ => thinChronInitial) halt)
  | .read phase => StackIndexEmbedding.statement thinChronReadSlots
      ((thinChronLocalTag .read).returningStatement thinChronLoadEntry (ThinChronReader.m phase))
  | .restore phase => StackIndexEmbedding.statement thinChronLoadSlots
      ((thinChronLocalTag .restore).returningStatement thinChronAdmitEntry (ThinChronLoader.m phase))
  | .admit phase => StackIndexEmbedding.statement thinChronWorkSlots
      (thinChronAdmitTag.returningStatement .prepareReset (ThinChronAdmit.m phase))
  | .prepareReset => load (fun _ => thinChronInitial) (goto fun _ => thinChronResetEntry)
  | .reset phase => StackIndexEmbedding.statement thinChronWorkSlots
      ((thinChronLocalTag .reset).returningStatement .inspect (ThinChronReset.m phase))

/-- Inspect, read, reload, admit and reset on one frame. The queue and
three archive words occupy tapes outside the admission and reset workers. -/
abbrev steinerUnaryThinChronologicalAdmissionMachine : FinTM2 where
  K := ThinChronPorts
  k₀ := 87
  k₁ := 73
  Γ _ := ThinChronSymbol
  Λ := ThinChronLabel
  σ := ThinChronRegister
  main := .inspect
  initialState := thinChronInitial
  m := thinChronProgram

private abbrev ThinChronHost := steinerUnaryThinChronologicalAdmissionMachine
private abbrev ThinChronRun (first last : ThinChronHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinChronHost.step first (some last) time

private def thinChronQueue (low : Fin 87 → ThinChronWord) (queue : ThinChronWord) : ThinChronTapes :=
  Fin.addCases (m := 87) (n := 1) (motive := fun _ => ThinChronWord) low (fun _ => queue)

private def thinChronPack (work : Fin 82 → ThinChronWord) (archive : Fin 5 → ThinChronWord)
    (queue : ThinChronWord) : ThinChronTapes :=
  thinChronQueue (Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinChronWord) work archive) queue

private def thinChronCfg (phase : Option ThinChronLabel) (tapes : ThinChronTapes) : ThinChronHost.Cfg :=
  ⟨phase,thinChronInitial,tapes⟩

private def thinChronReady (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (history : ThinChronHistory) (queue : ThinChronWord) : ThinChronTapes :=
  thinChronQueue (steinerUnaryThinArchivedInputTapes graph bits n [] history) queue

/-- The revealed queue, cached graph fields and previously admitted history
are supplied on the normal input tapes of the chronological worker. -/
def steinerUnaryThinChronologicalAdmissionStart (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (history : ThinChronHistory) (queue : ThinChronWord) : ThinChronHost.Cfg :=
  thinChronCfg (some .inspect) (thinChronReady graph bits n history queue)

private def thinChronThen {first middle last : ThinChronHost.Cfg} {m n : ℕ}
    (before : ThinChronRun first middle m) (after : ThinChronRun middle last n) : ThinChronRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinChronAgreement {K : Type} (slots : K ↪ ThinChronPorts)
    (active : K → ThinChronWord) (extra target : ThinChronTapes)
    (within : ∀ i, active i=target (slots i))
    (outside : ∀ i, (∀ j, slots j≠i) → extra i=target i) :
    StackIndexEmbedding.tapesAt slots active extra=target := by
  funext i
  by_cases used : ∃ j, slots j=i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,within]
  · have other (j : K) : slots j≠i := fun eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ other,outside _ other]

private theorem thinChronLoadMount (low : Fin 87 → ThinChronWord) (queue : ThinChronWord) :
    StackIndexEmbedding.tapesAt thinChronLoadSlots low (fun _ => queue) = thinChronQueue low queue := by
  funext i
  refine Fin.addCases (m := 87) (n := 1) ?_ ?_ i
  · intro j
    change (StackIndexEmbedding.tapesAt thinChronLoadSlots low _) (thinChronLoadSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp [thinChronQueue]
  · intro j
    have outside (p : Fin 87) : thinChronLoadSlots p≠Fin.natAdd 87 j := by
      intro eq
      have places := congrArg Fin.val eq
      change p.val=87+j.val at places
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [thinChronQueue,Fin.addCases_right]

private theorem thinChronWorkMount (work old : Fin 82 → ThinChronWord) (archive : Fin 5 → ThinChronWord)
    (queue : ThinChronWord) :
    StackIndexEmbedding.tapesAt thinChronWorkSlots work (thinChronPack old archive queue) =
      thinChronPack work archive queue := by
  apply thinChronAgreement
  · intro i
    change work i = thinChronPack work archive queue (Fin.castAdd 1 (Fin.castAdd 5 i))
    simp [thinChronPack,thinChronQueue]
  · intro i off
    refine Fin.addCases (m := 87) (n := 1) ?_ ?_ i off
    · intro j
      refine Fin.addCases (m := 82) (n := 5) ?_ ?_ j
      · intro k impossible
        exact (impossible k rfl).elim
      · intro k _
        simp [thinChronPack,thinChronQueue]
    · intro j _
      simp [thinChronPack,thinChronQueue]

private def thinChronInspectRun (tapes : ThinChronTapes) :
    ThinChronRun (thinChronCfg (some .inspect) tapes)
      (thinChronCfg (if (tapes 87).isEmpty then none else some thinChronReadEntry) tapes) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinChronProgram .inspect) thinChronInitial tapes) = _
  cases queued : tapes 87 <;> simp [thinChronProgram,TM2.stepAux,queued,thinChronCfg] <;> rfl

private theorem thinChronOtherAfterRead (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinChronHistory) (before after : ThinChronWord) (port : ThinChronPorts)
    (notQueue : port ≠ 87) (notCandidate : port ≠ 72) :
    thinChronReady graph bits n history before port =
      thinChronQueue (steinerUnaryThinArchivedInputTapes graph bits n candidate history) after port := by
  refine Fin.addCases (m := 87) (n := 1) ?_ ?_ port notQueue notCandidate
  · intro i _ off
    simp only [thinChronReady,thinChronQueue,Fin.addCases_left,steinerUnaryThinArchivedInputTapes]
    refine Fin.addCases (m := 82) (n := 5) ?_ ?_ i off
    · intro j notRow
      simp only [Fin.addCases_left,steinerUnaryThinProbeInputTapes]
      have different : j.val ≠ 72 := by
        intro eq
        exact notRow (Fin.ext eq)
      split <;> simp_all
    · intro j _
      simp only [Fin.addCases_right]
  · intro i off _
    fin_cases i
    exact (off rfl).elim

private noncomputable def thinChronReadRun {n : ℕ} (graph : ThinChronGraph) (bits : List Bool)
    (demand : Fin n × Fin n) (history : ThinChronHistory) (unread : ThinChronWord) :
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let row := candidate.map Sum.inr
    ThinChronRun (steinerUnaryThinChronologicalAdmissionStart graph bits n history (row++unread))
      (thinChronCfg (some thinChronLoadEntry)
        (thinChronQueue (steinerUnaryThinArchivedInputTapes graph bits n candidate history) unread))
      (1+(4*n+2)) := by
  intro candidate row
  let tapes := thinChronReady graph bits n history (row++unread)
  let target := thinChronQueue (steinerUnaryThinArchivedInputTapes graph bits n candidate history) unread
  let first := steinerUnaryThinNextArrivalStart (row++unread) []
  let last := steinerUnaryThinNextArrivalHalted unread row
  let tag := thinChronLocalTag ThinChronLabel.read
  have read := steinerUnaryThinNextArrivalMachine_run demand unread []
  simp only [List.append_nil] at read
  have mounted := StackIndexEmbedding.mountedReturn_run thinChronReadSlots tag thinChronLoadEntry tapes
    (base := ThinChronReader.m) (host := thinChronProgram) (fun _ => rfl) read
  have firstMounted : StackIndexEmbedding.mountedReturn thinChronReadSlots tag thinChronLoadEntry tapes first =
      thinChronCfg (some thinChronReadEntry) tapes := by
    change (⟨some thinChronReadEntry,thinChronInitial,
      StackIndexEmbedding.tapesAt thinChronReadSlots (fun i => (first.stk i).map id) tapes⟩ : ThinChronHost.Cfg)=_
    simp only [List.map_id]
    have chart : StackIndexEmbedding.tapesAt thinChronReadSlots first.stk tapes = tapes := by
      apply thinChronAgreement
      · intro i
        fin_cases i <;> rfl
      · intro _ _
        rfl
    rw [chart]
    rfl
  have lastMounted : StackIndexEmbedding.mountedReturn thinChronReadSlots tag thinChronLoadEntry tapes last =
      thinChronCfg (some thinChronLoadEntry) target := by
    change (⟨some thinChronLoadEntry,thinChronInitial,
      StackIndexEmbedding.tapesAt thinChronReadSlots (fun i => (last.stk i).map id) tapes⟩ : ThinChronHost.Cfg)=_
    simp only [List.map_id]
    have chart : StackIndexEmbedding.tapesAt thinChronReadSlots last.stk tapes = target := by
      apply thinChronAgreement
      · intro i
        fin_cases i <;> rfl
      · intro i off
        exact thinChronOtherAfterRead graph bits n candidate history _ _ i (Ne.symm (off 0)) (Ne.symm (off 2))
    rw [chart]
    rfl
  change ThinChronRun (StackIndexEmbedding.mountedReturn thinChronReadSlots tag thinChronLoadEntry tapes first)
    (StackIndexEmbedding.mountedReturn thinChronReadSlots tag thinChronLoadEntry tapes last) _ at mounted
  rw [firstMounted,lastMounted] at mounted
  have size : 0 < row.length := by
    simp only [row,candidate,List.length_map,steinerForestOriginalRoundArrivalWord_length]
    omega
  have nonempty : (tapes 87).isEmpty = false := by
    change (row++unread).isEmpty = false
    cases shape : row
    · simp [shape] at size
    · rfl
  have peek := thinChronInspectRun tapes
  simp only [nonempty,Bool.false_eq_true,ite_false] at peek
  exact thinChronThen peek mounted

private theorem thinChronLoadMounted (state : ThinChronLoader.Cfg) (queue : ThinChronWord)
    (phase : ThinChronLabel)
    (label : ((thinChronLocalTag ThinChronLabel.restore).returningConfiguration thinChronAdmitEntry state).l=some phase)
    (initial : state.var=ThinChronLoader.initialState) :
    StackIndexEmbedding.mountedReturn thinChronLoadSlots (thinChronLocalTag ThinChronLabel.restore)
      thinChronAdmitEntry (fun _ => queue) state =
        thinChronCfg (some phase) (thinChronQueue state.stk queue) := by
  change (⟨((thinChronLocalTag ThinChronLabel.restore).returningConfiguration thinChronAdmitEntry state).l,
    (state.var,ThinChronAdmit.initialState),
    StackIndexEmbedding.tapesAt thinChronLoadSlots (fun i => (state.stk i).map id) (fun _ => queue)⟩
    : ThinChronHost.Cfg)=_
  simp only [label,initial,List.map_id,thinChronLoadMount]
  rfl

private noncomputable def thinChronLoadRun (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinChronHistory) (unread : ThinChronWord) :
    let ready := steinerUnaryThinProbeArrivalStart graph bits n [] candidate history []
    ThinChronRun (thinChronCfg (some thinChronLoadEntry)
        (thinChronQueue (steinerUnaryThinArchivedInputTapes graph bits n candidate history) unread))
      (thinChronCfg (some thinChronAdmitEntry) (thinChronPack ready.stk
        (steinerUnaryThinArchiveWords graph bits n) unread))
      (3*(graph.length+bits.length+n)+10) := by
  intro ready
  let first := steinerUnaryThinReloadFrameStart (steinerUnaryThinArchivedInputTapes graph bits n candidate history)
  let last : ThinChronLoader.Cfg := ⟨none,ThinChronLoader.initialState,
    Fin.addCases (m := 82) (n := 5) (motive := fun _ => ThinChronWord)
      ready.stk (steinerUnaryThinArchiveWords graph bits n)⟩
  have load := steinerUnaryThinReloadFrame_toProbe graph bits n candidate history
  change EvalsToInTime ThinChronLoader.step first (some last) _ at load
  have mounted := StackIndexEmbedding.mountedReturn_run thinChronLoadSlots
    (thinChronLocalTag ThinChronLabel.restore) thinChronAdmitEntry (fun _ => unread)
    (base := ThinChronLoader.m) (host := thinChronProgram) (fun _ => rfl) load
  rw [thinChronLoadMounted first unread thinChronLoadEntry rfl rfl,
    thinChronLoadMounted last unread thinChronAdmitEntry rfl rfl] at mounted
  exact mounted

private def thinChronWithWorker (phase : ThinChronLabel) (state : ThinChronAdmit.Cfg)
    (archive : Fin 5 → ThinChronWord) (unread : ThinChronWord) : ThinChronHost.Cfg :=
  ⟨some phase,(none,state.var),thinChronPack state.stk archive unread⟩

private theorem thinChronAdmitMounted (state : ThinChronAdmit.Cfg)
    (archive : Fin 5 → ThinChronWord) (unread : ThinChronWord) (phase : ThinChronLabel)
    (chart : (thinChronAdmitTag.returningConfiguration .prepareReset state).l=some phase) :
    StackIndexEmbedding.mountedReturn thinChronWorkSlots thinChronAdmitTag .prepareReset
      (thinChronPack (fun _ => []) archive unread) state =
        thinChronWithWorker phase state archive unread := by
  change (⟨(thinChronAdmitTag.returningConfiguration .prepareReset state).l,(none,state.var),
    StackIndexEmbedding.tapesAt thinChronWorkSlots (fun i => (state.stk i).map id)
      (thinChronPack (fun _ => []) archive unread)⟩ : ThinChronHost.Cfg)=_
  simp only [chart,List.map_id,thinChronWorkMount]
  rfl

private theorem thinChronResetMounted (state : ThinChronReset.Cfg)
    (archive : Fin 5 → ThinChronWord) (unread : ThinChronWord) (phase : ThinChronLabel)
    (chart : ((thinChronLocalTag ThinChronLabel.reset).returningConfiguration .inspect state).l=some phase)
    (initial : state.var = ThinChronReset.initialState) :
    StackIndexEmbedding.mountedReturn thinChronWorkSlots (thinChronLocalTag ThinChronLabel.reset) .inspect
      (thinChronPack (fun _ => []) archive unread) state =
        thinChronCfg (some phase) (thinChronPack state.stk archive unread) := by
  change (⟨((thinChronLocalTag ThinChronLabel.reset).returningConfiguration .inspect state).l,
    (state.var,ThinChronAdmit.initialState),StackIndexEmbedding.tapesAt thinChronWorkSlots
      (fun i => (state.stk i).map id) (thinChronPack (fun _ => []) archive unread)⟩ : ThinChronHost.Cfg)=_
  simp only [chart,initial,List.map_id,thinChronWorkMount]
  rfl

private theorem thinChronHistoryOnly (history : ThinChronHistory) :
    (steinerUnaryThinHistoryResetHalted (history.map Sum.inr)).stk =
      steinerUnaryThinProbeInputTapes [] [] 0 [] [] history [] := by
  funext i
  by_cases saved : i=73
  · subst i
    rfl
  change (if i=73 then history.map Sum.inr else []) = _
  simp only [saved,ite_false,steinerUnaryThinProbeInputTapes]
  have notSaved : i.val≠73 := fun eq => saved (Fin.ext eq)
  split <;> simp_all

private noncomputable def thinChronAdmissionTime (n m previous length : ℕ) : ℕ :=
  let admit := (6*n*(previous+1)+8)+((2*n+4)*length+2+
    (3*(2*n*(m+n)+4*n+8)+17)+1+steinerUnaryThinAdmissionClock.eval (n+m+previous)+1)+1
  let arrival := (6*n+3)+(admit+1+(6*n+5)+1)+1
  (2*n+2)+(5*n^2+2*n+3)+arrival+1

private def thinChronInputWidth (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinChronHistory) : ℕ :=
  graph.length+bits.length+n+candidate.length+history.length

private theorem thinChronInputWidth_le (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (candidate history : ThinChronHistory) (i : Fin 82) :
    ((steinerUnaryThinProbeArrivalStart graph bits n [] candidate history []).stk i).length ≤
      thinChronInputWidth graph bits n candidate history := by
  rw [steinerUnaryThinProbeArrivalStart_tapes]
  unfold steinerUnaryThinProbeInputTapes thinChronInputWidth
  split <;> simp only [List.length_map,List.length_nil,List.length_replicate] <;> omega

private noncomputable def thinChronStepTime (n m previous bits graphBytes width : ℕ) : ℕ :=
  let admit := thinChronAdmissionTime n m previous bits
  (1+(4*n+2))+(3*(graphBytes+bits+n)+10)+admit+1+
    (81*(width+steinerFinTM2PushBound ThinChronAdmit*admit)+2)

/-- Process one complete original request and leave the frame ready to inspect
the untouched suffix, with the exact newly admitted history on tape 73. -/
noncomputable def steinerUnaryThinChronologicalAdmissionMachine_step {n : ℕ}
    (graph past : List (Fin n × Fin n)) (demand : Fin n × Fin n) (bits : List Bool) (unread : ThinChronWord) :
    let threshold := binaryWordValue bits
    let prior := (thinStandaloneArrivals graph.toFinset threshold past).reverse
    let later := (thinStandaloneArrivals graph.toFinset threshold (past++[demand])).reverse
    let stored := prior.flatMap steinerForestOriginalRoundArrivalWord
    let next := later.flatMap steinerForestOriginalRoundArrivalWord
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let graphWord := steinerUnaryOriginalLateGraph graph
    let width := thinChronInputWidth graphWord bits n candidate stored
    let clock := thinChronStepTime n graph.length prior.length bits.length graphWord.length width
    ThinChronRun
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n stored (candidate.map Sum.inr++unread))
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n next unread) clock := by
  intro threshold prior later stored next candidate graphWord width clock
  let admit := thinChronAdmissionTime n graph.length prior.length bits.length
  let archive := steinerUnaryThinArchiveWords graphWord bits n
  let core := steinerUnaryThinProbeArrivalStart graphWord bits n [] candidate stored []
  have read := thinChronReadRun graphWord bits demand stored unread
  have load := thinChronLoadRun graphWord bits n candidate stored unread
  obtain ⟨returned,run,halted,_,_,_,_,_,_,saved,_,_,_,_⟩ :=
    steinerUnaryThinProbeArrivalMachine_run graph past demand bits [] []
  change EvalsToInTime ThinChronAdmit.step core (some returned) admit at run
  have admitted := StackIndexEmbedding.mountedReturn_run thinChronWorkSlots thinChronAdmitTag .prepareReset
    (thinChronPack (fun _ => []) archive unread) (base := ThinChronAdmit.m) (host := thinChronProgram) (fun _ => rfl) run
  have noLabel := thinChronAdmitTag.returningConfiguration_label_of_halt .prepareReset returned halted
  rw [thinChronAdmitMounted core archive unread thinChronAdmitEntry rfl,
    thinChronAdmitMounted returned archive unread .prepareReset noLabel] at admitted
  let clean := steinerUnaryThinHistoryResetStart returned.stk
  let cleanDone := steinerUnaryThinHistoryResetHalted (returned.stk 73)
  have prepare : ThinChronRun (thinChronWithWorker .prepareReset returned archive unread)
      (thinChronCfg (some thinChronResetEntry) (thinChronPack clean.stk archive unread)) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  have clear := steinerUnaryThinHistoryResetMachine_run returned.stk
  have restored := StackIndexEmbedding.mountedReturn_run thinChronWorkSlots
    (thinChronLocalTag ThinChronLabel.reset) .inspect (thinChronPack (fun _ => []) archive unread)
    (base := ThinChronReset.m) (host := thinChronProgram) (fun _ => rfl) clear
  rw [thinChronResetMounted clean archive unread thinChronResetEntry rfl rfl,
    thinChronResetMounted cleanDone archive unread .inspect rfl rfl] at restored
  have exactHistory : cleanDone.stk = steinerUnaryThinProbeInputTapes [] [] 0 [] [] next [] := by
    change (steinerUnaryThinHistoryResetHalted (returned.stk 73)).stk = _
    rw [saved]
    exact thinChronHistoryOnly next
  rw [exactHistory] at restored
  have resetBound := steinerUnaryThinHistoryReset_afterArrival run
    (thinChronInputWidth_le graphWord bits n candidate stored)
  change steinerUnaryThinHistoryResetTime returned.stk ≤
    81*(width+steinerFinTM2PushBound ThinChronAdmit*admit)+2 at resetBound
  have all := thinChronThen (thinChronThen (thinChronThen (thinChronThen read load) admitted) prepare) restored
  have resetClock := Nat.add_le_add_left resetBound
    ((1+(4*n+2))+(3*(graphWord.length+bits.length+n)+10)+admit+1)
  exact ⟨all.toEvalsTo,all.steps_le_m.trans resetClock⟩

private theorem thinChronAdmissionTime_le (n m bits : ℕ) {a b : ℕ} (count : a≤b) :
    thinChronAdmissionTime n m a bits ≤ thinChronAdmissionTime n m b bits := by
  have eval : steinerUnaryThinAdmissionClock.eval (n+m+a) ≤
      steinerUnaryThinAdmissionClock.eval (n+m+b) := by
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left count _) _))
  unfold thinChronAdmissionTime
  dsimp only
  gcongr

private theorem thinChronStepTime_le (n m bits graphBytes : ℕ) {a b x y : ℕ} (count : a≤b) (room : x≤y) :
    thinChronStepTime n m a bits graphBytes x ≤ thinChronStepTime n m b bits graphBytes y := by
  have admit := thinChronAdmissionTime_le n m bits count
  unfold thinChronStepTime
  dsimp only
  gcongr

private theorem thinChronRowLength {n : ℕ} (demand : Fin n × Fin n) :
    (steinerForestOriginalRoundArrivalWord demand).length≤2*n := by
  rw [steinerForestOriginalRoundArrivalWord_length]
  have source := demand.1.isLt
  have target := demand.2.isLt
  omega

private theorem thinChronHistoryLength {n : ℕ} (requests : List (Fin n × Fin n)) :
    (requests.flatMap steinerForestOriginalRoundArrivalWord).length≤2*n*requests.length := by
  induction requests with
  | nil => simp
  | cons request rest small =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (thinChronRowLength request) small).trans_eq (Nat.add_comm _ _)

private theorem thinChronPriorCount {n : ℕ} (G : Arcs (Fin n)) (τ : ℕ) (past : List (Fin n × Fin n)) :
    ((thinStandaloneArrivals G τ past).reverse).length≤past.length := by
  rw [List.length_reverse,thinStandaloneArrivals]
  let filtered := past.filter (fun d => decide ((reachInterval G d).card≤τ))
  change (distinctNonselfTrace filtered).length≤past.length
  rw [← List.toFinset_card_of_nodup (distinctNonselfTrace_nodup filtered)]
  exact (Finset.card_le_card (show (distinctNonselfTrace filtered).toFinset⊆filtered.toFinset from fun _ on =>
    List.mem_toFinset.mpr (mem_distinctNonselfTrace.mp (List.mem_toFinset.mp on)).1)).trans
      ((List.toFinset_card_le filtered).trans (List.length_filter_le ..))

private def thinChronHistoryWord {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool)
    (past : List (Fin n × Fin n)) : ThinChronHistory :=
  (thinStandaloneArrivals graph.toFinset (binaryWordValue bits) past).reverse.flatMap steinerForestOriginalRoundArrivalWord

/-- Serialize only the supplied chronological requests, in their original alphabet. -/
def steinerUnaryThinChronologicalQueue {n : ℕ} (requests : List (Fin n × Fin n)) : ThinChronWord :=
  (requests.flatMap steinerForestOriginalRoundArrivalWord).map Sum.inr

/-- The worker halts with the archive and newest-first history, with all
other work tapes empty. -/
def steinerUnaryThinChronologicalAdmissionHalted (graph : ThinChronGraph) (bits : List Bool) (n : ℕ)
    (history : ThinChronHistory) : ThinChronHost.Cfg :=
  thinChronCfg none (thinChronReady graph bits n history [])

/-- One transition allowance for any reveal within the supplied arrival bound. -/
noncomputable def steinerUnaryThinChronologicalPerArrival (n m bits graphBytes count : ℕ) : ℕ :=
  thinChronStepTime n m count bits graphBytes (graphBytes+bits+n+2*n*(count+1))

private noncomputable def thinChronRunFrom {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool)
    (budget : ℕ) (remaining past : List (Fin n × Fin n)) (within : past.length+remaining.length≤budget) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let one := steinerUnaryThinChronologicalPerArrival n graph.length bits.length graphWord.length budget
    ThinChronRun
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n (thinChronHistoryWord graph bits past)
        (steinerUnaryThinChronologicalQueue remaining))
      (steinerUnaryThinChronologicalAdmissionHalted graphWord bits n (thinChronHistoryWord graph bits (past++remaining)))
      (remaining.length*one+1) := by
  induction remaining generalizing past with
  | nil =>
    simp only [List.append_nil,List.length_nil,Nat.zero_mul,Nat.zero_add]
    let frame := thinChronReady (steinerUnaryOriginalLateGraph graph) bits n (thinChronHistoryWord graph bits past) []
    have stop := thinChronInspectRun frame
    have empty : (frame 87).isEmpty=true := rfl
    simp only [empty,ite_true] at stop
    exact stop
  | cons demand rest ih =>
    intro graphWord one
    let prior := (thinStandaloneArrivals graph.toFinset (binaryWordValue bits) past).reverse
    let stored := thinChronHistoryWord graph bits past
    let updated := thinChronHistoryWord graph bits (past++[demand])
    let candidate := steinerForestOriginalRoundArrivalWord demand
    let unread := steinerUnaryThinChronologicalQueue rest
    have pastBound : past.length≤budget := by omega
    have seenBound : prior.length≤budget :=
      (thinChronPriorCount graph.toFinset (binaryWordValue bits) past).trans pastBound
    have storedLength : stored.length≤2*n*budget := by
      change (prior.flatMap steinerForestOriginalRoundArrivalWord).length≤_
      exact (thinChronHistoryLength prior).trans (Nat.mul_le_mul_left _ seenBound)
    have width : thinChronInputWidth graphWord bits n candidate stored≤graphWord.length+bits.length+n+2*n*(budget+1) := by
      have row := thinChronRowLength demand
      rw [thinChronInputWidth,Nat.mul_succ]
      change candidate.length≤2*n at row
      omega
    have joinedBudget : (past++[demand]).length+rest.length≤budget := by
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at within ⊢
      omega
    have first := steinerUnaryThinChronologicalAdmissionMachine_step graph past demand bits unread
    change ThinChronRun
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n stored (candidate.map Sum.inr++unread))
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n updated unread)
      (thinChronStepTime n graph.length prior.length bits.length graphWord.length
        (thinChronInputWidth graphWord bits n candidate stored)) at first
    have oneBound := thinChronStepTime_le n graph.length bits.length graphWord.length seenBound width
    have bounded : ThinChronRun
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n stored (candidate.map Sum.inr++unread))
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n updated unread) one :=
      ⟨first.toEvalsTo,first.steps_le_m.trans oneBound⟩
    have tail := ih (past++[demand]) joinedBudget
    simp only [List.append_assoc,List.singleton_append] at tail
    have all := thinChronThen bounded tail
    have queue : steinerUnaryThinChronologicalQueue (demand::rest)=candidate.map Sum.inr++unread := by
      simp only [steinerUnaryThinChronologicalQueue,List.flatMap_cons,List.map_append,candidate,unread]
    rw [queue]
    simpa only [List.length_cons,Nat.succ_mul,Nat.add_comm one,Nat.add_assoc] using all

/-- Use the same native frame throughout a chronological trace. The returned
newest-first history is exactly the independently specified admission rule. -/
noncomputable def steinerUnaryThinChronologicalAdmissionMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let admitted := (thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests).reverse
    let one := steinerUnaryThinChronologicalPerArrival n graph.length bits.length graphWord.length requests.length
    ThinChronRun
      (steinerUnaryThinChronologicalAdmissionStart graphWord bits n [] (steinerUnaryThinChronologicalQueue requests))
      (steinerUnaryThinChronologicalAdmissionHalted graphWord bits n (admitted.flatMap steinerForestOriginalRoundArrivalWord))
      (requests.length*one+1) := by
  intro graphWord admitted one
  have run := thinChronRunFrom graph bits requests.length requests [] (by simp)
  have empty : thinChronHistoryWord graph bits [] = [] := rfl
  simp only [List.nil_append,empty] at run
  exact run

/-- A single natural polynomial bounds the complete chronological run. -/
noncomputable def steinerUnaryThinChronologicalAdmissionClock : Polynomial ℕ :=
  let x := Polynomial.X
  let admit := (6*x*(x+1)+8)+((2*x+4)*x+2+
    (3*(2*x*(x+x)+4*x+8)+17)+1+steinerUnaryThinAdmissionClock.comp (x+x+x)+1)+1
  let arrival := (6*x+3)+(admit+1+(6*x+5)+1)+1
  let work := (2*x+2)+(5*x^2+2*x+3)+arrival+1
  let width := x+x+x+2*x*(x+1)
  let reset := 81*(width+Polynomial.C (steinerFinTM2PushBound ThinChronAdmit)*work)+2
  x*((1+(4*x+2))+(3*(x+x+x)+10)+work+1+reset)+1

theorem steinerUnaryThinChronologicalAdmissionTime_le (n m bits graphBytes count size : ℕ)
    (nLe : n≤size) (mLe : m≤size) (bitsLe : bits≤size) (graphLe : graphBytes≤size) (countLe : count≤size) :
    count*steinerUnaryThinChronologicalPerArrival n m bits graphBytes count+1 ≤
      steinerUnaryThinChronologicalAdmissionClock.eval size := by
  have eval : steinerUnaryThinAdmissionClock.eval (n+m+count) ≤
      steinerUnaryThinAdmissionClock.eval (size+size+size) := by
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))
  have work : thinChronAdmissionTime n m count bits ≤ thinChronAdmissionTime size size size size := by
    unfold thinChronAdmissionTime
    dsimp only
    gcongr
  have perArrival : steinerUnaryThinChronologicalPerArrival n m bits graphBytes count ≤
      steinerUnaryThinChronologicalPerArrival size size size size size := by
    unfold steinerUnaryThinChronologicalPerArrival thinChronStepTime
    dsimp only
    gcongr
  have polynomial : steinerUnaryThinChronologicalAdmissionClock.eval size =
      size*steinerUnaryThinChronologicalPerArrival size size size size size+1 := by
    simp only [steinerUnaryThinChronologicalAdmissionClock,steinerUnaryThinChronologicalPerArrival,
      thinChronStepTime,thinChronAdmissionTime,Polynomial.eval_comp,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_ofNat,Polynomial.eval_one]
  rw [polynomial]
  exact Nat.add_le_add_right (Nat.mul_le_mul countLe perArrival) 1

end OnlineReachabilityPreservers
