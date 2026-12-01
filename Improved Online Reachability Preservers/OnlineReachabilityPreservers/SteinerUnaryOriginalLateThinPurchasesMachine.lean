import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPhaseMachine
import OnlineReachabilityPreservers.SteinerUnaryThinReplyFoldReplay
import OnlineReachabilityPreservers.SteinerUnaryThinReplyChooseGraphMachine

/-! On each revealed late prefix, hand the actual thin records to the native purchase decision. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateThinPurchaseSymbol := SteinerThinTraceSymbol
private abbrev LateThinPurchaseWord := List LateThinPurchaseSymbol
private abbrev LateThinPurchaseRaw := List SteinerGraphSeedStartSymbol
private abbrev LateThinPurchasePorts := Fin (244+5)
private abbrev LateThinPurchasePhase (height : ℕ) := steinerUnaryOriginalLateThinPhaseMachine height
private abbrev LateThinPurchaseCollect := steinerUnaryThinReplyFoldMachine
private abbrev LateThinPurchaseChoose := steinerUnaryThinReplyChooseGraphMachine

private instance : Fintype LateThinPurchaseSymbol := LateThinPurchaseCollect.Γk₀Fin
private instance : DecidableEq LateThinPurchaseSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private instance : Fintype (LateThinPurchasePhase 0).Λ := (LateThinPurchasePhase 0).ΛFin
private instance : Fintype (LateThinPurchasePhase 0).σ := (LateThinPurchasePhase 0).σFin
private instance : Fintype LateThinPurchaseCollect.Λ := LateThinPurchaseCollect.ΛFin
private instance : Fintype LateThinPurchaseChoose.Λ := LateThinPurchaseChoose.ΛFin

private inductive LateThinPurchaseLabel where
  | phase (stage : (LateThinPurchasePhase 0).Λ)
  | inspect
  | copy | restore
  | collect (stage : LateThinPurchaseCollect.Λ)
  | choose (stage : LateThinPurchaseChoose.Λ)
  | finish
  deriving Fintype

private abbrev LateThinPurchaseRegister := Option LateThinPurchaseSymbol × (LateThinPurchasePhase 0).σ
private abbrev LateThinPurchaseCode :=
  StackMachineTag.Program LateThinPurchasePorts LateThinPurchaseSymbol LateThinPurchaseLabel LateThinPurchaseRegister
private abbrev LateThinPurchaseTapes := LateThinPurchasePorts → LateThinPurchaseWord

private def lateThinPurchaseInitial : LateThinPurchaseRegister := (none,(LateThinPurchasePhase 0).initialState)
private def lateThinPurchaseRecord (seen : Option LateThinPurchaseSymbol) : LateThinPurchaseRegister :=
  (seen,(LateThinPurchasePhase 0).initialState)
private def lateThinPurchaseReadyFlag : LateThinPurchaseSymbol := Sum.inr (steinerLateSeedStatusTag .ready)
private def lateThinPurchaseGoto (label : LateThinPurchaseLabel) : LateThinPurchaseCode :=
  load (fun _ => lateThinPurchaseInitial) (goto fun _ => label)

private def lateThinPurchasePhaseSlots : Fin 244 ↪ LateThinPurchasePorts := Fin.castAddEmb 5
private def lateThinPurchaseCollectSlots : Fin 5 ↪ LateThinPurchasePorts := Fin.natAddEmb 244
private def lateThinPurchaseChooseSlots : Fin 5 ↪ LateThinPurchasePorts where
  toFun := ![247,149,246,91,248]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def lateThinPurchasePhaseTag : StackMachineTag LateThinPurchaseSymbol LateThinPurchaseSymbol
    (LateThinPurchasePhase 0).Λ LateThinPurchaseLabel (LateThinPurchasePhase 0).σ LateThinPurchaseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun phase => (none,phase)
  readRegister := Prod.snd
  writeLabel := .phase
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPurchaseReplyTag {L : Type} (label : L → LateThinPurchaseLabel) :
    StackMachineTag LateThinPurchaseSymbol LateThinPurchaseSymbol L LateThinPurchaseLabel
      (Option LateThinPurchaseSymbol) LateThinPurchaseRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := lateThinPurchaseRecord
  readRegister := Prod.fst
  writeLabel := label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPurchaseCollectEntry : LateThinPurchaseLabel := .collect LateThinPurchaseCollect.main
private def lateThinPurchaseChooseEntry : LateThinPurchaseLabel := .choose LateThinPurchaseChoose.main
private def lateThinPurchaseCopy :
    StackWordCopy LateThinPurchasePorts LateThinPurchaseSymbol LateThinPurchaseLabel LateThinPurchaseRegister where
  source := 232
  scratch := 91
  destination := 244
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some lateThinPurchaseCollectEntry
  initial := lateThinPurchaseInitial
  record := lateThinPurchaseRecord
  read := Prod.fst
  read_record _ := rfl

private def lateThinPurchaseProgram (height : ℕ) : LateThinPurchaseLabel → LateThinPurchaseCode
  | .phase stage => StackIndexEmbedding.statement lateThinPurchasePhaseSlots
      (lateThinPurchasePhaseTag.returningStatement .inspect ((LateThinPurchasePhase height).m stage))
  | .inspect => peek 90 (fun _ seen => lateThinPurchaseRecord seen) <|
      branch (fun register => decide (register.1=some lateThinPurchaseReadyFlag))
        (lateThinPurchaseGoto .copy) (lateThinPurchaseGoto .finish)
  | .copy => lateThinPurchaseCopy.scanCode
  | .restore => lateThinPurchaseCopy.restorePart.code
  | .collect stage => StackIndexEmbedding.statement lateThinPurchaseCollectSlots
      ((lateThinPurchaseReplyTag .collect).returningStatement lateThinPurchaseChooseEntry (LateThinPurchaseCollect.m stage))
  | .choose stage => StackIndexEmbedding.statement lateThinPurchaseChooseSlots
      ((lateThinPurchaseReplyTag .choose).returningStatement .finish (LateThinPurchaseChoose.m stage))
  | .finish => load (fun _ => lateThinPurchaseInitial) halt

/-- Only an accepted original seed enters the actual late thin purchase path. -/
abbrev steinerUnaryOriginalLateThinPurchasesMachine (height : ℕ) : FinTM2 where
  K := LateThinPurchasePorts
  k₀ := 82
  k₁ := 246
  Γ _ := LateThinPurchaseSymbol
  Λ := LateThinPurchaseLabel
  σ := LateThinPurchaseRegister
  main := .phase (LateThinPurchasePhase height).main
  initialState := lateThinPurchaseInitial
  m := lateThinPurchaseProgram height

private abbrev LateThinPurchaseHost := steinerUnaryOriginalLateThinPurchasesMachine
private abbrev LateThinPurchaseRun {height : ℕ} (first last : (LateThinPurchaseHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateThinPurchaseHost height).step first (some last) ticks

private def lateThinPurchaseTapes (old : Fin 244 → LateThinPurchaseWord)
    (reply : Fin 5 → LateThinPurchaseWord) : LateThinPurchaseTapes := Fin.addCases old reply

/-- The wrapper starts the original late phase with an empty service archive. -/
def steinerUnaryOriginalLateThinPurchasesStart (height : ℕ) (input queue : LateThinPurchaseRaw) :
    (LateThinPurchaseHost height).Cfg :=
  ⟨some (LateThinPurchaseHost height).main,lateThinPurchaseInitial,
    lateThinPurchaseTapes (steinerUnaryOriginalLateThinPhaseStart height input queue []).stk (fun _ => [])⟩

/-- The only new retained fields are the miss marker stream and the chosen arc stream. -/
def steinerUnaryOriginalLateThinPurchasesHalted (height : ℕ)
    (old : (LateThinPurchasePhase height).Cfg) (misses edges : LateThinPurchaseWord) : (LateThinPurchaseHost height).Cfg :=
  ⟨none,lateThinPurchaseInitial,
    lateThinPurchaseTapes old.stk (fun p => if p=3 then misses else if p=2 then edges else [])⟩

private def lateThinPurchaseCfg (height : ℕ) (stage : Option LateThinPurchaseLabel) (tapes : LateThinPurchaseTapes) :
    (LateThinPurchaseHost height).Cfg := ⟨stage,lateThinPurchaseInitial,tapes⟩

private def lateThinPurchaseThen {height : ℕ} {first middle last : (LateThinPurchaseHost height).Cfg} {x y : ℕ}
    (before : LateThinPurchaseRun first middle x) (after : LateThinPurchaseRun middle last y) :
    LateThinPurchaseRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def lateThinPurchaseInspect {height : ℕ} (ready : Bool) (tapes : LateThinPurchaseTapes)
    (test : decide ((tapes 90).head?=some lateThinPurchaseReadyFlag)=ready) :
    LateThinPurchaseRun (lateThinPurchaseCfg height (some .inspect) tapes)
      (lateThinPurchaseCfg height (some (if ready then .copy else .finish)) tapes) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (TM2.stepAux (lateThinPurchaseProgram height .inspect) lateThinPurchaseInitial tapes) :
    Option (LateThinPurchaseHost height).Cfg)=_
  simp only [lateThinPurchaseProgram,TM2.stepAux,lateThinPurchaseRecord,test]
  cases ready <;> rfl


private theorem lateThinPurchaseLowMount (low : Fin 244 → LateThinPurchaseWord) (high : Fin 5 → LateThinPurchaseWord) :
    StackIndexEmbedding.tapesAt lateThinPurchasePhaseSlots (fun i => (low i).map id)
      (lateThinPurchaseTapes (fun _ => []) high)=lateThinPurchaseTapes low high := by
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 244) (n := 5) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt lateThinPurchasePhaseSlots low (lateThinPurchaseTapes (fun _ => []) high)
      (lateThinPurchasePhaseSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateThinPurchaseTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateThinPurchaseTapes,Fin.addCases_right]
    · intro j same
      have val := congrArg Fin.val same
      change j.val=244+i.val at val
      omega

private theorem lateThinPurchaseHighMount (low : Fin 244 → LateThinPurchaseWord) (high : Fin 5 → LateThinPurchaseWord) :
    StackIndexEmbedding.tapesAt lateThinPurchaseCollectSlots (fun i => (high i).map id)
      (lateThinPurchaseTapes low (fun _ => []))=lateThinPurchaseTapes low high := by
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 244) (n := 5) ?_ ?_ port
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateThinPurchaseTapes,Fin.addCases_left]
    · intro j same
      have val := congrArg Fin.val same
      change 244+j.val=i.val at val
      omega
  · intro i
    change StackIndexEmbedding.tapesAt lateThinPurchaseCollectSlots high (lateThinPurchaseTapes low (fun _ => []))
      (lateThinPurchaseCollectSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateThinPurchaseTapes,Fin.addCases_right]

private noncomputable def lateThinPurchasePhaseMounted (height : ℕ) (state : (LateThinPurchasePhase height).Cfg) :
    (LateThinPurchaseHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPurchasePhaseSlots lateThinPurchasePhaseTag .inspect
    (lateThinPurchaseTapes (fun _ => []) (fun _ => [])) state

private theorem lateThinPurchasePhaseMounted_tapes (height : ℕ) (state : (LateThinPurchasePhase height).Cfg) :
    (lateThinPurchasePhaseMounted height state).stk=lateThinPurchaseTapes state.stk (fun _ => []) :=
  lateThinPurchaseLowMount state.stk (fun _ => [])

private noncomputable def lateThinPurchasePhaseRun (height : ℕ) (input queue : LateThinPurchaseRaw)
    (answer : (LateThinPurchasePhase height).Cfg) (halted : answer.l=none)
    (reset : answer.var=(LateThinPurchasePhase height).initialState) {time : ℕ}
    (run : EvalsToInTime (LateThinPurchasePhase height).step
      (steinerUnaryOriginalLateThinPhaseStart height input queue []) (some answer) time) :
    LateThinPurchaseRun (steinerUnaryOriginalLateThinPurchasesStart height input queue)
      (lateThinPurchaseCfg height (some .inspect) (lateThinPurchaseTapes answer.stk (fun _ => []))) time := by
  let first := steinerUnaryOriginalLateThinPhaseStart height input queue []
  have runHost := StackIndexEmbedding.mountedReturn_run lateThinPurchasePhaseSlots lateThinPurchasePhaseTag .inspect
    (lateThinPurchaseTapes (fun _ => []) (fun _ => [])) (base := (LateThinPurchasePhase height).m)
    (host := lateThinPurchaseProgram height) (fun _ => rfl) run
  change LateThinPurchaseRun (lateThinPurchasePhaseMounted height first) (lateThinPurchasePhaseMounted height answer) _ at runHost
  have firstEq : lateThinPurchasePhaseMounted height first=steinerUnaryOriginalLateThinPurchasesStart height input queue :=
    congrArg (lateThinPurchaseCfg height (some (LateThinPurchaseHost height).main))
      (lateThinPurchasePhaseMounted_tapes height first)
  have lastEq : lateThinPurchasePhaseMounted height answer=
      lateThinPurchaseCfg height (some .inspect) (lateThinPurchaseTapes answer.stk (fun _ => [])) := by
    have label : (lateThinPurchasePhaseMounted height answer).l=some LateThinPurchaseLabel.inspect :=
      lateThinPurchasePhaseTag.returningConfiguration_label_of_halt .inspect answer halted
    have reg : (lateThinPurchasePhaseMounted height answer).var=lateThinPurchaseInitial := by
      change (none,answer.var)=_
      rw [reset]
      rfl
    calc
      _ = (⟨(lateThinPurchasePhaseMounted height answer).l,(lateThinPurchasePhaseMounted height answer).var,
        (lateThinPurchasePhaseMounted height answer).stk⟩ : (LateThinPurchaseHost height).Cfg) := rfl
      _ = _ := by rw [label,reg,lateThinPurchasePhaseMounted_tapes]; rfl
  rw [firstEq,lastEq] at runHost
  exact runHost

private def lateThinPurchaseCopyRun (height : ℕ) (tapes : LateThinPurchaseTapes)
    (word : LateThinPurchaseWord) (input : tapes 232=word.reverse)
    (scratch : tapes 91=[]) (target : tapes 244=[]) :
    LateThinPurchaseRun (lateThinPurchaseCfg height (some .copy) tapes)
      (lateThinPurchaseCfg height (some lateThinPurchaseCollectEntry)
        (Function.update tapes 244 word)) (2*word.length+2) := by
  have run := lateThinPurchaseCopy.run (host := lateThinPurchaseProgram height) rfl rfl word.reverse tapes input scratch
  change LateThinPurchaseRun (lateThinPurchaseCfg height (some .copy) tapes)
    (lateThinPurchaseCfg height (some lateThinPurchaseCollectEntry)
      (Function.update tapes 244 (word.reverse.reverse++tapes 244))) _ at run
  rwa [List.reverse_reverse,List.length_reverse,target,List.append_nil] at run

private noncomputable def lateThinPurchaseCollectMounted (height : ℕ) (low : Fin 244 → LateThinPurchaseWord)
    (state : LateThinPurchaseCollect.Cfg) : (LateThinPurchaseHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPurchaseCollectSlots (lateThinPurchaseReplyTag .collect)
    lateThinPurchaseChooseEntry (lateThinPurchaseTapes low (fun _ => [])) state

private theorem lateThinPurchaseCollectMounted_tapes (height : ℕ) (low : Fin 244 → LateThinPurchaseWord)
    (state : LateThinPurchaseCollect.Cfg) :
    (lateThinPurchaseCollectMounted height low state).stk=lateThinPurchaseTapes low state.stk :=
  lateThinPurchaseHighMount low state.stk

private noncomputable def lateThinPurchaseCollectRun (height : ℕ) {n : ℕ}
    (low : Fin 244 → LateThinPurchaseWord) (replies : List (SteinerThinServiceReply n)) :
    let input := steinerUnaryThinReplyFoldReady (encodeSteinerUnaryThinReplyRecords replies) [] [] []
    let output := steinerUnaryThinReplyFoldHalted
      (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies))
      (steinerUnaryThinReplyFoldMarkers replies) []
    LateThinPurchaseRun (lateThinPurchaseCfg height (some lateThinPurchaseCollectEntry) (lateThinPurchaseTapes low input.stk))
      (lateThinPurchaseCfg height (some lateThinPurchaseChooseEntry) (lateThinPurchaseTapes low output.stk))
      (steinerUnaryThinReplyFoldReplayTime replies) := by
  intro input output
  have child := steinerUnaryThinReplyFoldReplayMachine_run replies [] [] []
  simp only [List.append_nil] at child
  change EvalsToInTime LateThinPurchaseCollect.step input (some output) _ at child
  have run := StackIndexEmbedding.mountedReturn_run lateThinPurchaseCollectSlots (lateThinPurchaseReplyTag .collect)
    lateThinPurchaseChooseEntry (lateThinPurchaseTapes low (fun _ => []))
    (base := LateThinPurchaseCollect.m) (host := lateThinPurchaseProgram height) (fun _ => rfl) child
  change LateThinPurchaseRun (lateThinPurchaseCollectMounted height low input)
    (lateThinPurchaseCollectMounted height low output) _ at run
  have first := congrArg (lateThinPurchaseCfg height (some lateThinPurchaseCollectEntry))
    (lateThinPurchaseCollectMounted_tapes height low input)
  have last := congrArg (lateThinPurchaseCfg height (some lateThinPurchaseChooseEntry))
    (lateThinPurchaseCollectMounted_tapes height low output)
  change lateThinPurchaseCollectMounted height low input=_ at first
  change lateThinPurchaseCollectMounted height low output=_ at last
  rwa [first,last] at run

private theorem lateThinPurchaseWordMount (active : Fin 5 → LateThinPurchaseWord)
    (ambient wanted : LateThinPurchaseTapes)
    (on : ∀ i, active i=wanted (lateThinPurchaseChooseSlots i))
    (off : ∀ p, (∀ i, lateThinPurchaseChooseSlots i≠p) → ambient p=wanted p) :
    StackIndexEmbedding.tapesAt lateThinPurchaseChooseSlots (fun i => (active i).map id) ambient=wanted := by
  simp only [List.map_id]
  funext port
  by_cases hit : ∃ i, lateThinPurchaseChooseSlots i=port
  · obtain ⟨i,rfl⟩ := hit
    rw [StackIndexEmbedding.tapesAt_image,on]
  · have outside (i : Fin 5) : lateThinPurchaseChooseSlots i≠port := fun equal => hit ⟨i,equal⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,off port outside]

private theorem lateThinPurchaseReplaceRecord (low : Fin 244 → LateThinPurchaseWord) (records : LateThinPurchaseWord) :
    Function.update (lateThinPurchaseTapes low (fun _ => [])) 244 records=
      lateThinPurchaseTapes low (steinerUnaryThinReplyFoldReady records [] [] []).stk := by
  funext port
  refine Fin.addCases (m := 244) (n := 5) ?_ ?_ port
  · intro i
    have apart : Fin.castAdd 5 i≠(244 : LateThinPurchasePorts) := by
      intro same
      have val := congrArg Fin.val same
      change i.val=244 at val
      omega
    simp only [Function.update_of_ne apart,lateThinPurchaseTapes,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

private theorem lateThinPurchaseReplaceEdges (height : ℕ) (old : (LateThinPurchasePhase height).Cfg)
    (rounded misses selected : LateThinPurchaseWord) :
    Function.update (lateThinPurchaseTapes old.stk (steinerUnaryThinReplyFoldHalted rounded misses []).stk) 246 selected=
      (steinerUnaryOriginalLateThinPurchasesHalted height old misses selected).stk := by
  funext port
  refine Fin.addCases (m := 244) (n := 5) ?_ ?_ port
  · intro i
    have apart : Fin.castAdd 5 i≠(246 : LateThinPurchasePorts) := by
      intro same
      have val := congrArg Fin.val same
      change i.val=246 at val
      omega
    simp only [Function.update_of_ne apart,steinerUnaryOriginalLateThinPurchasesHalted,lateThinPurchaseTapes,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

private noncomputable def lateThinPurchaseChooseMounted (height : ℕ) (ambient : LateThinPurchaseTapes)
    (state : LateThinPurchaseChoose.Cfg) : (LateThinPurchaseHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPurchaseChooseSlots (lateThinPurchaseReplyTag .choose) .finish ambient state

private theorem lateThinPurchaseChooseInput (low : Fin 244 → LateThinPurchaseWord)
    (misses original rounded : LateThinPurchaseWord) (graph : low 149=original.reverse) (scratch : low 91=[]) :
    let ambient := lateThinPurchaseTapes low (steinerUnaryThinReplyFoldHalted rounded misses []).stk
    let child := steinerUnaryThinReplyChooseGraphStart misses original rounded []
    StackIndexEmbedding.tapesAt lateThinPurchaseChooseSlots (fun i => (child.stk i).map id) ambient=ambient := by
  intro ambient child
  apply lateThinPurchaseWordMount
  · intro i
    fin_cases i
    · rfl
    · exact graph.symm
    · rfl
    · exact scratch.symm
    · rfl
  · intro _ _
    rfl

private theorem lateThinPurchaseChooseOutput (low : Fin 244 → LateThinPurchaseWord)
    (misses original rounded : LateThinPurchaseWord) (graph : low 149=original.reverse) (scratch : low 91=[]) :
    let ambient := lateThinPurchaseTapes low (steinerUnaryThinReplyFoldHalted rounded misses []).stk
    let child := steinerUnaryThinReplyChooseGraphHalted misses original rounded []
    let selected := if misses.isEmpty then rounded else original
    StackIndexEmbedding.tapesAt lateThinPurchaseChooseSlots (fun i => (child.stk i).map id) ambient=
      Function.update ambient 246 selected := by
  intro ambient child selected
  apply lateThinPurchaseWordMount
  · intro i
    fin_cases i
    · rfl
    · exact graph.symm
    · change selected=Function.update ambient 246 selected 246
      exact (Function.update_self (246 : LateThinPurchasePorts) selected ambient).symm
    · exact scratch.symm
    · rfl
  · intro port off
    exact (Function.update_of_ne (fun same => off 2 same.symm) _ _).symm

private noncomputable def lateThinPurchaseChooseRun (height : ℕ) (old : (LateThinPurchasePhase height).Cfg)
    (misses original rounded : LateThinPurchaseWord) (graph : old.stk 149=original.reverse) (scratch : old.stk 91=[]) :
    let ambient := lateThinPurchaseTapes old.stk (steinerUnaryThinReplyFoldHalted rounded misses []).stk
    let selected := if misses.isEmpty then rounded else original
    LateThinPurchaseRun (lateThinPurchaseCfg height (some lateThinPurchaseChooseEntry) ambient)
      (lateThinPurchaseCfg height (some .finish) (Function.update ambient 246 selected))
      (steinerUnaryThinReplyChooseGraphTime misses original rounded) := by
  intro ambient selected
  let first := steinerUnaryThinReplyChooseGraphStart misses original rounded []
  let last := steinerUnaryThinReplyChooseGraphHalted misses original rounded []
  have child := steinerUnaryThinReplyChooseGraphMachine_run misses original rounded []
  have run := StackIndexEmbedding.mountedReturn_run lateThinPurchaseChooseSlots (lateThinPurchaseReplyTag .choose)
    .finish ambient (base := LateThinPurchaseChoose.m) (host := lateThinPurchaseProgram height) (fun _ => rfl) child
  change LateThinPurchaseRun (lateThinPurchaseChooseMounted height ambient first)
    (lateThinPurchaseChooseMounted height ambient last) _ at run
  have startEq : lateThinPurchaseChooseMounted height ambient first=lateThinPurchaseCfg height (some lateThinPurchaseChooseEntry) ambient :=
    congrArg (lateThinPurchaseCfg height (some lateThinPurchaseChooseEntry))
      (lateThinPurchaseChooseInput old.stk misses original rounded graph scratch)
  have finishEq : lateThinPurchaseChooseMounted height ambient last=lateThinPurchaseCfg height (some .finish)
      (Function.update ambient 246 selected) :=
    congrArg (lateThinPurchaseCfg height (some .finish)) (lateThinPurchaseChooseOutput old.stk misses original rounded graph scratch)
  rwa [startEq,finishEq] at run

private def lateThinPurchaseExit (height : ℕ) (tapes : LateThinPurchaseTapes) :
    LateThinPurchaseRun (lateThinPurchaseCfg height (some .finish) tapes) (lateThinPurchaseCfg height none tapes) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

/-- The original phase's accepted archive feeds the native collector and fallback decision directly. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesMachine_accept (height : ℕ) (raw pending : LateThinPurchaseRaw)
    (old : (LateThinPurchasePhase height).Cfg) (ended : old.l=none) (reset : old.var=(LateThinPurchasePhase height).initialState)
    (accepted : (old.stk 90).head?=some lateThinPurchaseReadyFlag) (scratch : old.stk 91=[])
    (original : LateThinPurchaseWord) (graph : old.stk 149=original.reverse) {n : ℕ} (replies : List (SteinerThinServiceReply n))
    (record : old.stk 232=(encodeSteinerUnaryThinReplyRecords replies).reverse) {time : ℕ}
    (phase : EvalsToInTime (LateThinPurchasePhase height).step (steinerUnaryOriginalLateThinPhaseStart height raw pending []) (some old) time) :
    let marks := steinerUnaryThinReplyFoldMarkers replies
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let size := (encodeSteinerUnaryThinReplyRecords replies).length
    let picked := if marks.isEmpty then rounded else original
    LateThinPurchaseRun (steinerUnaryOriginalLateThinPurchasesStart height raw pending)
      (steinerUnaryOriginalLateThinPurchasesHalted height old marks picked)
      (time+1+(2*size+2)+steinerUnaryThinReplyFoldReplayTime replies+
        steinerUnaryThinReplyChooseGraphTime marks original rounded+1) := by
  intro marks rounded size picked
  let taps := lateThinPurchaseTapes old.stk (fun _ => [])
  let words := encodeSteinerUnaryThinReplyRecords replies
  have initial := lateThinPurchasePhaseRun height raw pending old ended reset phase
  have gate : decide ((taps 90).head?=some lateThinPurchaseReadyFlag)=true := decide_eq_true accepted
  have inspect := lateThinPurchaseInspect (height := height) true taps gate
  have copy := lateThinPurchaseCopyRun height taps words record scratch rfl
  have folded := lateThinPurchaseCollectRun height old.stk replies
  have select := lateThinPurchaseChooseRun height old marks original rounded graph scratch
  have exit := lateThinPurchaseExit height (Function.update
    (lateThinPurchaseTapes old.stk (steinerUnaryThinReplyFoldHalted rounded marks []).stk) 246 picked)
  have unarchived := lateThinPurchaseReplaceRecord old.stk words
  change Function.update taps 244 words=_ at unarchived
  rw [unarchived] at copy
  have outputTape := lateThinPurchaseReplaceEdges height old rounded marks picked
  have finale : lateThinPurchaseCfg height none
      (Function.update (lateThinPurchaseTapes old.stk (steinerUnaryThinReplyFoldHalted rounded marks []).stk) 246 picked)=
        steinerUnaryOriginalLateThinPurchasesHalted height old marks picked :=
    congrArg (lateThinPurchaseCfg height none) outputTape
  rw [finale] at exit
  exact lateThinPurchaseThen (lateThinPurchaseThen (lateThinPurchaseThen (lateThinPurchaseThen
    (lateThinPurchaseThen initial inspect) copy) folded) select) exit

/-- A failed finite seed exits immediately and retains the exact original phase status. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesMachine_reject (height : ℕ) (raw pending : LateThinPurchaseRaw)
    (old : (LateThinPurchasePhase height).Cfg) (ended : old.l=none) (reset : old.var=(LateThinPurchasePhase height).initialState)
    (failed : (old.stk 90).head?≠some lateThinPurchaseReadyFlag) {time : ℕ}
    (phase : EvalsToInTime (LateThinPurchasePhase height).step (steinerUnaryOriginalLateThinPhaseStart height raw pending []) (some old) time) :
    LateThinPurchaseRun (steinerUnaryOriginalLateThinPurchasesStart height raw pending)
      (steinerUnaryOriginalLateThinPurchasesHalted height old [] []) (time+1+1) := by
  let taps := lateThinPurchaseTapes old.stk (fun _ => [])
  have initial := lateThinPurchasePhaseRun height raw pending old ended reset phase
  have gate : decide ((taps 90).head?=some lateThinPurchaseReadyFlag)=false := decide_eq_false_iff_not.mpr failed
  have inspect := lateThinPurchaseInspect (height := height) false taps gate
  have finish := lateThinPurchaseExit height taps
  have empty :
      (fun p : Fin 5 => if p=3 then ([] : LateThinPurchaseWord) else if p=2 then [] else [])=(fun _ => []) := by
    funext p
    split_ifs <;> rfl
  have terminal : steinerUnaryOriginalLateThinPurchasesHalted height old [] []=lateThinPurchaseCfg height none taps := by
    unfold steinerUnaryOriginalLateThinPurchasesHalted
    rw [empty]
    rfl
  rw [← terminal] at finish
  exact lateThinPurchaseThen (lateThinPurchaseThen initial inspect) finish

end OnlineReachabilityPreservers
