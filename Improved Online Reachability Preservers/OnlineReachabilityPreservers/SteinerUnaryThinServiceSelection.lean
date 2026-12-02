import OnlineReachabilityPreservers.SteinerUnaryThinReplyChooseGraphMachine
import OnlineReachabilityPreservers.SteinerUnaryThinReplyFoldReplay
import OnlineReachabilityPreservers.SteinerUnaryThinServiceReplayClock

/-! Transfer the live service records to the graph collector and selector. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinServiceSelectReplay := steinerUnaryThinServiceReplayMachine
private abbrev ThinServiceSelectFold := steinerUnaryThinReplyFoldMachine
private abbrev ThinServiceSelectChoose := steinerUnaryThinReplyChooseGraphMachine
private abbrev ThinServiceSelectSymbol := Unit ⊕ SteinerThinAdmissionSymbol
private abbrev ThinServiceSelectWord := List ThinServiceSelectSymbol
private abbrev ThinServiceSelectRecord := List SteinerThinTraceSymbol
private abbrev ThinServiceSelectPorts := Fin 186

private instance : Fintype ThinServiceSelectReplay.Λ := ThinServiceSelectReplay.ΛFin
private instance : Fintype ThinServiceSelectReplay.σ := ThinServiceSelectReplay.σFin
private instance : Fintype ThinServiceSelectFold.Λ := ThinServiceSelectFold.ΛFin
private instance : Fintype ThinServiceSelectChoose.Λ := ThinServiceSelectChoose.ΛFin
private instance : Fintype ThinServiceSelectSymbol := ThinServiceSelectReplay.Γk₀Fin

private inductive ThinServiceSelectLabel where
  | replay (phase : ThinServiceSelectReplay.Λ)
  | copy | restore
  | collect (phase : ThinServiceSelectFold.Λ)
  | choose (phase : ThinServiceSelectChoose.Λ)
  | finish
  deriving Fintype

private abbrev ThinServiceSelectRegister := ThinServiceSelectReplay.σ × Option ThinServiceSelectSymbol
private abbrev ThinServiceSelectProgram :=
  StackMachineTag.Program ThinServiceSelectPorts ThinServiceSelectSymbol ThinServiceSelectLabel ThinServiceSelectRegister

private def thinServiceSelectInitial : ThinServiceSelectRegister := (ThinServiceSelectReplay.initialState,none)
private def thinServiceSelectSave (symbol : Option ThinServiceSelectSymbol) : ThinServiceSelectRegister :=
  (ThinServiceSelectReplay.initialState,symbol)

private def thinServiceSelectReplaySlots : Fin 180 ↪ ThinServiceSelectPorts := Fin.castAddEmb 6
private def thinServiceSelectFoldSlots : Fin 5 ↪ ThinServiceSelectPorts :=
  (Fin.castAddEmb 1).trans (Fin.natAddEmb 180)
private def thinServiceSelectChoiceSlots : Fin 5 ↪ ThinServiceSelectPorts :=
  ⟨![183,91,182,185,184],by decide⟩
private def thinServiceSelectFoldEntry : ThinServiceSelectLabel := .collect ThinServiceSelectFold.main
private def thinServiceSelectChoiceEntry : ThinServiceSelectLabel := .choose ThinServiceSelectChoose.main

private def thinServiceSelectTraceSymbol : SteinerThinTraceSymbol → ThinServiceSelectSymbol :=
  Sum.elim Sum.inl (fun word => Sum.inr (Sum.inl word))

private def thinServiceSelectRead : ThinServiceSelectSymbol → Option SteinerThinTraceSymbol
  | .inl token => some (.inl token)
  | .inr (.inl word) => some (.inr word)
  | .inr (.inr _) => none

private def thinServiceSelectReplayTag :
    StackMachineTag ThinServiceSelectSymbol ThinServiceSelectSymbol ThinServiceSelectReplay.Λ ThinServiceSelectLabel
      ThinServiceSelectReplay.σ ThinServiceSelectRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,none)
  readRegister := Prod.fst
  writeLabel := .replay
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServiceSelectRecordTag {L : Type} (label : L → ThinServiceSelectLabel) :
    StackMachineTag SteinerThinTraceSymbol ThinServiceSelectSymbol L ThinServiceSelectLabel
      (Option SteinerThinTraceSymbol) ThinServiceSelectRegister where
  writeSymbol := thinServiceSelectTraceSymbol
  readSymbol := thinServiceSelectRead
  writeRegister := fun token => thinServiceSelectSave (token.map thinServiceSelectTraceSymbol)
  readRegister := fun state => state.2.bind thinServiceSelectRead
  writeLabel := label
  read_written_symbol token := by cases token <;> rfl
  read_written_register token := by
    cases token with
    | none => rfl
    | some word => cases word <;> rfl

private def thinServiceSelectCopy :
    StackWordCopy ThinServiceSelectPorts ThinServiceSelectSymbol ThinServiceSelectLabel ThinServiceSelectRegister where
  source := 177
  scratch := 185
  destination := 180
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some thinServiceSelectFoldEntry
  initial := thinServiceSelectInitial
  record := thinServiceSelectSave
  read := Prod.snd
  read_record _ := rfl

private def thinServiceSelectProgram : ThinServiceSelectLabel → ThinServiceSelectProgram
  | .replay phase => StackIndexEmbedding.statement thinServiceSelectReplaySlots
      (thinServiceSelectReplayTag.returningStatement .copy (ThinServiceSelectReplay.m phase))
  | .copy => thinServiceSelectCopy.scanCode
  | .restore => thinServiceSelectCopy.restorePart.code
  | .collect phase => StackIndexEmbedding.statement thinServiceSelectFoldSlots
      ((thinServiceSelectRecordTag .collect).returningStatement thinServiceSelectChoiceEntry (ThinServiceSelectFold.m phase))
  | .choose phase => StackIndexEmbedding.statement thinServiceSelectChoiceSlots
      ((thinServiceSelectRecordTag .choose).returningStatement .finish (ThinServiceSelectChoose.m phase))
  | .finish => halt

/-- Copy the live archive into the collector, then use the original graph only on a miss. -/
abbrev steinerUnaryThinServiceSelectionMachine : FinTM2 where
  K := ThinServiceSelectPorts
  k₀ := 87
  k₁ := 182
  Γ _ := ThinServiceSelectSymbol
  Λ := ThinServiceSelectLabel
  σ := ThinServiceSelectRegister
  main := .replay ThinServiceSelectReplay.main
  initialState := thinServiceSelectInitial
  m := thinServiceSelectProgram

private abbrev ThinServiceSelectHost := steinerUnaryThinServiceSelectionMachine
private abbrev ThinServiceSelectTapes := ThinServiceSelectPorts → ThinServiceSelectWord
private abbrev ThinServiceSelectRun (a b : ThinServiceSelectHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinServiceSelectHost.step a (some b) time

private def thinServiceSelectTapes (low : Fin 180 → ThinServiceSelectWord) (high : Fin 6 → ThinServiceSelectWord) :
    ThinServiceSelectTapes := Fin.addCases (m := 180) (n := 6) (motive := fun _ => ThinServiceSelectWord) low high

private def thinServiceSelectCfg (label : Option ThinServiceSelectLabel)
    (low : Fin 180 → ThinServiceSelectWord) (high : Fin 6 → ThinServiceSelectWord) : ThinServiceSelectHost.Cfg :=
  ⟨label,thinServiceSelectInitial,thinServiceSelectTapes low high⟩

def steinerUnaryThinServiceSelectionStart (graph : List SteinerGraphSeedStartSymbol) (bits : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (samples : List SteinerGraphSeedStartSymbol) : ThinServiceSelectHost.Cfg :=
  thinServiceSelectCfg (some ThinServiceSelectHost.main)
    (steinerUnaryThinServiceReplayStart graph bits n queue samples).stk (fun _ => [])

def steinerUnaryThinServiceSelectionHalted (replayed : ThinServiceSelectReplay.Cfg)
    (selected marks : ThinServiceSelectRecord) : ThinServiceSelectHost.Cfg :=
  thinServiceSelectCfg none replayed.stk ![[],[],selected.map thinServiceSelectTraceSymbol,marks.map thinServiceSelectTraceSymbol,[],[]]

/-- Select the accumulated rounded arcs unless a rounded reveal reported a miss. -/
def steinerUnaryThinServiceReplaySelectedRows {n : ℕ} (arcs : List (Fin n × Fin n))
    (replies : List (SteinerThinServiceReply n)) : List (Fin n × Fin n) :=
  if (steinerUnaryThinReplyFoldMarkers replies).isEmpty then steinerThinReplyFoldRoundedRows replies else arcs

private theorem thinServiceSelectMountReplay (low : Fin 180 → ThinServiceSelectWord) :
    StackIndexEmbedding.tapesAt thinServiceSelectReplaySlots low (fun _ => []) = thinServiceSelectTapes low (fun _ => []) := by
  funext port
  refine Fin.addCases (m := 180) (n := 6) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinServiceSelectReplaySlots low _ (thinServiceSelectReplaySlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinServiceSelectTapes,Fin.addCases_left]
  · intro i
    have off (j : Fin 180) : thinServiceSelectReplaySlots j ≠ Fin.natAdd 180 i := by
      intro eq
      have h := congrArg Fin.val eq
      change j.val=180+i.val at h
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinServiceSelectTapes,Fin.addCases_right]

private theorem thinServiceSelectSetInput (low : Fin 180 → ThinServiceSelectWord) (word : ThinServiceSelectWord) :
    Function.update (thinServiceSelectTapes low (fun _ => [])) 180 word =
      thinServiceSelectTapes low ![word,[],[],[],[],[]] := by
  funext port
  refine Fin.addCases (m := 180) (n := 6) ?_ ?_ port
  · intro i
    have off : Fin.castAdd 6 i ≠ (180 : ThinServiceSelectPorts) := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val=180 at h
      omega
    rw [Function.update_of_ne off]
    simp only [thinServiceSelectTapes,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

private theorem thinServiceSelectMountFold (low : Fin 180 → ThinServiceSelectWord)
    (pending edges marks : ThinServiceSelectRecord) :
    StackIndexEmbedding.tapesAt thinServiceSelectFoldSlots
      ![pending.map thinServiceSelectTraceSymbol,[],edges.map thinServiceSelectTraceSymbol,marks.map thinServiceSelectTraceSymbol,[]]
      (thinServiceSelectTapes low (fun _ => [])) =
    thinServiceSelectTapes low ![pending.map thinServiceSelectTraceSymbol,[],edges.map thinServiceSelectTraceSymbol,
      marks.map thinServiceSelectTraceSymbol,[],[]] := by
  funext port
  refine Fin.addCases (m := 180) (n := 6) ?_ ?_ port
  · intro i
    have off (j : Fin 5) : thinServiceSelectFoldSlots j ≠ Fin.castAdd 6 i := by
      intro eq
      have h := congrArg Fin.val eq
      change 180+j.val=i.val at h
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinServiceSelectTapes,Fin.addCases_left]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · have off (j : Fin 5) : thinServiceSelectFoldSlots j ≠ Fin.natAdd 180 (Fin.last 5) := by
        intro eq
        have h := congrArg Fin.val eq
        change 180+j.val=185 at h
        omega
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
      simp only [thinServiceSelectTapes,Fin.addCases_right]
      rfl
    · intro j
      change StackIndexEmbedding.tapesAt thinServiceSelectFoldSlots _ _ (thinServiceSelectFoldSlots j) = _
      rw [StackIndexEmbedding.tapesAt_image]
      fin_cases j <;> rfl

private theorem thinServiceSelectFoldReadyChart (pending edges marks : ThinServiceSelectRecord) :
    (steinerUnaryThinReplyFoldReady pending edges marks []).stk = ![pending,[],edges,marks,[]] := by
  funext i
  fin_cases i <;> rfl

private theorem thinServiceSelectFoldHaltedChart (edges marks : ThinServiceSelectRecord) :
    (steinerUnaryThinReplyFoldHalted edges marks []).stk = ![[],[],edges,marks,[]] := by
  funext i
  fin_cases i <;> rfl

private def thinServiceSelectThen {a b c : ThinServiceSelectHost.Cfg} {x y : ℕ}
    (first : ThinServiceSelectRun a b x) (second : ThinServiceSelectRun b c y) : ThinServiceSelectRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinServiceSelectCollected (low : Fin 180 → ThinServiceSelectWord) (rows marks : ThinServiceSelectRecord) :
    ThinServiceSelectTapes :=
  thinServiceSelectTapes low ![[],[],rows.map thinServiceSelectTraceSymbol,marks.map thinServiceSelectTraceSymbol,[],[]]

private theorem thinServiceSelectSetOutput (low : Fin 180 → ThinServiceSelectWord)
    (prior output marks : ThinServiceSelectRecord) :
    Function.update (thinServiceSelectCollected low prior marks) 182 (output.map thinServiceSelectTraceSymbol) =
      thinServiceSelectCollected low output marks := by
  funext port
  refine Fin.addCases (m := 180) (n := 6) ?_ ?_ port
  · intro i
    have off : Fin.castAdd 6 i ≠ (182 : ThinServiceSelectPorts) := by
      intro eq
      have h := congrArg Fin.val eq
      change i.val=182 at h
      omega
    rw [Function.update_of_ne off]
    simp only [thinServiceSelectCollected,thinServiceSelectTapes,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

private theorem thinServiceSelectMountChoice (low : Fin 180 → ThinServiceSelectWord)
    (original prior output marks : ThinServiceSelectRecord)
    (kept : low 91 = original.reverse.map thinServiceSelectTraceSymbol) :
    StackIndexEmbedding.tapesAt thinServiceSelectChoiceSlots
      ![marks.map thinServiceSelectTraceSymbol,original.reverse.map thinServiceSelectTraceSymbol,
        output.map thinServiceSelectTraceSymbol,[],[]] (thinServiceSelectCollected low prior marks) =
      thinServiceSelectCollected low output marks := by
  funext port
  by_cases mounted : ∃ i, thinServiceSelectChoiceSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i
    · rfl
    · change original.reverse.map thinServiceSelectTraceSymbol=low 91
      exact kept.symm
    · rfl
    · rfl
    · rfl
  · have off (i : Fin 5) : thinServiceSelectChoiceSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off,← thinServiceSelectSetOutput low prior output marks]
    have apart : port≠182 := fun eq => off 2 (by rw [eq]; rfl)
    rw [Function.update_of_ne apart]

private theorem thinServiceSelectChoiceStartChart (marks original rounded : ThinServiceSelectRecord) :
    (steinerUnaryThinReplyChooseGraphStart marks original rounded []).stk = ![marks,original.reverse,rounded,[],[]] := by
  funext i
  fin_cases i <;> rfl

private theorem thinServiceSelectChoiceHaltedChart (marks original rounded : ThinServiceSelectRecord) :
    (steinerUnaryThinReplyChooseGraphHalted marks original rounded []).stk =
      ![marks,original.reverse,(if marks.isEmpty then rounded else original),[],[]] := by
  funext i
  fin_cases i <;> rfl

private noncomputable def thinServiceSelectFoldRun {n : ℕ}
    (low : Fin 180 → ThinServiceSelectWord) (arcs keys : List (Fin n × Fin n))
    (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n)) (supply : ℕ)
    (requests : List (Fin n × Fin n)) (cells : List (List Bool)) :
    let replies := steinerThinServiceRepliesFrom arcs keys ceiling factor samples supply requests cells
    let records := (steinerThinNativeTraceFrom arcs keys ceiling factor samples supply requests cells).1
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let marks := steinerUnaryThinReplyFoldMarkers replies
    ThinServiceSelectRun
      (thinServiceSelectCfg (some thinServiceSelectFoldEntry) low ![records.map thinServiceSelectTraceSymbol,[],[],[],[],[]])
      ⟨some thinServiceSelectChoiceEntry,thinServiceSelectInitial,thinServiceSelectCollected low rounded marks⟩
      (2*records.length+1) := by
  intro replies records rounded marks
  have folded := steinerUnaryThinReplyFoldReplayMachine_live arcs keys ceiling factor samples supply requests cells [] [] []
  simp only [List.append_nil] at folded
  have mounted := StackIndexEmbedding.mountedReturn_run thinServiceSelectFoldSlots (thinServiceSelectRecordTag .collect)
    thinServiceSelectChoiceEntry (thinServiceSelectTapes low (fun _ => []))
    (base := ThinServiceSelectFold.m) (host := thinServiceSelectProgram) (fun _ => rfl) folded
  change ThinServiceSelectRun
    ⟨some thinServiceSelectFoldEntry,thinServiceSelectInitial,StackIndexEmbedding.tapesAt thinServiceSelectFoldSlots
      (fun i => ((steinerUnaryThinReplyFoldReady records [] [] []).stk i).map thinServiceSelectTraceSymbol)
      (thinServiceSelectTapes low (fun _ => []))⟩
    ⟨some thinServiceSelectChoiceEntry,thinServiceSelectInitial,StackIndexEmbedding.tapesAt thinServiceSelectFoldSlots
      (fun i => ((steinerUnaryThinReplyFoldHalted rounded marks []).stk i).map thinServiceSelectTraceSymbol)
      (thinServiceSelectTapes low (fun _ => []))⟩ _ at mounted
  have ready := thinServiceSelectFoldReadyChart records [] []
  have done := thinServiceSelectFoldHaltedChart rounded marks
  rw [ready,done] at mounted
  have inMap : (fun i : Fin 5 => (![records,[],[],[],[]] i).map thinServiceSelectTraceSymbol) =
      ![records.map thinServiceSelectTraceSymbol,[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  have outMap : (fun i : Fin 5 => (![([] : ThinServiceSelectRecord),[],rounded,marks,[]] i).map thinServiceSelectTraceSymbol) =
      ![[],[],rounded.map thinServiceSelectTraceSymbol,marks.map thinServiceSelectTraceSymbol,[]] := by
    funext i
    fin_cases i <;> rfl
  rw [inMap,outMap] at mounted
  have first := thinServiceSelectMountFold low records [] []
  have last := thinServiceSelectMountFold low [] rounded marks
  simp only [List.map_nil] at first last
  rw [first,last] at mounted
  exact mounted

private noncomputable def thinServiceSelectChooseRun (low : Fin 180 → ThinServiceSelectWord)
    (original rounded marks : ThinServiceSelectRecord)
    (kept : low 91=original.reverse.map thinServiceSelectTraceSymbol) :
    let selected := if marks.isEmpty then rounded else original
    ThinServiceSelectRun
      ⟨some thinServiceSelectChoiceEntry,thinServiceSelectInitial,thinServiceSelectCollected low rounded marks⟩
      ⟨some .finish,thinServiceSelectInitial,thinServiceSelectCollected low selected marks⟩
      (steinerUnaryThinReplyChooseGraphTime marks original rounded) := by
  intro selected
  have chosen := steinerUnaryThinReplyChooseGraphMachine_run marks original rounded []
  have mounted := StackIndexEmbedding.mountedReturn_run thinServiceSelectChoiceSlots (thinServiceSelectRecordTag .choose)
    .finish (thinServiceSelectCollected low rounded marks)
    (base := ThinServiceSelectChoose.m) (host := thinServiceSelectProgram) (fun _ => rfl) chosen
  change ThinServiceSelectRun
    ⟨some thinServiceSelectChoiceEntry,thinServiceSelectInitial,StackIndexEmbedding.tapesAt thinServiceSelectChoiceSlots
      (fun i => ((steinerUnaryThinReplyChooseGraphStart marks original rounded []).stk i).map thinServiceSelectTraceSymbol)
      (thinServiceSelectCollected low rounded marks)⟩
    ⟨some .finish,thinServiceSelectInitial,StackIndexEmbedding.tapesAt thinServiceSelectChoiceSlots
      (fun i => ((steinerUnaryThinReplyChooseGraphHalted marks original rounded []).stk i).map thinServiceSelectTraceSymbol)
      (thinServiceSelectCollected low rounded marks)⟩ _ at mounted
  rw [thinServiceSelectChoiceStartChart,thinServiceSelectChoiceHaltedChart] at mounted
  have tag (rows : ThinServiceSelectRecord) :
      (fun i : Fin 5 => (![marks,original.reverse,rows,[],[]] i).map thinServiceSelectTraceSymbol) =
      ![marks.map thinServiceSelectTraceSymbol,original.reverse.map thinServiceSelectTraceSymbol,
        rows.map thinServiceSelectTraceSymbol,[],[]] := by
    funext i
    fin_cases i <;> rfl
  rw [tag,tag,thinServiceSelectMountChoice low original rounded rounded marks kept,
    thinServiceSelectMountChoice low original rounded selected marks kept] at mounted
  exact mounted

/-- Consume the original arrivals with a supplied threshold stream and return the exact selected graph word. -/
noncomputable def steinerUnaryThinServiceSelectionMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
    let G := graph.toFinset
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals G (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n G.card
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let replies := steinerThinServiceRepliesFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let original := encodeSteinerUnaryThinReplyFoldArcs arcs
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let marks := steinerUnaryThinReplyFoldMarkers replies
    let replayed := steinerUnaryThinServiceReplayHalted raw bits n history (encodeSteinerUnaryCutRowStream kept)
      factor (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord
      (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := encodeSteinerUnaryThinReplyFoldArcs (steinerUnaryThinServiceReplaySelectedRows arcs replies)
    let clock := steinerUnaryThinServiceReplayClock.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples)
    ThinServiceSelectRun
      (steinerUnaryThinServiceSelectionStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (steinerUnaryThinServiceSelectionHalted replayed selected marks)
      (clock+(2*result.1.length+2)+(2*result.1.length+1)+steinerUnaryThinReplyChooseGraphTime marks original rounded+1) := by
  intro G raw kept history factor arcs keys cells sampleWord result replies original rounded marks replayed selected clock
  let queue := steinerUnaryThinChronologicalQueue requests
  let first := steinerUnaryThinServiceReplayStart raw bits n queue sampleWord
  let base := thinServiceSelectTapes replayed.stk (fun _ => [])
  have replay := steinerUnaryThinServiceReplayMachine_polytime graph requests bits samples
  change EvalsToInTime ThinServiceSelectReplay.step first (some replayed) clock at replay
  have live := StackIndexEmbedding.mountedReturn_run thinServiceSelectReplaySlots thinServiceSelectReplayTag .copy
    (fun _ => []) (base := ThinServiceSelectReplay.m) (host := thinServiceSelectProgram) (fun _ => rfl) replay
  change ThinServiceSelectRun
    ⟨some ThinServiceSelectHost.main,thinServiceSelectInitial,
      StackIndexEmbedding.tapesAt thinServiceSelectReplaySlots (fun i => (first.stk i).map id) (fun _ => [])⟩
    ⟨some .copy,thinServiceSelectInitial,
      StackIndexEmbedding.tapesAt thinServiceSelectReplaySlots (fun i => (replayed.stk i).map id) (fun _ => [])⟩ clock at live
  simp only [List.map_id,thinServiceSelectMountReplay] at live
  have replayRun : ThinServiceSelectRun (steinerUnaryThinServiceSelectionStart raw bits n queue sampleWord)
      ⟨some .copy,thinServiceSelectInitial,base⟩ clock := live
  have archive : base 177 = result.1.reverse.map thinServiceSelectTraceSymbol := by
    change replayed.stk 177 = _
    rfl
  have copied := thinServiceSelectCopy.run (host := thinServiceSelectProgram) rfl rfl
    (result.1.reverse.map thinServiceSelectTraceSymbol) base archive rfl
  change ThinServiceSelectRun ⟨some .copy,thinServiceSelectInitial,base⟩
    ⟨some thinServiceSelectFoldEntry,thinServiceSelectInitial,
      Function.update base 180 ((result.1.reverse.map thinServiceSelectTraceSymbol).reverse++[])⟩
    (2*(result.1.reverse.map thinServiceSelectTraceSymbol).length+2) at copied
  simp only [List.length_map,List.length_reverse,List.append_nil,List.map_reverse,List.reverse_reverse] at copied
  change ThinServiceSelectRun _ ⟨some thinServiceSelectFoldEntry,thinServiceSelectInitial,
      Function.update (thinServiceSelectTapes replayed.stk (fun _ => [])) 180
        (result.1.map thinServiceSelectTraceSymbol)⟩ _ at copied
  rw [thinServiceSelectSetInput] at copied
  have collected := thinServiceSelectFoldRun replayed.stk arcs keys G.card.bits factor.bits samples G.card kept cells
  have savedOriginal : replayed.stk 91=original.reverse.map thinServiceSelectTraceSymbol := by
    change (((encodeSteinerUnaryCutRowStream arcs).reverse.map Sum.inl).map Sum.inr) =
      ((encodeSteinerUnaryCutRowStream arcs).map Sum.inr).reverse.map thinServiceSelectTraceSymbol
    simp only [List.map_reverse,List.map_map]
    rfl
  have chosen := thinServiceSelectChooseRun replayed.stk original rounded marks savedOriginal
  change ThinServiceSelectRun _ ⟨some .finish,thinServiceSelectInitial,thinServiceSelectCollected replayed.stk
      (if marks.isEmpty then rounded else original) marks⟩ _ at chosen
  have same : (if marks.isEmpty then rounded else original)=selected := by
    by_cases empty : marks.isEmpty <;>
      simp [steinerUnaryThinServiceReplaySelectedRows,selected,rounded,original,marks,empty]
  rw [same] at chosen
  have halt : ThinServiceSelectRun ⟨some .finish,thinServiceSelectInitial,thinServiceSelectCollected replayed.stk selected marks⟩
      (steinerUnaryThinServiceSelectionHalted replayed selected marks) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinServiceSelectThen (thinServiceSelectThen (thinServiceSelectThen
    (thinServiceSelectThen replayRun copied) collected) chosen) halt


/-- Inserting a sample archive changes only tape 100 of a ready selector. -/
theorem steinerUnaryThinServiceSelectionStart_samples_tapes (graph : List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (n : ℕ) (queue : List SteinerThinAdmissionSymbol) (samples : List SteinerGraphSeedStartSymbol) :
    (steinerUnaryThinServiceSelectionStart graph bits n queue samples).stk =
      Function.update (steinerUnaryThinServiceSelectionStart graph bits n queue []).stk 100
        (samples.reverse.map fun word => Sum.inr (Sum.inl word)) := by
  unfold steinerUnaryThinServiceSelectionStart thinServiceSelectCfg
  rw [steinerUnaryThinServiceReplayStart_samples_tapes]
  funext port
  by_cases sampleSlot : port=100
  · subst port
    rw [Function.update_self]
    change Function.update (steinerUnaryThinServiceReplayStart graph bits n queue []).stk
      (100 : Fin 180) (samples.reverse.map fun word => Sum.inr (Sum.inl word)) 100=_
    rw [Function.update_self]
  · rw [Function.update_of_ne sampleSlot]
    refine Fin.addCases (m := 180) (n := 6) ?_ ?_ port sampleSlot
    · intro i different
      have differentLow : i≠100 := fun same => different (by subst i; rfl)
      simp only [thinServiceSelectTapes,Fin.addCases_left,Function.update_of_ne differentLow]
    · intro j _
      simp only [thinServiceSelectTapes,Fin.addCases_right]

/-- A ready selector has the exact original graph on its shared archive tape. -/
theorem steinerUnaryThinServiceSelectionStart_graph_tape (graph : List SteinerGraphSeedStartSymbol)
    (bits : List Bool) (n : ℕ) (queue : List SteinerThinAdmissionSymbol) (samples : List SteinerGraphSeedStartSymbol) :
    (steinerUnaryThinServiceSelectionStart graph bits n queue samples).stk 82 =
      graph.map (fun word => Sum.inr (Sum.inl word)) :=
  steinerUnaryThinServiceReplayStart_graph_tape graph bits n queue samples

end OnlineReachabilityPreservers
