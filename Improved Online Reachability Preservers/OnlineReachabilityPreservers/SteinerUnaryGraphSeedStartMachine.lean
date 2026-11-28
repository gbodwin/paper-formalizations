import OnlineReachabilityPreservers.SteinerUnaryGraphSeedDecoderMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedTapeMachine

/-! Sample the graph's exact finite fair word before decoding it. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerGraphSeedStartSymbol := Unit ⊕ SteinerPreparedSeedSymbol

private abbrev GraphStartSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphStartSample (h : ℕ) := steinerUnaryGraphSeedTapeMachine h
private abbrev GraphStartDecode (h : ℕ) := steinerUnaryGraphSeedDecoderMachine h
private abbrev GraphStartSampleLabel := (GraphStartSample 0).Λ
private abbrev GraphStartSampleRegister := (GraphStartSample 0).σ
private abbrev GraphStartDecodeLabel := (GraphStartDecode 0).Λ
private abbrev GraphStartDecodeRegister := (GraphStartDecode 0).σ

private instance : Fintype GraphStartSampleLabel := (GraphStartSample 0).ΛFin
private instance : Fintype GraphStartSampleRegister := (GraphStartSample 0).σFin
private instance : Fintype GraphStartDecodeLabel := (GraphStartDecode 0).ΛFin
private instance : Fintype GraphStartDecodeRegister := (GraphStartDecode 0).σFin

private inductive GraphStartLabel where
  | graph | tape | sampleFrame | sample (label : GraphStartSampleLabel)
  | seed | suffix | seedFrame | graphFrame | decode (label : GraphStartDecodeLabel)
  | outputs | finalSuffix | finalOutput | rejectGraph | rejectSeed
  deriving Fintype

private abbrev GraphStartRegister := Option GraphStartSymbol × GraphStartSampleRegister × GraphStartDecodeRegister
private abbrev GraphStartCode := StackMachineTag.Program (Fin 31) GraphStartSymbol GraphStartLabel GraphStartRegister

private def graphStartInputDivider : GraphStartSymbol := Sum.inr (Sum.inl false)
private def graphStartSampleTagSymbol (symbol : SteinerSeedWordsSymbol) : GraphStartSymbol := Sum.inr (Sum.inr symbol)
private def graphStartNormalizedDivider : GraphStartSymbol := graphStartSampleTagSymbol (Sum.inl false)
private def graphStartSeedDivider : GraphStartSymbol := graphStartSampleTagSymbol (Sum.inr none)
private def graphStartBit (bit : Bool) : GraphStartSymbol := graphStartSampleTagSymbol (Sum.inr (some bit))
private def graphStartResultDivider : GraphStartSymbol := Sum.inl ()
private def graphStartInitial : GraphStartRegister := (none,(GraphStartSample 0).initialState,(GraphStartDecode 0).initialState)

private def graphStartNext (label : GraphStartLabel) : GraphStartCode :=
  load (fun _ => graphStartInitial) (goto fun _ => label)
private def graphStartStop : GraphStartCode := load (fun _ => graphStartInitial) halt
private def graphStartPop (slot : Fin 31) (rest : GraphStartCode) : GraphStartCode :=
  pop slot (fun _ symbol => (symbol,(GraphStartSample 0).initialState,(GraphStartDecode 0).initialState)) rest
private def graphStartKeep (slot : Fin 31) (rest : GraphStartCode) : GraphStartCode :=
  push slot (fun r => r.1.getD graphStartResultDivider) rest
private def graphStartCopy (src dst : Fin 31) (again : GraphStartLabel) (finish : GraphStartCode) : GraphStartCode :=
  graphStartPop src <| branch (fun r => r.1.isSome) (graphStartKeep dst (graphStartNext again)) finish
private def graphStartDrop (slot : Fin 31) (again : GraphStartLabel) (finish : GraphStartCode) : GraphStartCode :=
  graphStartPop slot <| branch (fun r => r.1.isSome) (graphStartNext again) finish

private def graphStartSampleRead : GraphStartSymbol → Option SteinerSeedWordsSymbol
  | Sum.inr (Sum.inr inner) => some inner
  | _ => none
private def graphStartDecodeRead : GraphStartSymbol → Option SteinerPreparedSeedSymbol
  | Sum.inr symbol => some symbol
  | Sum.inl _ => none

private def graphStartSampleTag :
    StackMachineTag SteinerSeedWordsSymbol GraphStartSymbol GraphStartSampleLabel GraphStartLabel
      GraphStartSampleRegister GraphStartRegister where
  writeSymbol := graphStartSampleTagSymbol
  readSymbol := graphStartSampleRead
  writeRegister r := (none,r,(GraphStartDecode 0).initialState)
  readRegister r := r.2.1
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphStartDecodeTag :
    StackMachineTag SteinerPreparedSeedSymbol GraphStartSymbol GraphStartDecodeLabel GraphStartLabel
      GraphStartDecodeRegister GraphStartRegister where
  writeSymbol := Sum.inr
  readSymbol := graphStartDecodeRead
  writeRegister r := (none,(GraphStartSample 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphStartSlots : Fin 28 ↪ Fin 31 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) same)

private def graphStartSampleStart : GraphStartLabel := .sample (GraphStartSample 0).main
private def graphStartDecodeStart : GraphStartLabel := .decode (GraphStartDecode 0).main

private def graphStartSampleCode (h : ℕ) : GraphStartLabel →
    StackMachineTag.Program (Fin 28) GraphStartSymbol GraphStartLabel GraphStartRegister
  | .sample label => graphStartSampleTag.returningStatement .seed ((GraphStartSample h).m label)
  | _ => halt

private def graphStartDecodeCode (h : ℕ) : GraphStartLabel →
    StackMachineTag.Program (Fin 28) GraphStartSymbol GraphStartLabel GraphStartRegister
  | .decode label => graphStartDecodeTag.returningStatement .outputs ((GraphStartDecode h).m label)
  | _ => halt

private def graphStartProgram (h : ℕ) : GraphStartLabel → GraphStartCode
  | .graph => graphStartPop 5 <| branch (fun r => r.1.isSome && decide (r.1 ≠ some graphStartInputDivider))
      (graphStartKeep 28 <| graphStartKeep 29 (graphStartNext .graph))
      (push 29 (fun _ => graphStartNormalizedDivider) (graphStartNext .tape))
  | .tape => graphStartCopy 5 29 .tape (graphStartNext .sampleFrame)
  | .sampleFrame => graphStartCopy 29 5 .sampleFrame (graphStartNext graphStartSampleStart)
  | .sample label => StackIndexEmbedding.statement graphStartSlots (graphStartSampleCode h (.sample label))
  | .seed => graphStartPop 0 <| branch (fun r => r.1.isSome)
      (branch (fun r => decide (r.1 = some graphStartSeedDivider))
        (graphStartNext .suffix) (graphStartKeep 29 (graphStartNext .seed)))
      (graphStartNext .rejectGraph)
  | .suffix => graphStartCopy 0 30 .suffix (graphStartNext .seedFrame)
  | .seedFrame => graphStartCopy 29 5 .seedFrame (push 5 (fun _ => graphStartInputDivider) (graphStartNext .graphFrame))
  | .graphFrame => graphStartCopy 28 5 .graphFrame (graphStartNext graphStartDecodeStart)
  | .decode label => StackIndexEmbedding.statement graphStartSlots (graphStartDecodeCode h (.decode label))
  | .outputs => graphStartCopy 0 29 .outputs (graphStartNext .finalSuffix)
  | .finalSuffix => graphStartCopy 30 0 .finalSuffix (push 0 (fun _ => graphStartResultDivider) (graphStartNext .finalOutput))
  | .finalOutput => graphStartCopy 29 0 .finalOutput graphStartStop
  | .rejectGraph => graphStartDrop 28 .rejectGraph (graphStartNext .rejectSeed)
  | .rejectSeed => graphStartDrop 29 .rejectSeed graphStartStop

/-- Compute the exact seed budget, split the tape, decode the saved
prefix, and return the decoded fields with the untouched external suffix. -/
abbrev steinerUnaryGraphSeedStartMachine (h : ℕ) : FinTM2 where
  K := Fin 31
  k₀ := 5
  k₁ := 0
  Γ _ := GraphStartSymbol
  Λ := GraphStartLabel
  main := .graph
  σ := GraphStartRegister
  initialState := graphStartInitial
  m := graphStartProgram h

/-- Use the original graph-and-tape encoding with one tag for the result boundary. -/
def encodeSteinerUnaryGraphSeedStart {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) : List GraphStartSymbol :=
  (encodeSteinerUnaryGraphSeedDecoder rows tape).map Sum.inr

/-- A successful tape read returns the decoder output followed by the
external tape suffix. A short supplied tape returns the empty word. -/
def steinerUnaryGraphSeedStartAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    List GraphStartSymbol :=
  ((((readSteinerSeedWithWork (size := steinerBitBudget rows.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape).map
    (fun ((seed,_),tail) => (steinerUnaryGraphSeedDecoderAnswer h rows seed.toList).map Sum.inr ++ graphStartResultDivider::tail.map graphStartBit))).getD []

/-- A complete graph-budget word is decoded with the supplied suffix preserved. -/
theorem steinerUnaryGraphSeedStartAnswer_prefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget rows.toFinset h) → Bool) (suffix : List Bool) :
    steinerUnaryGraphSeedStartAnswer h rows (List.ofFn seed++suffix) =
      (steinerUnaryGraphSeedDecoderAnswer h rows (List.ofFn seed)).map Sum.inr ++ graphStartResultDivider::suffix.map graphStartBit := by
  rw [steinerUnaryGraphSeedStartAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,Vector.toList_ofFn]

/-- A tape shorter than the graph budget has no sample. -/
theorem steinerUnaryGraphSeedStartAnswer_short (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget rows.toFinset h) :
    steinerUnaryGraphSeedStartAnswer h rows tape = [] := by
  rw [steinerUnaryGraphSeedStartAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private def graphStartTapes (word live graph scratch suffix : List GraphStartSymbol) (i : Fin 31) :
    List GraphStartSymbol :=
  if i = 0 then word else if i = 5 then live else if i = 28 then graph
  else if i = 29 then scratch else if i = 30 then suffix else []

private def graphStartCfg (h : ℕ) (label : Option GraphStartLabel)
    (word live graph scratch suffix : List GraphStartSymbol) : (steinerUnaryGraphSeedStartMachine h).Cfg :=
  ⟨label,graphStartInitial,graphStartTapes word live graph scratch suffix⟩

private abbrev GraphStartRun {h : ℕ} (a b : (steinerUnaryGraphSeedStartMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedStartMachine h).step a (some b) time

private def graphStartOne {h : ℕ} {a b : (steinerUnaryGraphSeedStartMachine h).Cfg}
    (move : (steinerUnaryGraphSeedStartMachine h).step a = some b) : GraphStartRun (h := h) a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def graphStartThen {h : ℕ} {a b c : (steinerUnaryGraphSeedStartMachine h).Cfg} {x y : ℕ}
    (first : GraphStartRun (h := h) a b x) (second : GraphStartRun (h := h) b c y) :
    GraphStartRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem graphStartUpdate0 (word live graph scratch suffix new : List GraphStartSymbol) :
    Function.update (graphStartTapes word live graph scratch suffix) 0 new =
      graphStartTapes new live graph scratch suffix := by
  funext i
  by_cases same : i = 0
  · subst i; simp [graphStartTapes]
  · simp [graphStartTapes,same]

private theorem graphStartUpdate5 (word live graph scratch suffix new : List GraphStartSymbol) :
    Function.update (graphStartTapes word live graph scratch suffix) 5 new =
      graphStartTapes word new graph scratch suffix := by
  funext i
  by_cases same : i = 5
  · subst i; simp [graphStartTapes]
  · simp [graphStartTapes,same]

private theorem graphStartUpdate28 (word live graph scratch suffix new : List GraphStartSymbol) :
    Function.update (graphStartTapes word live graph scratch suffix) 28 new =
      graphStartTapes word live new scratch suffix := by
  funext i
  by_cases same : i = 28
  · subst i; simp [graphStartTapes]
  · simp [graphStartTapes,same]

private theorem graphStartUpdate29 (word live graph scratch suffix new : List GraphStartSymbol) :
    Function.update (graphStartTapes word live graph scratch suffix) 29 new =
      graphStartTapes word live graph new suffix := by
  funext i
  by_cases same : i = 29
  · subst i; simp [graphStartTapes]
  · simp [graphStartTapes,same]

private theorem graphStartUpdate30 (word live graph scratch suffix new : List GraphStartSymbol) :
    Function.update (graphStartTapes word live graph scratch suffix) 30 new =
      graphStartTapes word live graph scratch new := by
  funext i
  by_cases same : i = 30
  · subst i; simp [graphStartTapes]
  · simp [graphStartTapes,same]

private def graphStartMove {h : ℕ}
    (entry : List GraphStartSymbol → List GraphStartSymbol → (steinerUnaryGraphSeedStartMachine h).Cfg)
    (exit : List GraphStartSymbol → (steinerUnaryGraphSeedStartMachine h).Cfg)
    (step : ∀ symbol src dst, (steinerUnaryGraphSeedStartMachine h).step (entry (symbol::src) dst) = some (entry src (symbol::dst)))
    (last : ∀ dst, (steinerUnaryGraphSeedStartMachine h).step (entry [] dst) = some (exit dst))
    (src dst : List GraphStartSymbol) :
    GraphStartRun (h := h) (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact graphStartOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      graphStartThen (graphStartOne (step symbol src dst)) (ih (symbol::dst))

private def graphStartErase {h : ℕ}
    (entry : List GraphStartSymbol → (steinerUnaryGraphSeedStartMachine h).Cfg)
    (exit : (steinerUnaryGraphSeedStartMachine h).Cfg)
    (step : ∀ symbol src, (steinerUnaryGraphSeedStartMachine h).step (entry (symbol::src)) = some (entry src))
    (last : (steinerUnaryGraphSeedStartMachine h).step (entry []) = some exit)
    (src : List GraphStartSymbol) : GraphStartRun (h := h) (entry src) exit (src.length+1) := by
  induction src with
  | nil => exact graphStartOne last
  | cons symbol src ih =>
    simpa only [List.length_cons,Nat.add_comm] using graphStartThen (graphStartOne (step symbol src)) ih

private theorem graphStartGraphStep (h : ℕ) (symbol : GraphStartSymbol)
    (remaining graph scratch : List GraphStartSymbol) (different : symbol ≠ graphStartInputDivider) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartCfg h (some .graph) [] (symbol::remaining) graph scratch []) =
      some (graphStartCfg h (some .graph) [] remaining (symbol::graph) (symbol::scratch) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
    graphStartPop,graphStartKeep,graphStartNext]
  change some (TM2.stepAux
    (branch (fun r : GraphStartRegister => r.1.isSome && decide (r.1 ≠ some graphStartInputDivider))
      (graphStartKeep 28 (graphStartKeep 29 (graphStartNext .graph)))
      (push 29 (fun _ => graphStartNormalizedDivider) (graphStartNext .tape)))
    (some symbol,(GraphStartSample 0).initialState,(GraphStartDecode 0).initialState)
    (Function.update (graphStartTapes [] (symbol::remaining) graph scratch []) 5 remaining)) = _
  have apart : decide (some symbol ≠ some graphStartInputDivider) = true :=
    decide_eq_true_eq.mpr (fun same => different (Option.some.inj same))
  simp only [TM2.stepAux,Option.isSome_some,Bool.true_and,apart,Bool.cond_true,graphStartKeep,graphStartNext,
    Option.getD_some,graphStartUpdate5,graphStartUpdate28,graphStartUpdate29]
  rfl

private theorem graphStartGraphEnd (h : ℕ) (bits graph scratch : List GraphStartSymbol) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartCfg h (some .graph) [] (graphStartInputDivider::bits) graph scratch []) =
      some (graphStartCfg h (some .tape) [] bits graph (graphStartNormalizedDivider::scratch) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
    graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate5,graphStartUpdate29]
  rfl

private def graphStartReadGraph (h : ℕ) (graph bits archive scratch : List GraphStartSymbol)
    (separate : graphStartInputDivider ∉ graph) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .graph) [] (graph++graphStartInputDivider::bits) archive scratch [])
      (graphStartCfg h (some .tape) [] bits (graph.reverse++archive)
        (graphStartNormalizedDivider::(graph.reverse++scratch)) []) (graph.length+1) := by
  induction graph generalizing archive scratch with
  | nil => exact graphStartOne (graphStartGraphEnd h bits archive scratch)
  | cons symbol rest ih =>
    have props : symbol ≠ graphStartInputDivider ∧ graphStartInputDivider ∉ rest := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using separate
    have first := graphStartOne (graphStartGraphStep h symbol (rest++graphStartInputDivider::bits) archive scratch props.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using
      graphStartThen first (ih (symbol::archive) (symbol::scratch) props.2)

private theorem graphStartSeedStep (h : ℕ) (symbol : GraphStartSymbol)
    (remaining graph scratch : List GraphStartSymbol) (different : symbol ≠ graphStartSeedDivider) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartCfg h (some .seed) (symbol::remaining) [] graph scratch []) =
      some (graphStartCfg h (some .seed) remaining [] graph (symbol::scratch) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
    graphStartPop,graphStartKeep,graphStartNext]
  change some (TM2.stepAux
    (branch (fun r : GraphStartRegister => decide (r.1 = some graphStartSeedDivider))
      (graphStartNext .suffix) (graphStartKeep 29 (graphStartNext .seed)))
    (some symbol,(GraphStartSample 0).initialState,(GraphStartDecode 0).initialState)
    (Function.update (graphStartTapes (symbol::remaining) [] graph scratch []) 0 remaining)) = _
  have apart : decide (some symbol = some graphStartSeedDivider) = false :=
    decide_eq_false_iff_not.mpr (fun same => different (Option.some.inj same))
  simp only [TM2.stepAux,apart,Bool.cond_false,graphStartKeep,graphStartNext,
    Option.getD_some,graphStartUpdate0,graphStartUpdate29]
  rfl

private theorem graphStartSeedEnd (h : ℕ) (suffix graph scratch : List GraphStartSymbol) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartCfg h (some .seed) (graphStartSeedDivider::suffix) [] graph scratch []) =
      some (graphStartCfg h (some .suffix) suffix [] graph scratch []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
    graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0]
  rfl

private def graphStartReadSeed (h : ℕ) (seed suffix graph scratch : List GraphStartSymbol)
    (separate : graphStartSeedDivider ∉ seed) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .seed) (seed++graphStartSeedDivider::suffix) [] graph scratch [])
      (graphStartCfg h (some .suffix) suffix [] graph (seed.reverse++scratch) []) (seed.length+1) := by
  induction seed generalizing scratch with
  | nil => exact graphStartOne (graphStartSeedEnd h suffix graph scratch)
  | cons symbol rest ih =>
    have props : symbol ≠ graphStartSeedDivider ∧ graphStartSeedDivider ∉ rest := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using separate
    have first := graphStartOne (graphStartSeedStep h symbol (rest++graphStartSeedDivider::suffix) graph scratch props.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using
      graphStartThen first (ih (symbol::scratch) props.2)

private def graphStartArchiveTape (h : ℕ) (tape start graph : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .tape) [] tape graph start [])
      (graphStartCfg h (some .sampleFrame) [] [] graph (tape.reverse++start) []) (tape.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .tape) [] src graph dst [])
    (fun dst => graphStartCfg h (some .sampleFrame) [] [] graph dst []) ?_ ?_ tape start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate5,graphStartUpdate29]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate5,graphStartUpdate29]
    rfl

private def graphStartRestoreSample (h : ℕ) (frame start graph : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .sampleFrame) [] start graph frame [])
      (graphStartCfg h (some graphStartSampleStart) [] (frame.reverse++start) graph [] []) (frame.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .sampleFrame) [] dst graph src [])
    (fun dst => graphStartCfg h (some graphStartSampleStart) [] dst graph [] []) ?_ ?_ frame start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate29,graphStartUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate29,graphStartUpdate5]
    rfl

private def graphStartArchiveSuffix (h : ℕ) (suffix start graph seed : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .suffix) suffix [] graph seed start)
      (graphStartCfg h (some .seedFrame) [] [] graph seed (suffix.reverse++start)) (suffix.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .suffix) src [] graph seed dst)
    (fun dst => graphStartCfg h (some .seedFrame) [] [] graph seed dst) ?_ ?_ suffix start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0,graphStartUpdate30]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0,graphStartUpdate30]
    rfl

private def graphStartRestoreSeed (h : ℕ) (seed start graph suffix : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .seedFrame) [] start graph seed suffix)
      (graphStartCfg h (some .graphFrame) [] (graphStartInputDivider::(seed.reverse++start)) graph [] suffix) (seed.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .seedFrame) [] dst graph src suffix)
    (fun dst => graphStartCfg h (some .graphFrame) [] (graphStartInputDivider::dst) graph [] suffix) ?_ ?_ seed start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate29,graphStartUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate29,graphStartUpdate5]
    rfl

private def graphStartRestoreGraph (h : ℕ) (graph start suffix : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .graphFrame) [] start graph [] suffix)
      (graphStartCfg h (some graphStartDecodeStart) [] (graph.reverse++start) [] [] suffix) (graph.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .graphFrame) [] dst src [] suffix)
    (fun dst => graphStartCfg h (some graphStartDecodeStart) [] dst [] [] suffix) ?_ ?_ graph start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate28,graphStartUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate28,graphStartUpdate5]
    rfl

private def graphStartArchiveOutput (h : ℕ) (output start suffix : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .outputs) output [] [] start suffix)
      (graphStartCfg h (some .finalSuffix) [] [] [] (output.reverse++start) suffix) (output.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .outputs) src [] [] dst suffix)
    (fun dst => graphStartCfg h (some .finalSuffix) [] [] [] dst suffix) ?_ ?_ output start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0,graphStartUpdate29]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0,graphStartUpdate29]
    rfl

private def graphStartRestoreSuffix (h : ℕ) (suffix start output : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .finalSuffix) start [] [] output suffix)
      (graphStartCfg h (some .finalOutput) (graphStartResultDivider::(suffix.reverse++start)) [] [] output []) (suffix.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .finalSuffix) dst [] [] output src)
    (fun dst => graphStartCfg h (some .finalOutput) (graphStartResultDivider::dst) [] [] output []) ?_ ?_ suffix start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate30,graphStartUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate30,graphStartUpdate0]
    rfl

private def graphStartRestoreOutput (h : ℕ) (output start : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .finalOutput) start [] [] output [])
      (graphStartCfg h none (output.reverse++start) [] [] [] []) (output.length+1) := by
  refine graphStartMove (fun src dst => graphStartCfg h (some .finalOutput) dst [] [] src [])
    (fun dst => graphStartCfg h none dst [] [] [] []) ?_ ?_ output start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate29,graphStartUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartCopy,graphStartPop,graphStartKeep,graphStartNext,graphStartStop,graphStartUpdate29,graphStartUpdate0]
    rfl

private theorem graphStartSeedReject (h : ℕ) (graph scratch : List GraphStartSymbol) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartCfg h (some .seed) [] [] graph scratch []) =
      some (graphStartCfg h (some .rejectGraph) [] [] graph scratch []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
    graphStartPop,graphStartKeep,graphStartNext,graphStartUpdate0]
  rfl

private def graphStartDiscardGraph (h : ℕ) (graph scratch : List GraphStartSymbol) :
    GraphStartRun (h := h) (graphStartCfg h (some .rejectGraph) [] [] graph scratch [])
      (graphStartCfg h (some .rejectSeed) [] [] [] scratch []) (graph.length+1) := by
  refine graphStartErase (fun src => graphStartCfg h (some .rejectGraph) [] [] src scratch []) _ ?_ ?_ graph
  · intro symbol src
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartDrop,graphStartPop,graphStartNext,graphStartUpdate28]
    rfl
  · simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartDrop,graphStartPop,graphStartNext,graphStartUpdate28]
    rfl

private def graphStartDiscardSeed (h : ℕ) (scratch : List GraphStartSymbol) :
    GraphStartRun (h := h) (graphStartCfg h (some .rejectSeed) [] [] [] scratch [])
      (graphStartCfg h none [] [] [] [] []) (scratch.length+1) := by
  refine graphStartErase (fun src => graphStartCfg h (some .rejectSeed) [] [] [] src []) _ ?_ ?_ scratch
  · intro symbol src
    simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartDrop,graphStartPop,graphStartNext,graphStartUpdate29]
    rfl
  · simp only [FinTM2.step,steinerUnaryGraphSeedStartMachine,graphStartCfg,TM2.step,TM2.stepAux,graphStartProgram,
      graphStartDrop,graphStartPop,graphStartStop,graphStartUpdate29]
    rfl

private theorem graphStartMountedTapes (first : Fin 28) (word graph suffix : List GraphStartSymbol)
    (active : Fin 28 → List GraphStartSymbol)
    (shape : ∀ i, active i = if i = first then word else []) :
    let passive := graphStartTapes [] [] graph [] suffix
    StackIndexEmbedding.tapesAt graphStartSlots active passive = Function.update passive (graphStartSlots first) word := by
  dsimp only
  let passive := graphStartTapes [] [] graph [] suffix
  change StackIndexEmbedding.tapesAt graphStartSlots active passive = Function.update passive (graphStartSlots first) word
  funext j
  by_cases mounted : ∃ i, graphStartSlots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = first
    · subst i
      simp
    · have before28 : graphStartSlots i ≠ 28 := by
        intro eq
        have : i.val = 28 := congrArg Fin.val eq
        omega
      have before30 : graphStartSlots i ≠ 30 := by
        intro eq
        have : i.val = 30 := congrArg Fin.val eq
        omega
      rw [ite_eq_right same,Function.update_of_ne (graphStartSlots.injective.ne same)]
      simp [passive,graphStartTapes,before28,before30]
  · have outside : ∀ i, graphStartSlots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside first).symm)]

private noncomputable def graphStartLift {h : ℕ} {C : Type} {base : C → Option C}
    (mount : C → (steinerUnaryGraphSeedStartMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryGraphSeedStartMachine h).step (mount a) = some (mount b))
    {a b : C} {entry exit : (steinerUnaryGraphSeedStartMachine h).Cfg} {time : ℕ}
    (initial : mount a = entry) (terminal : mount b = exit)
    (run : EvalsToInTime base a (some b) time) : GraphStartRun (h := h) entry exit time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def graphStartMountSample (h : ℕ) (graph : List GraphStartSymbol) (c : (GraphStartSample h).Cfg) :
    (steinerUnaryGraphSeedStartMachine h).Cfg :=
  StackIndexEmbedding.configuration graphStartSlots (graphStartTapes [] [] graph [] [])
    (graphStartSampleTag.returningConfiguration .seed c)

private theorem graphStartSampleStep (h : ℕ) (graph : List GraphStartSymbol) {a b : (GraphStartSample h).Cfg}
    (move : (GraphStartSample h).step a = some b) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartMountSample h graph a) = some (graphStartMountSample h graph b) := by
  have tagged := graphStartSampleTag.step_embedded_return .seed (base := (GraphStartSample h).m)
    (host := graphStartSampleCode h) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on graphStartSlots (base := graphStartSampleCode h)
    (graphStartTapes [] [] graph [] []) (graphStartSampleTag.returningConfiguration .seed a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem graphStartSampleInit (h : ℕ) (word : List SteinerSeedWordsSymbol) (graph : List GraphStartSymbol) :
    graphStartMountSample h graph (initList (GraphStartSample h) word) =
      graphStartCfg h (some graphStartSampleStart) [] (word.map graphStartSampleTagSymbol) graph [] [] := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨some graphStartSampleStart,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  refine (graphStartMountedTapes 5 (word.map graphStartSampleTagSymbol) graph [] _ ?_).trans
    (graphStartUpdate5 [] [] graph [] [] (word.map graphStartSampleTagSymbol))
  intro i
  change ((initList (GraphStartSample h) word).stk i).map graphStartSampleTagSymbol = _
  simp [initList,GraphStartSample,steinerUnaryGraphSeedTapeMachine]
  split <;> rfl

private theorem graphStartSampleHalt (h : ℕ) (word : List SteinerSeedWordsSymbol) (graph : List GraphStartSymbol) :
    graphStartMountSample h graph (haltList (GraphStartSample h) word) =
      graphStartCfg h (some .seed) (word.map graphStartSampleTagSymbol) [] graph [] [] := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨some .seed,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  refine (graphStartMountedTapes 0 (word.map graphStartSampleTagSymbol) graph [] _ ?_).trans
    (graphStartUpdate0 [] [] graph [] [] (word.map graphStartSampleTagSymbol))
  intro i
  change ((haltList (GraphStartSample h) word).stk i).map graphStartSampleTagSymbol = _
  simp [haltList,GraphStartSample,steinerUnaryGraphSeedTapeMachine]
  split <;> rfl

private noncomputable def graphStartMountDecode (h : ℕ) (suffix : List GraphStartSymbol) (c : (GraphStartDecode h).Cfg) :
    (steinerUnaryGraphSeedStartMachine h).Cfg :=
  StackIndexEmbedding.configuration graphStartSlots (graphStartTapes [] [] [] [] suffix)
    (graphStartDecodeTag.returningConfiguration .outputs c)

private theorem graphStartDecodeStep (h : ℕ) (suffix : List GraphStartSymbol) {a b : (GraphStartDecode h).Cfg}
    (move : (GraphStartDecode h).step a = some b) :
    (steinerUnaryGraphSeedStartMachine h).step (graphStartMountDecode h suffix a) = some (graphStartMountDecode h suffix b) := by
  have tagged := graphStartDecodeTag.step_embedded_return .outputs (base := (GraphStartDecode h).m)
    (host := graphStartDecodeCode h) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on graphStartSlots (base := graphStartDecodeCode h)
    (graphStartTapes [] [] [] [] suffix) (graphStartDecodeTag.returningConfiguration .outputs a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem graphStartDecodeInit (h : ℕ) (word : List SteinerPreparedSeedSymbol) (suffix : List GraphStartSymbol) :
    graphStartMountDecode h suffix (initList (GraphStartDecode h) word) =
      graphStartCfg h (some graphStartDecodeStart) [] (word.map Sum.inr) [] [] suffix := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨some graphStartDecodeStart,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  refine (graphStartMountedTapes 5 (word.map Sum.inr) [] suffix _ ?_).trans
    (graphStartUpdate5 [] [] [] [] suffix (word.map Sum.inr))
  intro i
  change ((initList (GraphStartDecode h) word).stk i).map Sum.inr = _
  simp [initList,GraphStartDecode,steinerUnaryGraphSeedDecoderMachine]
  split <;> rfl

private theorem graphStartDecodeHalt (h : ℕ) (word : List SteinerPreparedSeedSymbol) (suffix : List GraphStartSymbol) :
    graphStartMountDecode h suffix (haltList (GraphStartDecode h) word) =
      graphStartCfg h (some .outputs) (word.map Sum.inr) [] [] [] suffix := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨some .outputs,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  refine (graphStartMountedTapes 0 (word.map Sum.inr) [] suffix _ ?_).trans
    (graphStartUpdate0 [] [] [] [] suffix (word.map Sum.inr))
  intro i
  change ((haltList (GraphStartDecode h) word).stk i).map Sum.inr = _
  simp [haltList,GraphStartDecode,steinerUnaryGraphSeedDecoderMachine]
  split <;> rfl

private theorem graphStartInit (h : ℕ) (word : List GraphStartSymbol) :
    initList (steinerUnaryGraphSeedStartMachine h) word = graphStartCfg h (some .graph) [] word [] [] [] := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨some .graph,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryGraphSeedStartMachine,graphStartTapes,same]

private theorem graphStartHalt (h : ℕ) (word : List GraphStartSymbol) :
    haltList (steinerUnaryGraphSeedStartMachine h) word = graphStartCfg h none word [] [] [] [] := by
  apply congrArg (fun stk : Fin 31 → List GraphStartSymbol =>
    (⟨none,graphStartInitial,stk⟩ : (steinerUnaryGraphSeedStartMachine h).Cfg))
  funext i
  by_cases same : i = 0
  · subst i; rfl
  · simp [steinerUnaryGraphSeedStartMachine,graphStartTapes,same]

private def graphStartGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List GraphStartSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map graphStartSampleTagSymbol

private theorem graphStartInputShape {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerUnaryGraphSeedStart rows tape = graphStartGraph rows ++ graphStartInputDivider::tape.map graphStartBit := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.map_append,List.map_cons,
    List.map_map,Function.comp_def,graphStartGraph]
  rfl

private theorem graphStartSampleShape {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    (encodeSteinerUnaryGraphSeedTape rows tape).map graphStartSampleTagSymbol =
      graphStartGraph rows ++ graphStartNormalizedDivider::tape.map graphStartBit := by
  simp only [encodeSteinerUnaryGraphSeedTape,List.map_append,List.map_cons,List.map_map,Function.comp_def,graphStartGraph]
  rfl

private theorem graphStartGraphSeparate {n : ℕ} (rows : List (Fin n × Fin n)) :
    graphStartInputDivider ∉ graphStartGraph rows := by
  simp [graphStartGraph,graphStartInputDivider,graphStartSampleTagSymbol]

private theorem graphStartBitsSeparate (tape : List Bool) :
    graphStartSeedDivider ∉ tape.map graphStartBit := by
  simp [graphStartSeedDivider,graphStartSampleTagSymbol,graphStartBit]

private theorem graphStartLength {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    (encodeSteinerUnaryGraphSeedStart rows tape).length =
      (graphStartGraph rows).length+tape.length+1 := by
  rw [graphStartInputShape]
  simp only [List.length_map,List.length_append,List.length_cons]
  omega

private theorem graphStartDecodeLength {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    (encodeSteinerUnaryGraphSeedDecoder rows tape).length = (encodeSteinerUnaryGraphSeedStart rows tape).length := by
  simp [encodeSteinerUnaryGraphSeedStart]

private theorem graphStartSampleLength {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    (encodeSteinerUnaryGraphSeedTape rows tape).length = (encodeSteinerUnaryGraphSeedStart rows tape).length := by
  have sample := congrArg List.length (graphStartSampleShape rows tape)
  have input := congrArg List.length (graphStartInputShape rows tape)
  simp only [List.length_map,List.length_append,List.length_cons] at sample input
  exact sample.trans input.symm

/-- At fixed height, bound the sampler, saved-word decoder, and every
copy or cleanup transition in the complete framed input length. -/
noncomputable def steinerUnaryGraphSeedStartTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphSeedTapeTime h X+steinerUnaryGraphSeedDecoderTime h X+
    14*X+8*steinerUnaryGraphSeedDecoderCountBound h X+12

private def graphStartIngest (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    GraphStartRun (h := h)
      (initList (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape))
      (graphStartMountSample h (graphStartGraph rows).reverse
        (initList (GraphStartSample h) (encodeSteinerUnaryGraphSeedTape rows tape)))
      (2*(encodeSteinerUnaryGraphSeedStart rows tape).length+2) := by
  let graph := graphStartGraph rows
  let bits := tape.map graphStartBit
  have first := graphStartReadGraph h graph bits [] [] (graphStartGraphSeparate rows)
  rw [List.append_nil] at first
  have second := graphStartArchiveTape h bits (graphStartNormalizedDivider::graph.reverse) graph.reverse
  let frame := bits.reverse++graphStartNormalizedDivider::graph.reverse
  have last := graphStartRestoreSample h frame [] graph.reverse
  have framed : frame.reverse++[] = (encodeSteinerUnaryGraphSeedTape rows tape).map graphStartSampleTagSymbol := by
    rw [graphStartSampleShape]
    simp only [frame,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append,List.append_nil]
    rfl
  rw [framed] at last
  rw [graphStartInit,graphStartInputShape,graphStartSampleInit]
  have all := graphStartThen (graphStartThen first second) last
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [frame,List.length_append,List.length_cons,List.length_reverse,bits,List.length_map]
  change graph.length+1+(tape.length+1)+(tape.length+(graph.length+1)+1) ≤ 2*(graph.length+(tape.length+1))+2
  omega

private noncomputable def graphStartTakeSample (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    GraphStartRun (h := h)
      (initList (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape))
      (graphStartCfg h (some .seed) ((steinerUnaryGraphSeedTapeAnswer h rows tape).map graphStartSampleTagSymbol)
        [] (graphStartGraph rows).reverse [] [])
      (2*(encodeSteinerUnaryGraphSeedStart rows tape).length+2+
        steinerUnaryGraphSeedTapeTime h (encodeSteinerUnaryGraphSeedStart rows tape).length) := by
  let graph := (graphStartGraph rows).reverse
  have child : EvalsToInTime (GraphStartSample h).step
      (initList (GraphStartSample h) (encodeSteinerUnaryGraphSeedTape rows tape))
      (some (haltList (GraphStartSample h) (steinerUnaryGraphSeedTapeAnswer h rows tape)))
      (steinerUnaryGraphSeedTapeTime h (encodeSteinerUnaryGraphSeedStart rows tape).length) := by
    have run := (steinerUnaryGraphSeedTapeMachine_polytime h).outputsFun ⟨n,rows,tape⟩
    change TM2OutputsInTime (GraphStartSample h) ((encodeSteinerUnaryGraphSeedTape rows tape).map id)
      (some ((steinerUnaryGraphSeedTapeAnswer h rows tape).map id))
      ((steinerUnaryGraphSeedTapeMachine_polytime h).time.eval (encodeSteinerUnaryGraphSeedTape rows tape).length) at run
    change TM2OutputsInTime (GraphStartSample h) (encodeSteinerUnaryGraphSeedTape rows tape)
      (some (steinerUnaryGraphSeedTapeAnswer h rows tape))
      (steinerUnaryGraphSeedTapeTime h (encodeSteinerUnaryGraphSeedStart rows tape).length)
    simpa only [List.map_id_fun,id_eq,steinerUnaryGraphSeedTapeTime_eval,graphStartSampleLength] using run
  have sample := graphStartLift (h := h) (base := (GraphStartSample h).step)
    (graphStartMountSample h graph) (fun move => graphStartSampleStep h graph move) rfl
    (graphStartSampleHalt h (steinerUnaryGraphSeedTapeAnswer h rows tape) graph) child
  exact graphStartThen (graphStartIngest h rows tape) sample

private def graphStartSeparateSample (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed suffix : List Bool) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .seed) (seed.map graphStartBit++graphStartSeedDivider::suffix.map graphStartBit)
        [] (graphStartGraph rows).reverse [] [])
      (graphStartMountDecode h (suffix.map graphStartBit).reverse
        (initList (GraphStartDecode h) (encodeSteinerUnaryGraphSeedDecoder rows seed)))
      (2*seed.length+suffix.length+(graphStartGraph rows).length+4) := by
  let saved := seed.map graphStartBit
  let trailing := suffix.map graphStartBit
  let graph := graphStartGraph rows
  have read := graphStartReadSeed h saved trailing graph.reverse [] (graphStartBitsSeparate seed)
  rw [List.append_nil] at read
  have archive := graphStartArchiveSuffix h trailing [] graph.reverse saved.reverse
  rw [List.append_nil] at archive
  have restore := graphStartRestoreSeed h saved.reverse [] graph.reverse trailing.reverse
  rw [List.reverse_reverse,List.append_nil] at restore
  have frame := graphStartRestoreGraph h graph.reverse (graphStartInputDivider::saved) trailing.reverse
  rw [List.reverse_reverse] at frame
  have all := graphStartThen (graphStartThen (graphStartThen read archive) restore) frame
  rw [graphStartDecodeInit,← encodeSteinerUnaryGraphSeedStart,graphStartInputShape]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [List.length_reverse,saved,trailing,List.length_map]
  change seed.length+1+(suffix.length+1)+(seed.length+1)+(graph.length+1) ≤ 2*seed.length+suffix.length+graph.length+4
  omega

private def graphStartAssemble (h : ℕ) (output suffix : List GraphStartSymbol) :
    GraphStartRun (h := h)
      (graphStartCfg h (some .outputs) output [] [] [] suffix.reverse)
      (haltList (steinerUnaryGraphSeedStartMachine h) (output++graphStartResultDivider::suffix))
      (2*output.length+suffix.length+3) := by
  have archive := graphStartArchiveOutput h output [] suffix.reverse
  rw [List.append_nil] at archive
  have next := graphStartRestoreSuffix h suffix.reverse [] output.reverse
  rw [List.reverse_reverse,List.append_nil] at next
  have finish := graphStartRestoreOutput h output.reverse (graphStartResultDivider::suffix)
  rw [List.reverse_reverse,← graphStartHalt] at finish
  have all := graphStartThen (graphStartThen archive next) finish
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  rw [List.length_reverse,List.length_reverse]
  omega

private noncomputable def graphStartRunPrefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget rows.toFinset h) → Bool) (suffix : List Bool) :
    let tape := List.ofFn seed++suffix
    TM2OutputsInTime (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape)
      (some (steinerUnaryGraphSeedStartAnswer h rows tape))
      (steinerUnaryGraphSeedStartTime h (encodeSteinerUnaryGraphSeedStart rows tape).length) := by
  let saved := List.ofFn seed
  let tape := saved++suffix
  let graph := graphStartGraph rows
  let rest := suffix.map graphStartBit
  let output := steinerUnaryGraphSeedDecoderAnswer h rows saved
  let X := (encodeSteinerUnaryGraphSeedStart rows tape).length
  have sized : X = graph.length+saved.length+suffix.length+1 := by
    change (encodeSteinerUnaryGraphSeedStart rows (saved++suffix)).length = _
    rw [graphStartLength,List.length_append]
    change graph.length+(saved.length+suffix.length)+1 = _
    omega
  have original : (encodeSteinerUnaryGraphHopCodes rows).length = graph.length := by simp [graph,graphStartGraph]
  have subset : (encodeSteinerUnaryGraphSeedDecoder rows saved).length ≤ X := by
    rw [graphStartDecodeLength,graphStartLength]
    change graph.length+saved.length+1 ≤ X
    omega
  have sampled := graphStartTakeSample h rows tape
  change GraphStartRun (h := h) (initList (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape))
    (graphStartCfg h (some .seed) ((steinerUnaryGraphSeedTapeAnswer h rows (List.ofFn seed++suffix)).map graphStartSampleTagSymbol)
      [] graph.reverse [] []) (2*X+2+steinerUnaryGraphSeedTapeTime h X) at sampled
  rw [steinerUnaryGraphSeedTapeAnswer_prefix] at sampled
  simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def] at sampled
  have split := graphStartSeparateSample h rows saved suffix
  have child : EvalsToInTime (GraphStartDecode h).step
      (initList (GraphStartDecode h) (encodeSteinerUnaryGraphSeedDecoder rows saved))
      (some (haltList (GraphStartDecode h) output)) (steinerUnaryGraphSeedDecoderTime h X) :=
    let run := steinerUnaryGraphSeedDecoderMachine_run h rows saved
    ⟨run.toEvalsTo,run.steps_le_m.trans (steinerUnaryGraphSeedDecoderTime_mono h subset)⟩
  have decoded := graphStartLift (h := h) (base := (GraphStartDecode h).step)
    (graphStartMountDecode h rest.reverse) (fun move => graphStartDecodeStep h rest.reverse move) rfl
    (graphStartDecodeHalt h output rest.reverse) child
  have assemble := graphStartAssemble h (output.map Sum.inr) rest
  have all := graphStartThen (graphStartThen (graphStartThen sampled split) decoded) assemble
  change TM2OutputsInTime (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape)
    (some (steinerUnaryGraphSeedStartAnswer h rows (List.ofFn seed++suffix))) (steinerUnaryGraphSeedStartTime h X)
  rw [steinerUnaryGraphSeedStartAnswer_prefix]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have outputSize := steinerUnaryGraphSeedDecoderAnswer_length_le h rows saved
  rw [original] at outputSize
  have countBound := steinerUnaryGraphSeedDecoderCountBound_mono h (show graph.length ≤ X by omega)
  change output.length ≤ 4*(steinerUnaryGraphSeedDecoderCountBound h graph.length+saved.length) at outputSize
  simp only [rest,List.length_map,steinerUnaryGraphSeedStartTime]
  change 2*X+2+steinerUnaryGraphSeedTapeTime h X+
    (2*saved.length+suffix.length+graph.length+4)+steinerUnaryGraphSeedDecoderTime h X+
    (2*output.length+suffix.length+3) ≤ steinerUnaryGraphSeedTapeTime h X+steinerUnaryGraphSeedDecoderTime h X+
      14*X+8*steinerUnaryGraphSeedDecoderCountBound h X+12
  omega

private noncomputable def graphStartRunShort (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget rows.toFinset h) :
    TM2OutputsInTime (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape)
      (some (steinerUnaryGraphSeedStartAnswer h rows tape))
      (steinerUnaryGraphSeedStartTime h (encodeSteinerUnaryGraphSeedStart rows tape).length) := by
  let graph := graphStartGraph rows
  let X := (encodeSteinerUnaryGraphSeedStart rows tape).length
  have sampled := graphStartTakeSample h rows tape
  rw [steinerUnaryGraphSeedTapeAnswer_short h rows tape short] at sampled
  have rejected := graphStartOne (graphStartSeedReject h graph.reverse [])
  have discard := graphStartDiscardGraph h graph.reverse []
  have finish := graphStartDiscardSeed h []
  rw [← graphStartHalt] at finish
  have all := graphStartThen (graphStartThen (graphStartThen sampled rejected) discard) finish
  rw [steinerUnaryGraphSeedStartAnswer_short h rows tape short]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have sized := graphStartLength rows tape
  simp only [List.length_reverse,List.length_nil,steinerUnaryGraphSeedStartTime]
  change 2*X+2+steinerUnaryGraphSeedTapeTime h X+1+(graph.length+1)+(0+1) ≤
    steinerUnaryGraphSeedTapeTime h X+steinerUnaryGraphSeedDecoderTime h X+
      14*X+8*steinerUnaryGraphSeedDecoderCountBound h X+12
  change X = graph.length+tape.length+1 at sized
  omega

/-- The native sampler-decoder either halts on exhaustion of the supplied tape
or decodes exactly the saved word and returns the separate, unchanged tail. -/
noncomputable def steinerUnaryGraphSeedStartMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let X := (encodeSteinerUnaryGraphSeedStart rows tape).length
    TM2OutputsInTime (steinerUnaryGraphSeedStartMachine h) (encodeSteinerUnaryGraphSeedStart rows tape)
      (some (steinerUnaryGraphSeedStartAnswer h rows tape)) (steinerUnaryGraphSeedStartTime h X) := by
  let B := steinerBitBudget rows.toFinset h
  by_cases short : tape.length < B
  · exact graphStartRunShort h rows tape short
  · let savedList := tape.take B
    have size : savedList.length = B := by simp [savedList,Nat.min_eq_left (Nat.le_of_not_gt short)]
    let seed (i : Fin B) := savedList.get (Fin.cast size.symm i)
    have ofSeed : List.ofFn seed = savedList := by
      apply List.ext_getElem
      · simp [size]
      · intro i iSeed iPrefix
        simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
    have whole : List.ofFn seed++tape.drop B = tape := by rw [ofSeed,List.take_append_drop]
    rw [← whole]
    exact graphStartRunPrefix h rows seed (tape.drop B)

/-- The sampler-decoder transition polynomial for a fixed height. -/
noncomputable def steinerUnaryGraphSeedStartPolynomial (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryGraphSeedTapeMachine_polytime h).time+(steinerUnaryGraphSeedDecoderMachine_polytime h).time+
    Polynomial.C 14*Polynomial.X+Polynomial.C 8*steinerUnaryGraphSeedDecoderCountPolynomial h+Polynomial.C 12

/-- Evaluation includes both child runs and the outer copying and cleanup. -/
theorem steinerUnaryGraphSeedStartPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedStartPolynomial h).eval X = steinerUnaryGraphSeedStartTime h X := by
  simp only [steinerUnaryGraphSeedStartPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryGraphSeedTapeTime_eval,steinerUnaryGraphSeedDecoderTime_eval,steinerUnaryGraphSeedDecoderCountPolynomial_eval,
    steinerUnaryGraphSeedStartTime]

/-- Exact finite sampling followed by decoding is polynomial in the framed
graph and the complete supplied tape at a fixed height. -/
noncomputable def steinerUnaryGraphSeedStartMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedStartAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedStartMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedStartPolynomial h
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphSeedStartPolynomial_eval] using
      steinerUnaryGraphSeedStartMachine_run h input.2.1 input.2.2

/-- A supplied complete fair word is decoded by the source metered
procedure at cursor zero. The unread part of the saved word belongs
to the decoded fields. The external suffix follows a separate boundary
even when the decoder exhausts the saved word. -/
theorem steinerUnaryGraphSeedStartAnswer_metered (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate rows.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate rows.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : rows.toFinset ≃ Fin rows.toFinset.card)
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (suffix : List Bool)
    (sizes : SteinerSeedDecoderSizes rows.toFinset h ((forestScale rows.toFinset h).log2+1)) :
    let width := (forestScale rows.toFinset h).log2+1
    let cursor : BitCursor (steinerBitBudget rows.toFinset h) := ⟨0,Nat.zero_le _⟩
    let out := decodeCompleteSteinerSeedCursorWithWork rows.toFinset h width rfl sizes coordinates vertices arcs bits cursor
    let fields := (out.1.1.map (fun (seed,rejections) => encodeSteinerPreparedSeedFields
      (completeSteinerSeedFieldLists rows.toFinset h coordinates vertices arcs (seed,rejections,cursorSuffix bits out.1.2)))).getD []
    steinerUnaryGraphSeedStartAnswer h rows (List.ofFn bits++suffix) =
      fields.map Sum.inr ++ Sum.inl ()::suffix.map (fun b => Sum.inr (Sum.inr (Sum.inr (some b)))) := by
  dsimp only
  rw [steinerUnaryGraphSeedStartAnswer_prefix,
    steinerUnaryGraphSeedDecoderAnswer_fixedBudget_cursor h rows coordinates vertices arcs bits sizes]
  rfl

end OnlineReachabilityPreservers
