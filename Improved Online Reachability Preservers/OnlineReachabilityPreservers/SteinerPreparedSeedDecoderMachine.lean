import OnlineReachabilityPreservers.SteinerSeedFieldBridge
import OnlineReachabilityPreservers.SteinerStackFrame

/-! Compose the exact early, hub and arc reads on one finite bit tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Unary dimensions and the finite tape for the three decoder stages. -/
structure SteinerPreparedSeedInput where
  earlyCount : ℕ
  width : ℕ
  hubCount : ℕ
  vertexCount : ℕ
  arcCount : ℕ
  tape : List Bool

abbrev SteinerPreparedSeedSymbol := Bool ⊕ SteinerSeedWordsSymbol

private abbrev PreparedSeedSymbol := SteinerPreparedSeedSymbol
private abbrev PreparedSeedEarly := steinerFixedSeedWordsMachine
private abbrev PreparedSeedBatch := steinerSeedIndexBatchMachine

private instance : Fintype PreparedSeedEarly.Λ := PreparedSeedEarly.ΛFin
private instance : Fintype PreparedSeedEarly.σ := PreparedSeedEarly.σFin
private instance : Fintype PreparedSeedBatch.Λ := PreparedSeedBatch.ΛFin
private instance : Fintype PreparedSeedBatch.σ := PreparedSeedBatch.σFin

private inductive PreparedSeedLabel where
  | hubHeader | arcHeader | early (label : PreparedSeedEarly.Λ)
  | collectEarly | feedHubs | batch (arc : Bool) (label : PreparedSeedBatch.Λ)
  | collectHubs | feedArcs | finishArcs | returnRows | rejectHubs | rejectArcs | rejectRows
  deriving Fintype

private abbrev PreparedSeedRegister := Option PreparedSeedSymbol × PreparedSeedEarly.σ × PreparedSeedBatch.σ
private abbrev PreparedSeedCode := StackMachineTag.Program (Fin 12) PreparedSeedSymbol PreparedSeedLabel PreparedSeedRegister

private def preparedSeedDivider : PreparedSeedSymbol := Sum.inl false
private def preparedSeedHubDivider : PreparedSeedSymbol := Sum.inl true
private def preparedSeedEarlyEnd : PreparedSeedSymbol := Sum.inr (Sum.inl false)
private def preparedSeedBatchEnd : PreparedSeedSymbol := Sum.inr (Sum.inl true)
private def preparedSeedInitial : PreparedSeedRegister := (none,PreparedSeedEarly.initialState,PreparedSeedBatch.initialState)

private def preparedSeedNext (label : PreparedSeedLabel) : PreparedSeedCode :=
  load (fun _ => preparedSeedInitial) (goto fun _ => label)
private def preparedSeedStop : PreparedSeedCode := load (fun _ => preparedSeedInitial) halt
private def preparedSeedObserve (_ : PreparedSeedRegister) (tag : Option PreparedSeedSymbol) : PreparedSeedRegister :=
  (tag,PreparedSeedEarly.initialState,PreparedSeedBatch.initialState)
private def preparedSeedPop (slot : Fin 12) (rest : PreparedSeedCode) : PreparedSeedCode :=
  pop slot preparedSeedObserve rest
private def preparedSeedKeep (slot : Fin 12) (rest : PreparedSeedCode) : PreparedSeedCode :=
  push slot (fun r => r.1.getD preparedSeedDivider) rest
private def preparedSeedCopy (src dest : Fin 12) (retry : PreparedSeedLabel) (finish : PreparedSeedCode) : PreparedSeedCode :=
  preparedSeedPop src <| branch (fun r => r.1.isSome) (preparedSeedKeep dest (preparedSeedNext retry)) finish
private def preparedSeedErase (slot : Fin 12) (retry : PreparedSeedLabel) (finish : PreparedSeedCode) : PreparedSeedCode :=
  preparedSeedPop slot <| branch (fun r => r.1.isSome) (preparedSeedNext retry) finish
private def preparedSeedFrame (slot : Fin 12) (retry next : PreparedSeedLabel) : PreparedSeedCode :=
  preparedSeedPop 0 <| branch (fun r => r.1.isSome && decide (r.1 ≠ some preparedSeedDivider))
    (preparedSeedKeep slot (preparedSeedNext retry)) (preparedSeedNext next)

private def preparedSeedCollect (marker divider : PreparedSeedSymbol) (retry next : PreparedSeedLabel) : PreparedSeedCode :=
  preparedSeedPop 0 <| branch (fun r => r.1.isSome)
    (branch (fun r => decide (r.1 = some marker))
      (push 11 (fun _ => divider) (preparedSeedNext next)) (preparedSeedKeep 11 (preparedSeedNext retry)))
    (preparedSeedNext .rejectHubs)

private def preparedSeedRead : PreparedSeedSymbol → Option SteinerSeedWordsSymbol
  | Sum.inl _ => none
  | Sum.inr tag => some tag

private def preparedSeedEarlyTag :
    StackMachineTag SteinerSeedWordsSymbol PreparedSeedSymbol PreparedSeedEarly.Λ PreparedSeedLabel
      PreparedSeedEarly.σ PreparedSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := preparedSeedRead
  writeRegister r := (none,r,PreparedSeedBatch.initialState)
  readRegister r := r.2.1
  writeLabel := .early
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedSeedBatchTag (arc : Bool) :
    StackMachineTag SteinerSeedWordsSymbol PreparedSeedSymbol PreparedSeedBatch.Λ PreparedSeedLabel
      PreparedSeedBatch.σ PreparedSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := preparedSeedRead
  writeRegister r := (none,PreparedSeedEarly.initialState,r)
  readRegister r := r.2.2
  writeLabel := .batch arc
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def preparedSeedEarlyCode : PreparedSeedLabel → StackMachineTag.Program (Fin 5) PreparedSeedSymbol PreparedSeedLabel PreparedSeedRegister
  | .early label => preparedSeedEarlyTag.returningStatement .collectEarly (PreparedSeedEarly.m label)
  | _ => halt

private def preparedSeedBatchReturn (arc : Bool) : PreparedSeedLabel :=
  if arc then .finishArcs else .collectHubs

private def preparedSeedBatchCode (arc : Bool) : PreparedSeedLabel →
    StackMachineTag.Program (Fin 9) PreparedSeedSymbol PreparedSeedLabel PreparedSeedRegister
  | .batch _ label => (preparedSeedBatchTag arc).returningStatement (preparedSeedBatchReturn arc) (PreparedSeedBatch.m label)
  | _ => halt

private def preparedSeedSlots (k : ℕ) (fits : k ≤ 12) : Fin k ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) h)
private abbrev preparedSeedEarlySlots := preparedSeedSlots 5 (by decide)
private abbrev preparedSeedBatchSlots := preparedSeedSlots 9 (by decide)

private def preparedSeedEarlyStart : PreparedSeedLabel := .early PreparedSeedEarly.main
private def preparedSeedBatchStart (arc : Bool) : PreparedSeedLabel := .batch arc PreparedSeedBatch.main

private def preparedSeedProgram : PreparedSeedLabel → PreparedSeedCode
  | .hubHeader => preparedSeedFrame 9 .hubHeader .arcHeader
  | .arcHeader => preparedSeedFrame 10 .arcHeader preparedSeedEarlyStart
  | .early label => StackIndexEmbedding.statement preparedSeedEarlySlots (preparedSeedEarlyCode (.early label))
  | .collectEarly => preparedSeedCollect preparedSeedEarlyEnd preparedSeedDivider .collectEarly .feedHubs
  | .feedHubs => preparedSeedCopy 9 0 .feedHubs (preparedSeedNext (preparedSeedBatchStart false))
  | .batch arc label => StackIndexEmbedding.statement preparedSeedBatchSlots (preparedSeedBatchCode arc (.batch arc label))
  | .collectHubs => preparedSeedCollect preparedSeedBatchEnd preparedSeedHubDivider .collectHubs .feedArcs
  | .feedArcs => preparedSeedCopy 10 0 .feedArcs (preparedSeedNext (preparedSeedBatchStart true))
  | .finishArcs => peek 0 preparedSeedObserve <| branch (fun r => r.1.isSome)
      (preparedSeedNext .returnRows) (preparedSeedNext .rejectHubs)
  | .returnRows => preparedSeedCopy 11 0 .returnRows preparedSeedStop
  | .rejectHubs => preparedSeedErase 9 .rejectHubs (preparedSeedNext .rejectArcs)
  | .rejectArcs => preparedSeedErase 10 .rejectArcs (preparedSeedNext .rejectRows)
  | .rejectRows => preparedSeedErase 11 .rejectRows preparedSeedStop

/-- Archive the two later headers, read the early field, and run the
hub and arc readers in order on the remaining tape. -/
abbrev steinerPreparedSeedDecoderMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := PreparedSeedSymbol
  Λ := PreparedSeedLabel
  main := .hubHeader
  σ := PreparedSeedRegister
  initialState := preparedSeedInitial
  m := preparedSeedProgram

private def preparedHubHeader (input : SteinerPreparedSeedInput) : List SteinerSeedWordsSymbol :=
  encodeSteinerSeedIndexBatch (input.hubCount,input.vertexCount,[])
private def preparedArcHeader (input : SteinerPreparedSeedInput) : List SteinerSeedWordsSymbol :=
  encodeSteinerSeedIndexBatch (input.arcCount,input.arcCount,[])
private def preparedEarlyFrame (input : SteinerPreparedSeedInput) : List SteinerSeedWordsSymbol :=
  encodeSteinerFixedSeedWords (input.earlyCount,input.width,input.tape)

/-- Frame each native stage's dimensions before the single supplied tape. -/
def encodeSteinerPreparedSeedDecoder (input : SteinerPreparedSeedInput) : List PreparedSeedSymbol :=
  (preparedHubHeader input).map Sum.inr ++ preparedSeedDivider ::
    ((preparedArcHeader input).map Sum.inr ++ preparedSeedDivider :: (preparedEarlyFrame input).map Sum.inr)

private def preparedSeedInnerBit (bit : Bool) : SteinerSeedWordsSymbol := Sum.inr (some bit)
private def preparedSeedInnerField : SteinerSeedWordsSymbol := Sum.inr none
private def preparedSeedEarlyPayload {width : ℕ} (words : List (Fin (2^width))) : List SteinerSeedWordsSymbol :=
  words.flatMap fun word => (List.ofFn ((uniformBitsEquiv width).symm word)).map preparedSeedInnerBit ++ [preparedSeedInnerField]
private def preparedSeedIndexPayload {N : ℕ} (values : List (Fin N × ℕ)) : List SteinerSeedWordsSymbol :=
  values.flatMap encodeSteinerSeedIndexRow

/-- The first two fields have outer delimiters. The arc output retains
its internal end-of-batch marker and unread suffix. -/
def encodeSteinerPreparedSeedFields {width vertices arcs : ℕ} (result : SteinerSeedFieldLists width vertices arcs) :
    List PreparedSeedSymbol :=
  let (early,hubs,thin,tail) := result
  (preparedSeedEarlyPayload early).map Sum.inr ++ preparedSeedDivider ::
    ((preparedSeedIndexPayload hubs).map Sum.inr ++ preparedSeedHubDivider ::
      ((preparedSeedIndexPayload thin ++ Sum.inl true::tail.map preparedSeedInnerBit).map Sum.inr))

/-- Exact fields from the source decoder's list presentation. The empty
word denotes exhaustion in any of the three fields. -/
def steinerPreparedSeedDecoderAnswer (input : SteinerPreparedSeedInput) : List PreparedSeedSymbol :=
  ((decodeSteinerSeedFieldLists input.width input.earlyCount input.vertexCount input.hubCount input.arcCount input.tape).map
    encodeSteinerPreparedSeedFields).getD []

private def preparedSeedTapes (live hubs arcs rows : List PreparedSeedSymbol) : Fin 12 → List PreparedSeedSymbol :=
  ![live,[],[],[],[],[],[],[],[],hubs,arcs,rows]
private def preparedSeedCfg (label : Option PreparedSeedLabel) (live hubs arcs rows : List PreparedSeedSymbol) :
    steinerPreparedSeedDecoderMachine.Cfg :=
  ⟨label,preparedSeedInitial,preparedSeedTapes live hubs arcs rows⟩

private abbrev PreparedSeedRun (a b : steinerPreparedSeedDecoderMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerPreparedSeedDecoderMachine.step a (some b) time

private def preparedSeedOne {a b : steinerPreparedSeedDecoderMachine.Cfg}
    (step : steinerPreparedSeedDecoderMachine.step a = some b) : PreparedSeedRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def preparedSeedThen {a b c : steinerPreparedSeedDecoderMachine.Cfg} {x y : ℕ}
    (first : PreparedSeedRun a b x) (second : PreparedSeedRun b c y) : PreparedSeedRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def preparedSeedRelax {a b : steinerPreparedSeedDecoderMachine.Cfg} {x y : ℕ}
    (run : PreparedSeedRun a b x) (bound : x ≤ y) : PreparedSeedRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem preparedSeedUpdate0 (live hubs arcs rows new : List PreparedSeedSymbol) :
    Function.update (preparedSeedTapes live hubs arcs rows) 0 new = preparedSeedTapes new hubs arcs rows := by
  funext i
  fin_cases i <;> simp [preparedSeedTapes,Function.update]

private theorem preparedSeedUpdate9 (live hubs arcs rows new : List PreparedSeedSymbol) :
    Function.update (preparedSeedTapes live hubs arcs rows) 9 new = preparedSeedTapes live new arcs rows := by
  funext i
  fin_cases i <;> simp [preparedSeedTapes,Function.update]

private theorem preparedSeedUpdate10 (live hubs arcs rows new : List PreparedSeedSymbol) :
    Function.update (preparedSeedTapes live hubs arcs rows) 10 new = preparedSeedTapes live hubs new rows := by
  funext i
  fin_cases i <;> simp [preparedSeedTapes,Function.update]

private theorem preparedSeedUpdate11 (live hubs arcs rows new : List PreparedSeedSymbol) :
    Function.update (preparedSeedTapes live hubs arcs rows) 11 new = preparedSeedTapes live hubs arcs new := by
  funext i
  fin_cases i <;> simp [preparedSeedTapes,Function.update]

private def preparedSeedScan
    (marker : PreparedSeedSymbol) (entry exit : List PreparedSeedSymbol → List PreparedSeedSymbol → steinerPreparedSeedDecoderMachine.Cfg)
    (tick : ∀ symbol src dst, symbol ≠ marker →
      steinerPreparedSeedDecoderMachine.step (entry (symbol::src) dst) = some (entry src (symbol::dst)))
    (last : ∀ src dst, steinerPreparedSeedDecoderMachine.step (entry (marker::src) dst) = some (exit src dst))
    (src suffix dst : List PreparedSeedSymbol) (clean : marker ∉ src) :
    PreparedSeedRun (entry (src++marker::suffix) dst) (exit suffix (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact preparedSeedOne (last suffix dst)
  | cons symbol src ih =>
    have absences : symbol ≠ marker ∧ marker ∉ src := by simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using clean
    have one := preparedSeedOne (tick symbol (src++marker::suffix) dst absences.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_assoc,Nat.add_left_comm] using preparedSeedThen one (ih (symbol::dst) absences.2)

private theorem preparedSeedFrameSeparated (header : List SteinerSeedWordsSymbol) :
    preparedSeedDivider ∉ header.map Sum.inr := by
  simp [preparedSeedDivider]

private def preparedSeedArchiveHubs (header : List SteinerSeedWordsSymbol) (after : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .hubHeader) ((header.map Sum.inr)++preparedSeedDivider::after) [] [] [])
      (preparedSeedCfg (some .arcHeader) after (header.map Sum.inr).reverse [] []) (header.length+1) := by
  have run := preparedSeedScan preparedSeedDivider
    (fun src dst => preparedSeedCfg (some .hubHeader) src dst [] [])
    (fun src dst => preparedSeedCfg (some .arcHeader) src dst [] []) ?_ ?_
    (header.map Sum.inr) after [] (preparedSeedFrameSeparated header)
  · simpa only [List.length_map,List.append_nil] using run
  · intro tag src dst ne
    have yes : decide (some tag ≠ some preparedSeedDivider) = true :=
      decide_eq_true_eq.mpr (fun eq => ne (Option.some.inj eq))
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedFrame,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate9]
    change some (bif decide (some tag ≠ some preparedSeedDivider) then _ else _) = _
    rw [yes]
    rfl
  · intro src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedFrame,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0]
    rfl

private def preparedSeedArchiveArcs (header : List SteinerSeedWordsSymbol) (after hubs : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .arcHeader) ((header.map Sum.inr)++preparedSeedDivider::after) hubs [] [])
      (preparedSeedCfg (some preparedSeedEarlyStart) after hubs (header.map Sum.inr).reverse []) (header.length+1) := by
  have run := preparedSeedScan preparedSeedDivider
    (fun src dst => preparedSeedCfg (some .arcHeader) src hubs dst [])
    (fun src dst => preparedSeedCfg (some preparedSeedEarlyStart) src hubs dst []) ?_ ?_
    (header.map Sum.inr) after [] (preparedSeedFrameSeparated header)
  · simpa only [List.length_map,List.append_nil] using run
  · intro tag src dst ne
    have yes : decide (some tag ≠ some preparedSeedDivider) = true :=
      decide_eq_true_eq.mpr (fun eq => ne (Option.some.inj eq))
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedFrame,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate10]
    change some (bif decide (some tag ≠ some preparedSeedDivider) then _ else _) = _
    rw [yes]
    rfl
  · intro src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedFrame,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0]
    rfl

private def preparedSeedMove
    (entry : List PreparedSeedSymbol → List PreparedSeedSymbol → steinerPreparedSeedDecoderMachine.Cfg)
    (exit : List PreparedSeedSymbol → steinerPreparedSeedDecoderMachine.Cfg)
    (tick : ∀ symbol src dst, steinerPreparedSeedDecoderMachine.step (entry (symbol::src) dst) =
      some (entry src (symbol::dst)))
    (endStep : ∀ dst, steinerPreparedSeedDecoderMachine.step (entry [] dst) = some (exit dst))
    (src dst : List PreparedSeedSymbol) :
    PreparedSeedRun (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact preparedSeedOne (endStep dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      preparedSeedThen (preparedSeedOne (tick symbol src dst)) (ih (symbol::dst))

private def preparedSeedDrop
    (entry : List PreparedSeedSymbol → steinerPreparedSeedDecoderMachine.Cfg)
    (exit : steinerPreparedSeedDecoderMachine.Cfg)
    (tick : ∀ symbol src, steinerPreparedSeedDecoderMachine.step (entry (symbol::src)) = some (entry src))
    (endStep : steinerPreparedSeedDecoderMachine.step (entry []) = some exit) (src : List PreparedSeedSymbol) :
    PreparedSeedRun (entry src) exit (src.length+1) := by
  induction src with
  | nil => exact preparedSeedOne endStep
  | cons symbol src ih =>
    simpa only [List.length_cons,Nat.add_comm] using preparedSeedThen (preparedSeedOne (tick symbol src)) ih

private def preparedSeedFeedHubs (header : List SteinerSeedWordsSymbol) (bits arcs rows : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .feedHubs) bits (header.map Sum.inr).reverse arcs rows)
      (preparedSeedCfg (some (preparedSeedBatchStart false)) ((header.map Sum.inr)++bits) [] arcs rows) (header.length+1) := by
  have move := preparedSeedMove (fun src dst => preparedSeedCfg (some .feedHubs) dst src arcs rows)
    (fun dst => preparedSeedCfg (some (preparedSeedBatchStart false)) dst [] arcs rows) ?_ ?_ (header.map Sum.inr).reverse bits
  · simpa only [List.length_reverse,List.length_map,List.reverse_reverse] using move
  · intro symbol src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate9,preparedSeedUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate9]
    rfl

private def preparedSeedFeedArcs (header : List SteinerSeedWordsSymbol) (bits rows : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .feedArcs) bits [] (header.map Sum.inr).reverse rows)
      (preparedSeedCfg (some (preparedSeedBatchStart true)) ((header.map Sum.inr)++bits) [] [] rows) (header.length+1) := by
  have move := preparedSeedMove (fun src dst => preparedSeedCfg (some .feedArcs) dst [] src rows)
    (fun dst => preparedSeedCfg (some (preparedSeedBatchStart true)) dst [] [] rows) ?_ ?_ (header.map Sum.inr).reverse bits
  · simpa only [List.length_reverse,List.length_map,List.reverse_reverse] using move
  · intro symbol src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate10,preparedSeedUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate10]
    rfl

private theorem preparedSeedMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 12)
    (active : Fin k → List PreparedSeedSymbol) (word hubs arcs rows : List PreparedSeedSymbol)
    (first : Fin k) (one : slot first = (0 : Fin 12))
    (shape : ∀ i, active i = preparedSeedTapes word hubs arcs rows (slot i)) :
    StackIndexEmbedding.tapesAt slot active (preparedSeedTapes [] hubs arcs rows) = preparedSeedTapes word hubs arcs rows := by
  funext j
  by_cases used : ∃ i, slot i = j
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    exact shape i
  · have outside : ∀ i, slot i ≠ j := fun i eq => used ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have ne : j ≠ 0 := fun same => outside first (one.trans same.symm)
    have field := congrFun (preparedSeedUpdate0 [] hubs arcs rows word) j
    rw [Function.update_of_ne ne] at field
    exact field

private noncomputable def preparedSeedMountEarly (hubs arcs : List PreparedSeedSymbol) (c : PreparedSeedEarly.Cfg) :
    steinerPreparedSeedDecoderMachine.Cfg :=
  StackIndexEmbedding.configuration preparedSeedEarlySlots (preparedSeedTapes [] hubs arcs [])
    (preparedSeedEarlyTag.returningConfiguration .collectEarly c)

private theorem preparedSeedEarlyStep (hubs arcs : List PreparedSeedSymbol) {a b : PreparedSeedEarly.Cfg}
    (move : PreparedSeedEarly.step a = some b) :
    steinerPreparedSeedDecoderMachine.step (preparedSeedMountEarly hubs arcs a) = some (preparedSeedMountEarly hubs arcs b) := by
  have tagged := preparedSeedEarlyTag.step_embedded_return .collectEarly (base := PreparedSeedEarly.m)
    (host := preparedSeedEarlyCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on preparedSeedEarlySlots (base := preparedSeedEarlyCode)
    (preparedSeedTapes [] hubs arcs []) (preparedSeedEarlyTag.returningConfiguration .collectEarly a)
  rw [tagged] at embedded
  cases a with
  | mk label reg tapes =>
    cases label with
    | none => contradiction
    | some _ => exact embedded

private theorem preparedSeedEarlyTapes (hubs arcs : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol)
    (c : PreparedSeedEarly.Cfg) (shape : c.stk = ![word,[],[],[],[]]) :
    (preparedSeedMountEarly hubs arcs c).stk = preparedSeedTapes (word.map Sum.inr) hubs arcs [] := by
  apply preparedSeedMountedTapes preparedSeedEarlySlots _ _ _ _ _ 0 rfl
  intro i
  change (c.stk i).map Sum.inr = preparedSeedTapes _ _ _ _ _
  rw [shape]
  fin_cases i <;> rfl

private theorem preparedSeedEarlyInit (hubs arcs : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol) :
    preparedSeedMountEarly hubs arcs (initList PreparedSeedEarly word) =
      preparedSeedCfg (some preparedSeedEarlyStart) (word.map Sum.inr) hubs arcs [] := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨some preparedSeedEarlyStart,preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  exact preparedSeedEarlyTapes hubs arcs word _ (by funext i; fin_cases i <;> rfl)

private theorem preparedSeedEarlyHalt (hubs arcs : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol) :
    preparedSeedMountEarly hubs arcs (haltList PreparedSeedEarly word) =
      preparedSeedCfg (some .collectEarly) (word.map Sum.inr) hubs arcs [] := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨some .collectEarly,preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  exact preparedSeedEarlyTapes hubs arcs word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def preparedSeedMountBatch (arc : Bool) (arcHeader rows : List PreparedSeedSymbol) (c : PreparedSeedBatch.Cfg) :
    steinerPreparedSeedDecoderMachine.Cfg :=
  StackIndexEmbedding.configuration preparedSeedBatchSlots (preparedSeedTapes [] [] arcHeader rows)
    ((preparedSeedBatchTag arc).returningConfiguration (preparedSeedBatchReturn arc) c)

private theorem preparedSeedBatchStep (arc : Bool) (arcHeader rows : List PreparedSeedSymbol) {a b : PreparedSeedBatch.Cfg}
    (move : PreparedSeedBatch.step a = some b) :
    steinerPreparedSeedDecoderMachine.step (preparedSeedMountBatch arc arcHeader rows a) =
      some (preparedSeedMountBatch arc arcHeader rows b) := by
  have tagged := (preparedSeedBatchTag arc).step_embedded_return (preparedSeedBatchReturn arc) (base := PreparedSeedBatch.m)
    (host := preparedSeedBatchCode arc) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on preparedSeedBatchSlots (base := preparedSeedBatchCode arc)
    (preparedSeedTapes [] [] arcHeader rows) ((preparedSeedBatchTag arc).returningConfiguration (preparedSeedBatchReturn arc) a)
  rw [tagged] at embedded
  rcases a with ⟨label,reg,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem preparedSeedBatchTapes (arc : Bool) (arcHeader rows : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol)
    (c : PreparedSeedBatch.Cfg) (shape : c.stk = ![word,[],[],[],[],[],[],[],[]]) :
    (preparedSeedMountBatch arc arcHeader rows c).stk = preparedSeedTapes (word.map Sum.inr) [] arcHeader rows := by
  apply preparedSeedMountedTapes preparedSeedBatchSlots _ _ _ _ _ 0 rfl
  intro i
  change (c.stk i).map Sum.inr = preparedSeedTapes _ _ _ _ _
  rw [shape]
  fin_cases i <;> rfl

private theorem preparedSeedBatchInit (arc : Bool) (arcHeader rows : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol) :
    preparedSeedMountBatch arc arcHeader rows (initList PreparedSeedBatch word) =
      preparedSeedCfg (some (preparedSeedBatchStart arc)) (word.map Sum.inr) [] arcHeader rows := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨some (preparedSeedBatchStart arc),preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  exact preparedSeedBatchTapes arc arcHeader rows word _ (by funext i; fin_cases i <;> rfl)

private theorem preparedSeedBatchHalt (arc : Bool) (arcHeader rows : List PreparedSeedSymbol) (word : List SteinerSeedWordsSymbol) :
    preparedSeedMountBatch arc arcHeader rows (haltList PreparedSeedBatch word) =
      preparedSeedCfg (some (preparedSeedBatchReturn arc)) (word.map Sum.inr) [] arcHeader rows := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨some (preparedSeedBatchReturn arc),preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  exact preparedSeedBatchTapes arc arcHeader rows word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def preparedSeedLift {C : Type} {base : C → Option C}
    (mount : C → steinerPreparedSeedDecoderMachine.Cfg)
    (simulate : ∀ {a b : C}, base a = some b → steinerPreparedSeedDecoderMachine.step (mount a) = some (mount b))
    {a b : C} {entry exit : steinerPreparedSeedDecoderMachine.Cfg} {time : ℕ}
    (initial : mount a = entry) (terminal : mount b = exit)
    (run : EvalsToInTime base a (some b) time) : PreparedSeedRun entry exit time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private def preparedEarlyTime (X : ℕ) := 3*X^2+5*X+10
private def preparedBatchTime (X : ℕ) := 16*X^2+34*X+5

private noncomputable def preparedSeedEarlyRun (request : ℕ × ℕ × List Bool) (hubs arcs : List PreparedSeedSymbol) :
    let frame := encodeSteinerFixedSeedWords request
    let result := steinerFixedSeedWordsAnswer request
    PreparedSeedRun (preparedSeedCfg (some preparedSeedEarlyStart) (frame.map Sum.inr) hubs arcs [])
      (preparedSeedCfg (some .collectEarly) (result.map Sum.inr) hubs arcs []) (preparedEarlyTime frame.length) := by
  let frame := encodeSteinerFixedSeedWords request
  let result := steinerFixedSeedWordsAnswer request
  have child : EvalsToInTime PreparedSeedEarly.step (initList PreparedSeedEarly frame) (some (haltList PreparedSeedEarly result))
      (preparedEarlyTime frame.length) := by
    simpa only [steinerFixedSeedWordsMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,preparedEarlyTime,TM2OutputsInTime,Option.map_some,frame,result] using
      steinerFixedSeedWordsMachine_polytime.outputsFun request
  exact preparedSeedLift (base := PreparedSeedEarly.step) (preparedSeedMountEarly hubs arcs) (fun step => preparedSeedEarlyStep hubs arcs step)
    (preparedSeedEarlyInit hubs arcs frame) (preparedSeedEarlyHalt hubs arcs result) child

private noncomputable def preparedSeedBatchRun (arc : Bool) (request : ℕ × ℕ × List Bool) (arcHeader rows : List PreparedSeedSymbol) :
    let frame := encodeSteinerSeedIndexBatch request
    let result := steinerSeedIndexBatchAnswer request
    PreparedSeedRun (preparedSeedCfg (some (preparedSeedBatchStart arc)) (frame.map Sum.inr) [] arcHeader rows)
      (preparedSeedCfg (some (preparedSeedBatchReturn arc)) (result.map Sum.inr) [] arcHeader rows) (preparedBatchTime frame.length) := by
  let frame := encodeSteinerSeedIndexBatch request
  let result := steinerSeedIndexBatchAnswer request
  have child : EvalsToInTime PreparedSeedBatch.step (initList PreparedSeedBatch frame) (some (haltList PreparedSeedBatch result))
      (preparedBatchTime frame.length) := steinerSeedIndexBatchMachine_run request
  exact preparedSeedLift (base := PreparedSeedBatch.step) (preparedSeedMountBatch arc arcHeader rows)
    (fun step => preparedSeedBatchStep arc arcHeader rows step) (preparedSeedBatchInit arc arcHeader rows frame)
    (preparedSeedBatchHalt arc arcHeader rows result) child

private theorem preparedSeedEarlySeparated {w : ℕ} (words : List (Fin (2^w))) :
    preparedSeedEarlyEnd ∉ (preparedSeedEarlyPayload words).map Sum.inr := by
  simp [preparedSeedEarlyEnd,preparedSeedEarlyPayload,preparedSeedInnerBit,preparedSeedInnerField,List.mem_flatMap]

private theorem preparedSeedIndexRowSeparated {N : ℕ} (row : Fin N × ℕ) :
    (Sum.inl true : SteinerSeedWordsSymbol) ∉ encodeSteinerSeedIndexRow row := by
  let word : Fin (uniformProposalWidth N) → Bool := (uniformBitsEquiv (uniformProposalWidth N)).symm
    ⟨row.1.val,row.1.isLt.trans_le (uniformProposalSize_bounds (Nat.zero_lt_of_lt row.1.isLt)).1⟩
  change (Sum.inl true : SteinerSeedWordsSymbol) ∉
    (((List.ofFn word).map preparedSeedInnerBit ++ preparedSeedInnerField :: List.replicate row.2 preparedSeedInnerField) ++ [Sum.inl false])
  simp [preparedSeedInnerBit,preparedSeedInnerField,List.mem_replicate]

private theorem preparedSeedBatchSeparated {N : ℕ} (values : List (Fin N × ℕ)) :
    preparedSeedBatchEnd ∉ (preparedSeedIndexPayload values).map Sum.inr := by
  simp only [preparedSeedBatchEnd,preparedSeedIndexPayload,List.mem_map,List.mem_flatMap,Sum.inr.injEq,not_exists]
  intro x ⟨member,eq⟩
  obtain ⟨row,_,inside⟩ := member
  subst x
  exact preparedSeedIndexRowSeparated row inside

private def preparedSeedCollectEarlyRows {w : ℕ} (words : List (Fin (2^w))) (rest hubs arcs : List PreparedSeedSymbol) :
    let payload := (preparedSeedEarlyPayload words).map Sum.inr
    PreparedSeedRun (preparedSeedCfg (some .collectEarly) (payload++preparedSeedEarlyEnd::rest) hubs arcs [])
      (preparedSeedCfg (some .feedHubs) rest hubs arcs (preparedSeedDivider::payload.reverse)) (payload.length+1) := by
  dsimp only
  have run := preparedSeedScan preparedSeedEarlyEnd (fun src dst => preparedSeedCfg (some .collectEarly) src hubs arcs dst)
    (fun src dst => preparedSeedCfg (some .feedHubs) src hubs arcs (preparedSeedDivider::dst))
    ?_ ?_ ((preparedSeedEarlyPayload words).map Sum.inr) rest [] (preparedSeedEarlySeparated words)
  · simpa only [List.append_nil] using run
  · intro tag src dst ne
    have no : decide (some tag = some preparedSeedEarlyEnd) = false := by simp [ne]
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate11]
    change some (bif decide (some tag = some preparedSeedEarlyEnd) then _ else _) = _
    rw [no]
    rfl
  · intro src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate11]
    rfl

private def preparedSeedCollectHubRows {N : ℕ} (values : List (Fin N × ℕ)) (rest arcs rows : List PreparedSeedSymbol) :
    let payload := (preparedSeedIndexPayload values).map Sum.inr
    PreparedSeedRun (preparedSeedCfg (some .collectHubs) (payload++preparedSeedBatchEnd::rest) [] arcs rows)
      (preparedSeedCfg (some .feedArcs) rest [] arcs (preparedSeedHubDivider::(payload.reverse++rows))) (payload.length+1) := by
  dsimp only
  refine preparedSeedScan preparedSeedBatchEnd (fun src dst => preparedSeedCfg (some .collectHubs) src [] arcs dst)
    (fun src dst => preparedSeedCfg (some .feedArcs) src [] arcs (preparedSeedHubDivider::dst))
    ?_ ?_ ((preparedSeedIndexPayload values).map Sum.inr) rest rows (preparedSeedBatchSeparated values)
  · intro tag src dst ne
    have no : decide (some tag = some preparedSeedBatchEnd) = false := by simp [ne]
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate11]
    change some (bif decide (some tag = some preparedSeedBatchEnd) then _ else _) = _
    rw [no]
    rfl
  · intro src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0,preparedSeedUpdate11]
    rfl

private def preparedSeedFinish (result rows : List PreparedSeedSymbol) (nonempty : result ≠ []) :
    PreparedSeedRun (preparedSeedCfg (some .finishArcs) result [] [] rows)
      (preparedSeedCfg none (rows.reverse++result) [] [] []) (rows.length+2) := by
  have begin : steinerPreparedSeedDecoderMachine.step (preparedSeedCfg (some .finishArcs) result [] [] rows) =
      some (preparedSeedCfg (some .returnRows) result [] [] rows) := by
    cases result
    · contradiction
    · rfl
  have restore := preparedSeedMove (fun src dst => preparedSeedCfg (some .returnRows) dst [] [] src)
    (fun dst => preparedSeedCfg none dst [] [] []) ?_ ?_ rows result
  · exact preparedSeedRelax (preparedSeedThen (preparedSeedOne begin) restore) (by omega)
  · intro symbol src dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate11,preparedSeedUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCopy,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedStop,preparedSeedUpdate11]
    rfl

private def preparedSeedReject (hubs arcs rows : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .rejectHubs) [] hubs arcs rows)
      (preparedSeedCfg none [] [] [] []) (hubs.length+arcs.length+rows.length+3) := by
  have dropHubs : PreparedSeedRun (preparedSeedCfg (some .rejectHubs) [] hubs arcs rows)
      (preparedSeedCfg (some .rejectArcs) [] [] arcs rows) (hubs.length+1) := by
    refine preparedSeedDrop (fun src => preparedSeedCfg (some .rejectHubs) [] src arcs rows) _ ?_ ?_ hubs
    · intro symbol rest
      simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedUpdate9]
      rfl
    · simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedUpdate9]
      rfl
  have dropArcs : PreparedSeedRun (preparedSeedCfg (some .rejectArcs) [] [] arcs rows)
      (preparedSeedCfg (some .rejectRows) [] [] [] rows) (arcs.length+1) := by
    refine preparedSeedDrop (fun src => preparedSeedCfg (some .rejectArcs) [] [] src rows) _ ?_ ?_ arcs
    · intro symbol rest
      simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedUpdate10]
      rfl
    · simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedUpdate10]
      rfl
  have dropRows : PreparedSeedRun (preparedSeedCfg (some .rejectRows) [] [] [] rows)
      (preparedSeedCfg none [] [] [] []) (rows.length+1) := by
    refine preparedSeedDrop (fun src => preparedSeedCfg (some .rejectRows) [] [] [] src) _ ?_ ?_ rows
    · intro symbol rest
      simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedStop,preparedSeedUpdate11]
      rfl
    · simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
        preparedSeedErase,preparedSeedPop,preparedSeedObserve,preparedSeedNext,preparedSeedStop,preparedSeedUpdate11]
      rfl
  exact preparedSeedRelax (preparedSeedThen (preparedSeedThen dropHubs dropArcs) dropRows) (by omega)

private def preparedSeedRejectEarly (hubs arcs : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .collectEarly) [] hubs arcs [])
      (preparedSeedCfg none [] [] [] []) (hubs.length+arcs.length+4) := by
  have fail : steinerPreparedSeedDecoderMachine.step (preparedSeedCfg (some .collectEarly) [] hubs arcs []) =
      some (preparedSeedCfg (some .rejectHubs) [] hubs arcs []) := by
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0]
    rfl
  exact preparedSeedRelax (preparedSeedThen (preparedSeedOne fail) (preparedSeedReject hubs arcs [])) (by simp; omega)

private def preparedSeedRejectHubs (arcs rows : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .collectHubs) [] [] arcs rows)
      (preparedSeedCfg none [] [] [] []) (arcs.length+rows.length+4) := by
  have fail : steinerPreparedSeedDecoderMachine.step (preparedSeedCfg (some .collectHubs) [] [] arcs rows) =
      some (preparedSeedCfg (some .rejectHubs) [] [] arcs rows) := by
    simp only [FinTM2.step,steinerPreparedSeedDecoderMachine,preparedSeedCfg,TM2.step,TM2.stepAux,preparedSeedProgram,
      preparedSeedCollect,preparedSeedPop,preparedSeedObserve,preparedSeedKeep,preparedSeedNext,preparedSeedUpdate0]
    rfl
  exact preparedSeedRelax (preparedSeedThen (preparedSeedOne fail) (preparedSeedReject [] arcs rows)) (by simp; omega)

private def preparedSeedRejectArcs (rows : List PreparedSeedSymbol) :
    PreparedSeedRun (preparedSeedCfg (some .finishArcs) [] [] [] rows)
      (preparedSeedCfg none [] [] [] []) (rows.length+4) := by
  have fail : steinerPreparedSeedDecoderMachine.step (preparedSeedCfg (some .finishArcs) [] [] [] rows) =
      some (preparedSeedCfg (some .rejectHubs) [] [] [] rows) := rfl
  exact preparedSeedRelax (preparedSeedThen (preparedSeedOne fail) (preparedSeedReject [] [] rows)) (by simp; omega)

private theorem preparedEarlyFrameLength (count width : ℕ) (bits : List Bool) :
    (encodeSteinerFixedSeedWords (count,width,bits)).length = count+width+bits.length+2 := by
  change (List.replicate count (Sum.inr none : SteinerSeedWordsSymbol) ++ Sum.inl true ::
    (List.replicate width (Sum.inr none : SteinerSeedWordsSymbol) ++ Sum.inl true :: bits.map preparedSeedInnerBit)).length = _
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_map]
  omega

private theorem preparedBatchFrameLength (count N : ℕ) (bits : List Bool) :
    (encodeSteinerSeedIndexBatch (count,N,bits)).length = count+N+bits.length+2 := by
  change (List.replicate count (Sum.inl true : SteinerSeedWordsSymbol) ++ Sum.inr none ::
    (List.replicate N (Sum.inl true : SteinerSeedWordsSymbol) ++ Sum.inr none :: bits.map preparedSeedInnerBit)).length = _
  simp only [List.length_append,List.length_replicate,List.length_cons,List.length_map]
  omega

private theorem preparedBatchFrameAppend (count N : ℕ) (bits : List Bool) :
    (encodeSteinerSeedIndexBatch (count,N,bits)).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) =
      (encodeSteinerSeedIndexBatch (count,N,[])).map Sum.inr ++ (bits.map preparedSeedInnerBit).map Sum.inr := by
  simp only [encodeSteinerSeedIndexBatch,List.map_nil,List.map_append,List.map_cons,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem preparedEarlyRead_eq {count width : ℕ} {bits rest : List Bool} {words : List (Fin (2^width))}
    (read : consumeSteinerSeedWords width count bits = some (words,rest)) :
    (steinerFixedSeedWordsAnswer (count,width,bits)).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) =
      (preparedSeedEarlyPayload words).map Sum.inr ++ preparedSeedEarlyEnd :: (rest.map preparedSeedInnerBit).map Sum.inr := by
  simp only [steinerFixedSeedWordsAnswer,read,Option.map_some,Option.getD_some,encodeSteinerSeedWordRows,
    List.map_append,List.map_cons]
  rfl

private theorem preparedBatchRead_eq {count N : ℕ} {bits rest : List Bool} {values : List (Fin N × ℕ)}
    (read : consumeSteinerSeedIndices N count bits = some (values,rest)) :
    (steinerSeedIndexBatchAnswer (count,N,bits)).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) =
      (preparedSeedIndexPayload values).map Sum.inr ++ preparedSeedBatchEnd :: (rest.map preparedSeedInnerBit).map Sum.inr := by
  simp only [steinerSeedIndexBatchAnswer,read,Option.map_some,Option.getD_some,List.map_append,List.map_cons]
  rfl

private theorem preparedEarlyRead_sizes {width count : ℕ} {bits rest : List Bool} {words : List (Fin (2^width))}
    (read : consumeSteinerSeedWords width count bits = some (words,rest)) :
    words.length = count ∧ rest.length+width*count = bits.length := by
  induction count generalizing bits rest words with
  | zero =>
    simp only [consumeSteinerSeedWords,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    simp
  | succ count ih =>
    cases first : consumeFairWord width bits with
    | none => simp [consumeSteinerSeedWords,first] at read
    | some value =>
      rcases value with ⟨word,tail⟩
      simp only [consumeSteinerSeedWords,first,Option.bind_some,Option.map_eq_some_iff] at read
      obtain ⟨⟨words,suffix⟩,next,eq⟩ := read
      cases eq
      have here := (consumeFairWord_suffix first).1
      obtain ⟨number,there⟩ := ih next
      change suffix.length+width*count = tail.length at there
      refine ⟨by simp [number],?_⟩
      change suffix.length+width*(count+1) = bits.length
      rw [Nat.mul_succ]
      omega

private theorem preparedEarlyPayloadLength {w : ℕ} (words : List (Fin (2^w))) :
    (preparedSeedEarlyPayload words).length = words.length*(w+1) := by
  induction words with
  | nil => simp [preparedSeedEarlyPayload]
  | cons word words ih =>
    simp only [preparedSeedEarlyPayload,List.flatMap_cons,List.length_append,List.length_map,List.length_ofFn,
      List.length_nil,List.length_cons,Nat.succ_mul]
    change w+1+(preparedSeedEarlyPayload words).length = words.length*(w+1)+(w+1)
    rw [ih,Nat.add_comm]

private theorem preparedEarlyPayloadBound {width count : ℕ} {bits rest : List Bool} {words : List (Fin (2^width))}
    (read : consumeSteinerSeedWords width count bits = some (words,rest)) :
    (preparedSeedEarlyPayload words).length ≤ bits.length+count := by
  obtain ⟨count_eq,len⟩ := preparedEarlyRead_sizes read
  rw [preparedEarlyPayloadLength,count_eq,Nat.mul_add,Nat.mul_one,Nat.mul_comm count width]
  omega

private theorem preparedIndexRowCost {N : ℕ} {bits rest : List Bool} {row : Fin N × ℕ}
    (read : consumeFairIndex N bits = some (row,rest)) :
    (encodeSteinerSeedIndexRow row).length+rest.length ≤ bits.length+2 := by
  rcases row with ⟨index,k⟩
  let word : Fin (uniformProposalWidth N) → Bool := (uniformBitsEquiv (uniformProposalWidth N)).symm
    ⟨index.val,index.isLt.trans_le (uniformProposalSize_bounds (Nat.zero_lt_of_lt index.isLt)).1⟩
  change (((List.ofFn word).map preparedSeedInnerBit ++ preparedSeedInnerField :: List.replicate k preparedSeedInnerField) ++
    [Sum.inl false]).length+rest.length ≤ bits.length+2
  simp only [List.length_append,List.length_map,List.length_ofFn,List.length_cons,List.length_replicate,List.length_nil]
  have length := (consumeFairIndex_suffix read).1
  by_cases width : 0 < uniformProposalWidth N
  · have rej := Nat.mul_le_mul_right k (show 1 ≤ uniformProposalWidth N by omega)
    rw [Nat.one_mul] at rej
    rw [Nat.mul_succ] at length
    omega
  · have positive : 0 < N := Nat.zero_lt_of_lt index.isLt
    rw [consumeFairIndex,dite_eq_right width,dite_eq_left positive] at read
    have amount := congrArg (fun pair : (Fin N × ℕ) × List Bool => pair.1.2) (Option.some.inj read)
    change 0 = k at amount
    omega

private theorem preparedIndexPayloadBound {N count : ℕ} {bits rest : List Bool} {rows : List (Fin N × ℕ)}
    (read : consumeSteinerSeedIndices N count bits = some (rows,rest)) :
    (preparedSeedIndexPayload rows).length+rest.length ≤ bits.length+2*count := by
  induction count generalizing bits rest rows with
  | zero =>
    simp only [consumeSteinerSeedIndices,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    simp [preparedSeedIndexPayload]
  | succ count ih =>
    cases first : consumeFairIndex N bits with
    | none => simp [consumeSteinerSeedIndices,first] at read
    | some picked =>
      rcases picked with ⟨row,tail⟩
      simp only [consumeSteinerSeedIndices,first,Option.bind_some,Option.map_eq_some_iff] at read
      obtain ⟨⟨values,suffix⟩,later,eq⟩ := read
      cases eq
      have here := preparedIndexRowCost first
      have there := ih later
      change ((encodeSteinerSeedIndexRow row)++preparedSeedIndexPayload values).length+suffix.length ≤ bits.length+2*(count+1)
      rw [List.length_append]
      omega

private theorem preparedEarlyTime_mono : Monotone preparedEarlyTime := by
  intro a b bound
  unfold preparedEarlyTime
  gcongr

private theorem preparedBatchTime_mono : Monotone preparedBatchTime := by
  intro a b bound
  unfold preparedBatchTime
  gcongr

/-- Combined transition bound in the framed decoder input length. -/
def steinerPreparedSeedDecoderTime (X : ℕ) : ℕ := preparedEarlyTime X+2*preparedBatchTime X+12*X+20

private theorem preparedSeedTime_eq (X : ℕ) :
    steinerPreparedSeedDecoderTime X = 35*X^2+85*X+40 := by
  unfold steinerPreparedSeedDecoderTime preparedEarlyTime preparedBatchTime
  ring

private theorem preparedSeedInit (word : List PreparedSeedSymbol) :
    initList steinerPreparedSeedDecoderMachine word = preparedSeedCfg (some .hubHeader) word [] [] [] := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨some .hubHeader,preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem preparedSeedHalt (word : List PreparedSeedSymbol) :
    haltList steinerPreparedSeedDecoderMachine word = preparedSeedCfg none word [] [] [] := by
  apply congrArg (fun stk : Fin 12 → List PreparedSeedSymbol =>
    (⟨none,preparedSeedInitial,stk⟩ : steinerPreparedSeedDecoderMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The exact native composition returns all three ordered fields or
the exhaustion word. The bound includes all framing and cleanup. -/
noncomputable def steinerPreparedSeedDecoderMachine_run (input : SteinerPreparedSeedInput) :
    let word := encodeSteinerPreparedSeedDecoder input
    TM2OutputsInTime steinerPreparedSeedDecoderMachine word (some (steinerPreparedSeedDecoderAnswer input))
      (steinerPreparedSeedDecoderTime word.length) := by
  let h := preparedHubHeader input
  let a := preparedArcHeader input
  let e := preparedEarlyFrame input
  let word := encodeSteinerPreparedSeedDecoder input
  let X := word.length
  let hubArchive := (h.map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)).reverse
  let arcArchive := (a.map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)).reverse
  have hubSize : h.length = input.hubCount+input.vertexCount+2 := by
    simpa only [h,preparedHubHeader,List.length_nil,Nat.add_zero] using preparedBatchFrameLength input.hubCount input.vertexCount []
  have arcSize : a.length = input.arcCount+input.arcCount+2 := by
    simpa only [a,preparedArcHeader,List.length_nil,Nat.add_zero] using preparedBatchFrameLength input.arcCount input.arcCount []
  have earlySize : e.length = input.earlyCount+input.width+input.tape.length+2 := preparedEarlyFrameLength _ _ _
  have framed : X = h.length+a.length+e.length+2 := by
    simp only [X,word,encodeSteinerPreparedSeedDecoder,h,a,e,List.length_append,List.length_cons,List.length_map]
    omega
  have fitsEarly : e.length ≤ X := by omega
  have earlyTime := preparedEarlyTime_mono fitsEarly
  have archiveH := preparedSeedArchiveHubs h ((a.map Sum.inr)++preparedSeedDivider::(e.map Sum.inr))
  have archiveA := preparedSeedArchiveArcs a (e.map Sum.inr) hubArchive
  have archived := preparedSeedThen archiveH archiveA
  have earlyRun := preparedSeedEarlyRun (input.earlyCount,input.width,input.tape) hubArchive arcArchive
  have first := preparedSeedThen archived earlyRun
  change PreparedSeedRun (initList steinerPreparedSeedDecoderMachine word)
    (haltList steinerPreparedSeedDecoderMachine (steinerPreparedSeedDecoderAnswer input)) (steinerPreparedSeedDecoderTime X)
  rw [preparedSeedInit,preparedSeedHalt]
  unfold steinerPreparedSeedDecoderAnswer
  rw [decodeSteinerSeedFieldLists_machineReaders]
  cases firstRead : consumeSteinerSeedWords input.width input.earlyCount input.tape with
  | none =>
    simp only [Option.bind_none,Option.map_none,Option.getD_none]
    simp only [steinerFixedSeedWordsAnswer,firstRead,Option.map_none,Option.getD_none,List.map_nil] at first
    have abort := preparedSeedRejectEarly hubArchive arcArchive
    simp only [hubArchive,arcArchive,List.length_reverse,List.length_map] at abort
    have all := preparedSeedThen first abort
    refine preparedSeedRelax all ?_
    change h.length+1+(a.length+1)+preparedEarlyTime e.length+(h.length+a.length+4) ≤ steinerPreparedSeedDecoderTime X
    unfold steinerPreparedSeedDecoderTime
    omega
  | some firstFields =>
    rcases firstFields with ⟨earlyWords,afterEarly⟩
    simp only [Option.bind_some]
    rw [preparedEarlyRead_eq firstRead] at first
    let earlyTape := (afterEarly.map preparedSeedInnerBit).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)
    let earlyPayload := (preparedSeedEarlyPayload earlyWords).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)
    let savedEarly := preparedSeedDivider::earlyPayload.reverse
    have earlyTail : afterEarly.length ≤ input.tape.length := by
      have len := (preparedEarlyRead_sizes firstRead).2
      omega
    have earlyPayloadBound : earlyPayload.length ≤ X := by
      have charged := preparedEarlyPayloadBound firstRead
      change (preparedSeedEarlyPayload earlyWords).length ≤ input.tape.length+input.earlyCount at charged
      simp only [earlyPayload,List.length_map]
      omega
    have earlySavedLen : savedEarly.length = earlyPayload.length+1 := by
      simp only [savedEarly,List.length_cons,List.length_reverse]
    have collectEarly := preparedSeedCollectEarlyRows earlyWords earlyTape hubArchive arcArchive
    have frameHub := preparedSeedFeedHubs h earlyTape arcArchive savedEarly
    have readyHub : (h.map Sum.inr)++earlyTape =
        (encodeSteinerSeedIndexBatch (input.hubCount,input.vertexCount,afterEarly)).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) :=
      (preparedBatchFrameAppend input.hubCount input.vertexCount afterEarly).symm
    rw [readyHub] at frameHub
    let hubInput := encodeSteinerSeedIndexBatch (input.hubCount,input.vertexCount,afterEarly)
    have hubInputSize : hubInput.length ≤ X := by
      have exactSize := preparedBatchFrameLength input.hubCount input.vertexCount afterEarly
      change hubInput.length = input.hubCount+input.vertexCount+afterEarly.length+2 at exactSize
      omega
    have hubTime := preparedBatchTime_mono hubInputSize
    have hubRun := preparedSeedBatchRun false (input.hubCount,input.vertexCount,afterEarly) arcArchive savedEarly
    have second := preparedSeedThen (preparedSeedThen (preparedSeedThen first collectEarly) frameHub) hubRun
    cases secondRead : consumeSteinerSeedIndices input.vertexCount input.hubCount afterEarly with
    | none =>
      simp only [Option.bind_none,Option.map_none,Option.getD_none]
      simp only [steinerSeedIndexBatchAnswer,secondRead,Option.map_none,Option.getD_none,List.map_nil] at second
      have abort := preparedSeedRejectHubs arcArchive savedEarly
      simp only [arcArchive,List.length_reverse,List.length_map,earlySavedLen] at abort
      have all := preparedSeedThen second abort
      refine preparedSeedRelax all ?_
      change h.length+1+(a.length+1)+preparedEarlyTime e.length+(earlyPayload.length+1)+(h.length+1)+
        preparedBatchTime hubInput.length+(a.length+(earlyPayload.length+1)+4) ≤ steinerPreparedSeedDecoderTime X
      unfold steinerPreparedSeedDecoderTime
      omega
    | some hubFields =>
      rcases hubFields with ⟨hubValues,afterHubs⟩
      simp only [Option.bind_some]
      rw [preparedBatchRead_eq secondRead] at second
      let hubTape := (afterHubs.map preparedSeedInnerBit).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)
      let hubPayload := (preparedSeedIndexPayload hubValues).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)
      let saved := preparedSeedHubDivider::(hubPayload.reverse++savedEarly)
      have hubTail := (consumeSteinerSeedIndices_sizes secondRead).2
      have hubPayloadBound : hubPayload.length ≤ 2*X := by
        have charged := preparedIndexPayloadBound secondRead
        change (preparedSeedIndexPayload hubValues).length+afterHubs.length ≤ afterEarly.length+2*input.hubCount at charged
        simp only [hubPayload,List.length_map]
        omega
      have savedLen : saved.length = hubPayload.length+earlyPayload.length+2 := by
        simp only [saved,List.length_cons,List.length_append,List.length_reverse,earlySavedLen]
        omega
      have collectHub := preparedSeedCollectHubRows hubValues hubTape arcArchive savedEarly
      have frameArc := preparedSeedFeedArcs a hubTape saved
      have readyArc : (a.map Sum.inr)++hubTape =
          (encodeSteinerSeedIndexBatch (input.arcCount,input.arcCount,afterHubs)).map (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) :=
        (preparedBatchFrameAppend input.arcCount input.arcCount afterHubs).symm
      rw [readyArc] at frameArc
      let arcInput := encodeSteinerSeedIndexBatch (input.arcCount,input.arcCount,afterHubs)
      have arcInputSize : arcInput.length ≤ X := by
        have exactSize := preparedBatchFrameLength input.arcCount input.arcCount afterHubs
        change arcInput.length = input.arcCount+input.arcCount+afterHubs.length+2 at exactSize
        omega
      have arcTime := preparedBatchTime_mono arcInputSize
      have arcRun := preparedSeedBatchRun true (input.arcCount,input.arcCount,afterHubs) [] saved
      have third := preparedSeedThen (preparedSeedThen (preparedSeedThen second collectHub) frameArc) arcRun
      have allowed : h.length+1+(a.length+1)+preparedEarlyTime e.length+(earlyPayload.length+1)+(h.length+1)+
          preparedBatchTime hubInput.length+(hubPayload.length+1)+(a.length+1)+preparedBatchTime arcInput.length+
          (saved.length+4) ≤ steinerPreparedSeedDecoderTime X := by
        rw [savedLen]
        unfold steinerPreparedSeedDecoderTime
        omega
      cases thirdRead : consumeSteinerSeedIndices input.arcCount input.arcCount afterHubs with
      | none =>
        simp only [Option.map_none,Option.getD_none]
        simp only [steinerSeedIndexBatchAnswer,thirdRead,Option.map_none,Option.getD_none,List.map_nil] at third
        exact preparedSeedRelax (preparedSeedThen third (preparedSeedRejectArcs saved)) allowed
      | some arcFields =>
        rcases arcFields with ⟨arcValues,tail⟩
        simp only [Option.map_some,Option.getD_some]
        let arcOut := (steinerSeedIndexBatchAnswer (input.arcCount,input.arcCount,afterHubs)).map
          (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol)
        have arcOutEq := preparedBatchRead_eq thirdRead
        have nonempty : arcOut ≠ [] := by
          change (steinerSeedIndexBatchAnswer (input.arcCount,input.arcCount,afterHubs)).map
            (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) ≠ []
          rw [arcOutEq]
          intro empty
          have absent := congrArg List.length empty
          simp only [List.length_append,List.length_cons,List.length_nil] at absent
          omega
        have exactOutput : saved.reverse++arcOut = encodeSteinerPreparedSeedFields (earlyWords,hubValues,arcValues,tail) := by
          change saved.reverse++(steinerSeedIndexBatchAnswer (input.arcCount,input.arcCount,afterHubs)).map
            (Sum.inr : SteinerSeedWordsSymbol → PreparedSeedSymbol) = _
          rw [arcOutEq]
          simp only [saved,savedEarly,earlyPayload,hubPayload,encodeSteinerPreparedSeedFields,List.reverse_cons,
            List.reverse_append,List.reverse_reverse,List.append_assoc,List.cons_append,List.nil_append,
            List.map_append,List.map_cons]
          rfl
        have finish := preparedSeedFinish arcOut saved nonempty
        rw [exactOutput] at finish
        refine preparedSeedRelax (preparedSeedThen third finish) ?_
        change h.length+1+(a.length+1)+preparedEarlyTime e.length+(earlyPayload.length+1)+(h.length+1)+
          preparedBatchTime hubInput.length+(hubPayload.length+1)+(a.length+1)+preparedBatchTime arcInput.length+
          (saved.length+2) ≤ steinerPreparedSeedDecoderTime X
        exact (Nat.add_le_add_left (show saved.length+2 ≤ saved.length+4 by omega) _).trans allowed

/-- The three native readers and their framing have a quadratic
transition bound in the supplied unary dimensions and tape length. -/
noncomputable def steinerPreparedSeedDecoderMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerPreparedSeedDecoder id steinerPreparedSeedDecoderAnswer where
  tm := steinerPreparedSeedDecoderMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 35*Polynomial.X^2+Polynomial.C 85*Polynomial.X+Polynomial.C 40
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,preparedSeedTime_eq] using steinerPreparedSeedDecoderMachine_run request

/-- With the graph's actual decoder dimensions, the native output
format encodes the original source decoder's result on the same tape. -/
theorem steinerPreparedSeedDecoderAnswer_refines {V : Type*} [LinearOrder V] [Fintype V]
    (G : Arcs V) (height : ℕ)
    (coordinates : EarlySeedCoordinate G height ≃ Fin (Fintype.card (EarlySeedCoordinate G height)))
    (vertices : V ≃ Fin (Fintype.card V)) (arcs : G ≃ Fin G.card) (bits : List Bool) :
    let width := (forestScale G height).log2+1
    let input : SteinerPreparedSeedInput :=
      ⟨earlySeedCoordinateCountByWidth V height width,width,completeSteinerHubCount V,Fintype.card V,G.card,bits⟩
    steinerPreparedSeedDecoderAnswer input =
      ((decodeCompleteSteinerSeed G height coordinates vertices arcs bits).map
        (fun value => encodeSteinerPreparedSeedFields (completeSteinerSeedFieldLists G height coordinates vertices arcs value))).getD [] := by
  dsimp only
  unfold steinerPreparedSeedDecoderAnswer
  rw [earlySeedCoordinateCountByWidth_eq G height _ rfl,
    ← decodeCompleteSteinerSeed_fieldLists G height coordinates vertices arcs,Option.map_map]
  rfl


/-- Returned fields and the unread suffix occupy at most twice the
complete prepared frame length. -/
theorem steinerPreparedSeedDecoderAnswer_length_le (input : SteinerPreparedSeedInput) :
    (steinerPreparedSeedDecoderAnswer input).length ≤ 2*(encodeSteinerPreparedSeedDecoder input).length := by
  have framed : (encodeSteinerPreparedSeedDecoder input).length =
      input.hubCount+input.vertexCount+2*input.arcCount+input.earlyCount+input.width+input.tape.length+8 := by
    simp only [encodeSteinerPreparedSeedDecoder,preparedHubHeader,preparedArcHeader,preparedEarlyFrame,
      List.length_append,List.length_cons,List.length_map,preparedBatchFrameLength,preparedEarlyFrameLength,List.length_nil]
    omega
  unfold steinerPreparedSeedDecoderAnswer
  rw [decodeSteinerSeedFieldLists_machineReaders]
  cases first : consumeSteinerSeedWords input.width input.earlyCount input.tape with
  | none => simp
  | some values =>
    rcases values with ⟨early,rest⟩
    simp only [Option.bind_some]
    have ⟨number,earlyAdvance⟩ := preparedEarlyRead_sizes first
    have earlyLength : (preparedSeedEarlyPayload early).length+rest.length = input.tape.length+input.earlyCount := by
      rw [preparedEarlyPayloadLength,number,Nat.mul_add,Nat.mul_one,Nat.mul_comm input.earlyCount input.width]
      omega
    cases second : consumeSteinerSeedIndices input.vertexCount input.hubCount rest with
    | none => simp
    | some values =>
      rcases values with ⟨hubs,afterHubs⟩
      simp only [Option.bind_some]
      have hubLength := preparedIndexPayloadBound second
      cases third : consumeSteinerSeedIndices input.arcCount input.arcCount afterHubs with
      | none => simp
      | some values =>
        rcases values with ⟨arcs,tail⟩
        have arcLength := preparedIndexPayloadBound third
        simp only [Option.map_some,Option.getD_some,encodeSteinerPreparedSeedFields,List.length_append,
          List.length_cons,List.length_map]
        rw [framed]
        omega
end OnlineReachabilityPreservers
