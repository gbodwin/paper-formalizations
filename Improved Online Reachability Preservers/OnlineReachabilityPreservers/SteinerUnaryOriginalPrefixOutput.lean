import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixGraph

/-! Interpret the graph word emitted by the original-input Section 5 program. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixOutputRows (n : ℕ) := List (Fin n × Fin n)
private abbrev PrefixOutputSymbol := SteinerForestScheduledLegEndpointSymbol ⊕ SteinerThinTraceSymbol
private abbrev PrefixOutputWord := List PrefixOutputSymbol
private abbrev PrefixOutputSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- The early field is absent before a nonself early request. Otherwise it is a canonical native graph. -/
def steinerUnaryPrefixEarlyGraphWord {n : ℕ} (early : Option (Arcs (Fin n))) : PrefixOutputWord :=
  (early.map (fun graph => (steinerForestCanonicalRoundGraphWord graph).map Sum.inl)).getD []

/-- The two late streams use the same unary endpoint encoding, preceded by the early field. -/
def steinerUnaryPrefixPhasesGraphWord {n : ℕ} (early : Option (Arcs (Fin n)))
    (late : PrefixOutputRows n) : PrefixOutputWord :=
  steinerUnaryPrefixEarlyGraphWord early++(encodeSteinerUnaryThinReplyFoldArcs late).map Sum.inr

/-- Interpret the original-graph fallback or the tagged early field followed by directed late rows. -/
inductive SteinerUnaryPrefixGraphRep (n : ℕ) : PrefixOutputWord → Arcs (Fin n) → Prop where
  | original (rows : PrefixOutputRows n) :
      SteinerUnaryPrefixGraphRep n (steinerOriginalPrefixGraphFallbackMarker::steinerOriginalPrefixGraphOriginalWord rows)
        rows.toFinset
  | phases (early : Option (Arcs (Fin n))) (late : PrefixOutputRows n) :
      SteinerUnaryPrefixGraphRep n (steinerUnaryPrefixPhasesGraphWord early late) (early.getD ∅∪late.toFinset)

private theorem prefixOutputEarlyPacket {n : ℕ} (graphs : List (Arcs (Fin n))) :
    (steinerForestOriginalEarlyLastPacket graphs).map (Sum.inl : SteinerForestScheduledLegEndpointSymbol → PrefixOutputSymbol)=
      steinerUnaryPrefixEarlyGraphWord graphs.getLast? := by
  cases graphs using List.reverseRecOn with
  | nil => rfl
  | append_singleton previous last =>
    simp only [steinerForestOriginalEarlyLastPacket,steinerUnaryPrefixEarlyGraphWord,List.map_append,List.map_singleton,
      List.getLastD_concat,List.getLast?_concat,Option.map_some,Option.getD_some]

private theorem prefixOutputEarlyGraph {n : ℕ} (graphs : List (Arcs (Fin n))) :
    graphs.getLast?.getD ∅=((∅ : Arcs (Fin n))::graphs).getLastD ∅ := by
  cases graphs using List.reverseRecOn with
  | nil => rfl
  | append_singleton previous last =>
    change (previous++[last]).getLast?.getD ∅=((∅::previous)++[last]).getLastD ∅
    rw [List.getLast?_concat,Option.getD_some,List.getLastD_concat]

private theorem prefixOutputLateAppend {n : ℕ} (hub thin : PrefixOutputRows n) :
    (encodeSteinerUnaryThinReplyFoldArcs (hub++thin)).map (Sum.inr : SteinerThinTraceSymbol → PrefixOutputSymbol)=
      ((encodeSteinerUnaryCutRowStream hub).map (Sum.inr : SteinerGraphSeedStartSymbol → SteinerThinTraceSymbol)).map Sum.inr++
        (encodeSteinerUnaryThinReplyFoldArcs thin).map Sum.inr := by
  simp only [encodeSteinerUnaryThinReplyFoldArcs,encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem prefixOutputSampleFields {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : PrefixOutputSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let tape := List.ofFn bits++external
    steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape=
      steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed := by
  intro tape
  have length : (List.ofFn bits).length=steinerBitBudget graph.toFinset height := List.length_ofFn
  have enough : steinerBitBudget graph.toFinset height≤tape.length := by
    simp only [tape,List.length_append,List.length_ofFn]
    exact Nat.le_add_right _ _
  have used : tape.take (steinerBitBudget graph.toFinset height)=List.ofFn bits := by
    exact List.take_left' length
  have extra : tape.drop (steinerBitBudget graph.toFinset height)=external := by
    rw [← length]
    exact List.drop_left
  unfold steinerUnaryOriginalLateWorkersFiniteAnswer
  rw [ite_eq_right (Nat.not_lt_of_ge enough),used,extra,decoded]

private theorem prefixOutputLateReady {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape external : List Bool) (seed : PrefixOutputSeed graph.toFinset height) :
    (steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed).stk 999=
      [Sum.inr (steinerLateSeedStatusTag .ready)] := by
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let queue := encodeSteinerUnaryCutRowStream revealed
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] revealed
  let selected := steinerUnaryLateThinPrefixHalted height raw (steinerUnaryLateHubSeedPrefix graph tape)
    (encodeSteinerUnaryCutRowStream admitted)
  let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
  have status := (steinerUnaryOriginalLateThinPurchaseFields height graph external seed admitted selected).1
  change thin.stk 90=_ at status
  exact (steinerUnaryOriginalLateWorkersHalted_status height raw queue thick hub thin).trans status

private theorem prefixOutputAcceptedTapes {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape external : List Bool) (seed : PrefixOutputSeed graph.toFinset height) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let saved := steinerUnaryLateHubSeedPrefix graph tape
    let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
    let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed
    let marks := steinerUnaryLateThickMissReplayMarks height graph tape revealed []
    let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
      (steinerUnaryLateThickMissReplayHalted height saved marks [])
    let out := steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed
    out.stk 76=(thick.stk 66).map Sum.inr ∧ out.stk 795=(hub.stk 711).map Sum.inr ∧ out.stk 1155=thin.stk 246 :=
  steinerUnaryOriginalLateWorkersHalted_tapes height _ _ _ _ _

private theorem prefixOutputEarlyTape {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n) (tape : List Bool) :
    let trace := steinerForestOriginalRoutedEarlyPurchases height graph revealed tape
    (steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape).stk 126=
      steinerUnaryPrefixEarlyGraphWord trace.getLast? := by
  intro trace
  rw [(steinerUnaryOriginalPrefixPhasesHalted_tapes height graph revealed tape).1,
    (steinerUnaryOriginalPrefixReady_tapes height graph revealed tape).2.2,List.map_map]
  exact prefixOutputEarlyPacket trace

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- With a decoded seed and feasible revealed requests, the actual machine word denotes exactly the Section 5 graph. -/
theorem steinerUnaryOriginalPrefixMachine_output_decoded {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : PrefixOutputSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (feasible : ∀ demand∈revealed,Reach graph.toFinset demand.1 demand.2) :
    let tape := List.ofFn bits++external
    SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287)
      (completeSteinerDrawRun graph.toFinset height seed.1.1 seed.1.2.1 seed.1.2.2 revealed) := by
  intro tape
  let G := graph.toFinset
  let late := (distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)
  let trace := steinerForestOriginalRoutedEarlyPurchases height graph revealed tape
  let firstWord := steinerUnaryPrefixEarlyGraphWord trace.getLast?
  let phase := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) late)
  let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed late
  let saved := steinerUnaryLateHubSeedPrefix graph tape
  let marks := steinerUnaryLateThickMissReplayMarks height graph tape late []
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height saved marks [])
  let earlyGraph := steinerForestOriginalRoutedEarlyFinalGraph height graph revealed tape
  have source := steinerUnaryOriginalPrefixPhasesHalted_tapes height graph revealed tape
  have early : phase.stk 126=firstWord := prefixOutputEarlyTape height graph revealed tape
  have lateFields := prefixOutputSampleFields height graph late bits external seed decoded
  change steinerUnaryOriginalLateWorkersFiniteAnswer height graph late tape=
    steinerUnaryOriginalLateWorkersAnswer height graph late tape external seed at lateFields
  have lateTapes := prefixOutputAcceptedTapes height graph late tape external seed
  change (steinerUnaryOriginalLateWorkersAnswer height graph late tape external seed).stk 76=(thick.stk 66).map Sum.inr ∧
    (steinerUnaryOriginalLateWorkersAnswer height graph late tape external seed).stk 795=(hub.stk 711).map Sum.inr ∧
    (steinerUnaryOriginalLateWorkersAnswer height graph late tape external seed).stk 1155=thin.stk 246 at lateTapes
  have actualMarks : phase.stk 203=((thick.stk 66).map Sum.inr).map Sum.inr := by rw [source.2.1,lateFields,lateTapes.1]
  have actualHub : phase.stk 922=((hub.stk 711).map Sum.inr).map Sum.inr := by rw [source.2.2.1,lateFields,lateTapes.2.1]
  have actualThin : phase.stk 1282=(thin.stk 246).map Sum.inr := by rw [source.2.2.2.2,lateFields,lateTapes.2.2]
  have status : phase.stk 1126=[steinerOriginalPrefixGraphReadyMarker] := by
    rw [source.2.2.2.1,lateFields,prefixOutputLateReady]
    rfl
  obtain ⟨hubRows,thinRows,hubWord,thinWord,graphEq⟩ :=
    steinerUnaryOriginalPrefixGraph_decoded height graph revealed bits external seed decoded feasible
  change hub.stk 711=encodeSteinerUnaryCutRowStream hubRows at hubWord
  change thin.stk 246=encodeSteinerUnaryThinReplyFoldArcs thinRows at thinWord
  change (if (thick.stk 66).isEmpty then earlyGraph∪hubRows.toFinset∪thinRows.toFinset else G)=_ at graphEq
  rw [steinerUnaryOriginalPrefixMachineHalted_output,← graphEq]
  change SteinerUnaryPrefixGraphRep n
    (steinerOriginalPrefixGraphSelectedWord (phase.stk 1126) (phase.stk 203) (steinerOriginalPrefixGraphOriginalWord graph)
      (phase.stk 126) (phase.stk 922) (phase.stk 1282)) _
  rw [status,actualMarks,steinerOriginalPrefixGraphSelectedWord]
  simp only [List.head?_cons,ite_true,List.isEmpty_map]
  by_cases noMiss : (thick.stk 66).isEmpty
  · rw [ite_eq_left noMiss,ite_eq_left noMiss,early,actualHub,actualThin,hubWord,thinWord]
    change SteinerUnaryPrefixGraphRep n (firstWord++_++_) (earlyGraph∪hubRows.toFinset∪thinRows.toFinset)
    have encoded := prefixOutputLateAppend hubRows thinRows
    have union : earlyGraph∪hubRows.toFinset∪thinRows.toFinset=trace.getLast?.getD ∅∪(hubRows++thinRows).toFinset := by
      rw [prefixOutputEarlyGraph,List.toFinset_append,Finset.union_assoc]
      rfl
    rw [List.append_assoc,← encoded,union]
    exact SteinerUnaryPrefixGraphRep.phases trace.getLast? (hubRows++thinRows)
  · rw [ite_eq_right noMiss,ite_eq_right noMiss]
    exact SteinerUnaryPrefixGraphRep.original graph

/-- Before the first nonself request the returned graph is empty. Either seed shortage thereafter buys the input graph. -/
def steinerOriginalPrefixFallbackGraph {n : ℕ} (graph revealed : PrefixOutputRows n) : Arcs (Fin n) :=
  if distinctNonselfTrace revealed=[] then ∅ else graph.toFinset

private theorem prefixOutputExhausted {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n) (tape : List Bool)
    (sampling : Bool) (short : if sampling then tape.length<steinerBitBudget graph.toFinset height
      else steinerBitBudget graph.toFinset height≤tape.length ∧ steinerForestOriginalReplaySeed height graph tape=none)
    (status : let late := (distinctNonselfTrace revealed).drop (steinerEarlyCutoff n)
      (steinerUnaryOriginalLateWorkersFiniteAnswer height graph late tape).stk 999=
        [Sum.inr (steinerLateSeedStatusTag (if sampling then .sampleShort else .decoderShort))]) :
    SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287)
      (steinerOriginalPrefixFallbackGraph graph revealed) := by
  let trace := steinerForestOriginalRoutedEarlyPurchases height graph revealed tape
  let phase := steinerUnaryOriginalPrefixPhasesHalted height graph revealed tape
  let tag : PrefixOutputSymbol := Sum.inr (Sum.inr (steinerLateSeedStatusTag (if sampling then .sampleShort else .decoderShort)))
  have phaseStatus : phase.stk 1126=[tag] := by
    rw [(steinerUnaryOriginalPrefixPhasesHalted_tapes height graph revealed tape).2.2.2.1,status]
    rfl
  have noAccept : ([tag] : PrefixOutputWord).head?≠some steinerOriginalPrefixGraphReadyMarker := by
    cases sampling <;> unfold tag steinerOriginalPrefixGraphReadyMarker steinerLateSeedStatusTag steinerGraphSeedEarlyDivider <;> decide
  have early := prefixOutputEarlyTape height graph revealed tape
  change phase.stk 126=steinerUnaryPrefixEarlyGraphWord trace.getLast? at early
  have edges : trace.getLast?.getD ∅∪([] : PrefixOutputRows n).toFinset=steinerOriginalPrefixFallbackGraph graph revealed := by
    rw [List.toFinset_nil,Finset.union_empty,prefixOutputEarlyGraph]
    exact steinerForestOriginalRoutedEarlyFinalGraph_exhausted height graph revealed tape sampling short
  rw [steinerUnaryOriginalPrefixMachineHalted_output]
  change SteinerUnaryPrefixGraphRep n
    (steinerOriginalPrefixGraphSelectedWord (phase.stk 1126) (phase.stk 203) (steinerOriginalPrefixGraphOriginalWord graph)
      (phase.stk 126) (phase.stk 922) (phase.stk 1282)) _
  rw [phaseStatus,steinerOriginalPrefixGraphSelectedWord,ite_eq_right noAccept,early,← edges]
  have code : steinerUnaryPrefixPhasesGraphWord trace.getLast? []=steinerUnaryPrefixEarlyGraphWord trace.getLast? := by
    simp only [steinerUnaryPrefixPhasesGraphWord,show encodeSteinerUnaryThinReplyFoldArcs ([] : PrefixOutputRows n)=[] from rfl,
      List.map_nil,List.append_nil]
  rw [← code]
  exact SteinerUnaryPrefixGraphRep.phases trace.getLast? []

/-- The original-input program returns the exact conservative graph when the finite seed ends before its budget. -/
theorem steinerUnaryOriginalPrefixMachine_output_sampleShort {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height) :
    SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287)
      (steinerOriginalPrefixFallbackGraph graph revealed) := by
  apply prefixOutputExhausted height graph revealed tape true short
  intro late
  have answer : steinerUnaryOriginalLateWorkersFiniteAnswer height graph late tape=
      steinerUnaryOriginalLateWorkersRejected height graph late tape .sampleShort [] := by
    unfold steinerUnaryOriginalLateWorkersFiniteAnswer
    exact ite_eq_left short
  rw [answer]
  exact (steinerUnaryOriginalLateWorkersRejected_status height graph late tape .sampleShort []).1

/-- A full budget which the seed decoder exhausts has the same exact fallback graph. -/
theorem steinerUnaryOriginalPrefixMachine_output_decoderShort {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape : List Bool) (enough : steinerBitBudget graph.toFinset height≤tape.length)
    (failed : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset)
      (tape.take (steinerBitBudget graph.toFinset height))=none) :
    SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287)
      (steinerOriginalPrefixFallbackGraph graph revealed) := by
  have replay : steinerForestOriginalReplaySeed height graph tape=none := by
    simpa only [steinerForestOriginalReplaySeed,finSteinerEarlyCoordinateIndexWithWordWork_eq,
      finSteinerVertexIndex_eq,steinerUniverseArrayIndex_eq,steinerEarlyCoordinateIndexLex_eq,
      steinerEarlyCoordinateIndexAtWidth_eq] using failed
  apply prefixOutputExhausted height graph revealed tape false ⟨enough,replay⟩
  intro late
  let rest := Sum.inl ()::(tape.drop (steinerBitBudget graph.toFinset height)).map (steinerGraphSeedWordSymbol ∘ some)
  have answer : steinerUnaryOriginalLateWorkersFiniteAnswer height graph late tape=
      steinerUnaryOriginalLateWorkersRejected height graph late tape .decoderShort rest := by
    unfold steinerUnaryOriginalLateWorkersFiniteAnswer
    rw [ite_eq_right (Nat.not_lt_of_ge enough),failed]
    rfl
  rw [answer]
  exact (steinerUnaryOriginalLateWorkersRejected_status height graph late tape .decoderShort rest).1

/-- The sampled Section 5 graph with the two finite-seed outcomes explicitly totalized. -/
noncomputable def steinerOriginalPrefixSourceGraph {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape : List Bool) : Arcs (Fin n) :=
  let G := graph.toFinset
  let budget := steinerBitBudget G height
  if tape.length<budget then steinerOriginalPrefixFallbackGraph graph revealed
  else match decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
    (steinerArcIndex G) (tape.take budget) with
  | none => steinerOriginalPrefixFallbackGraph graph revealed
  | some seed => completeSteinerDrawRun G height seed.1.1 seed.1.2.1 seed.1.2.2 revealed

/-- For every finite tape and feasible revealed prefix, the native output word represents exactly the totalized source graph. -/
theorem steinerUnaryOriginalPrefixMachine_output_correct {n : ℕ} (height : ℕ) (graph revealed : PrefixOutputRows n)
    (tape : List Bool) (feasible : ∀ demand∈revealed,Reach graph.toFinset demand.1 demand.2) :
    SteinerUnaryPrefixGraphRep n ((steinerUnaryOriginalPrefixMachineHalted height graph revealed tape).stk 1287)
      (steinerOriginalPrefixSourceGraph height graph revealed tape) := by
  let G := graph.toFinset
  let budget := steinerBitBudget G height
  by_cases short : tape.length<budget
  · rw [steinerOriginalPrefixSourceGraph,ite_eq_left short]
    exact steinerUnaryOriginalPrefixMachine_output_sampleShort height graph revealed tape short
  · have enough : budget≤tape.length := Nat.le_of_not_gt short
    let used := tape.take budget
    let read := decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
      (steinerArcIndex G) used
    rw [steinerOriginalPrefixSourceGraph,ite_eq_right short]
    change SteinerUnaryPrefixGraphRep n _ (match read with
      | none => steinerOriginalPrefixFallbackGraph graph revealed
      | some seed => completeSteinerDrawRun G height seed.1.1 seed.1.2.1 seed.1.2.2 revealed)
    cases choice : read with
    | none =>
      exact steinerUnaryOriginalPrefixMachine_output_decoderShort height graph revealed tape enough choice
    | some seed =>
      have width : used.length=budget := by simp only [used,List.length_take,min_eq_left enough]
      let bits : Fin budget → Bool := fun i => used.get (Fin.cast width.symm i)
      have usedEq : List.ofFn bits=used := by
        apply List.ext_getElem (by simp only [List.length_ofFn,width])
        intro i source target
        rw [List.getElem_ofFn]
        rfl
      have whole : List.ofFn bits++tape.drop budget=tape := by rw [usedEq]; exact List.take_append_drop budget tape
      have decoded : decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
          (steinerArcIndex G) (List.ofFn bits)=some seed := by
        rw [usedEq]
        exact choice
      simpa only [whole] using steinerUnaryOriginalPrefixMachine_output_decoded height graph revealed bits
        (tape.drop budget) seed decoded feasible

end OnlineReachabilityPreservers
