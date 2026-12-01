import OnlineReachabilityPreservers.SteinerUnaryOriginalLateGraph
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRoutedEarlyReplayMachine

/-! Identify the output graph of every original-input phase on the same revealed prefix. -/

namespace OnlineReachabilityPreservers

private abbrev PrefixGraphRows (n : ℕ) := List (Fin n × Fin n)
private abbrev PrefixGraphSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

private theorem prefixGraphLast {A B : Type*} (trace : List A) (f : List A → B) (base : B) :
    (trace.inits.map f).getLastD base=f trace := by
  cases trace using List.reverseRecOn with
  | nil => rfl
  | append_singleton prior item =>
    rw [List.inits_append,List.inits_cons]
    simp [List.getLastD_eq_getLast?]

private theorem prefixGraphDecode {n : ℕ} (height : ℕ) (graph : PrefixGraphRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool) :
    steinerForestOriginalReplaySeed height graph (List.ofFn bits++external)=
      decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
        (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits) := by
  let G := graph.toFinset
  have length : (List.ofFn bits).length=steinerBitBudget G height := List.length_ofFn
  have savedInput : (List.ofFn bits++external).take (steinerBitBudget graph.toFinset height)=List.ofFn bits := by
    nth_rw 1 [← length]
    rw [List.take_append_of_le_length le_rfl,List.take_length]
  simp only [steinerForestOriginalReplaySeed,savedInput,finSteinerEarlyCoordinateIndexWithWordWork_eq,
    finSteinerVertexIndex_eq,steinerUniverseArrayIndex_eq,steinerEarlyCoordinateIndexLex_eq,
    steinerEarlyCoordinateIndexAtWidth_eq]

/-- The last entry of the actual early trace is the early phase's purchase graph, or empty before its first request. -/
noncomputable def steinerForestOriginalRoutedEarlyFinalGraph {n : ℕ} (height : ℕ)
    (graph arrivals : PrefixGraphRows n) (tape : List Bool) : Arcs (Fin n) :=
  ((∅ : Arcs (Fin n))::steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape).getLastD ∅

/-- The early replay uses the same decoded seed and exactly the fixed initial block of requests. -/
theorem steinerForestOriginalRoutedEarlyFinalGraph_decoded {n : ℕ} (height : ℕ) (graph arrivals : PrefixGraphRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : PrefixGraphSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    steinerForestOriginalRoutedEarlyFinalGraph height graph arrivals (List.ofFn bits++external)=
      earlyRoundedGraph graph.toFinset height ((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)) seed.1.1 := by
  let tape := List.ofFn bits++external
  let first := (distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)
  have enough : steinerBitBudget graph.toFinset height≤tape.length := by
    simp only [tape,List.length_append,List.length_ofFn]
    exact Nat.le_add_right _ _
  have read : steinerForestOriginalReplaySeed height graph tape=some seed :=
    (prefixGraphDecode height graph bits external).trans decoded
  have exactTrace := steinerForestOriginalEarlyReplayPurchases_prefixes height graph tape first enough read
  change ((∅ : Arcs (Fin n))::steinerForestOriginalEarlyReplayPurchases height graph [] tape ∅ first).getLastD ∅=_
  rw [exactTrace,prefixGraphLast]

private theorem prefixGraphFallbackEmpty {n : ℕ} (arrivals : PrefixGraphRows n) :
    distinctNonselfTrace ((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n))=[] ↔
      distinctNonselfTrace arrivals=[] := by
  cases shape : distinctNonselfTrace arrivals with
  | nil => simp [distinctNonselfTrace]
  | cons d rest =>
    have present : d∈distinctNonselfTrace arrivals := by simp [shape]
    have nonself := (mem_distinctNonselfTrace.mp present).2
    have inside : d∈((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)) := by
      simp [shape,steinerEarlyCutoff]
    have retained : d∈distinctNonselfTrace ((distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)) :=
      mem_distinctNonselfTrace.mpr ⟨inside,nonself⟩
    rw [shape] at retained
    constructor
    · intro empty
      rw [empty] at retained
      exact (List.not_mem_nil retained).elim
    · intro impossible
      cases impossible

/-- The early graph returns the whole input graph after either seed shortage and any non-self request. -/
theorem steinerForestOriginalRoutedEarlyFinalGraph_exhausted {n : ℕ} (height : ℕ) (graph arrivals : PrefixGraphRows n)
    (tape : List Bool) (sampling : Bool)
    (short : if sampling then tape.length<steinerBitBudget graph.toFinset height
      else steinerBitBudget graph.toFinset height≤tape.length ∧ steinerForestOriginalReplaySeed height graph tape=none) :
    steinerForestOriginalRoutedEarlyFinalGraph height graph arrivals tape=
      if distinctNonselfTrace arrivals=[] then ∅ else graph.toFinset := by
  let first := (distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)
  have trace := steinerForestOriginalEarlyReplayPurchases_exhausted_prefixes height graph tape first sampling short
  change ((∅ : Arcs (Fin n))::steinerForestOriginalEarlyReplayPurchases height graph [] tape ∅ first).getLastD ∅=_
  rw [trace,steinerFallbackPrefixScan_eq,List.map_map,prefixGraphLast]
  change (if distinctNonselfTrace first=[] then ∅ else graph.toFinset)=_
  have emptyIff : distinctNonselfTrace first=[] ↔ distinctNonselfTrace arrivals=[] := prefixGraphFallbackEmpty arrivals
  by_cases empty : distinctNonselfTrace arrivals=[]
  · rw [ite_eq_left (emptyIff.mpr empty),ite_eq_left empty]
  · rw [ite_eq_right (fun h => empty (emptyIff.mp h)),ite_eq_right empty]

private theorem prefixGraphLateRule {n : ℕ} (G : Arcs (Fin n)) (a b : EarlySteinerRule G)
    (hubs : Finset (Fin n)) (sample : ThinSample G) (revealed : PrefixGraphRows n) :
    assembledSteiner a 0 (steinerThinThreshold n) hubs sample revealed =
      assembledSteiner b 0 (steinerThinThreshold n) hubs sample revealed := by
  have same : steinerPhaseStep a 0 hubs=steinerPhaseStep b 0 hubs := by
    funext trace request
    simp only [steinerPhaseStep,Nat.not_lt_zero,ite_false]
  have traces : steinerPhaseTraces a 0 hubs revealed=steinerPhaseTraces b 0 hubs revealed := by
    simp only [steinerPhaseTraces,same]
  rw [assembledSteiner_zero_cutoff,assembledSteiner_zero_cutoff,traces]

/-- The exact phase results on the revealed prefix assemble to the verified Section 5 sampled graph. -/
theorem steinerUnaryOriginalPrefixGraph_decoded {n : ℕ} (height : ℕ) (graph arrivals : PrefixGraphRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : PrefixGraphSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (feasible : ∀ demand ∈ arrivals, Reach graph.toFinset demand.1 demand.2) :
    let tape := List.ofFn bits++external
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let saved := steinerUnaryLateHubSeedPrefix graph tape
    let late := (distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n)
    let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) late)
    let thin := steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed late
    let marks := steinerUnaryLateThickMissReplayMarks height graph tape late []
    let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
      (steinerUnaryLateThickMissReplayHalted height saved marks [])
    ∃ hubRows thinRows : PrefixGraphRows n,
      hub.stk 711=encodeSteinerUnaryCutRowStream hubRows ∧ thin.stk 246=encodeSteinerUnaryThinReplyFoldArcs thinRows ∧
      (if (thick.stk 66).isEmpty then
        steinerForestOriginalRoutedEarlyFinalGraph height graph arrivals tape∪hubRows.toFinset∪thinRows.toFinset
       else graph.toFinset)=completeSteinerDrawRun graph.toFinset height seed.1.1 seed.1.2.1 seed.1.2.2 arrivals := by
  intro tape raw saved late hub thin marks thick
  let G := graph.toFinset
  let H := sampledVertices seed.1.2.1
  let first := (distinctNonselfTrace arrivals).take (steinerEarlyCutoff n)
  let early := earlyRoundedRule G height seed.1.1
  have possible (d : Fin n × Fin n) (present : d∈late) : Reach G d.1 d.2 :=
    feasible d (mem_distinctNonselfTrace.mp (List.mem_of_mem_drop present)).1
  obtain ⟨hubRows,thinRows,hubTape,thinTape,result⟩ :=
    steinerUnaryOriginalLateGraph_correct height graph bits external seed decoded early late possible
  have earlyResult : steinerForestOriginalRoutedEarlyFinalGraph height graph arrivals tape=
      earlyRoundedGraph G height first seed.1.1 :=
    steinerForestOriginalRoutedEarlyFinalGraph_decoded height graph arrivals bits external seed decoded
  refine ⟨hubRows,thinRows,hubTape,thinTape,?_⟩
  rw [earlyResult,completeSteinerDrawRun,completeSteinerRun]
  simp only [Fintype.card_fin]
  rw [prefixGraphLateRule G _ early]
  change (if (thick.stk 66).isEmpty then earlyRoundedGraph G height first seed.1.1∪hubRows.toFinset∪thinRows.toFinset
    else G)=earlyRoundedGraph G height first seed.1.1∪assembledSteiner early 0 (steinerThinThreshold n) H seed.1.2.2 late
  rw [← result]
  by_cases clean : (thick.stk 66).isEmpty
  · rw [ite_eq_left clean,ite_eq_left clean,Finset.union_assoc]
  · rw [ite_eq_right clean,ite_eq_right clean]
    exact (Finset.union_eq_right.mpr (earlyRoundedGraph_sub G height first seed.1.1)).symm

end OnlineReachabilityPreservers
