import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayMachine

/-! Bound the native chronological thin execution by the graph, seed word, and request stream lengths. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinOriginalClockSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool
private def thinOriginalClockRecords {n height : ℕ} (G : Arcs (Fin n)) (seed : ThinOriginalClockSeed G height) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))

private def thinOriginalReplayPacketWidth : ℕ :=
  steinerThinTracePrefixLayout.length+steinerThinTraceSuffixLayout.length+2

private noncomputable def thinOriginalReplayBankBound (height : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (steinerUnaryThinOriginalStartupMachine height))*
    steinerUnaryThinOriginalStartupClock height+Polynomial.C 1

/-- Bound the comparison trace with one table and a bounded number of current packets. -/
noncomputable def steinerUnaryThinOriginalReplayFrameBound (height : ℕ) : Polynomial ℕ :=
  (Polynomial.C thinOriginalReplayPacketWidth*Polynomial.X+Polynomial.C 3)*thinOriginalReplayBankBound height

/-- A native thin replay has a polynomial bound in the actual input lengths at every fixed height. -/
noncomputable def steinerUnaryThinOriginalReplayClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryThinOriginalStartupClock height+
    steinerUnaryThinQueueTraceClock.comp (steinerUnaryThinOriginalReplayFrameBound height)+Polynomial.C 2

private theorem thinOriginalReplayEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y order
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem thinOriginalReplayQueue_count {n : ℕ} (requests : List (Fin n × Fin n)) :
    requests.length≤(encodeSteinerUnaryThinQueue requests).length := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons demand rest ih =>
    simp only [encodeSteinerUnaryThinQueue,encodeSteinerUnaryCutRowStream,List.length_map] at ih ⊢
    rw [List.map_cons]
    change rest.length+1≤(encodeSteinerUnaryArcRows ((demand.1.val,demand.2.val)::rest.map steinerUnaryArcValues)).length
    rw [encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega

private theorem thinOriginalReplayFragment_length
    (fields : SteinerThinTraceField → List SteinerGraphSeedStartSymbol) (layout : List SteinerThinTracePart)
    (size : ℕ) (positive : 1≤size) (fits : ∀ field, (fields field).length≤size) :
    (assembleSteinerThinTraceFragment fields layout).length≤layout.length*size := by
  induction layout with
  | nil => simp [assembleSteinerThinTraceFragment]
  | cons first rest ih =>
    have word : (Sum.elim (fun symbol => [symbol]) fields first).length≤size := by
      cases first with
      | inl symbol => exact positive
      | inr field => exact fits field
    change (Sum.elim (fun symbol => [symbol]) fields first++assembleSteinerThinTraceFragment fields rest).length≤
      (rest.length+1)*size
    rw [List.length_append,Nat.succ_mul]
    omega

/-- Each native trace packet has a fixed number of bounded fields, plus the shared table. -/
theorem encodeSteinerUnaryThinTrace_length_le {n : ℕ} (arcs keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling factor : List Bool) (samples : List (BinaryThinThresholdRow n))
    (requests : List (Fin n × Fin n)) (supply limit : ℕ) (positive : 1≤limit)
    (fits : ∀ demand ∈ requests, ∀ field,
      (steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply field).length≤limit) :
    (encodeSteinerUnaryThinTrace arcs keys cells ceiling factor samples requests supply).length≤
      (steinerUnaryThinLiveTable cells).length+1+requests.length*
        ((steinerThinTracePrefixLayout.length+steinerThinTraceSuffixLayout.length+2)*limit) := by
  let fields demand := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
  let packet demand : List SteinerThinTraceSymbol :=
    (assembleSteinerThinTraceFragment (fields demand) steinerThinTracePrefixLayout).map Sum.inr++Sum.inl ()::
      ((assembleSteinerThinTraceFragment (fields demand) steinerThinTraceSuffixLayout).map Sum.inr++[Sum.inl ()])
  have each (demand : Fin n × Fin n) (appears : demand∈requests) :
      (packet demand).length≤thinOriginalReplayPacketWidth*limit := by
    have first := thinOriginalReplayFragment_length (fields demand) steinerThinTracePrefixLayout limit positive (fits demand appears)
    have last := thinOriginalReplayFragment_length (fields demand) steinerThinTraceSuffixLayout limit positive (fits demand appears)
    simp only [packet,List.length_append,List.length_cons,List.length_map,List.length_nil,
      thinOriginalReplayPacketWidth,Nat.add_mul,Nat.two_mul]
    omega
  have all (stream : List (Fin n × Fin n)) (bound : ∀ demand ∈ stream, (packet demand).length≤thinOriginalReplayPacketWidth*limit) :
      (stream.flatMap packet).length≤stream.length*(thinOriginalReplayPacketWidth*limit) := by
    induction stream with
    | nil => exact Nat.zero_le _
    | cons demand rest ih =>
      have first := bound demand List.mem_cons_self
      have tail := ih (fun d mem => bound d (List.mem_cons_of_mem demand mem))
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  rw [steinerThinTraceLayouts_trace]
  change (steinerUnaryThinLiveTable cells++Sum.inl ()::requests.flatMap packet).length≤_
  have summed := all requests each
  simp only [thinOriginalReplayPacketWidth] at summed
  simp only [List.length_append,List.length_cons]
  omega

/-- Bound the framed trace length using only the original encoded input. -/
theorem steinerUnaryThinOriginalReplayFrameBound_covers (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinOriginalClockSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (requests : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let size := input.length+(encodeSteinerUnaryThinQueue requests).length
    n+(encodeSteinerUnaryCanonicalThinTrace G (thinOriginalClockRecords G seed) requests).length≤
      (steinerUnaryThinOriginalReplayFrameBound height).eval size := by
  intro G input size
  let records := thinOriginalClockRecords G seed
  let shared := steinerUnaryThinOriginalSharedFields G records
  let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
  let limit := (thinOriginalReplayBankBound height).eval size
  let tm := steinerUnaryThinOriginalStartupMachine height
  let growth := steinerFinTM2PushBound tm
  let clock := steinerUnaryThinOriginalStartupClock height
  have run := steinerUnaryThinOriginalStartupMachine_ready height graph bits external seed decoded
  have inputSize : input.length≤size := by dsimp only [size]; omega
  have requestCount : requests.length≤size := (thinOriginalReplayQueue_count requests).trans (by dsimp only [size]; omega)
  have monotone := thinOriginalReplayEvalMono clock inputSize
  have enlarged := Nat.mul_le_mul_left growth monotone
  have lengthBound : limit=size+growth*clock.eval size+1 := by
    simp only [limit,thinOriginalReplayBankBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    rfl
  have positive : 1≤limit := by omega
  have extent (port : Fin 69) (empty : (steinerUnaryThinOriginalStartupStart height input).stk port=[]) :
      (startup.stk port).length≤limit := by
    have bound := steinerFinTM2FrameLength_le tm run port
    change (startup.stk port).length≤((steinerUnaryThinOriginalStartupStart height input).stk port).length+
      growth*clock.eval input.length at bound
    rw [empty,List.length_nil] at bound
    change growth*clock.eval input.length≤growth*clock.eval size at enlarged
    omega
  obtain ⟨status,original,dimension,supply,arcRows,keys,ceiling,factor,samples,cells⟩ :=
    steinerUnaryThinOriginalStartupPrepared_tapes height graph external seed
  have reversed (port : Fin 69) (word : List SteinerGraphSeedStartSymbol)
      (empty : (steinerUnaryThinOriginalStartupStart height input).stk port=[])
      (exactWord : startup.stk port=word.reverse) : word.length≤limit := by
    have bound := extent port empty
    rwa [exactWord,List.length_reverse] at bound
  have dimensionBound := reversed 13 (shared .dimension) rfl dimension
  have dimensionSize : n≤limit := by
    change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length≤limit at dimensionBound
    rwa [List.length_replicate] at dimensionBound
  have table : (steinerUnaryThinLiveTable (steinerUnaryCanonicalThinCells n G.card)).length≤limit := by
    rw [steinerUnaryThinLiveTable,List.length_map]
    exact reversed 67 _ rfl cells
  have fit (demand : Fin n × Fin n) (_ : demand∈requests) (field : SteinerThinTraceField) :
      (steinerThinTraceFieldWords (steinerPresentArcQueries G) (steinerAllArcQueries n) G.card.bits
        (thinRoundingFactor n (steinerThinThreshold n)).bits (steinerUnaryThinCacheCanonicalSamples G records) demand G.card field).length≤limit := by
    cases field with
    | source =>
      change (List.replicate demand.1.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length≤limit
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      exact (Nat.succ_le_of_lt demand.1.isLt).trans dimensionSize
    | target =>
      change (List.replicate demand.2.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length≤limit
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      exact (Nat.succ_le_of_lt demand.2.isLt).trans dimensionSize
    | dimension => exact dimensionBound
    | supply => exact reversed 14 (shared .supply) rfl supply
    | arcs => exact reversed 63 (shared .arcs) rfl arcRows
    | tableKeys => exact reversed 64 (shared .tableKeys) rfl keys
    | ceiling => exact reversed 65 (shared .ceiling) rfl ceiling
    | factor => exact reversed 66 (shared .factor) rfl factor
    | samples => exact reversed 9 (shared .samples) rfl samples
  have length := encodeSteinerUnaryThinTrace_length_le (steinerPresentArcQueries G) (steinerAllArcQueries n)
    (steinerUnaryCanonicalThinCells n G.card) G.card.bits (thinRoundingFactor n (steinerThinThreshold n)).bits
    (steinerUnaryThinCacheCanonicalSamples G records) requests G.card limit positive fit
  change (encodeSteinerUnaryCanonicalThinTrace G records requests).length≤
      (steinerUnaryThinLiveTable (steinerUnaryCanonicalThinCells n G.card)).length+1+
        requests.length*(thinOriginalReplayPacketWidth*limit) at length
  have paid := Nat.mul_le_mul_right (thinOriginalReplayPacketWidth*limit) requestCount
  simp only [steinerUnaryThinOriginalReplayFrameBound,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  change n+(encodeSteinerUnaryCanonicalThinTrace G records requests).length≤(thinOriginalReplayPacketWidth*size+3)*limit
  rw [Nat.add_mul]
  have regroup : thinOriginalReplayPacketWidth*size*limit=size*(thinOriginalReplayPacketWidth*limit) := by ac_rfl
  rw [regroup]
  omega

/-- The ready branch's exact certified clocks are bounded by the original-input polynomial. -/
theorem steinerUnaryThinOriginalReplayClock_covers (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinOriginalClockSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (requests : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let size := input.length+(encodeSteinerUnaryThinQueue requests).length
    (steinerUnaryThinOriginalStartupClock height).eval input.length+
      steinerUnaryThinQueueTraceClock.eval
        (n+(encodeSteinerUnaryCanonicalThinTrace graph.toFinset (thinOriginalClockRecords graph.toFinset seed) requests).length)+2≤
      (steinerUnaryThinOriginalReplayClock height).eval size := by
  intro input size
  have bounds := steinerUnaryThinOriginalReplayFrameBound_covers height graph bits external seed decoded requests
  have startup : (steinerUnaryThinOriginalStartupClock height).eval input.length≤
      (steinerUnaryThinOriginalStartupClock height).eval size :=
    thinOriginalReplayEvalMono _ (by dsimp only [size]; omega)
  have replay := thinOriginalReplayEvalMono steinerUnaryThinQueueTraceClock bounds
  simp only [steinerUnaryThinOriginalReplayClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C]
  exact Nat.add_le_add_right (Nat.add_le_add startup replay) 2

end OnlineReachabilityPreservers
