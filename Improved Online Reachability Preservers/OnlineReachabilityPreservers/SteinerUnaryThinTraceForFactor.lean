import OnlineReachabilityPreservers.SteinerUnaryLateIntervalOriginalMachine
import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayClock
import OnlineReachabilityPreservers.SteinerUnaryThinReplyFoldReplay
import OnlineReachabilityPreservers.SteinerUnaryThinReplyRound
import OnlineReachabilityPreservers.SteinerUnaryThinReplyChooseGraphMachine

/-! Native prepared-frame service and graph output at a supplied rounding factor. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinFactorTraceRows (n : ℕ) := List (Fin n × Fin n)
private abbrev ThinFactorTraceWord := List SteinerThinTraceSymbol

private def thinFactorTraceSamples {n : ℕ} (G : Arcs (Fin n)) (sample : ThinSample G)
    (rejections : G → ℕ) : List (BinaryThinThresholdRow n) :=
  steinerUnaryThinCacheCanonicalSamples G fun i =>
    (sample ((steinerArcIndex G).symm i), rejections ((steinerArcIndex G).symm i))

/-- Encode the original arcs, the supplied rounding factor, and the admitted requests for the native worker. -/
def encodeSteinerUnaryThinTraceForFactor {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) :
    ThinFactorTraceWord :=
  encodeSteinerUnaryThinTrace (steinerPresentArcQueries G) (steinerAllArcQueries n)
    (steinerUnaryCanonicalThinCells n G.card) G.card.bits factor.bits
    (thinFactorTraceSamples G sample rejections) requests G.card

/-- The machine writes the exact chronological replies and updated table at the supplied factor. -/
noncomputable def steinerUnaryThinTraceForFactorMachine_run {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) :
    let input := encodeSteinerUnaryThinTraceForFactor G factor sample rejections requests
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
    let trace := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits (thinFactorTraceSamples G sample rejections) G.card requests
      (steinerUnaryCanonicalThinCells n G.card)
    TM2OutputsInTime steinerUnaryThinTraceMachine input
      (some (encodeSteinerUnaryThinReplyRecords replies ++ Sum.inl () :: steinerUnaryThinLiveTable trace.2))
      (steinerUnaryThinTraceTime input.length) := by
  intro input replies trace
  let arcs := steinerPresentArcQueries G
  let keys := steinerAllArcQueries n
  let cells := steinerUnaryCanonicalThinCells n G.card
  let samples := thinFactorTraceSamples G sample rejections
  have archive : trace.1 = encodeSteinerUnaryThinReplyRecords replies :=
    steinerThinServiceRepliesFrom_archive arcs keys G.card.bits factor.bits samples G.card requests cells
  have run := steinerUnaryThinTraceMachine_run arcs keys cells G.card.bits factor.bits samples requests G.card
  change TM2OutputsInTime steinerUnaryThinTraceMachine input
    (some (trace.1 ++ Sum.inl () :: steinerUnaryThinLiveTable trace.2))
    (steinerUnaryThinTraceTime input.length) at run
  exact archive ▸ run

/-- The original row archive is used exactly when some rounded reply misses its request. -/
def steinerUnaryThinSelectedRowsForFactor {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) : ThinFactorTraceRows n :=
  let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
  if (steinerUnaryThinReplyFoldMarkers replies).isEmpty then steinerThinReplyFoldRoundedRows replies
  else steinerPresentArcQueries G

/-- The selector's row output represents the exact checked thin controller graph. -/
theorem steinerUnaryThinSelectedRowsForFactor_set {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n)
    (feasible : ∀ d ∈ requests, Reach G d.1 d.2) :
    (steinerUnaryThinSelectedRowsForFactor G factor sample rejections requests).toFinset =
      thinRoundRun G factor sample requests := by
  classical
  let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
  have original : (steinerPresentArcQueries G).toFinset = G := by
    ext edge
    rw [List.mem_toFinset, steinerPresentArcQueries_mem]
  have empty := steinerUnaryThinReplyFoldMarkers_isEmpty replies
  have exactGraph := steinerUnaryCanonicalThinRepliesForFactor_thinRoundRun G factor sample rejections requests feasible
  change (if ∃ reply ∈ replies, reply.miss=true then G
    else (replies.flatMap SteinerThinServiceReply.rounded).toFinset) = _ at exactGraph
  change (if (steinerUnaryThinReplyFoldMarkers replies).isEmpty then steinerThinReplyFoldRoundedRows replies
    else steinerPresentArcQueries G).toFinset = _
  by_cases miss : ∃ reply ∈ replies, reply.miss=true
  · rw [ite_eq_left miss] at exactGraph
    rw [ite_eq_right (fun h => empty.mp h miss), original]
    exact exactGraph
  · rw [ite_eq_right miss] at exactGraph
    rw [ite_eq_left (empty.mpr miss), steinerThinReplyFoldRoundedRows_set]
    exact exactGraph

/-- The collecting and graph-selection workers run on the exact trace output. -/
noncomputable def steinerUnaryThinTraceForFactorMachine_collect {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) (carry : ThinFactorTraceWord) :
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
    let trace := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits (thinFactorTraceSamples G sample rejections) G.card requests
      (steinerUnaryCanonicalThinCells n G.card)
    EvalsToInTime steinerUnaryThinReplyFoldMachine.step (steinerUnaryThinReplyFoldReady trace.1 [] [] carry)
      (some (steinerUnaryThinReplyFoldHalted
        (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies))
        (steinerUnaryThinReplyFoldMarkers replies) carry))
      (2 * trace.1.length + 1) := by
  intro replies trace
  have run : EvalsToInTime steinerUnaryThinReplyFoldMachine.step (steinerUnaryThinReplyFoldReady trace.1 [] [] carry)
      (some (steinerUnaryThinReplyFoldHalted
        (encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies) ++ [])
        (steinerUnaryThinReplyFoldMarkers replies ++ []) carry))
      (2 * trace.1.length + 1) :=
    steinerUnaryThinReplyFoldReplayMachine_live (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits (thinFactorTraceSamples G sample rejections) G.card requests
      (steinerUnaryCanonicalThinCells n G.card) [] [] carry
  simpa only [List.append_nil] using run

/-- A native selector run produces the exact chosen row word on its output port. -/
noncomputable def steinerUnaryThinTraceForFactorMachine_choose {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) (carry : ThinFactorTraceWord) :
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
    let marks := steinerUnaryThinReplyFoldMarkers replies
    let original := encodeSteinerUnaryThinReplyFoldArcs (steinerPresentArcQueries G)
    let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
    let chosen := steinerUnaryThinReplyChooseGraphHalted marks original rounded carry
    Subtype (fun _ : EvalsToInTime steinerUnaryThinReplyChooseGraphMachine.step
      (steinerUnaryThinReplyChooseGraphStart marks original rounded carry) (some chosen)
      (steinerUnaryThinReplyChooseGraphTime marks original rounded) =>
      chosen.stk 2 = encodeSteinerUnaryThinReplyFoldArcs (steinerUnaryThinSelectedRowsForFactor G factor sample rejections requests)) := by
  intro replies marks original rounded chosen
  refine ⟨steinerUnaryThinReplyChooseGraphMachine_run marks original rounded carry, ?_⟩
  change (if marks.isEmpty then rounded else original) =
    encodeSteinerUnaryThinReplyFoldArcs
      (if marks.isEmpty then steinerThinReplyFoldRoundedRows replies else steinerPresentArcQueries G)
  by_cases empty : marks.isEmpty
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]

private theorem thinFactorBitsLength (x : ℕ) : x.bits.length ≤ x := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem encodeSteinerUnaryThinRoundingSampleStream_length_le {n : ℕ} (rows : List (BinaryThinThresholdRow n)) (m : ℕ)
    (fits : ∀ row ∈ rows, row.sample.length ≤ m) :
    (encodeSteinerUnaryThinRoundingSampleStream rows).length ≤ rows.length * (2*n+m+1) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    have arc := encodeSteinerUnaryCutRowStream_length_le [row.arc]
    simp only [List.length_singleton,Nat.mul_one] at arc
    have digits := fits row List.mem_cons_self
    have tail := ih (fun other present => fits other (List.mem_cons_of_mem row present))
    have frame : (encodeSteinerUnaryThinRoundingSample row.arc row.sample).length =
        (encodeSteinerUnaryCutRowStream [row.arc]).length+row.sample.length+1 := by
      change (encodeSteinerUnaryCutRowStream [row.arc]++
        (row.sample.map (steinerGraphSeedWordSymbol ∘ some)++[Sum.inl ()])).length = _
      simp only [List.length_append,List.length_map,List.length_singleton]
      omega
    change (encodeSteinerUnaryThinRoundingSample row.arc row.sample ++
      encodeSteinerUnaryThinRoundingSampleStream rest).length ≤ (rest.length+1)*(2*n+m+1)
    rw [List.length_append,frame,Nat.succ_mul]
    omega

private theorem thinFactorTraceTableLength (n m : ℕ) :
    (steinerUnaryThinLiveTable (steinerUnaryCanonicalThinCells n m)).length = n*n*(m+2) := by
  simp only [steinerUnaryThinLiveTable,steinerUnaryCanonicalThinCells,List.length_map]
  let cell := List.replicate (m+1) false
  change (encodeSteinerUnaryBitCells (List.replicate (n*n) cell)).length = n*n*(m+2)
  generalize n*n = count
  induction count with
  | zero => simp [encodeSteinerUnaryBitCells]
  | succ count ih =>
    rw [List.replicate_succ,Nat.succ_mul]
    change ((cell.map some++[none])++encodeSteinerUnaryBitCells (List.replicate count cell)).length =
      count*(m+2)+(m+2)
    have width : cell.length = m+1 := List.length_replicate
    simp only [List.length_append,List.length_map,List.length_singleton,width,ih]
    omega

private def thinFactorTraceFieldBound (n m digits : ℕ) : ℕ :=
  n+2*m+digits+2*n*(n*n+m)+m*(2*n+m+1)+1

/-- Polynomial frame length in the dimension, arc count, request count and factor width. -/
def steinerUnaryThinTraceForFactorLengthBound (n m p digits : ℕ) : ℕ :=
  n*n*(m+2)+1+p*((steinerThinTracePrefixLayout.length+steinerThinTraceSuffixLayout.length+2)*
    thinFactorTraceFieldBound n m digits)

/-- Every prepared frame fits a bound stated in the original quantitative parameters. -/
theorem steinerUnaryThinTraceForFactor_length {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) :
    (encodeSteinerUnaryThinTraceForFactor G factor sample rejections requests).length ≤
      steinerUnaryThinTraceForFactorLengthBound n G.card requests.length factor.bits.length := by
  let m := G.card
  let limit := thinFactorTraceFieldBound n m factor.bits.length
  let arcs := steinerPresentArcQueries G
  let keys := steinerAllArcQueries n
  let samples := thinFactorTraceSamples G sample rejections
  have arcsLength : (encodeSteinerUnaryCutRowStream arcs).length ≤ 2*n*m := by
    have bound := encodeSteinerUnaryCutRowStream_length_le arcs
    rwa [show arcs.length = m from steinerPresentArcQueries_length G] at bound
  have keysLength : (encodeSteinerUnaryCutRowStream keys).length ≤ 2*n*(n*n) := by
    have bound := encodeSteinerUnaryCutRowStream_length_le keys
    rwa [show keys.length = n*n from steinerAllArcQueries_length n] at bound
  have digits (row : BinaryThinThresholdRow n) (present : row ∈ samples) : row.sample.length ≤ m := by
    change row ∈ List.ofFn _ at present
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
    change (sample ((steinerArcIndex G).symm i)).val.bits.length ≤ m
    exact (thinFactorBitsLength _).trans (sample ((steinerArcIndex G).symm i)).isLt.le
  have samplesLength : (encodeSteinerUnaryThinRoundingSampleStream samples).length ≤ m*(2*n+m+1) := by
    have bound := encodeSteinerUnaryThinRoundingSampleStream_length_le samples m digits
    rwa [show samples.length = m from List.length_ofFn] at bound
  have ceilingLength : m.bits.length ≤ m := thinFactorBitsLength m
  have one : 1 ≤ limit := by dsimp [limit,thinFactorTraceFieldBound]; omega
  have fit (d : Fin n × Fin n) (_ : d ∈ requests) (field : SteinerThinTraceField) :
      (steinerThinTraceFieldWords arcs keys m.bits factor.bits samples d m field).length ≤ limit := by
    have source := d.1.isLt
    have target := d.2.isLt
    have space : limit = n+2*m+factor.bits.length+(2*n*(n*n)+2*n*m)+m*(2*n+m+1)+1 := by
      dsimp [limit,thinFactorTraceFieldBound]
      rw [Nat.mul_add]
    cases field with
    | source =>
      change (List.replicate d.1.val (steinerGraphSeedWordSymbol (some true))++
        [steinerGraphSeedWordSymbol none]).length ≤ limit
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      omega
    | target =>
      change (List.replicate d.2.val (steinerGraphSeedWordSymbol (some true))++
        [steinerGraphSeedWordSymbol none]).length ≤ limit
      simp only [List.length_append,List.length_replicate,List.length_singleton]
      omega
    | dimension =>
      change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length ≤ limit
      rw [List.length_replicate]
      omega
    | supply =>
      change (List.replicate m (steinerGraphSeedWordSymbol (some true))).length ≤ limit
      rw [List.length_replicate]
      omega
    | arcs =>
      change (encodeSteinerUnaryCutRowStream arcs).length ≤ limit
      omega
    | tableKeys =>
      change (encodeSteinerUnaryCutRowStream keys).length ≤ limit
      omega
    | ceiling =>
      change (m.bits.map (steinerGraphSeedWordSymbol ∘ some)).length ≤ limit
      rw [List.length_map]
      omega
    | factor =>
      change (factor.bits.map (steinerGraphSeedWordSymbol ∘ some)).length ≤ limit
      rw [List.length_map]
      omega
    | samples =>
      change (encodeSteinerUnaryThinRoundingSampleStream samples).length ≤ limit
      omega
  have size := encodeSteinerUnaryThinTrace_length_le arcs keys (steinerUnaryCanonicalThinCells n m)
    m.bits factor.bits samples requests m limit one fit
  rw [thinFactorTraceTableLength] at size
  exact size

/-- A single native service pass is polynomial in the original counts and factor bits. -/
noncomputable def steinerUnaryThinTraceForFactorMachine_countBound {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ)
    (sample : ThinSample G) (rejections : G → ℕ) (requests : ThinFactorTraceRows n) :
    let input := encodeSteinerUnaryThinTraceForFactor G factor sample rejections requests
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample rejections requests
    let trace := steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits (thinFactorTraceSamples G sample rejections) G.card requests
      (steinerUnaryCanonicalThinCells n G.card)
    let bound := steinerUnaryThinTraceForFactorLengthBound n G.card requests.length factor.bits.length
    TM2OutputsInTime steinerUnaryThinTraceMachine input
      (some (encodeSteinerUnaryThinReplyRecords replies ++ Sum.inl () :: steinerUnaryThinLiveTable trace.2))
      (steinerUnaryThinTraceMachine_polytime.time.eval bound) := by
  intro input replies trace bound
  have run := steinerUnaryThinTraceForFactorMachine_run G factor sample rejections requests
  have size := steinerUnaryThinTraceForFactor_length G factor sample rejections requests
  have spend := steinerUnaryThinTraceTime_mono size
  rw [steinerUnaryThinTraceTime_eval]
  exact ⟨run.toEvalsTo,run.steps_le_m.trans spend⟩

end OnlineReachabilityPreservers
