import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayClock
import OnlineReachabilityPreservers.SteinerUnaryThinServiceReplay

/-! Bound the native service replay by the actual input tape lengths. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

/-- The sum of the five supplied tape lengths, including the unary vertex count. -/
def steinerUnaryThinServiceReplayInputLength {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) : ℕ :=
  (steinerUnaryOriginalLateGraph graph).length+bits.length+n+
    (steinerUnaryThinChronologicalQueue requests).length+(encodeSteinerUnaryThinRoundingSampleStream samples).length

private def thinServiceReplayPacketWidth : ℕ :=
  steinerThinTracePrefixLayout.length+steinerThinTraceSuffixLayout.length+2

private noncomputable def thinServiceReplayFieldBound : Polynomial ℕ :=
  let x := Polynomial.X
  2*x^3+x^2+5*x+4

/-- One quartic polynomial covers the initial table and all serialized packets. -/
noncomputable def steinerUnaryThinServiceReplayFrameBound : Polynomial ℕ :=
  let x := Polynomial.X
  x+x^4+2*x^2+1+x*Polynomial.C thinServiceReplayPacketWidth*thinServiceReplayFieldBound

/-- The native preparation and queue clocks, both in terms of the input lengths. -/
noncomputable def steinerUnaryThinServiceReplayClock : Polynomial ℕ :=
  steinerUnaryThinServicePreparationClock+
    steinerUnaryThinQueueTraceClock.comp steinerUnaryThinServiceReplayFrameBound+1

theorem steinerUnaryThinServiceRawGraphCount_le {n : ℕ} (graph : List (Fin n × Fin n)) :
    graph.length≤(steinerUnaryOriginalLateGraph graph).length := by
  have count := steinerUnaryArcRows_count_le_frame (graph.map steinerUnaryArcValues)
  simp only [List.length_map] at count
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

private theorem thinServiceReplayQueueCount {n : ℕ} (requests : List (Fin n × Fin n)) :
    requests.length≤(steinerUnaryThinChronologicalQueue requests).length := by
  simp only [steinerUnaryThinChronologicalQueue,List.length_map]
  induction requests with
  | nil => rfl
  | cons next rest ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append,steinerForestOriginalRoundArrivalWord_length]
    omega

private theorem thinServiceReplayKeptCount {n : ℕ} (G : Arcs (Fin n)) (cutoff : ℕ) (requests : List (Fin n × Fin n)) :
    (thinStandaloneArrivals G cutoff requests).length≤requests.length := by
  have unique : (thinStandaloneArrivals G cutoff requests).Nodup := distinctNonselfTrace_nodup _
  rw [← List.toFinset_card_of_nodup unique]
  have sub : (thinStandaloneArrivals G cutoff requests).toFinset⊆requests.toFinset := fun _ member =>
    List.mem_toFinset.mpr (mem_thinStandaloneArrivals.mp (List.mem_toFinset.mp member)).1
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le requests)

private theorem thinServiceReplayEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y le
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

/-- Size of the ordinary queue comparison input for the live service frame. -/
def steinerUnaryThinServiceReplayFrameSize {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) : ℕ :=
  let G := graph.toFinset
  let factor := thinRoundingFactor n (min n (binaryWordValue bits))
  let kept := thinStandaloneArrivals G (binaryWordValue bits) requests
  n+(encodeSteinerUnaryThinTrace (steinerPresentArcQueries G) (steinerAllArcQueries n)
    (steinerUnaryCanonicalThinCells n G.card) G.card.bits factor.bits samples kept G.card).length

/-- The serialized service trace has quartic size in the original input lengths. -/
theorem steinerUnaryThinServiceReplayFrameSize_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
    steinerUnaryThinServiceReplayFrameSize graph requests bits samples≤
      steinerUnaryThinServiceReplayFrameBound.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples) := by
  let size := steinerUnaryThinServiceReplayInputLength graph requests bits samples
  let G := graph.toFinset
  let m := G.card
  let factor := thinRoundingFactor n (min n (binaryWordValue bits))
  let kept := thinStandaloneArrivals G (binaryWordValue bits) requests
  let arcs := steinerPresentArcQueries G
  let keys := steinerAllArcQueries n
  let cells := steinerUnaryCanonicalThinCells n m
  let limit := 2*size^3+size^2+5*size+4
  let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
  have nLe : n≤size := by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega
  have sampleLe : sampleWord.length≤size := by dsimp only [sampleWord,size,steinerUnaryThinServiceReplayInputLength]; omega
  have countLe : requests.length≤size :=
    (thinServiceReplayQueueCount requests).trans (by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega)
  have keptLe : kept.length≤size := (thinServiceReplayKeptCount G _ requests).trans countLe
  have mLe : m≤size^2 := by
    have card : m≤n^2 := by
      simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Finset.card_le_univ G
    exact card.trans (Nat.pow_le_pow_left nLe 2)
  have bitsOf (value : ℕ) : value.bits.length≤value := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have ceilingLe : m.bits.length≤size^2 := (bitsOf m).trans mLe
  have factorLe : factor.bits.length≤5*size+4 := by
    apply (bitsOf factor).trans
    have cutoff := min_le_left n (binaryWordValue bits)
    have log := Nat.log2_le_self n
    change min n (binaryWordValue bits)+4*(n.log2+1)≤_
    omega
  have arcLe : (encodeSteinerUnaryCutRowStream arcs).length≤2*size^3 := by
    refine (encodeSteinerUnaryCutRowStream_length_le arcs).trans ?_
    change 2*n*(steinerPresentArcQueries G).length≤_
    rw [steinerPresentArcQueries_length]
    calc
      2*n*m ≤ 2*size*size^2 := by gcongr
      _ = 2*size^3 := by ring
  have keyLe : (encodeSteinerUnaryCutRowStream keys).length≤2*size^3 := by
    refine (encodeSteinerUnaryCutRowStream_length_le keys).trans ?_
    change 2*n*(steinerAllArcQueries n).length≤_
    rw [steinerAllArcQueries_length]
    calc
      2*n*(n*n) ≤ 2*size*(size*size) := by gcongr
      _ = 2*size^3 := by ring
  have tableLe : (steinerUnaryThinLiveTable cells).length≤size^4+2*size^2 := by
    rw [show (steinerUnaryThinLiveTable cells).length=(steinerUnaryThinZeroTableAnswer (n*n) (m+1)).length by
      simp only [cells,steinerUnaryCanonicalThinCells,steinerUnaryThinLiveTable,steinerUnaryThinZeroTableAnswer,List.length_map],
      steinerUnaryThinZeroTableAnswer_length]
    calc
      n*n*(m+1+1) ≤ size*size*(size^2+1+1) := by gcongr
      _ = size^4+2*size^2 := by ring
  have one : 1≤limit := by dsimp only [limit]; omega
  have fit (demand : Fin n × Fin n) (_ : demand∈kept) (field : SteinerThinTraceField) :
      (steinerThinTraceFieldWords arcs keys m.bits factor.bits samples demand m field).length≤limit := by
    have source := demand.1.isLt
    have target := demand.2.isLt
    cases field with
    | source =>
      change (List.replicate demand.1.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length≤limit
      simp only [List.length_append,List.length_replicate,List.length_singleton,limit]
      omega
    | target =>
      change (List.replicate demand.2.val (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).length≤limit
      simp only [List.length_append,List.length_replicate,List.length_singleton,limit]
      omega
    | dimension =>
      change (List.replicate n (steinerGraphSeedWordSymbol (some true))).length≤limit
      rw [List.length_replicate]
      dsimp only [limit]
      omega
    | supply =>
      change (List.replicate m (steinerGraphSeedWordSymbol (some true))).length≤limit
      rw [List.length_replicate]
      dsimp only [limit]
      omega
    | arcs => exact arcLe.trans (by dsimp only [limit]; omega)
    | tableKeys => exact keyLe.trans (by dsimp only [limit]; omega)
    | ceiling =>
      change (m.bits.map (steinerGraphSeedWordSymbol ∘ some)).length≤limit
      rw [List.length_map]
      exact ceilingLe.trans (by dsimp only [limit]; omega)
    | factor =>
      change (factor.bits.map (steinerGraphSeedWordSymbol ∘ some)).length≤limit
      rw [List.length_map]
      exact factorLe.trans (by dsimp only [limit]; omega)
    | samples => exact sampleLe.trans (by dsimp only [limit]; omega)
  have encoded := encodeSteinerUnaryThinTrace_length_le arcs keys cells m.bits factor.bits samples kept m limit one fit
  change (encodeSteinerUnaryThinTrace arcs keys cells m.bits factor.bits samples kept m).length≤
    (steinerUnaryThinLiveTable cells).length+1+kept.length*(thinServiceReplayPacketWidth*limit) at encoded
  have packets := Nat.mul_le_mul_right (thinServiceReplayPacketWidth*limit) keptLe
  simp only [steinerUnaryThinServiceReplayFrameBound,thinServiceReplayFieldBound,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_ofNat,
    Polynomial.eval_one]
  change n+(encodeSteinerUnaryThinTrace arcs keys cells m.bits factor.bits samples kept m).length≤
    size+size^4+2*size^2+1+size*thinServiceReplayPacketWidth*limit
  rw [Nat.mul_assoc]
  omega

/-- Bound the exact replay theorem's transition allowance by one polynomial in the supplied tape lengths. -/
theorem steinerUnaryThinServiceReplayTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
    steinerUnaryThinServicePreparationTime graph requests bits+
      steinerUnaryThinQueueTraceClock.eval (steinerUnaryThinServiceReplayFrameSize graph requests bits samples)+1≤
        steinerUnaryThinServiceReplayClock.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples) := by
  let size := steinerUnaryThinServiceReplayInputLength graph requests bits samples
  have nLe : n≤size := by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega
  have graphBytes : (steinerUnaryOriginalLateGraph graph).length≤size := by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega
  have bitsLe : bits.length≤size := by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega
  have countLe : requests.length≤size :=
    (thinServiceReplayQueueCount requests).trans (by dsimp only [size,steinerUnaryThinServiceReplayInputLength]; omega)
  have preparation := steinerUnaryThinServicePreparationTime_le graph requests bits size nLe
    ((steinerUnaryThinServiceRawGraphCount_le graph).trans graphBytes) bitsLe graphBytes countLe
  have queue := thinServiceReplayEvalMono steinerUnaryThinQueueTraceClock
    (steinerUnaryThinServiceReplayFrameSize_le graph requests bits samples)
  simp only [steinerUnaryThinServiceReplayClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add preparation queue) 1

/-- Process the original frame and return its exact service records and load table within the input-length polynomial. -/
noncomputable def steinerUnaryThinServiceReplayMachine_polytime {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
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
    EvalsToInTime steinerUnaryThinServiceReplayMachine.step
      (steinerUnaryThinServiceReplayStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (some (steinerUnaryThinServiceReplayHalted raw bits n history (encodeSteinerUnaryCutRowStream kept) factor
        (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord (steinerUnaryThinLiveTable result.2).reverse result.1.reverse))
      (steinerUnaryThinServiceReplayClock.eval (steinerUnaryThinServiceReplayInputLength graph requests bits samples)) := by
  intro G raw kept history factor arcs keys cells sampleWord result
  have run := steinerUnaryThinServiceReplayMachine_run graph requests bits samples
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (steinerUnaryThinServiceReplayTime_le graph requests bits samples)⟩

end OnlineReachabilityPreservers
