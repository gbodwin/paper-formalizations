import OnlineReachabilityPreservers.SteinerUnaryForestRawScheduledTierMachine

/-! The raw scheduled tier's result agrees with the original rounding decision. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

/-- The first symbol distinguishes stopping, the two exhaustion cases, and a tier verdict. -/
inductive SteinerForestScheduledTierOutcome where
  | finished | sampleShort | decodeShort | decided (accepted : Bool)
  deriving DecidableEq

private abbrev ScheduledOutcomeSymbol := SteinerForestScheduledTierFrameSymbol

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))

private def scheduledOutcomeWorker (token : SteinerForestOriginalRankedTierSymbol) : ScheduledOutcomeSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl token)))
private def scheduledOutcomeDone : ScheduledOutcomeSymbol := Sum.inr (Sum.inr (Sum.inl false))
private def scheduledOutcomeReply (token : SteinerForestSeedReplySymbol) : ScheduledOutcomeSymbol :=
  scheduledOutcomeWorker (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr token))))))
private def scheduledOutcomeDigit (accepted : Bool) : ScheduledOutcomeSymbol :=
  scheduledOutcomeWorker (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr
    (steinerOriginalRankedHistoryWire (Sum.inr (some accepted))))))))

/-- Read the exact verdict tag. Capacity tallies and retained fields follow it. -/
def steinerForestScheduledTierOutcome (letter : Option SteinerForestScheduledTierFrameSymbol) : Option SteinerForestScheduledTierOutcome :=
  if letter = some scheduledOutcomeDone then some .finished
  else if letter = some (scheduledOutcomeReply (Sum.inl .sampleShort)) then some .sampleShort
  else if letter = some (scheduledOutcomeReply (Sum.inl .decodeShort)) then some .decodeShort
  else if letter = some (scheduledOutcomeDigit false) then some (.decided false)
  else if letter = some (scheduledOutcomeDigit true) then some (.decided true)
  else none

/-- An accepted tier buys a forest leg exactly when its history is nonempty. -/
def steinerForestScheduledTierSelects (letter : Option SteinerForestScheduledTierFrameSymbol) (labels : List ℕ) : Bool :=
  steinerForestScheduledTierOutcome letter == some (.decided true) && !labels.isEmpty

private theorem scheduledOutcomeReaches {α : Type*} {step : α → Option α} {start last : α} {count : ℕ}
    (run : (flip bind step)^[count] (some start) = some last) : Reaches step start last := by
  induction count generalizing last with
  | zero =>
    have same : start = last := Option.some.inj run
    rw [same]
    exact Relation.ReflTransGen.refl
  | succ count ih =>
    rw [Function.iterate_succ_apply'] at run
    cases prev : (flip bind step)^[count] (some start) with
    | none => rw [prev] at run; cases run
    | some point =>
      rw [prev] at run
      exact (ih prev).tail run

private theorem scheduledOutcomeUnique {machine : FinTM2} {input : List (machine.Γ machine.k₀)}
    {left right : List (machine.Γ machine.k₁)} {x y : ℕ}
    (first : TM2OutputsInTime machine input (some left) x) (second : TM2OutputsInTime machine input (some right) y) : left = right := by
  have terminal (word : List (machine.Γ machine.k₁)) : machine.step (haltList machine word) = none := rfl
  have firstEval : haltList machine left ∈ eval machine.step (initList machine input) :=
    mem_eval.mpr ⟨scheduledOutcomeReaches first.evals_in_steps,terminal left⟩
  have secondEval : haltList machine right ∈ eval machine.step (initList machine input) :=
    mem_eval.mpr ⟨scheduledOutcomeReaches second.evals_in_steps,terminal right⟩
  have same := congrArg (fun cfg : machine.Cfg => cfg.stk machine.k₁) (Part.mem_unique firstEval secondEval)
  simpa [haltList] using same

private theorem scheduledTierAnswer_eq_reply (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape (steinerForestScheduledTierCoordinates h graph.toFinset job member) reply) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let chosen := steinerForestScheduledTierOriginalReply h graph tape job member
    steinerForestScheduledTierRunAnswer h graph arrivals coords chosen ⟨n,job::rest⟩ =
      steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩ := by
  intro coords chosen
  let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
  let vertex := data.2.2
  have chosenValid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords chosen :=
    (steinerForestOriginalRankedDrawCorrespondence_original h graph tape data.1 (heightForestRoot vertex) data.2.1
      (heightForestSide vertex) (heightForestHistory vertex)).choose_spec
  have first := steinerUnaryForestOriginalTierFromPacketMachine_run h graph arrivals tape coords chosen chosenValid
  have second := steinerUnaryForestOriginalTierFromPacketMachine_run h graph arrivals tape coords reply valid
  have equal := scheduledOutcomeUnique first second
  unfold steinerForestScheduledTierRunAnswer
  rw [equal]

/-- A short original tape reports sampling exhaustion, with its job reply still attached. -/
theorem steinerForestScheduledTierOutcome_sampleShort (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (short : tape.length < steinerBitBudget graph.toFinset h) :
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    let out := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
    steinerForestScheduledTierOutcome out.head? = some .sampleShort := by
  intro coords reply out
  let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
  let vertex := data.2.2
  have valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords .sampleShort :=
    ⟨encodeSteinerForestSeedReply_sampleShort_original h graph tape data.1 (heightForestRoot vertex) data.2.1 (heightForestSide vertex)
      (heightForestHistory vertex) short,trivial⟩
  have exactReply := scheduledTierAnswer_eq_reply h graph arrivals tape job member rest .sampleShort valid
  change steinerForestScheduledTierOutcome (steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩).head? = _
  rw [exactReply]
  rfl

/-- A complete budget with no source seed decode reports decoding exhaustion. -/
theorem steinerForestScheduledTierOutcome_decodeShort (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    (failed : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = none) :
    let tape := List.ofFn seed++unread
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    let out := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
    steinerForestScheduledTierOutcome out.head? = some .decodeShort := by
  intro tape coords reply out
  let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
  let vertex := data.2.2
  have valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords (.decodeShort unread) :=
    ⟨encodeSteinerForestSeedReply_decodeShort_original h graph seed unread data.1 (heightForestRoot vertex) data.2.1 (heightForestSide vertex)
      (heightForestHistory vertex) failed,trivial⟩
  have exactReply := scheduledTierAnswer_eq_reply h graph arrivals tape job member rest (.decodeShort unread) valid
  change steinerForestScheduledTierOutcome (steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩).head? = _
  rw [exactReply]
  rfl

/-- A completed seed decode returns the strict root activation and the original history test. -/
theorem steinerForestScheduledTierOutcome_decoded (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    {decoded} (success : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (List.ofFn seed) = some decoded) :
    let G := graph.toFinset
    let tape := List.ofFn seed++unread
    let data := steinerForestOriginalRoundingJobData h G job member
    let vertex := data.2.2
    let root := heightForestRoot vertex
    let side := heightForestSide vertex
    let node := heightForestHistory vertex
    let sample := decoded.1.1 data.1 root data.2.1
    let coords := steinerForestScheduledTierCoordinates h G job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    let out := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
    steinerForestScheduledTierOutcome out.head? = some (.decided (decide (sample.1.val < 2^data.2.1.val ∧
      forestLegSelected G (forestFractionalRun G h arrivals).1 (forestScale G h) root data.2.1 sample side node))) := by
  intro G tape data vertex root side node sample coords reply out
  let width := (forestScale G h).log2+1
  let E := finSteinerEarlyCoordinateIndexWithWordWork G h width rfl
  let V := finSteinerVertexIndex n
  let A := steinerArcIndex G
  let fields := completeSteinerSeedFieldLists G h E V A decoded
  have fieldEq : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields := by
    rw [← steinerGraphSeedFieldsOfTape_source h graph E V A,success,Option.map_some]
  obtain ⟨suffix,valid⟩ := steinerForestOriginalRankedDrawCorrespondence_words h graph seed unread data.1 root data.2.1 side node fieldEq
  let packet := steinerForestRankedDrawJoinInputOfCells h G data.1 root data.2.1 side node (fields.1.map steinerSeedValueWord) suffix
  have exactReply := scheduledTierAnswer_eq_reply h graph arrivals tape job member rest (.words packet) valid
  have joined := steinerUnaryForestRankedTierJoinedAnswer_decoded h graph arrivals data.1 root data.2.1 side node (List.ofFn seed) suffix
  dsimp only at joined
  rw [fieldEq,success,Option.map_some,Option.map_some,Option.some.injEq] at joined
  change steinerForestScheduledTierOutcome (steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩).head? = _
  rw [exactReply]
  unfold steinerForestScheduledTierRunAnswer steinerUnaryForestOriginalTierFromPacketAnswer steinerUnaryForestOriginalRankedTierAnswer
  change steinerForestScheduledTierOutcome ((((steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width coords.tier packet).map _).map _).map _++
    _::_).head? = _
  have tier : coords.tier = data.2.1.val := rfl
  rw [tier,joined,steinerUnaryForestRankedTierAnswer_original]
  simp only [List.map_cons,List.cons_append,List.head?_cons]
  generalize decide (sample.1.val < 2^data.2.1.val ∧ forestLegSelected G (forestFractionalRun G h arrivals).1 (forestScale G h)
    root data.2.1 sample side node) = accepted
  cases accepted <;> rfl

/-- The tested head and the nonempty-history guard select exactly the paper's forest arc. -/
theorem steinerForestScheduledTierSelects_decoded (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob)
    {decoded} (success : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (List.ofFn seed) = some decoded) :
    let tape := List.ofFn seed++unread
    let data := steinerForestOriginalRoundingJobData h graph.toFinset job member
    let vertex := data.2.2
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    let out := steinerForestScheduledTierRunAnswer h graph arrivals coords reply ⟨n,job::rest⟩
    (if steinerForestScheduledTierSelects out.head? coords.labels then
      some (heightForestLegArc (heightForestRoot vertex) (heightForestSide vertex) (heightForestHistory vertex)) else none) =
      steinerForestOriginalRoundingJobDecision h graph.toFinset arrivals decoded.1.1 job member := by
  classical
  intro tape data vertex coords reply out
  let G := graph.toFinset
  let root := heightForestRoot vertex
  let side := heightForestSide vertex
  let node := heightForestHistory vertex
  let sample := decoded.1.1 data.1 root data.2.1
  let choice := sample.1.val < 2^data.2.1.val ∧ forestLegSelected G (forestFractionalRun G h arrivals).1 (forestScale G h)
    root data.2.1 sample side node
  have verdict : steinerForestScheduledTierOutcome out.head? = some (.decided (decide choice)) :=
    steinerForestScheduledTierOutcome_decoded h graph arrivals seed unread job member rest success
  have labels : coords.labels = node.val.map Fin.val := rfl
  unfold steinerForestScheduledTierSelects
  rw [verdict,labels]
  change (if (some (SteinerForestScheduledTierOutcome.decided (decide choice)) ==
      some (SteinerForestScheduledTierOutcome.decided true) && !(node.val.map Fin.val).isEmpty) then
      some (heightForestLegArc root side node) else none) =
    (if node.val ≠ [] ∧ choice then some (heightForestLegArc root side node) else none)
  by_cases selected : choice
  · rw [decide_eq_true selected]
    cases node.val <;> simp [selected]
  · rw [decide_eq_false selected]
    simp [selected]

end OnlineReachabilityPreservers
