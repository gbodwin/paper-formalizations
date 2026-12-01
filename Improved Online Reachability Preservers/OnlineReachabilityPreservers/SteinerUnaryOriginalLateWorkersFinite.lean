import OnlineReachabilityPreservers.SteinerUnaryOriginalLateWorkers
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchaseFailure

/-! Run every finite-seed outcome of the same original-input late program. -/

namespace OnlineReachabilityPreservers

open StateTransition

private abbrev FiniteLateRows (n : ℕ) := List (Fin n × Fin n)
private abbrev FiniteLateRaw := List SteinerGraphSeedStartSymbol
private abbrev FiniteLateHost (height : ℕ) := steinerUnaryOriginalLateWorkersMachine height
private abbrev FiniteLateRun {height : ℕ} (first last : (FiniteLateHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (FiniteLateHost height).step first (some last) ticks

private def finiteLateUnread (external : List Bool) : FiniteLateRaw :=
  Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)

/-- The failed output retains the published native seed status for the final graph selection. -/
noncomputable def steinerUnaryOriginalLateWorkersRejected {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) (status : SteinerLateSeedStatus) (unread : FiniteLateRaw) : (FiniteLateHost height).Cfg :=
  steinerUnaryOriginalLateWorkersAnswerWithThin height graph revealed tape
    (steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape status unread)

/-- The rejected run pays for input duplication, both routing workers, and the early thin exit. -/
noncomputable def steinerUnaryOriginalLateWorkersRejectedClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.C 9*Polynomial.X+Polynomial.C 19+steinerUnaryOriginalLateThickMissReplayClock height+
    steinerUnaryOriginalLateHubPurchasesClock height+steinerUnaryOriginalLateThinPurchasesFailedClock height+Polynomial.C 1

/-- A short original tape reaches the sample-short status in the combined native program. -/
noncomputable def steinerUnaryOriginalLateWorkersMachine_sampleShort {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) (short : tape.length < steinerBitBudget graph.toFinset height) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    FiniteLateRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (steinerUnaryOriginalLateWorkersRejected height graph revealed tape .sampleShort [])
      ((steinerUnaryOriginalLateWorkersRejectedClock height).eval (raw.length+queue.length)) := by
  intro raw queue
  let rejected := steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape .sampleShort []
  have thin := steinerUnaryOriginalLateThinPurchasesMachine_sampleShort height graph revealed tape short
  have run := steinerUnaryOriginalLateWorkersMachine_run_withThin height graph revealed tape rejected rfl rfl thin
  simpa only [steinerUnaryOriginalLateWorkersRejected,steinerUnaryOriginalLateWorkersRejectedClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Nat.add_assoc] using run

/-- A complete but undecodable budget prefix reaches the distinct decoder-short status. -/
noncomputable def steinerUnaryOriginalLateWorkersMachine_decoderShort {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (failed : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none) :
    let tape := List.ofFn bits++external
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    FiniteLateRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (steinerUnaryOriginalLateWorkersRejected height graph revealed tape .decoderShort (finiteLateUnread external))
      ((steinerUnaryOriginalLateWorkersRejectedClock height).eval (raw.length+queue.length)) := by
  intro tape raw queue
  let rejected := steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape .decoderShort (finiteLateUnread external)
  have thin := steinerUnaryOriginalLateThinPurchasesMachine_decoderShort height graph revealed bits external failed
  have run := steinerUnaryOriginalLateWorkersMachine_run_withThin height graph revealed tape rejected rfl rfl thin
  simpa only [steinerUnaryOriginalLateWorkersRejected,steinerUnaryOriginalLateWorkersRejectedClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Nat.add_assoc] using run

/-- The outer program keeps the failed status and emits no thin purchase word. -/
theorem steinerUnaryOriginalLateWorkersRejected_status {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) (status : SteinerLateSeedStatus) (unread : FiniteLateRaw) :
    let out := steinerUnaryOriginalLateWorkersRejected height graph revealed tape status unread
    out.stk 999=[Sum.inr (steinerLateSeedStatusTag status)] ∧ out.stk 1155=[] := by
  intro out
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let queue := encodeSteinerUnaryCutRowStream revealed
  let thick := steinerUnaryOriginalLateThickMissReplayHalted height raw
    (steinerUnaryLateThickMissReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
      (steinerUnaryLateThickMissReplayMarks height graph tape revealed []) [])
  let hub := steinerUnaryOriginalLateHubPurchasesHalted height raw
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
  let thin := steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape status unread
  have tags := steinerUnaryOriginalLateThinPurchasesFailed_tapes height graph revealed tape status unread
  have read := steinerUnaryOriginalLateWorkersHalted_status height raw queue thick hub thin
  have words := steinerUnaryOriginalLateWorkersHalted_tapes height raw queue thick hub thin
  exact ⟨read.trans tags.1,words.2.2.trans tags.2.1⟩

/-- Once the tape supplies the budget, the seed decoder uses that prefix and preserves the external suffix. -/
noncomputable def steinerUnaryOriginalLateWorkersFiniteAnswer {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) : (FiniteLateHost height).Cfg :=
  let G := graph.toFinset
  let count := steinerBitBudget G height
  if tape.length<count then steinerUnaryOriginalLateWorkersRejected height graph revealed tape .sampleShort []
  else
    let external := tape.drop count
    match decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
        (steinerArcIndex G) (tape.take count) with
    | none => steinerUnaryOriginalLateWorkersRejected height graph revealed tape .decoderShort (finiteLateUnread external)
    | some seed => steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed

/-- An exhausted or accepted seed produces a halted native response with restored control register. -/
theorem steinerUnaryOriginalLateWorkersFiniteAnswer_halted {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) :
    let out := steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape
    out.l=none ∧ out.var=(FiniteLateHost height).initialState := by
  simp only [steinerUnaryOriginalLateWorkersFiniteAnswer]
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

/-- The same polynomial covers successful rounding and both finite shortages. -/
noncomputable def steinerUnaryOriginalLateWorkersFiniteClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryOriginalLateWorkersClock height+steinerUnaryOriginalLateWorkersRejectedClock height

set_option maxRecDepth 4096 in
/-- For every original finite tape, the same native worker terminates at its exact read outcome. -/
noncomputable def steinerUnaryOriginalLateWorkersFiniteMachine_run {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    FiniteLateRun (steinerUnaryOriginalLateWorkersStart height raw queue)
      (steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape)
      ((steinerUnaryOriginalLateWorkersFiniteClock height).eval (raw.length+queue.length)) := by
  intro raw queue
  let G := graph.toFinset
  let count := steinerBitBudget G height
  let size := raw.length+queue.length
  have acceptedBound : (steinerUnaryOriginalLateWorkersClock height).eval size≤
      (steinerUnaryOriginalLateWorkersFiniteClock height).eval size := by
    simp only [steinerUnaryOriginalLateWorkersFiniteClock,Polynomial.eval_add]
    exact Nat.le_add_right _ _
  have rejectedBound : (steinerUnaryOriginalLateWorkersRejectedClock height).eval size≤
      (steinerUnaryOriginalLateWorkersFiniteClock height).eval size := by
    simp only [steinerUnaryOriginalLateWorkersFiniteClock,Polynomial.eval_add]
    exact Nat.le_add_left _ _
  by_cases short : tape.length<count
  · have run := steinerUnaryOriginalLateWorkersMachine_sampleShort height graph revealed tape short
    have answer : steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape=
      steinerUnaryOriginalLateWorkersRejected height graph revealed tape .sampleShort [] := by
      unfold steinerUnaryOriginalLateWorkersFiniteAnswer
      exact ite_eq_left short
    rw [answer]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans rejectedBound⟩
  · let saved := tape.take count
    let external := tape.drop count
    have enough : count≤tape.length := Nat.le_of_not_gt short
    have width : saved.length=count := by
      simp only [saved,List.length_take,min_eq_left enough]
    let bits : Fin count → Bool := fun i => saved.get (Fin.cast width.symm i)
    have savedEq : List.ofFn bits=saved := by
      apply List.ext_getElem (by simp only [List.length_ofFn,width])
      intro i a b
      rw [List.getElem_ofFn]
      rfl
    have original : List.ofFn bits++external=tape := by
      rw [savedEq]
      exact List.take_append_drop count tape
    let outcome := decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
      (steinerArcIndex G) saved
    cases read : outcome with
    | none =>
      have failed : decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
          (steinerArcIndex G) (List.ofFn bits)=none := by
        rw [savedEq]
        exact read
      have run := steinerUnaryOriginalLateWorkersMachine_decoderShort height graph revealed bits external failed
      change FiniteLateRun (steinerUnaryOriginalLateWorkersStart height
          (encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)) queue)
        (steinerUnaryOriginalLateWorkersRejected height graph revealed (List.ofFn bits++external) .decoderShort (finiteLateUnread external))
        ((steinerUnaryOriginalLateWorkersRejectedClock height).eval
          ((encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)).length+queue.length)) at run
      rw [original] at run
      have answer : steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape=
        steinerUnaryOriginalLateWorkersRejected height graph revealed tape .decoderShort (finiteLateUnread external) := by
        unfold steinerUnaryOriginalLateWorkersFiniteAnswer
        rw [ite_eq_right short]
        change (match outcome with | none => _ | some seed => _) = _
        rw [read]
      rw [answer]
      exact ⟨run.toEvalsTo,run.steps_le_m.trans rejectedBound⟩
    | some seed =>
      have decoded : decodeCompleteSteinerSeed G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
          (steinerArcIndex G) (List.ofFn bits)=some seed := by
        rw [savedEq]
        exact read
      have run := steinerUnaryOriginalLateWorkersMachine_run height graph revealed bits external seed decoded
      change FiniteLateRun (steinerUnaryOriginalLateWorkersStart height
          (encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)) queue)
        (steinerUnaryOriginalLateWorkersAnswer height graph revealed (List.ofFn bits++external) external seed)
        ((steinerUnaryOriginalLateWorkersClock height).eval
          ((encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)).length+queue.length)) at run
      rw [original] at run
      have answer : steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape=
        steinerUnaryOriginalLateWorkersAnswer height graph revealed tape external seed := by
        unfold steinerUnaryOriginalLateWorkersFiniteAnswer
        rw [ite_eq_right short]
        change (match outcome with | none => _ | some seed => _) = _
        rw [read]
      rw [answer]
      exact ⟨run.toEvalsTo,run.steps_le_m.trans acceptedBound⟩

/-- The finite seed status affects the output, while both original input words stay on their own tapes. -/
theorem steinerUnaryOriginalLateWorkersFiniteAnswer_inputs {n : ℕ} (height : ℕ) (graph revealed : FiniteLateRows n)
    (tape : List Bool) :
    let out := steinerUnaryOriginalLateWorkersFiniteAnswer height graph revealed tape
    out.stk 0=(encodeSteinerUnaryGraphSeedStart graph tape).map Sum.inr ∧
      out.stk 1=(encodeSteinerUnaryCutRowStream revealed).map Sum.inr := by
  simp only [steinerUnaryOriginalLateWorkersFiniteAnswer]
  split
  · exact steinerUnaryOriginalLateWorkersAnswerWithThin_inputs height graph revealed tape _
  · split <;> exact steinerUnaryOriginalLateWorkersAnswerWithThin_inputs height graph revealed tape _

end OnlineReachabilityPreservers
