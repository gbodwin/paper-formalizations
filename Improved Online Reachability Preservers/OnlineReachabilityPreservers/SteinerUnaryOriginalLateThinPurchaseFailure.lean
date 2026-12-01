import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchasesMachine

/-! Reject both kinds of finite seed exhaustion at the actual thin purchase boundary. -/

namespace OnlineReachabilityPreservers

open StateTransition

private abbrev RejectedThinWord := List SteinerGraphSeedStartSymbol
private abbrev RejectedThinHost (height : ℕ) := steinerUnaryOriginalLateThinPurchasesMachine height

/-- No thin purchase or miss record is created when startup rejects the original finite seed. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesFailed {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) (status : SteinerLateSeedStatus) (unread : RejectedThinWord) :
    (RejectedThinHost height).Cfg :=
  steinerUnaryOriginalLateThinPurchasesHalted height
    (steinerUnaryOriginalLateThinPhaseRejected height graph tape revealed status unread []) [] []

/-- Reading the failed reply adds the existing native gate and halt to the startup clock. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesFailedClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryOriginalLateThinPhaseRejectedClock height+Polynomial.C 2

set_option maxRecDepth 4096 in
/-- The outer purchase wrapper retains the actual seed status and keeps both purchase outputs empty. -/
theorem steinerUnaryOriginalLateThinPurchasesFailed_tapes {n : ℕ} (height : ℕ)
    (graph revealed : List (Fin n × Fin n)) (tape : List Bool) (status : SteinerLateSeedStatus) (unread : RejectedThinWord) :
    let output := steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape status unread
    output.stk 90=[Sum.inr (steinerLateSeedStatusTag status)] ∧ output.stk 246=[] ∧ output.stk 247=[] := by
  intro output
  exact ⟨(steinerUnaryOriginalLateThinPhaseRejected_fields height graph tape revealed status unread []).2.2,rfl,rfl⟩

private noncomputable def rejectedThinRun {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) (status : SteinerLateSeedStatus) (unread : RejectedThinWord)
    (failure : status=.sampleShort ∨ status=.decoderShort)
    (phase :
      let raw := encodeSteinerUnaryGraphSeedStart graph tape
      let pending := encodeSteinerUnaryCutRowStream revealed
      let out := steinerUnaryOriginalLateThinPhaseRejected height graph tape revealed status unread []
      EvalsToInTime (steinerUnaryOriginalLateThinPhaseMachine height).step
        (steinerUnaryOriginalLateThinPhaseStart height raw pending []) (some out)
        ((steinerUnaryOriginalLateThinPhaseRejectedClock height).eval (raw.length+pending.length))) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let pending := encodeSteinerUnaryCutRowStream revealed
    EvalsToInTime (RejectedThinHost height).step (steinerUnaryOriginalLateThinPurchasesStart height raw pending)
      (some (steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape status unread))
      ((steinerUnaryOriginalLateThinPurchasesFailedClock height).eval (raw.length+pending.length)) := by
  intro raw pending
  let old := steinerUnaryOriginalLateThinPhaseRejected height graph tape revealed status unread []
  have properties := steinerUnaryOriginalLateThinPhaseRejected_fields height graph tape revealed status unread []
  have missing : (old.stk 90).head?≠some (Sum.inr (steinerLateSeedStatusTag .ready)) := by
    rw [show old.stk 90=[Sum.inr (steinerLateSeedStatusTag status)] from properties.2.2,List.head?_cons]
    rcases failure with failed | failed <;> rw [failed] <;> intro unequal <;> cases unequal
  have native := steinerUnaryOriginalLateThinPurchasesMachine_reject height raw pending old properties.1 properties.2.1 missing phase
  simpa only [steinerUnaryOriginalLateThinPurchasesFailed,steinerUnaryOriginalLateThinPurchasesFailedClock,
    Polynomial.eval_add,Polynomial.eval_C,Nat.add_assoc] using native

/-- Finite sampling exhaustion reaches the real purchase gate with its sample-short status. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesMachine_sampleShort {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let pending := encodeSteinerUnaryCutRowStream revealed
    EvalsToInTime (RejectedThinHost height).step (steinerUnaryOriginalLateThinPurchasesStart height raw pending)
      (some (steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape .sampleShort []))
      ((steinerUnaryOriginalLateThinPurchasesFailedClock height).eval (raw.length+pending.length)) :=
  rejectedThinRun height graph revealed tape .sampleShort [] (Or.inl rfl)
    (steinerUnaryOriginalLateThinPhaseMachine_sampleShort height graph tape short revealed [])

/-- A failed decoder keeps the external portion of the original tape and emits the decoder-short status. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesMachine_decoderShort {n : ℕ} (height : ℕ) (graph revealed : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (failed : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none) :
    let tape := List.ofFn bits++external
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let pending := encodeSteinerUnaryCutRowStream revealed
    let unread := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    EvalsToInTime (RejectedThinHost height).step (steinerUnaryOriginalLateThinPurchasesStart height raw pending)
      (some (steinerUnaryOriginalLateThinPurchasesFailed height graph revealed tape .decoderShort unread))
      ((steinerUnaryOriginalLateThinPurchasesFailedClock height).eval (raw.length+pending.length)) :=
  rejectedThinRun height graph revealed (List.ofFn bits++external) .decoderShort
    (Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)) (Or.inr rfl)
    (steinerUnaryOriginalLateThinPhaseMachine_decoderShort height graph bits external failed revealed [])

end OnlineReachabilityPreservers
