import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchasesMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPurchaseFields

/-! Certify the original-input native thin purchases and their polynomial transition bound. -/

namespace OnlineReachabilityPreservers

open StateTransition

private abbrev LateThinRows (n : ℕ) := List (Fin n × Fin n)
private abbrev LateThinPurchaseSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool
private abbrev OriginalThinPurchases (height : ℕ) := steinerUnaryOriginalLateThinPurchasesMachine height

/-- The graph worker writes canonical original rows on any miss and the collected rounded rows otherwise. -/
noncomputable def steinerUnaryOriginalLateThinPurchaseRows {n : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) (requests : LateThinRows n) : LateThinRows n :=
  let replies := steinerUnaryCanonicalThinReplies G sample rejections requests
  if (steinerUnaryThinReplyFoldMarkers replies).isEmpty then steinerThinReplyFoldRoundedRows replies
  else steinerPresentArcQueries G

/-- The directed row stream represents the exact graph of the formal thin controller. -/
theorem steinerUnaryOriginalLateThinPurchaseRows_eq {n : ℕ} (G : Arcs (Fin n))
    (sample : ThinSample G) (rejections : G → ℕ) (requests : LateThinRows n)
    (feasible : ∀ d ∈ requests, Reach G d.1 d.2) :
    (steinerUnaryOriginalLateThinPurchaseRows G sample rejections requests).toFinset =
      thinRoundRun G (thinRoundingFactor n (steinerThinThreshold n)) sample requests := by
  classical
  let replies := steinerUnaryCanonicalThinReplies G sample rejections requests
  have original : (steinerPresentArcQueries G).toFinset=G := by
    ext e
    rw [List.mem_toFinset,steinerPresentArcQueries_mem]
  have maybe := steinerUnaryThinReplyFoldMarkers_isEmpty replies
  have want := steinerUnaryCanonicalThinReplies_thinRoundRun G sample rejections requests feasible
  change (if ∃ reply ∈ replies, reply.miss=true then G else (replies.flatMap SteinerThinServiceReply.rounded).toFinset)=_ at want
  change (if (steinerUnaryThinReplyFoldMarkers replies).isEmpty then
    steinerThinReplyFoldRoundedRows replies else steinerPresentArcQueries G).toFinset=_
  by_cases hit : ∃ reply ∈ replies, reply.miss=true
  · rw [ite_eq_left hit] at want
    rw [ite_eq_right (fun h => maybe.mp h hit),original]
    exact want
  · rw [ite_eq_right hit] at want
    rw [ite_eq_left (maybe.mpr hit),steinerThinReplyFoldRoundedRows_set]
    exact want

private noncomputable def thinPurchaseOldAnswer (height : ℕ) {n : ℕ} (graph : LateThinRows n)
    (tape external : List Bool) (seed : LateThinPurchaseSeed graph.toFinset height) (revealed : LateThinRows n) :
    (steinerUnaryOriginalLateThinPhaseMachine height).Cfg :=
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] revealed
  let selected := steinerUnaryLateThinPrefixHalted height (encodeSteinerUnaryGraphSeedStart graph tape)
    (steinerUnaryLateHubSeedPrefix graph tape) (encodeSteinerUnaryCutRowStream admitted)
  steinerUnaryOriginalLateThinPhaseHalted height selected (steinerUnaryThinOriginalPhaseAnswer height graph external seed admitted []) []

/-- The accepted execution emits its actual thin miss markers and graph purchases. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesAnswer (height : ℕ) {n : ℕ} (graph : LateThinRows n)
    (tape external : List Bool) (seed : LateThinPurchaseSeed graph.toFinset height) (revealed : LateThinRows n) :
    (OriginalThinPurchases height).Cfg :=
  let G := graph.toFinset
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] revealed
  let replies := steinerUnaryCanonicalThinReplies G seed.1.2.2 seed.2.1.2 admitted
  let original := thinPurchaseOldAnswer height graph tape external seed revealed
  let bought := steinerUnaryOriginalLateThinPurchaseRows G seed.1.2.2 seed.2.1.2 admitted
  steinerUnaryOriginalLateThinPurchasesHalted height original (steinerUnaryThinReplyFoldMarkers replies)
    (encodeSteinerUnaryThinReplyFoldArcs bought)

/-- Record and original-graph lengths are bounded by the actual prior transition budget. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesClock (height : ℕ) : Polynomial ℕ :=
  let oldWrites := steinerFinTM2PushBound (steinerUnaryOriginalLateThinPhaseMachine height)
  let foldWrites := steinerFinTM2PushBound steinerUnaryThinReplyFoldMachine
  Polynomial.C (1+(6+2*foldWrites)*oldWrites)*steinerUnaryOriginalLateThinPhaseClock height+
    Polynomial.C (foldWrites+9)

private theorem lateThinPurchaseChoiceTime_bound (misses original rounded : List SteinerThinTraceSymbol) :
    steinerUnaryThinReplyChooseGraphTime misses original rounded ≤ rounded.length+2*original.length+4 := by
  unfold steinerUnaryThinReplyChooseGraphTime
  split <;> omega

set_option maxRecDepth 1600 in
/-- One accepted original-input late prefix produces the exact purchases in polynomial transitions at fixed height. -/
noncomputable def steinerUnaryOriginalLateThinPurchasesMachine_run (height : ℕ) {n : ℕ} (graph : LateThinRows n)
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : LateThinPurchaseSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (revealed : LateThinRows n) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let pending := encodeSteinerUnaryCutRowStream revealed
    EvalsToInTime (OriginalThinPurchases height).step (steinerUnaryOriginalLateThinPurchasesStart height input pending)
      (some (steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed))
      ((steinerUnaryOriginalLateThinPurchasesClock height).eval (input.length+pending.length)) := by
  intro tape input pending
  let G := graph.toFinset
  let admitted := steinerUnaryLateThinReplayRows height graph tape [] revealed
  let replies := steinerUnaryCanonicalThinReplies G seed.1.2.2 seed.2.1.2 admitted
  let seedArchive := steinerUnaryLateHubSeedPrefix graph tape
  let selected := steinerUnaryLateThinPrefixHalted height input seedArchive (encodeSteinerUnaryCutRowStream admitted)
  let old := thinPurchaseOldAnswer height graph tape external seed revealed
  let oldTime := (steinerUnaryOriginalLateThinPhaseClock height).eval (input.length+pending.length)
  let oldWrites := steinerFinTM2PushBound (steinerUnaryOriginalLateThinPhaseMachine height)
  let foldWrites := steinerFinTM2PushBound steinerUnaryThinReplyFoldMachine
  let records := encodeSteinerUnaryThinReplyRecords replies
  let original := encodeSteinerUnaryThinReplyFoldArcs (steinerPresentArcQueries G)
  let rounded := encodeSteinerUnaryThinReplyFoldArcs (steinerThinReplyFoldRoundedRows replies)
  let marks := steinerUnaryThinReplyFoldMarkers replies
  have fields := steinerUnaryOriginalLateThinPurchaseFields height graph external seed admitted selected
  change old.stk 90=[Sum.inr (steinerLateSeedStatusTag .ready)] ∧ old.stk 91=[] ∧
    old.stk 149=original.reverse ∧ old.stk 232=records.reverse at fields
  have decodedReady : (old.stk 90).head?=some (Sum.inr (steinerLateSeedStatusTag .ready)) := by
    rw [fields.1]
    rfl
  have phase := steinerUnaryOriginalLateThinPhaseMachine_run height graph bits external seed decoded revealed []
  change EvalsToInTime (steinerUnaryOriginalLateThinPhaseMachine height).step
    (steinerUnaryOriginalLateThinPhaseStart height input pending []) (some old) oldTime at phase
  have run := steinerUnaryOriginalLateThinPurchasesMachine_accept height input pending old rfl rfl
    decodedReady fields.2.1 original fields.2.2.1 replies fields.2.2.2 phase
  have archive := steinerFinTM2FrameLength_le (steinerUnaryOriginalLateThinPhaseMachine height) phase 232
  change (old.stk 232).length≤0+oldWrites*oldTime at archive
  rw [fields.2.2.2,List.length_reverse,zero_add] at archive
  have orig := steinerFinTM2FrameLength_le (steinerUnaryOriginalLateThinPhaseMachine height) phase 149
  change (old.stk 149).length≤0+oldWrites*oldTime at orig
  rw [fields.2.2.1,List.length_reverse,zero_add] at orig
  have foldClock : steinerUnaryThinReplyFoldReplayTime replies≤2*records.length+1 :=
    steinerUnaryThinReplyFoldReplayTime_bound replies
  have folded := steinerUnaryThinReplyFoldReplayMachine_run replies [] [] []
  have round := steinerFinTM2FrameLength_le steinerUnaryThinReplyFoldMachine folded 2
  change (rounded++[]).length≤0+foldWrites*steinerUnaryThinReplyFoldReplayTime replies at round
  rw [List.append_nil,zero_add] at round
  have foldedBound : rounded.length≤foldWrites*(2*(oldWrites*oldTime)+1) :=
    round.trans (Nat.mul_le_mul_left _ (foldClock.trans (by omega)))
  have choose := lateThinPurchaseChoiceTime_bound marks original rounded
  have total : oldTime+1+(2*records.length+2)+steinerUnaryThinReplyFoldReplayTime replies+
      steinerUnaryThinReplyChooseGraphTime marks original rounded+1≤
      oldTime+6*(oldWrites*oldTime)+foldWrites*(2*(oldWrites*oldTime)+1)+9 := by omega
  have finalBound : oldTime+6*(oldWrites*oldTime)+foldWrites*(2*(oldWrites*oldTime)+1)+9=
       (1+(6+2*foldWrites)*oldWrites)*oldTime+(foldWrites+9) := by ring
  have serialized : encodeSteinerUnaryThinReplyFoldArcs
      (steinerUnaryOriginalLateThinPurchaseRows G seed.1.2.2 seed.2.1.2 admitted)=
      (if marks.isEmpty then rounded else original) := by
    unfold steinerUnaryOriginalLateThinPurchaseRows
    change encodeSteinerUnaryThinReplyFoldArcs
      (if marks.isEmpty then steinerThinReplyFoldRoundedRows replies else steinerPresentArcQueries G)=_
    split <;> rfl
  have outputEq : steinerUnaryOriginalLateThinPurchasesHalted height old marks
      (if marks.isEmpty then rounded else original)=
        steinerUnaryOriginalLateThinPurchasesAnswer height graph tape external seed revealed := by
    change _=steinerUnaryOriginalLateThinPurchasesHalted height old marks
      (encodeSteinerUnaryThinReplyFoldArcs (steinerUnaryOriginalLateThinPurchaseRows G seed.1.2.2 seed.2.1.2 admitted))
    rw [serialized]
  change EvalsToInTime (OriginalThinPurchases height).step (steinerUnaryOriginalLateThinPurchasesStart height input pending)
    (some (steinerUnaryOriginalLateThinPurchasesHalted height old marks (if marks.isEmpty then rounded else original))) _ at run
  rw [outputEq] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans (total.trans ?_)⟩
  simp only [steinerUnaryOriginalLateThinPurchasesClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  exact finalBound.le

end OnlineReachabilityPreservers
