import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinPhaseMachine
import OnlineReachabilityPreservers.SteinerUnaryThinReplyFoldReplay
import OnlineReachabilityPreservers.SteinerUnaryThinReplyRound

/-! Identify the portions of the original thin replay used by the purchase worker. -/

namespace OnlineReachabilityPreservers

private abbrev ThinPurchaseFieldSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

private def thinPurchaseFieldRecords {n height : ℕ} (G : Arcs (Fin n)) (seed : ThinPurchaseFieldSeed G height) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))

private theorem thinPurchaseFieldStatusPassive (i : Fin 89) : steinerUnaryThinOriginalReplaySlots i≠4 := by
  exact (show ∀ j : Fin 89, steinerUnaryThinOriginalReplaySlots j≠4 by decide) i

private theorem thinPurchaseFieldSavedStatus (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinPurchaseFieldSeed graph.toFinset height) (requests : List (Fin n × Fin n)) :
    (steinerUnaryThinOriginalPhaseAnswer height graph external seed requests []).stk 4=
      [Sum.inr (steinerLateSeedStatusTag .ready)] := by
  let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
  unfold steinerUnaryThinOriginalPhaseAnswer steinerUnaryThinOriginalReplayHalted
  change StackIndexEmbedding.tapesAt steinerUnaryThinOriginalReplaySlots _
    (steinerUnaryThinOriginalReplayTapes startup.stk (encodeSteinerUnaryThinQueue requests) []) 4=_
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ thinPurchaseFieldStatusPassive]
  change (startup.stk 4).map Sum.inr=_
  rw [(steinerUnaryThinOriginalStartupPrepared_tapes height graph external seed).1]
  rfl

private theorem thinPurchaseFieldSavedArcs (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinPurchaseFieldSeed graph.toFinset height) (requests : List (Fin n × Fin n)) :
    (steinerUnaryThinOriginalPhaseAnswer height graph external seed requests []).stk 63=
      (encodeSteinerUnaryThinReplyFoldArcs (steinerPresentArcQueries graph.toFinset)).reverse := by
  let G := graph.toFinset
  let sample := thinPurchaseFieldRecords G seed
  let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
  let result := steinerUnaryThinOriginalPhaseTrace G sample requests
  let shared := steinerUnaryThinOriginalSharedFields G sample
  let final := steinerUnaryThinQueueStepHalted shared
    (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++[])
  change (steinerUnaryThinOriginalReplayHalted height startup (encodeSteinerUnaryThinQueue requests) [] final).stk
    (steinerUnaryThinOriginalReplaySlots 82)=_
  rw [steinerUnaryThinOriginalReplayHalted_tape]
  change (steinerUnaryThinQueueStepReady shared [] (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++[])).stk 82=_
  rw [steinerUnaryThinQueueStepReady_tapes]
  change (shared .arcs).reverse.map Sum.inr=_
  rw [List.map_reverse]
  rfl

private theorem thinPurchaseFieldScratchPassive (i : Fin 158) :
    steinerUnaryOriginalLateThinPhaseSolveSlots i≠91 := by
  let route : Equiv.Perm (Fin 244) :=
    (Equiv.swap (91 : Fin 244) 82).trans (Equiv.swap (243 : Fin 244) 85)
  intro same
  change route (Fin.natAdd 86 i)=91 at same
  have reserved : route 82=91 := rfl
  have back := route.injective (same.trans reserved.symm)
  have val := congrArg Fin.val back
  change 86+i.val=82 at val
  omega

private theorem thinPurchaseFieldFromSolver (height : ℕ)
    (selected : (steinerUnaryLateThinPrefixMachine height).Cfg) (solved : (steinerUnaryThinOriginalReplayMachine height).Cfg)
    (i : Fin 158) :
    (steinerUnaryOriginalLateThinPhaseHalted height selected solved []).stk
      (steinerUnaryOriginalLateThinPhaseSolveSlots i)=solved.stk i := by
  unfold steinerUnaryOriginalLateThinPhaseHalted
  exact StackIndexEmbedding.tapesAt_image _ _ _ i

/-- At the real accepted return, the native status, scratch, original arcs, and service record bytes are exact. -/
theorem steinerUnaryOriginalLateThinPurchaseFields {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinPurchaseFieldSeed graph.toFinset height) (requests : List (Fin n × Fin n))
    (selected : (steinerUnaryLateThinPrefixMachine height).Cfg) :
    let G := graph.toFinset
    let replies := steinerUnaryCanonicalThinReplies G seed.1.2.2 seed.2.1.2 requests
    let solved := steinerUnaryThinOriginalPhaseAnswer height graph external seed requests []
    let old := steinerUnaryOriginalLateThinPhaseHalted height selected solved []
    old.stk 90=[Sum.inr (steinerLateSeedStatusTag .ready)] ∧ old.stk 91=[] ∧
      old.stk 149=(encodeSteinerUnaryThinReplyFoldArcs (steinerPresentArcQueries G)).reverse ∧
      old.stk 232=(encodeSteinerUnaryThinReplyRecords replies).reverse := by
  intro G replies solved old
  have status : old.stk 90=solved.stk 4 := thinPurchaseFieldFromSolver height selected solved 4
  have edges : old.stk 149=solved.stk 63 := thinPurchaseFieldFromSolver height selected solved 63
  have archive : old.stk 232=solved.stk 146 := thinPurchaseFieldFromSolver height selected solved 146
  have scratch : old.stk 91=[] := by
    change (steinerUnaryOriginalLateThinPhaseHalted height selected solved []).stk 91=_
    unfold steinerUnaryOriginalLateThinPhaseHalted
    change StackIndexEmbedding.tapesAt steinerUnaryOriginalLateThinPhaseSolveSlots solved.stk _ 91=_
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ thinPurchaseFieldScratchPassive]
    rfl
  have trace := (steinerUnaryThinOriginalPhaseAnswer_tapes height graph external seed requests []).2.1
  have aligned : (steinerUnaryThinOriginalPhaseTrace G (thinPurchaseFieldRecords G seed) requests).1 =
      encodeSteinerUnaryThinReplyRecords replies := by
    exact steinerThinServiceRepliesFrom_archive _ _ _ _ _ _ _ _
  change solved.stk 146=(steinerUnaryThinOriginalPhaseTrace G (thinPurchaseFieldRecords G seed) requests).1.reverse++[] at trace
  rw [List.append_nil,aligned] at trace
  exact ⟨status.trans (thinPurchaseFieldSavedStatus height graph external seed requests),scratch,
    edges.trans (thinPurchaseFieldSavedArcs height graph external seed requests),archive.trans trace⟩

end OnlineReachabilityPreservers
