import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayClock
import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayCorrect
import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayShortage

/-! Return the exact Section 5 fractional state and service archive from the original finite input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinOriginalPhaseWord := List SteinerThinTraceSymbol
private abbrev ThinOriginalPhaseSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool
private def thinOriginalPhaseRecords {n height : ℕ} (G : Arcs (Fin n)) (seed : ThinOriginalPhaseSeed G height) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
private abbrev ThinOriginalPhaseMachine (height : ℕ) := steinerUnaryThinOriginalReplayMachine height

/-- This is the typed chronological service fold on the initial dense zero table. -/
noncomputable def steinerUnaryThinOriginalPhaseTrace {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (requests : List (Fin n × Fin n)) :
    ThinOriginalPhaseWord × List (List Bool) :=
  steinerThinNativeTraceFrom (steinerPresentArcQueries G) (steinerAllArcQueries n) G.card.bits
    (thinRoundingFactor n (steinerThinThreshold n)).bits (steinerUnaryThinCacheCanonicalSamples G records)
    G.card requests (steinerUnaryCanonicalThinCells n G.card)

private noncomputable def thinOriginalPhaseFinalWorker {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (requests : List (Fin n × Fin n)) (saved : ThinOriginalPhaseWord) :
    steinerUnaryThinQueueStepMachine.Cfg :=
  let out := steinerUnaryThinOriginalPhaseTrace G records requests
  steinerUnaryThinQueueStepHalted (steinerUnaryThinOriginalSharedFields G records)
    (steinerUnaryThinLiveTable out.2).reverse (out.1.reverse++saved)

/-- An accepted original finite tape yields the exact native archive and final table. -/
noncomputable def steinerUnaryThinOriginalPhaseAnswer (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinOriginalPhaseSeed graph.toFinset height)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalPhaseWord) : (ThinOriginalPhaseMachine height).Cfg :=
  let G := graph.toFinset
  let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
  let final := thinOriginalPhaseFinalWorker G (thinOriginalPhaseRecords G seed) requests saved
  steinerUnaryThinOriginalReplayHalted height startup (encodeSteinerUnaryThinQueue requests) saved final

/-- The native run is polynomial in the original graph, seed tape and chronological request lengths. -/
noncomputable def steinerUnaryThinOriginalPhaseMachine_run (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinOriginalPhaseSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalPhaseWord) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let queue := encodeSteinerUnaryThinQueue requests
    EvalsToInTime (ThinOriginalPhaseMachine height).step (steinerUnaryThinOriginalReplayStart height input queue saved)
      (some (steinerUnaryThinOriginalPhaseAnswer height graph external seed requests saved))
      ((steinerUnaryThinOriginalReplayClock height).eval (input.length+queue.length)) := by
  intro input queue
  have run := steinerUnaryThinOriginalReplayMachine_ready height graph bits external seed decoded requests saved
  have clock := steinerUnaryThinOriginalReplayClock_covers height graph bits external seed decoded requests
  exact ⟨run.toEvalsTo,run.steps_le_m.trans clock⟩

/-- The reconstructed low table and the high archive have their exact byte orientations. -/
theorem steinerUnaryThinOriginalPhaseAnswer_tapes (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinOriginalPhaseSeed graph.toFinset height)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalPhaseWord) :
    let G := graph.toFinset
    let records := thinOriginalPhaseRecords G seed
    let result := steinerUnaryThinOriginalPhaseTrace G records requests
    let out := steinerUnaryThinOriginalPhaseAnswer height graph external seed requests saved
    out.stk 67=(steinerUnaryThinLiveTable result.2).reverse ∧ out.stk 146=result.1.reverse++saved ∧ out.stk 157=[] := by
  intro G records result out
  let startup := steinerUnaryThinOriginalStartupPrepared height graph external seed
  let queue := encodeSteinerUnaryThinQueue requests
  let final := thinOriginalPhaseFinalWorker G records requests saved
  have port (i : Fin 89) : out.stk (steinerUnaryThinOriginalReplaySlots i)=final.stk i :=
    steinerUnaryThinOriginalReplayHalted_tape height startup queue saved final i
  have layout : final.stk=(steinerUnaryThinQueueStepReady (steinerUnaryThinOriginalSharedFields G records) []
    (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++saved)).stk := rfl
  have chart := layout.trans (steinerUnaryThinQueueStepReady_tapes (steinerUnaryThinOriginalSharedFields G records) []
    (steinerUnaryThinLiveTable result.2).reverse (result.1.reverse++saved))
  exact ⟨(port 76).trans (congrFun chart 76),(port 77).trans (congrFun chart 77),(port 88).trans (congrFun chart 88)⟩

/-- The native table is the exact feasible fractional cut-load fold of the formal Section 5 controller. -/
theorem steinerUnaryThinOriginalPhaseAnswer_loads (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinOriginalPhaseSeed graph.toFinset height)
    (requests : List (Fin n × Fin n)) (saved : ThinOriginalPhaseWord)
    (feasible : ∀ demand ∈ requests, Reach graph.toFinset demand.1 demand.2) :
    let G := graph.toFinset
    let result := steinerUnaryThinOriginalPhaseTrace G (thinOriginalPhaseRecords G seed) requests
    let reply := steinerUnaryThinOriginalPhaseAnswer height graph external seed requests saved
    ∃ final : FinThinLoadTable n, EncodesThinLoadTable final result.2 (G.card+1) ∧
      reply.stk 67=(steinerUnaryThinLiveTable result.2).reverse ∧
      final.read=thinCoverRun G requests ∧ ∀ e ∈ G, final.read e≤G.card.log2+1 := by
  intro G result reply
  obtain ⟨loads,encoded,exactLoads,cap⟩ :=
    steinerUnaryCanonicalThinTrace_loads G (thinOriginalPhaseRecords G seed) requests feasible
  have exactTape := (steinerUnaryThinOriginalPhaseAnswer_tapes height graph external seed requests saved).1
  exact ⟨loads,encoded,exactTape,exactLoads,cap⟩

end OnlineReachabilityPreservers
