import OnlineReachabilityPreservers.SteinerUnaryThinOriginalReplayMachine

/-! Preserve the later reveal stream when the original finite seed cannot be initialized. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinReplayShortageInput := List SteinerGraphSeedStartSymbol
private abbrev ThinReplayShortageWord := List SteinerThinTraceSymbol
private abbrev ThinReplayShortageParam (height : ℕ) := steinerUnaryThinOriginalParametersMachine height
private abbrev ThinReplayShortageNative (height : ℕ) := steinerUnaryThinOriginalReplayMachine height

private noncomputable def thinReplayShortageRun (height : ℕ) (input : ThinReplayShortageInput)
    (param : (ThinReplayShortageParam height).Cfg) (ended : param.l=none)
    (failed : (param.stk 4).head?≠some (steinerLateSeedStatusTag .ready))
    (initialization : EvalsToInTime (ThinReplayShortageParam height).step (steinerUnaryThinOriginalParametersStart height input)
      (some param) ((steinerUnaryThinOriginalParametersClock height).eval input.length))
    (queue records : ThinReplayShortageWord) :
    let startup := steinerUnaryThinOriginalStartupFailed height param
    EvalsToInTime (ThinReplayShortageNative height).step (steinerUnaryThinOriginalReplayStart height input queue records)
      (some (steinerUnaryThinOriginalReplayFailed height startup queue records))
      ((steinerUnaryThinOriginalStartupClock height).eval input.length+1) := by
  intro startup
  have pass := steinerUnaryThinOriginalStartupMachine_reject height input param ended failed initialization
  have status : (startup.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := failed
  exact steinerUnaryThinOriginalReplayMachine_reject height input startup queue records rfl status pass

/-- A short sample tape leaves every later request and the supplied record archive untouched. -/
noncomputable def steinerUnaryThinOriginalReplayMachine_sampleShort (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height)
    (queue records : ThinReplayShortageWord) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let packet := steinerUnaryThinCachePacketHalted .sampleShort [] (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let cache := steinerUnaryThinCacheDimensionsFailed height (steinerUnaryThinCacheOriginHalted height packet)
    let param := steinerUnaryThinOriginalParametersFailed height cache
    let startup := steinerUnaryThinOriginalStartupFailed height param
    EvalsToInTime (ThinReplayShortageNative height).step (steinerUnaryThinOriginalReplayStart height input queue records)
      (some (steinerUnaryThinOriginalReplayFailed height startup queue records))
      ((steinerUnaryThinOriginalStartupClock height).eval input.length+1) := by
  intro input packet cache param startup
  have status : (param.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .sampleShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact thinReplayShortageRun height input param rfl status
    (steinerUnaryThinOriginalParametersMachine_sampleShort height graph tape short) queue records

/-- A complete-budget decoder failure also preserves the unread external bits. -/
noncomputable def steinerUnaryThinOriginalReplayMachine_decoderShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (failed : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none)
    (queue records : ThinReplayShortageWord) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let tail := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let packet := steinerUnaryThinCachePacketHalted .decoderShort tail (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let cache := steinerUnaryThinCacheDimensionsFailed height (steinerUnaryThinCacheOriginHalted height packet)
    let param := steinerUnaryThinOriginalParametersFailed height cache
    let startup := steinerUnaryThinOriginalStartupFailed height param
    EvalsToInTime (ThinReplayShortageNative height).step (steinerUnaryThinOriginalReplayStart height input queue records)
      (some (steinerUnaryThinOriginalReplayFailed height startup queue records))
      ((steinerUnaryThinOriginalStartupClock height).eval input.length+1) := by
  intro input tail packet cache param startup
  have status : (param.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .decoderShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact thinReplayShortageRun height input param rfl status
    (steinerUnaryThinOriginalParametersMachine_decoderShort height graph bits external failed) queue records

end OnlineReachabilityPreservers
