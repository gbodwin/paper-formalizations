import OnlineReachabilityPreservers.SteinerUnaryThinOriginalStartupMachine
import OnlineReachabilityPreservers.SteinerUnaryCanonicalThinTrace

/-! Identify every shared reveal word produced by the original graph-and-seed startup. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev ThinStartupFieldsWord := List SteinerGraphSeedStartSymbol
private abbrev ThinStartupFieldsSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool
private def thinStartupFieldsCount (n : ℕ) : ThinStartupFieldsWord :=
  List.replicate n (steinerGraphSeedWordSymbol (some true))
private def thinStartupFieldsBits (bits : List Bool) : ThinStartupFieldsWord :=
  bits.map (steinerGraphSeedWordSymbol ∘ some)
private def thinStartupFieldsRecords {n height : ℕ} (G : Arcs (Fin n)) (seed : ThinStartupFieldsSeed G height) :
    Fin G.card → Fin G.card × ℕ :=
  fun i => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))

/-- The endpoint tapes are empty at startup. The other words are shared by all thin arrivals. -/
noncomputable def steinerUnaryThinOriginalSharedFields {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) : SteinerThinTraceField → ThinStartupFieldsWord
  | .source | .target => []
  | .dimension => thinStartupFieldsCount n
  | .supply => thinStartupFieldsCount G.card
  | .arcs => encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
  | .tableKeys => encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  | .ceiling => thinStartupFieldsBits G.card.bits
  | .factor => thinStartupFieldsBits (thinRoundingFactor n (steinerThinThreshold n)).bits
  | .samples => encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinCacheCanonicalSamples G records)

/-- Each revealed demand changes just its endpoint fields. -/
theorem steinerUnaryThinOriginalSharedFields_agree {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) (demand : Fin n × Fin n) (field : SteinerThinTraceField)
    (awaySource : field≠.source) (awayTarget : field≠.target) :
    steinerUnaryThinOriginalSharedFields G records field =
      steinerThinTraceFieldWords (steinerPresentArcQueries G) (steinerAllArcQueries n) G.card.bits
        (thinRoundingFactor n (steinerThinThreshold n)).bits
        (steinerUnaryThinCacheCanonicalSamples G records) demand G.card field := by
  cases field <;> first | contradiction | rfl

/-- The ready original-cache initialization and its archived startup output have one exact layout. -/
noncomputable def steinerUnaryThinOriginalStartupPrepared (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinStartupFieldsSeed graph.toFinset height) :
    (steinerUnaryThinOriginalStartupMachine height).Cfg :=
  let cache := steinerUnaryThinCacheDimensionsAccepted height graph external seed
  let parameters := steinerUnaryThinOriginalParametersReady height cache n graph.toFinset.card
  steinerUnaryThinOriginalStartupReady height parameters

/-- Read the original graph, seven shared fields, initial table and ready status at their actual ports. -/
theorem steinerUnaryThinOriginalStartupPrepared_tapes (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinStartupFieldsSeed graph.toFinset height) :
    let G := graph.toFinset
    let shared := steinerUnaryThinOriginalSharedFields G (thinStartupFieldsRecords G seed)
    let out := steinerUnaryThinOriginalStartupPrepared height graph external seed
    out.stk 4=[steinerLateSeedStatusTag .ready] ∧ out.stk 11=steinerUnaryOriginalLateGraph graph ∧
      out.stk 13=(shared .dimension).reverse ∧ out.stk 14=(shared .supply).reverse ∧ out.stk 63=(shared .arcs).reverse ∧
      out.stk 64=(shared .tableKeys).reverse ∧ out.stk 65=(shared .ceiling).reverse ∧ out.stk 66=(shared .factor).reverse ∧
      out.stk 9=(shared .samples).reverse ∧
      out.stk 67=((encodeSteinerUnaryBitCells (steinerUnaryCanonicalThinCells n G.card)).map steinerGraphSeedWordSymbol).reverse := by
  intro G shared out
  let cache := steinerUnaryThinCacheDimensionsAccepted height graph external seed
  let param := steinerUnaryThinOriginalParametersReady height cache n G.card
  let side : Fin 6 → ThinStartupFieldsWord :=
    ![(param.stk 12).reverse,(param.stk 58).reverse,(param.stk 39).reverse,(param.stk 37).reverse,(param.stk 53).reverse,[]]
  have chart : out.stk=Fin.addCases param.stk side := steinerUnaryThinOriginalStartupReady_tapes height param
  have original := steinerUnaryThinCacheDimensionsAccepted_fields height graph external seed
  have accepted := steinerUnaryThinCacheDimensionsAccepted_counts height graph external seed
  have counts := steinerUnaryThinOriginalParametersReady_counts height cache n G.card
  have numbers := steinerUnaryThinOriginalParametersReady_words height cache n G.card
  have keep (i : Fin 63) : out.stk (Fin.castAdd 6 i)=param.stk i := by
    refine (congrFun chart (Fin.castAdd 6 i)).trans ?_
    change Fin.addCases (motive := fun _ : Fin 69 => ThinStartupFieldsWord) param.stk side (Fin.castAdd 6 i)=_
    rw [Fin.addCases_left]
  have copy (i : Fin 6) : out.stk (Fin.natAdd 63 i)=side i := by
    refine (congrFun chart (Fin.natAdd 63 i)).trans ?_
    change Fin.addCases (motive := fun _ : Fin 69 => ThinStartupFieldsWord) param.stk side (Fin.natAdd 63 i)=_
    rw [Fin.addCases_right]
  have mode : param.stk 4=[steinerLateSeedStatusTag .ready] :=
    (steinerUnaryThinOriginalParametersReady_cache height cache n G.card 4 (by decide) (by decide)).trans accepted.1
  have wholeGraph : param.stk 11=steinerUnaryOriginalLateGraph graph :=
    (steinerUnaryThinOriginalParametersReady_cache height cache n G.card 11 (by decide) (by decide)).trans original.2.1
  have samples : param.stk 9=(shared .samples).reverse :=
    (steinerUnaryThinOriginalParametersReady_cache height cache n G.card 9 (by decide) (by decide)).trans original.1
  have arcKeys : param.stk 12=shared .arcs :=
    (steinerUnaryThinOriginalParametersReady_cache height cache n G.card 12 (by decide) (by decide)).trans original.2.2
  have dim : param.stk 13=(shared .dimension).reverse := by
    change param.stk 13=(thinStartupFieldsCount n).reverse
    rw [thinStartupFieldsCount,List.reverse_replicate]
    exact counts.1
  have capacity : param.stk 14=(shared .supply).reverse := by
    change param.stk 14=(thinStartupFieldsCount G.card).reverse
    rw [thinStartupFieldsCount,List.reverse_replicate]
    exact counts.2
  exact ⟨(keep 4).trans mode,(keep 11).trans wholeGraph,(keep 13).trans dim,(keep 14).trans capacity,
    (copy 0).trans (congrArg List.reverse arcKeys),(copy 1).trans (congrArg List.reverse numbers.2.2.2),
    (copy 2).trans (congrArg List.reverse numbers.2.1),(copy 3).trans (congrArg List.reverse numbers.1),
    (keep 9).trans samples,(copy 4).trans (congrArg List.reverse numbers.2.2.1)⟩

/-- The archived startup words are produced by the actual native graph and finite tape execution. -/
noncomputable def steinerUnaryThinOriginalStartupMachine_ready (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinStartupFieldsSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let tm := steinerUnaryThinOriginalStartupMachine height
    EvalsToInTime tm.step (steinerUnaryThinOriginalStartupStart height input)
      (some (steinerUnaryThinOriginalStartupPrepared height graph external seed))
      ((steinerUnaryThinOriginalStartupClock height).eval input.length) := by
  intro input tm
  let cache := steinerUnaryThinCacheDimensionsAccepted height graph external seed
  let param := steinerUnaryThinOriginalParametersReady height cache n graph.toFinset.card
  have tag : (param.stk 4).head?=some (steinerLateSeedStatusTag .ready) := by
    have preserved := steinerUnaryThinOriginalParametersReady_cache height cache n graph.toFinset.card 4 (by decide) (by decide)
    have accepted := (steinerUnaryThinCacheDimensionsAccepted_counts height graph external seed).1
    change param.stk 4=cache.stk 4 at preserved
    rw [preserved,accepted]
    rfl
  exact steinerUnaryThinOriginalStartupMachine_accept height input param rfl tag
    (steinerUnaryThinOriginalParametersMachine_ready height graph bits external seed decoded)

end OnlineReachabilityPreservers
