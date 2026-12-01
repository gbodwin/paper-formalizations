import OnlineReachabilityPreservers.SteinerUnaryThinCacheOriginMachine
import OnlineReachabilityPreservers.SteinerUnaryThinGraphFieldsMachine

/-! Read the solver's two counts from the actual original graph and its decoded cache. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinCacheDimSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinCacheDimWord := List ThinCacheDimSymbol
private abbrev ThinCacheDimPorts := Fin 34
private abbrev ThinCacheDimOrigin (height : ℕ) := steinerUnaryThinCacheOriginMachine height
private abbrev ThinCacheDimFields := steinerUnaryThinGraphFieldsMachine
private instance : Fintype ThinCacheDimSymbol := ThinCacheDimFields.Γk₀Fin
private instance : DecidableEq ThinCacheDimSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (ThinCacheDimOrigin 0).Λ := (ThinCacheDimOrigin 0).ΛFin
private instance : Fintype (ThinCacheDimOrigin 0).σ := (ThinCacheDimOrigin 0).σFin
private instance : Fintype ThinCacheDimFields.Λ := ThinCacheDimFields.ΛFin
private instance : Fintype ThinCacheDimFields.σ := ThinCacheDimFields.σFin

private inductive ThinCacheDimLabel where
  | initialize (state : (ThinCacheDimOrigin 0).Λ) | gate | fields (state : ThinCacheDimFields.Λ) | finish
  deriving Fintype

private abbrev ThinCacheDimRegister := Option ThinCacheDimSymbol × (ThinCacheDimOrigin 0).σ × ThinCacheDimFields.σ
private abbrev ThinCacheDimCode := StackMachineTag.Program ThinCacheDimPorts ThinCacheDimSymbol ThinCacheDimLabel ThinCacheDimRegister
private def thinCacheDimInitial : ThinCacheDimRegister := (none,(ThinCacheDimOrigin 0).initialState,ThinCacheDimFields.initialState)
private def thinCacheDimFieldsEntry : ThinCacheDimLabel := .fields ThinCacheDimFields.main
private def thinCacheDimSlots : Fin 7 ↪ ThinCacheDimPorts where
  toFun := ![1,10,9,11,12,13,14]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def thinCacheDimOriginTag : StackMachineTag ThinCacheDimSymbol ThinCacheDimSymbol (ThinCacheDimOrigin 0).Λ ThinCacheDimLabel
    (ThinCacheDimOrigin 0).σ ThinCacheDimRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister origin := (none,origin,ThinCacheDimFields.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .initialize
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCacheDimFieldsTag : StackMachineTag ThinCacheDimSymbol ThinCacheDimSymbol ThinCacheDimFields.Λ ThinCacheDimLabel
    ThinCacheDimFields.σ ThinCacheDimRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister fields := (none,(ThinCacheDimOrigin 0).initialState,fields)
  readRegister := fun r => r.2.2
  writeLabel := .fields
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinCacheDimProgram (height : ℕ) : ThinCacheDimLabel → ThinCacheDimCode
  | .initialize state => thinCacheDimOriginTag.returningStatement .gate ((ThinCacheDimOrigin height).m state)
  | .gate => peek 4 (fun _ current => (current,(ThinCacheDimOrigin 0).initialState,ThinCacheDimFields.initialState)) <|
      branch (fun r => decide (r.1=some (steinerLateSeedStatusTag .ready)))
        (load (fun _ => thinCacheDimInitial) (goto fun _ => thinCacheDimFieldsEntry))
        (load (fun _ => thinCacheDimInitial) halt)
  | .fields state => StackIndexEmbedding.statement thinCacheDimSlots
      (thinCacheDimFieldsTag.returningStatement .finish (ThinCacheDimFields.m state))
  | .finish => load (fun _ => thinCacheDimInitial) halt

/-- Pass the actual decoded graph and keys into the count worker, reusing their live stacks. -/
abbrev steinerUnaryThinCacheDimensionsMachine (height : ℕ) : FinTM2 where
  K := ThinCacheDimPorts
  k₀ := 5
  k₁ := 14
  Γ _ := ThinCacheDimSymbol
  Λ := ThinCacheDimLabel
  σ := ThinCacheDimRegister
  main := .initialize (ThinCacheDimOrigin height).main
  initialState := thinCacheDimInitial
  m := thinCacheDimProgram height

private abbrev ThinCacheDimHost := steinerUnaryThinCacheDimensionsMachine
private abbrev ThinCacheDimRun {height : ℕ} (first last : (ThinCacheDimHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinCacheDimHost height).step first (some last) ticks

/-- Supply one original input graph and finite bit tape. -/
def steinerUnaryThinCacheDimensionsStart (height : ℕ) (input : ThinCacheDimWord) : (ThinCacheDimHost height).Cfg :=
  ⟨some (ThinCacheDimHost height).main,thinCacheDimInitial,(steinerUnaryThinCacheOriginStart height input).stk⟩

/-- A failed cache result keeps all archives exactly as returned by the initializer. -/
def steinerUnaryThinCacheDimensionsFailed (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg) : (ThinCacheDimHost height).Cfg :=
  ⟨none,thinCacheDimInitial,origin.stk⟩

/-- The accepted case returns n and m alongside the original graph, keys and sample archives. -/
noncomputable def steinerUnaryThinCacheDimensionsReady (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg)
    (fields : ThinCacheDimFields.Cfg) : (ThinCacheDimHost height).Cfg :=
  ⟨none,thinCacheDimInitial,StackIndexEmbedding.tapesAt thinCacheDimSlots fields.stk origin.stk⟩

private def thinCacheDimThen {height : ℕ} {first middle last : (ThinCacheDimHost height).Cfg} {x y : ℕ}
    (before : ThinCacheDimRun first middle x) (after : ThinCacheDimRun middle last y) : ThinCacheDimRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinCacheDimOriginMounted (height : ℕ) (state : (ThinCacheDimOrigin height).Cfg) :
    (ThinCacheDimHost height).Cfg := thinCacheDimOriginTag.returningConfiguration .gate state

private theorem thinCacheDimOriginMounted_tapes (height : ℕ) (state : (ThinCacheDimOrigin height).Cfg) :
    (thinCacheDimOriginMounted height state).stk=state.stk := by
  change (fun i => (state.stk i).map id)=state.stk
  simp

private noncomputable def thinCacheDimOriginRun (height : ℕ) (input : ThinCacheDimWord) {final : (ThinCacheDimOrigin height).Cfg}
    (run : EvalsToInTime (ThinCacheDimOrigin height).step (steinerUnaryThinCacheOriginStart height input) (some final)
      ((steinerUnaryThinCacheOriginClock height).eval input.length)) :
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (thinCacheDimOriginMounted height final)
      ((steinerUnaryThinCacheOriginClock height).eval input.length) := by
  let lift := thinCacheDimOriginMounted height
  have step {first last : (ThinCacheDimOrigin height).Cfg} (next : (ThinCacheDimOrigin height).step first=some last) :
      (ThinCacheDimHost height).step (lift first)=some (lift last) := by
    exact thinCacheDimOriginTag.step_embedded_return .gate (host := thinCacheDimProgram height) (fun _ => rfl) next
  have translated := iterate_map_some lift (fun tick => step tick) run.steps run.evals_in_steps
  have start : lift (steinerUnaryThinCacheOriginStart height input)=steinerUnaryThinCacheDimensionsStart height input :=
    congrArg (TM2.Cfg.mk (some (ThinCacheDimHost height).main) thinCacheDimInitial)
      (thinCacheDimOriginMounted_tapes height (steinerUnaryThinCacheOriginStart height input))
  rw [start] at translated
  exact ⟨⟨run.steps,translated⟩,run.steps_le_m⟩

private noncomputable def thinCacheDimFieldsMounted (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg)
    (state : ThinCacheDimFields.Cfg) : (ThinCacheDimHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinCacheDimSlots thinCacheDimFieldsTag .finish origin.stk state

private theorem thinCacheDimFieldsMounted_tapes (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg) (state : ThinCacheDimFields.Cfg) :
    (thinCacheDimFieldsMounted height origin state).stk=StackIndexEmbedding.tapesAt thinCacheDimSlots state.stk origin.stk := by
  change StackIndexEmbedding.tapesAt thinCacheDimSlots (fun i => (state.stk i).map id) origin.stk=_
  simp only [List.map_id]

private def thinCacheDimGateYes (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg)
    (ended : origin.l=none) (reset : origin.var=(ThinCacheDimOrigin height).initialState)
    (ready : origin.stk 4=[steinerLateSeedStatusTag .ready]) (fields : ThinCacheDimFields.Cfg)
    (label : fields.l=some ThinCacheDimFields.main) (state : fields.var=ThinCacheDimFields.initialState)
    (owned : ∀ i, fields.stk i=origin.stk (thinCacheDimSlots i)) :
    ThinCacheDimRun (thinCacheDimOriginMounted height origin) (thinCacheDimFieldsMounted height origin fields) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have gate : (thinCacheDimOriginMounted height origin).l=some ThinCacheDimLabel.gate :=
    thinCacheDimOriginTag.returningConfiguration_label_of_halt .gate origin ended
  have register : (thinCacheDimOriginMounted height origin).var=thinCacheDimInitial := by
    change thinCacheDimOriginTag.writeRegister origin.var=_
    rw [reset]; rfl
  have mounted : thinCacheDimFieldsMounted height origin fields=⟨some thinCacheDimFieldsEntry,thinCacheDimInitial,origin.stk⟩ := by
    have tapes := thinCacheDimFieldsMounted_tapes height origin fields
    have same : StackIndexEmbedding.tapesAt thinCacheDimSlots fields.stk origin.stk=origin.stk := by
      funext i
      by_cases present : ∃ k, thinCacheDimSlots k=i
      · obtain ⟨j,rfl⟩ := present
        rw [StackIndexEmbedding.tapesAt_image,owned]
      · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => present ⟨j,eq⟩)
    change (⟨some ((fields.l.map ThinCacheDimLabel.fields).getD .finish),thinCacheDimFieldsTag.writeRegister fields.var,_⟩ :
      (ThinCacheDimHost height).Cfg)=_
    rw [label,state]
    exact congrArg (TM2.Cfg.mk (some thinCacheDimFieldsEntry) thinCacheDimInitial) (tapes.trans same)
  change ((thinCacheDimOriginMounted height origin).l.map fun l => TM2.stepAux (thinCacheDimProgram height l)
    (thinCacheDimOriginMounted height origin).var (thinCacheDimOriginMounted height origin).stk) = _
  rw [gate,register,thinCacheDimOriginMounted_tapes,mounted]
  simp only [Option.map_some,thinCacheDimProgram,TM2.stepAux,ready,List.head?_cons,decide_true,Bool.cond_true]
  rfl

private def thinCacheDimGateNo (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg)
    (ended : origin.l=none) (reset : origin.var=(ThinCacheDimOrigin height).initialState)
    (reject : (origin.stk 4).head?≠some (steinerLateSeedStatusTag .ready)) :
    ThinCacheDimRun (thinCacheDimOriginMounted height origin) (steinerUnaryThinCacheDimensionsFailed height origin) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have gate : (thinCacheDimOriginMounted height origin).l=some ThinCacheDimLabel.gate :=
    thinCacheDimOriginTag.returningConfiguration_label_of_halt .gate origin ended
  have register : (thinCacheDimOriginMounted height origin).var=thinCacheDimInitial := by
    change thinCacheDimOriginTag.writeRegister origin.var=_
    rw [reset]; rfl
  change ((thinCacheDimOriginMounted height origin).l.map fun l => TM2.stepAux (thinCacheDimProgram height l)
    (thinCacheDimOriginMounted height origin).var (thinCacheDimOriginMounted height origin).stk) = _
  rw [gate,register,thinCacheDimOriginMounted_tapes]
  simp only [Option.map_some,thinCacheDimProgram,TM2.stepAux,reject,decide_false,Bool.cond_false]
  rfl

/-- The graph and key banks have sizes bounded by the actual initializer's frame growth. -/
noncomputable def steinerUnaryThinCacheDimensionsClock (height : ℕ) : Polynomial ℕ :=
  let initialization := steinerUnaryThinCacheOriginClock height
  initialization+Polynomial.C 4*(Polynomial.X+Polynomial.C (steinerFinTM2PushBound (ThinCacheDimOrigin height))*initialization)+Polynomial.C 6

private noncomputable def thinCacheDimAccepted (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (records : Fin graph.toFinset.card → Fin graph.toFinset.card × ℕ) (input : ThinCacheDimWord)
    (origin : (ThinCacheDimOrigin height).Cfg)
    (ended : origin.l=none) (reset : origin.var=(ThinCacheDimOrigin height).initialState)
    (ready : origin.stk 4=[steinerLateSeedStatusTag .ready])
    (originRun : EvalsToInTime (ThinCacheDimOrigin height).step (steinerUnaryThinCacheOriginStart height input) (some origin)
      ((steinerUnaryThinCacheOriginClock height).eval input.length))
    (framed : ∀ i, (steinerUnaryThinGraphFieldsStart
      (steinerUnaryOriginalLateGraph graph).reverse
      (steinerUnaryThinCacheSamplesKeys (steinerUnaryCanonicalArcSeedPairRequest graph.toFinset records)).reverse
      (origin.stk 9)).stk i=origin.stk (thinCacheDimSlots i)) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let keys := steinerUnaryThinCacheSamplesKeys (steinerUnaryCanonicalArcSeedPairRequest graph.toFinset records)
    let final := steinerUnaryThinGraphFieldsHalted graphWord keys (origin.stk 9) n graph.toFinset.card
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (steinerUnaryThinCacheDimensionsReady height origin final)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  intro graphWord keys final
  let initial := steinerUnaryThinGraphFieldsStart graphWord.reverse keys.reverse (origin.stk 9)
  have scan := thinCacheDimOriginRun height input originRun
  have branch := thinCacheDimGateYes height origin ended reset ready initial rfl rfl framed
  have run := steinerUnaryThinGraphFieldsMachine_cache graph records (origin.stk 9)
  have child := StackIndexEmbedding.mountedReturn_run thinCacheDimSlots thinCacheDimFieldsTag .finish origin.stk
    (base := ThinCacheDimFields.m) (host := thinCacheDimProgram height) (fun _ => rfl) run
  change ThinCacheDimRun (thinCacheDimFieldsMounted height origin initial) (thinCacheDimFieldsMounted height origin final)
    (steinerUnaryThinGraphFieldsTime graphWord keys n) at child
  have stop : ThinCacheDimRun (thinCacheDimFieldsMounted height origin final)
      (steinerUnaryThinCacheDimensionsReady height origin final) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have label : (thinCacheDimFieldsMounted height origin final).l=some ThinCacheDimLabel.finish :=
      thinCacheDimFieldsTag.returningConfiguration_label_of_halt .finish final rfl
    change ((thinCacheDimFieldsMounted height origin final).l.map fun l => TM2.stepAux (thinCacheDimProgram height l)
      (thinCacheDimFieldsMounted height origin final).var (thinCacheDimFieldsMounted height origin final).stk)=_
    rw [label,thinCacheDimFieldsMounted_tapes]
    rfl
  have all := thinCacheDimThen (thinCacheDimThen (thinCacheDimThen scan branch) child) stop
  let work := (steinerUnaryThinCacheOriginClock height).eval input.length
  let growth := steinerFinTM2PushBound (ThinCacheDimOrigin height)
  have graphExtent := steinerFinTM2FrameLength_le (ThinCacheDimOrigin height) originRun 1
  have keyExtent := steinerFinTM2FrameLength_le (ThinCacheDimOrigin height) originRun 10
  have G : graphWord.reverse=origin.stk 1 := framed 0
  have K : keys.reverse=origin.stk 10 := framed 1
  rw [← G,List.length_reverse] at graphExtent
  rw [← K,List.length_reverse] at keyExtent
  change graphWord.length≤0+growth*work at graphExtent
  change keys.length≤0+growth*work at keyExtent
  have enough : n≤graphWord.length := by
    change n≤(steinerUnaryOriginalLateGraph graph).length
    rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
    change n≤(List.replicate n (steinerGraphSeedWordSymbol (some true))++
      steinerGraphSeedWordSymbol none::(encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol).length
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change work+1+steinerUnaryThinGraphFieldsTime graphWord keys n+1≤_
  simp only [steinerUnaryThinCacheDimensionsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change work+1+steinerUnaryThinGraphFieldsTime graphWord keys n+1≤work+4*(input.length+growth*work)+6
  unfold steinerUnaryThinGraphFieldsTime
  omega

private abbrev ThinCacheDimSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- The decoded original-cache reply with its graph counts on their live tapes. -/
noncomputable def steinerUnaryThinCacheDimensionsAccepted (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinCacheDimSeed graph.toFinset height) : (ThinCacheDimHost height).Cfg :=
  let G := graph.toFinset
  let values := completeSteinerSeedFieldLists G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
    (steinerArcIndex G) seed
  let records := fun i : Fin G.card => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
  let tail := values.2.2.2.map (steinerGraphSeedWordSymbol ∘ some)++Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
  let rows := steinerUnaryCanonicalArcSeedPairRequest G records
  let sampleArchive := (steinerUnaryThinCacheSamplesAnswer rows).reverse
  let keys := steinerUnaryThinCacheSamplesKeys rows
  let packet := steinerUnaryThinCachePacketHalted .ready tail (steinerUnaryThinCacheGraph graph).reverse
    (encodeSteinerGraphSeedEarlyValues values.1).reverse (encodeSteinerSeedIndexUnaryField values.2.1).reverse sampleArchive keys.reverse
  let origin := steinerUnaryThinCacheOriginHalted height packet
  steinerUnaryThinCacheDimensionsReady height origin
    (steinerUnaryThinGraphFieldsHalted (steinerUnaryOriginalLateGraph graph) keys sampleArchive n G.card)

/-- On an accepted original seed, compute the counts from the actual initialized cache. -/
noncomputable def steinerUnaryThinCacheDimensionsMachine_ready (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool) (seed : ThinCacheDimSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let G := graph.toFinset
    let values := completeSteinerSeedFieldLists G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
      (steinerArcIndex G) seed
    let records := fun i : Fin G.card => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
    let tail := values.2.2.2.map (steinerGraphSeedWordSymbol ∘ some)++Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let rows := steinerUnaryCanonicalArcSeedPairRequest G records
    let sampleArchive := (steinerUnaryThinCacheSamplesAnswer rows).reverse
    let keys := steinerUnaryThinCacheSamplesKeys rows
    let packet := steinerUnaryThinCachePacketHalted .ready tail (steinerUnaryThinCacheGraph graph).reverse
      (encodeSteinerGraphSeedEarlyValues values.1).reverse (encodeSteinerSeedIndexUnaryField values.2.1).reverse sampleArchive keys.reverse
    let origin := steinerUnaryThinCacheOriginHalted height packet
    let final := steinerUnaryThinGraphFieldsHalted (steinerUnaryOriginalLateGraph graph) keys sampleArchive n G.card
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (steinerUnaryThinCacheDimensionsReady height origin final)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  intro tape input G values records tail rows sampleArchive keys packet origin final
  have initialized := steinerUnaryThinCacheOriginMachine_ready height graph bits external seed decoded
  apply thinCacheDimAccepted height graph records input origin rfl rfl rfl initialized
  intro i
  fin_cases i <;> rfl

private noncomputable def thinCacheDimRejected (height : ℕ) (input : ThinCacheDimWord)
    (origin : (ThinCacheDimOrigin height).Cfg) (ended : origin.l=none) (reset : origin.var=(ThinCacheDimOrigin height).initialState)
    (reject : (origin.stk 4).head?≠some (steinerLateSeedStatusTag .ready))
    (run : EvalsToInTime (ThinCacheDimOrigin height).step (steinerUnaryThinCacheOriginStart height input) (some origin)
      ((steinerUnaryThinCacheOriginClock height).eval input.length)) :
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (steinerUnaryThinCacheDimensionsFailed height origin)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  have all := thinCacheDimThen (thinCacheDimOriginRun height input run) (thinCacheDimGateNo height origin ended reset reject)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryThinCacheDimensionsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- A sample shortage preserves the initializer's exact return and skips graph field generation. -/
noncomputable def steinerUnaryThinCacheDimensionsMachine_sampleShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length<steinerBitBudget graph.toFinset height) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let packet := steinerUnaryThinCachePacketHalted .sampleShort [] (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let origin := steinerUnaryThinCacheOriginHalted height packet
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (steinerUnaryThinCacheDimensionsFailed height origin)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  intro input packet origin
  have reject : (origin.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .sampleShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact thinCacheDimRejected height input origin rfl rfl reject (steinerUnaryThinCacheOriginMachine_sampleShort height graph tape short)

/-- A failed complete-budget decode preserves the exact unread external bits and status. -/
noncomputable def steinerUnaryThinCacheDimensionsMachine_decoderShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none) :
    let input := encodeSteinerUnaryGraphSeedStart graph (List.ofFn bits++external)
    let tail := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let packet := steinerUnaryThinCachePacketHalted .decoderShort tail (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    let origin := steinerUnaryThinCacheOriginHalted height packet
    ThinCacheDimRun (steinerUnaryThinCacheDimensionsStart height input) (steinerUnaryThinCacheDimensionsFailed height origin)
      ((steinerUnaryThinCacheDimensionsClock height).eval input.length) := by
  intro input tail packet origin
  have reject : (origin.stk 4).head?≠some (steinerLateSeedStatusTag .ready) := by
    change some (steinerLateSeedStatusTag .decoderShort)≠some (steinerLateSeedStatusTag .ready)
    decide
  exact thinCacheDimRejected height input origin rfl rfl reject
    (steinerUnaryThinCacheOriginMachine_decoderShort height graph bits external decoded)

/-- The ready machine's graph and count output ports have their exact contents. -/
theorem steinerUnaryThinCacheDimensionsReady_counts (height : ℕ) (origin : (ThinCacheDimOrigin height).Cfg)
    (graph keys sampleArchive : ThinCacheDimWord) (n m : ℕ) :
    let result := steinerUnaryThinCacheDimensionsReady height origin (steinerUnaryThinGraphFieldsHalted graph keys sampleArchive n m)
    result.stk 13=List.replicate n (steinerGraphSeedWordSymbol (some true)) ∧
      result.stk 14=List.replicate m (steinerGraphSeedWordSymbol (some true)) := by
  intro result
  constructor
  · change StackIndexEmbedding.tapesAt thinCacheDimSlots (steinerUnaryThinGraphFieldsHalted graph keys sampleArchive n m).stk
      origin.stk (thinCacheDimSlots 5)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl
  · change StackIndexEmbedding.tapesAt thinCacheDimSlots (steinerUnaryThinGraphFieldsHalted graph keys sampleArchive n m).stk
      origin.stk (thinCacheDimSlots 6)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl

/-- A decoded original reply exposes the ready tag and both exact unary counts. -/
theorem steinerUnaryThinCacheDimensionsAccepted_counts (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinCacheDimSeed graph.toFinset height) :
    let reply := steinerUnaryThinCacheDimensionsAccepted height graph external seed
    reply.stk 4=[steinerLateSeedStatusTag .ready] ∧
      reply.stk 13=List.replicate n (steinerGraphSeedWordSymbol (some true)) ∧
      reply.stk 14=List.replicate graph.toFinset.card (steinerGraphSeedWordSymbol (some true)) := by
  intro reply
  constructor
  · dsimp only [reply,steinerUnaryThinCacheDimensionsAccepted,steinerUnaryThinCacheDimensionsReady]
    rw [StackIndexEmbedding.tapesAt_extra]
    · rfl
    · exact (by decide : ∀ port : Fin 7, thinCacheDimSlots port ≠ 4)
  · unfold reply steinerUnaryThinCacheDimensionsAccepted
    exact steinerUnaryThinCacheDimensionsReady_counts _ _ _ _ _ _ _

/-- The live fields are the exact canonical thin samples and graph keys, beside the original graph. -/
theorem steinerUnaryThinCacheDimensionsAccepted_fields (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (external : List Bool) (seed : ThinCacheDimSeed graph.toFinset height) :
    let G := graph.toFinset
    let records := fun i : Fin G.card => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
    let reply := steinerUnaryThinCacheDimensionsAccepted height graph external seed
    reply.stk 9=(encodeSteinerUnaryThinRoundingSampleStream (steinerUnaryThinCacheCanonicalSamples G records)).reverse ∧
      reply.stk 11=steinerUnaryOriginalLateGraph graph ∧
      reply.stk 12=encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G) := by
  intro G records reply
  let rows := steinerUnaryCanonicalArcSeedPairRequest G records
  let samples := (steinerUnaryThinCacheSamplesAnswer rows).reverse
  let keys := steinerUnaryThinCacheSamplesKeys rows
  let fields := steinerUnaryThinGraphFieldsHalted (steinerUnaryOriginalLateGraph graph) keys samples n G.card
  have atPort (port : Fin 7) :
      reply.stk (thinCacheDimSlots port)=fields.stk port := by
    dsimp only [reply,steinerUnaryThinCacheDimensionsAccepted,steinerUnaryThinCacheDimensionsReady]
    rw [StackIndexEmbedding.tapesAt_image]
  have sampleField : reply.stk 9=samples := atPort 2
  have graphField : reply.stk 11=steinerUnaryOriginalLateGraph graph := atPort 3
  have keyField : reply.stk 12=keys := atPort 4
  refine ⟨sampleField.trans ?_,graphField,keyField.trans ?_⟩
  · exact congrArg List.reverse (steinerUnaryThinCacheSamplesAnswer_canonical G records)
  · exact steinerUnaryThinCacheSamplesKeys_canonical G records

end OnlineReachabilityPreservers
