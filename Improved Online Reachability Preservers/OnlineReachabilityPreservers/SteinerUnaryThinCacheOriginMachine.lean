import OnlineReachabilityPreservers.SteinerUnaryThinCachePacketMachine
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Compute the native thin cache from one original graph and a supplied finite seed tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOriginSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinOriginWord := List ThinOriginSymbol
private abbrev ThinOriginInit (height : ℕ) := steinerUnaryGraphSeedCacheMachine height
private abbrev ThinOriginPacket := steinerUnaryThinCachePacketMachine
private abbrev ThinOriginPorts := Fin (11+23)
private instance : Fintype ThinOriginSymbol := ThinOriginPacket.Γk₀Fin
private instance : Fintype (ThinOriginInit 0).Λ := (ThinOriginInit 0).ΛFin
private instance : Fintype (ThinOriginInit 0).σ := (ThinOriginInit 0).σFin
private instance : Fintype ThinOriginPacket.Λ := ThinOriginPacket.ΛFin
private instance : Fintype ThinOriginPacket.σ := ThinOriginPacket.σFin

private inductive ThinOriginLabel where
  | initialize (state : (ThinOriginInit 0).Λ)
  | packet (state : ThinOriginPacket.Λ)
  | finish
  deriving Fintype

private abbrev ThinOriginRegister := (ThinOriginInit 0).σ × ThinOriginPacket.σ
private abbrev ThinOriginCode := StackMachineTag.Program ThinOriginPorts ThinOriginSymbol ThinOriginLabel ThinOriginRegister
private def thinOriginInitial : ThinOriginRegister := ((ThinOriginInit 0).initialState,ThinOriginPacket.initialState)
private def thinOriginEntry : ThinOriginLabel := .packet ThinOriginPacket.main
private def thinOriginSlots : Fin 11 ↪ ThinOriginPorts := Fin.castAddEmb 23

private def thinOriginInitTag : StackMachineTag ThinOriginSymbol ThinOriginSymbol (ThinOriginInit 0).Λ ThinOriginLabel
    (ThinOriginInit 0).σ ThinOriginRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister init := (init,ThinOriginPacket.initialState)
  readRegister := Prod.fst
  writeLabel := .initialize
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginPacketTag : StackMachineTag ThinOriginSymbol ThinOriginSymbol ThinOriginPacket.Λ ThinOriginLabel
    ThinOriginPacket.σ ThinOriginRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister packet := ((ThinOriginInit 0).initialState,packet)
  readRegister := Prod.snd
  writeLabel := .packet
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOriginProgram (height : ℕ) : ThinOriginLabel → ThinOriginCode
  | .initialize state => thinOriginInitTag.returningStatement thinOriginEntry ((ThinOriginInit height).m state)
  | .packet state => StackIndexEmbedding.statement thinOriginSlots
    (thinOriginPacketTag.returningStatement .finish (ThinOriginPacket.m state))
  | .finish => load (fun _ => thinOriginInitial) halt

/-- Reuse the initialization tapes and pass the live cache word to the thin packet worker. -/
abbrev steinerUnaryThinCacheOriginMachine (height : ℕ) : FinTM2 where
  K := ThinOriginPorts
  k₀ := 5
  k₁ := 9
  Γ _ := ThinOriginSymbol
  Λ := ThinOriginLabel
  σ := ThinOriginRegister
  main := .initialize (ThinOriginInit height).main
  initialState := thinOriginInitial
  m := thinOriginProgram height

private abbrev ThinOriginHost := steinerUnaryThinCacheOriginMachine
private abbrev ThinOriginRun {height : ℕ} (first last : (ThinOriginHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThinOriginHost height).step first (some last) ticks

/-- The single original graph-and-seed word starts the cache computation. -/
def steinerUnaryThinCacheOriginStart (height : ℕ) (input : ThinOriginWord) : (ThinOriginHost height).Cfg :=
  ⟨some (ThinOriginHost height).main,thinOriginInitial,fun i => if i=5 then input else []⟩

/-- The entire thin packet frame remains on the live lower bank when the origin worker returns. -/
def steinerUnaryThinCacheOriginHalted (height : ℕ) (packet : ThinOriginPacket.Cfg) : (ThinOriginHost height).Cfg :=
  ⟨none,thinOriginInitial,Fin.addCases packet.stk (fun _ => [])⟩

private def thinOriginThen {height : ℕ} {first middle last : (ThinOriginHost height).Cfg} {x y : ℕ}
    (before : ThinOriginRun first middle x) (after : ThinOriginRun middle last y) : ThinOriginRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinOriginPacketMounted (height : ℕ) (packet : ThinOriginPacket.Cfg) : (ThinOriginHost height).Cfg :=
  StackIndexEmbedding.mountedReturn thinOriginSlots thinOriginPacketTag .finish (fun _ => []) packet

private theorem thinOriginPacketMounted_tapes (height : ℕ) (packet : ThinOriginPacket.Cfg) :
    (thinOriginPacketMounted height packet).stk = Fin.addCases packet.stk (fun _ => []) := by
  change StackIndexEmbedding.tapesAt thinOriginSlots (fun p => (packet.stk p).map id) (fun _ => []) = _
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    rw [Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinOriginSlots packet.stk (fun _ => []) (thinOriginSlots i)=packet.stk i
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [Fin.addCases_right,StackIndexEmbedding.tapesAt_extra]
    intro p same
    have values := congrArg Fin.val same
    change p.val=11+i.val at values
    omega

private noncomputable def thinOriginInitMounted (height : ℕ) (cfg : (ThinOriginInit height).Cfg) : (ThinOriginHost height).Cfg :=
  thinOriginInitTag.returningConfiguration thinOriginEntry cfg

private theorem thinOriginInitMounted_tapes (height : ℕ) (cfg : (ThinOriginInit height).Cfg) :
    (thinOriginInitMounted height cfg).stk=cfg.stk := by
  change (fun i => (cfg.stk i).map id)=cfg.stk
  simp

private noncomputable def thinOriginInitializerRun (height : ℕ) {input output : ThinOriginWord} {time : ℕ}
    (run : TM2OutputsInTime (ThinOriginInit height) input (some output) time) :
    ThinOriginRun (steinerUnaryThinCacheOriginStart height input)
      (thinOriginPacketMounted height (steinerUnaryThinCachePacketStart output)) time := by
  let last := haltList (ThinOriginInit height) output
  let first := initList (ThinOriginInit height) input
  let lift := thinOriginInitMounted height
  have step {before after : (ThinOriginInit height).Cfg} (thisStep : (ThinOriginInit height).step before=some after) :
      (ThinOriginHost height).step (lift before)=some (lift after) := by
    exact thinOriginInitTag.step_embedded_return thinOriginEntry (host:=thinOriginProgram height)
      (fun _ => rfl) thisStep
  have trace := iterate_map_some lift (fun move => step move) run.steps run.evals_in_steps
  have started : lift first = steinerUnaryThinCacheOriginStart height input := by
    have tapes := thinOriginInitMounted_tapes height first
    have inputTape : first.stk=(fun i : ThinOriginPorts => if i=5 then input else []) := by
      funext i
      fin_cases i <;> rfl
    rw [inputTape] at tapes
    exact congrArg (fun stk : ThinOriginPorts → ThinOriginWord =>
      (⟨some (ThinOriginHost height).main,thinOriginInitial,stk⟩ : (ThinOriginHost height).Cfg)) tapes
  have scanned : lift last = thinOriginPacketMounted height (steinerUnaryThinCachePacketStart output) := by
    have before := thinOriginInitMounted_tapes height last
    have after := thinOriginPacketMounted_tapes height (steinerUnaryThinCachePacketStart output)
    rw [steinerUnaryThinCachePacketStart_stk] at after
    have agree : last.stk=Fin.addCases (motive := fun _ : ThinOriginPorts => ThinOriginWord)
        (fun i : Fin 11 => if i=0 then output else []) (fun _ : Fin 23 => []) := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun stk : ThinOriginPorts → ThinOriginWord =>
      (⟨some thinOriginEntry,thinOriginInitial,stk⟩ : (ThinOriginHost height).Cfg)) (before.trans (agree.trans after.symm))
  change (flip bind (ThinOriginHost height).step)^[run.steps] (some (lift first))=some (lift last) at trace
  rw [started,scanned] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

/-- Include the original graph-to-cache clock and the linear scan of its actual output. -/
noncomputable def steinerUnaryThinCacheOriginClock (height : ℕ) : Polynomial ℕ :=
  let cache := steinerUnaryGraphSeedCachePolynomial height
  let growth := Polynomial.C (steinerFinTM2PushBound (ThinOriginInit height))
  cache+Polynomial.C 7*(Polynomial.X+growth*cache)+Polynomial.C 4

private noncomputable def thinOriginCompose (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    {cache : ThinOriginWord} (cacheEq : steinerUnaryGraphSeedCacheAnswer height graph tape=cache)
    {packet : ThinOriginPacket.Cfg} (halted : packet.l=none) {time : ℕ}
    (finish : EvalsToInTime ThinOriginPacket.step (steinerUnaryThinCachePacketStart cache) (some packet) time)
    (size : time ≤ 7*cache.length+3) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    ThinOriginRun (steinerUnaryThinCacheOriginStart height input) (steinerUnaryThinCacheOriginHalted height packet)
      ((steinerUnaryThinCacheOriginClock height).eval input.length) := by
  intro input
  let first := steinerUnaryGraphSeedCacheMachine_run height graph tape
  change TM2OutputsInTime (ThinOriginInit height) input
    (some (steinerUnaryGraphSeedCacheAnswer height graph tape)) _ at first
  rw [cacheEq] at first
  let P := steinerUnaryGraphSeedCachePolynomial height
  have initializer : TM2OutputsInTime (ThinOriginInit height) input (some cache) (P.eval input.length) := by
    simpa only [P,steinerUnaryGraphSeedCachePolynomial_eval] using first
  have initialized := thinOriginInitializerRun height initializer
  have decoded := StackIndexEmbedding.mountedReturn_run thinOriginSlots thinOriginPacketTag .finish (fun _ => [])
    (host := thinOriginProgram height) (fun _ => rfl) finish
  change ThinOriginRun (thinOriginPacketMounted height (steinerUnaryThinCachePacketStart cache))
    (thinOriginPacketMounted height packet) time at decoded
  have tag : (thinOriginPacketMounted height packet).l=some ThinOriginLabel.finish := by
    exact thinOriginPacketTag.returningConfiguration_label_of_halt .finish packet halted
  have stop : ThinOriginRun (thinOriginPacketMounted height packet) (steinerUnaryThinCacheOriginHalted height packet) 1 := by
    have moved : (ThinOriginHost height).step (thinOriginPacketMounted height packet)=
        some (steinerUnaryThinCacheOriginHalted height packet) := by
      change ((thinOriginPacketMounted height packet).l.map (fun label => TM2.stepAux
        (thinOriginProgram height label) (thinOriginPacketMounted height packet).var (thinOriginPacketMounted height packet).stk)) = _
      rw [tag,thinOriginPacketMounted_tapes]
      rfl
    exact ⟨⟨1,moved⟩,le_rfl⟩
  have all := thinOriginThen (thinOriginThen initialized decoded) stop
  have extent := steinerFinTM2OutputLength_le (ThinOriginInit height) initializer
  have bank := Nat.mul_le_mul_left 7 extent
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change P.eval input.length+time+1≤_
  simp only [steinerUnaryThinCacheOriginClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  change P.eval input.length+time+1 ≤ P.eval input.length+7*(input.length+steinerFinTM2PushBound (ThinOriginInit height)*P.eval input.length)+4
  omega

private abbrev ThinOriginSeed {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :=
  (EarlyRoundSample G height × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

/-- An accepted tape gives the rounding sample bits, the original arc keys and both original unread suffixes. -/
noncomputable def steinerUnaryThinCacheOriginMachine_ready (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (seed : ThinOriginSeed graph.toFinset height)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=some seed) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let G := graph.toFinset
    let fields := completeSteinerSeedFieldLists G height (steinerEarlyCoordinateIndex G height) (steinerVertexIndex (Fin n))
      (steinerArcIndex G) seed
    let records := fun i : Fin G.card => (seed.1.2.2 ((steinerArcIndex G).symm i),seed.2.1.2 ((steinerArcIndex G).symm i))
    let suffix := fields.2.2.2.map (steinerGraphSeedWordSymbol ∘ some)++Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let rows := steinerUnaryCanonicalArcSeedPairRequest G records
    let packet := steinerUnaryThinCachePacketHalted .ready suffix (steinerUnaryThinCacheGraph graph).reverse
      (encodeSteinerGraphSeedEarlyValues fields.1).reverse (encodeSteinerSeedIndexUnaryField fields.2.1).reverse
      (steinerUnaryThinCacheSamplesAnswer rows).reverse (steinerUnaryThinCacheSamplesKeys rows).reverse
    ThinOriginRun (steinerUnaryThinCacheOriginStart height input) (steinerUnaryThinCacheOriginHalted height packet)
      ((steinerUnaryThinCacheOriginClock height).eval input.length) := by
  intro tape input G fields records suffix rows packet
  have exactCache : steinerUnaryGraphSeedCacheAnswer height graph tape=
      encodeSteinerUnarySeedCacheAnswer graph fields.1 fields.2.1 records suffix := by
    change steinerUnaryGraphSeedCacheAnswer height graph (List.ofFn bits++external)=_
    rw [steinerUnaryGraphSeedCacheAnswer_prefix,decoded]
    rfl
  have converted := steinerUnaryThinCachePacketMachine_ready graph fields.1 fields.2.1 records suffix
  exact thinOriginCompose height graph tape exactCache rfl converted le_rfl

/-- A tape shorter than the source budget returns the exact sampler status and canonical arc archive. -/
noncomputable def steinerUnaryThinCacheOriginMachine_sampleShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget graph.toFinset height) :
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let packet := steinerUnaryThinCachePacketHalted .sampleShort [] (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    ThinOriginRun (steinerUnaryThinCacheOriginStart height input) (steinerUnaryThinCacheOriginHalted height packet)
      ((steinerUnaryThinCacheOriginClock height).eval input.length) := by
  intro input packet
  have state := steinerUnaryGraphSeedCacheAnswer_short height graph tape short
  have converted := steinerUnaryThinCachePacketMachine_failed graph none
  apply thinOriginCompose height graph tape state rfl converted
  change (encodeSteinerUnarySeedCacheFrame graph []).length+2 ≤ 7*(encodeSteinerUnarySeedCacheFrame graph []).length+3
  omega

/-- A fully supplied tape can exhaust retries in the decoder, preserving its unread external bits. -/
noncomputable def steinerUnaryThinCacheOriginMachine_decoderShort (height : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget graph.toFinset height) → Bool) (external : List Bool)
    (decoded : decodeCompleteSteinerSeed graph.toFinset height (steinerEarlyCoordinateIndex graph.toFinset height)
      (steinerVertexIndex (Fin n)) (steinerArcIndex graph.toFinset) (List.ofFn bits)=none) :
    let tape := List.ofFn bits++external
    let input := encodeSteinerUnaryGraphSeedStart graph tape
    let suffix := Sum.inl ()::external.map (steinerGraphSeedWordSymbol ∘ some)
    let packet := steinerUnaryThinCachePacketHalted .decoderShort suffix (steinerUnaryThinCacheGraph graph).reverse
      (steinerUnaryThinCacheKeys graph).reverse [] [] []
    ThinOriginRun (steinerUnaryThinCacheOriginStart height input) (steinerUnaryThinCacheOriginHalted height packet)
      ((steinerUnaryThinCacheOriginClock height).eval input.length) := by
  intro tape input suffix packet
  have exactCache : steinerUnaryGraphSeedCacheAnswer height graph tape=encodeSteinerUnarySeedCacheFrame graph suffix := by
    change steinerUnaryGraphSeedCacheAnswer height graph (List.ofFn bits++external)=_
    rw [steinerUnaryGraphSeedCacheAnswer_prefix,decoded]
    rfl
  have converted := steinerUnaryThinCachePacketMachine_failed graph (some external)
  apply thinOriginCompose height graph tape exactCache rfl converted
  change (encodeSteinerUnarySeedCacheFrame graph suffix).length+2 ≤ 7*(encodeSteinerUnarySeedCacheFrame graph suffix).length+3
  omega

end OnlineReachabilityPreservers
