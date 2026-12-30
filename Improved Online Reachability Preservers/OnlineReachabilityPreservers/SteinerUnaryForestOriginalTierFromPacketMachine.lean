import OnlineReachabilityPreservers.SteinerUnaryForestOriginalTierPacketMachine

/-! Run the original tier worker after assembling its packet from one coordinate word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev TierFromPacketSymbol := SteinerForestOriginalTierPacketSymbol
private def tierFromPacketWire (token : SteinerForestOriginalRankedTierSymbol) : TierFromPacketSymbol := Sum.inr (Sum.inl token)

/-- The input frames the original graph, arrivals and seed around a single copy of the leg. -/
def encodeSteinerUnaryForestOriginalTierFromPacket (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestOriginalTierPacketSymbol :=
  encodeSteinerForestOriginalTierPacket (steinerForestOriginalTierPacketInput h graph arrivals tape coords)

/-- The worker returns the same verdict, capacity code and suffix or the exact exhaustion reply. -/
def steinerUnaryForestOriginalTierFromPacketAnswer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply) : List SteinerForestOriginalTierPacketSymbol :=
  (steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords reply).map tierFromPacketWire

private abbrev TierFromPacketAssembler := steinerUnaryForestOriginalTierPacketMachine
private abbrev TierFromPacketWorker (h : ℕ) := steinerUnaryForestOriginalRankedTierMachine h
private abbrev TierFromPacketWorkerLabel := (TierFromPacketWorker 0).Λ
private abbrev TierFromPacketWorkerRegister := (TierFromPacketWorker 0).σ
private instance : Fintype TierFromPacketAssembler.Λ := TierFromPacketAssembler.ΛFin
private instance : Fintype TierFromPacketAssembler.σ := TierFromPacketAssembler.σFin
private instance : Fintype TierFromPacketWorkerLabel := (TierFromPacketWorker 0).ΛFin
private instance : Fintype TierFromPacketWorkerRegister := (TierFromPacketWorker 0).σFin

private inductive TierFromPacketLabel where
  | assemble (label : TierFromPacketAssembler.Λ) | worker (label : TierFromPacketWorkerLabel) | finish
  deriving Fintype

private abbrev TierFromPacketRegister := TierFromPacketAssembler.σ × TierFromPacketWorkerRegister
private abbrev TierFromPacketCode := StackMachineTag.Program (Fin 88) TierFromPacketSymbol TierFromPacketLabel TierFromPacketRegister

private def tierFromPacketInitial : TierFromPacketRegister := (TierFromPacketAssembler.initialState,(TierFromPacketWorker 0).initialState)
private def tierFromPacketAssembleEntry : TierFromPacketLabel := .assemble TierFromPacketAssembler.main
private def tierFromPacketWorkerEntry : TierFromPacketLabel := .worker (TierFromPacketWorker 0).main
private def tierFromPacketAssembleSlots : Fin 5 ↪ Fin 88 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (4 : Fin 88) 32).toEmbedding
private def tierFromPacketWorkerSlots : Fin 88 ↪ Fin 88 := (Equiv.refl (Fin 88)).toEmbedding

private def tierFromPacketAssembleTag : StackMachineTag TierFromPacketSymbol TierFromPacketSymbol TierFromPacketAssembler.Λ
    TierFromPacketLabel TierFromPacketAssembler.σ TierFromPacketRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,(TierFromPacketWorker 0).initialState)
  readRegister := Prod.fst
  writeLabel := .assemble
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def tierFromPacketWorkerTag : StackMachineTag SteinerForestOriginalRankedTierSymbol TierFromPacketSymbol TierFromPacketWorkerLabel
    TierFromPacketLabel TierFromPacketWorkerRegister TierFromPacketRegister where
  writeSymbol := tierFromPacketWire
  readSymbol
    | .inr (.inl token) => some token
    | _ => none
  writeRegister r := (TierFromPacketAssembler.initialState,r)
  readRegister := Prod.snd
  writeLabel := .worker
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def tierFromPacketProgram (h : ℕ) : TierFromPacketLabel → TierFromPacketCode
  | .assemble label => StackIndexEmbedding.statement tierFromPacketAssembleSlots
      (tierFromPacketAssembleTag.returningStatement tierFromPacketWorkerEntry (TierFromPacketAssembler.m label))
  | .worker label => StackIndexEmbedding.statement tierFromPacketWorkerSlots
      (tierFromPacketWorkerTag.returningStatement .finish ((TierFromPacketWorker h).m label))
  | .finish => load (fun _ => tierFromPacketInitial) halt

/-- The assembled word is installed at the worker's input without an intervening copy. -/
abbrev steinerUnaryForestOriginalTierFromPacketMachine (h : ℕ) : FinTM2 where
  K := Fin 88
  k₀ := 0
  k₁ := 0
  Γ _ := TierFromPacketSymbol
  Λ := TierFromPacketLabel
  σ := TierFromPacketRegister
  m := tierFromPacketProgram h
  initialState := tierFromPacketInitial
  main := tierFromPacketAssembleEntry

private def tierFromPacketEmpty : Fin 88 → List TierFromPacketSymbol := fun _ => []
private def tierFromPacketCfg (h : ℕ) (label : Option TierFromPacketLabel) (port : Fin 88) (word : List TierFromPacketSymbol) :
    (steinerUnaryForestOriginalTierFromPacketMachine h).Cfg :=
  ⟨label,tierFromPacketInitial,Function.update tierFromPacketEmpty port word⟩

private abbrev TierFromPacketRun {h : ℕ} (a b : (steinerUnaryForestOriginalTierFromPacketMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalTierFromPacketMachine h).step a (some b) time

private def tierFromPacketThen {h : ℕ} {a b c : (steinerUnaryForestOriginalTierFromPacketMachine h).Cfg} {x y : ℕ}
    (first : TierFromPacketRun (h := h) a b x) (second : TierFromPacketRun (h := h) b c y) : TierFromPacketRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private noncomputable def tierFromPacketAssemble (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
    let frame := (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).map tierFromPacketWire
    TierFromPacketRun (h := h) (tierFromPacketCfg h (some tierFromPacketAssembleEntry) 0 raw)
      (tierFromPacketCfg h (some tierFromPacketWorkerEntry) 32 frame) (5*raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let frame := (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).map tierFromPacketWire
  have spare (slot : Fin 5) : tierFromPacketEmpty (tierFromPacketAssembleSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_singleton tierFromPacketAssembleSlots tierFromPacketAssembleTag tierFromPacketWorkerEntry
    tierFromPacketEmpty spare rfl (initList TierFromPacketAssembler raw) 0 raw tierFromPacketAssembleEntry tierFromPacketInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton tierFromPacketAssembleSlots tierFromPacketAssembleTag tierFromPacketWorkerEntry
    tierFromPacketEmpty spare rfl (haltList TierFromPacketAssembler frame) 4 frame tierFromPacketWorkerEntry tierFromPacketInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime TierFromPacketAssembler raw (some frame) (5*raw.length) :=
    steinerUnaryForestOriginalTierPacketMachine_run_original h graph arrivals tape coords
  have run := StackIndexEmbedding.mountedReturn_run tierFromPacketAssembleSlots tierFromPacketAssembleTag tierFromPacketWorkerEntry tierFromPacketEmpty
    (base := TierFromPacketAssembler.m) (host := tierFromPacketProgram h) (fun _ => rfl) child
  rw [input,output] at run
  exact run

private noncomputable def tierFromPacketRunWorker (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
    let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
    TierFromPacketRun (h := h) (tierFromPacketCfg h (some tierFromPacketWorkerEntry) 32 (raw.map tierFromPacketWire))
      (tierFromPacketCfg h (some .finish) 0 out) ((steinerUnaryForestOriginalRankedTierClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
  let out := steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords reply
  have spare (slot : Fin 88) : tierFromPacketEmpty (tierFromPacketWorkerSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_mappedSingleton tierFromPacketWorkerSlots tierFromPacketWorkerTag .finish tierFromPacketEmpty spare
    (initList (TierFromPacketWorker h) raw) 32 raw tierFromPacketWorkerEntry tierFromPacketInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_mappedSingleton tierFromPacketWorkerSlots tierFromPacketWorkerTag .finish tierFromPacketEmpty spare
    (haltList (TierFromPacketWorker h) out) 0 out .finish tierFromPacketInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (TierFromPacketWorker h) raw (some out) ((steinerUnaryForestOriginalRankedTierClock h).eval raw.length) :=
    steinerUnaryForestOriginalRankedTierMachine_run h graph arrivals tape coords reply valid
  have run := StackIndexEmbedding.mountedReturn_run tierFromPacketWorkerSlots tierFromPacketWorkerTag .finish tierFromPacketEmpty
    (base := (TierFromPacketWorker h).m) (host := tierFromPacketProgram h) (fun _ => rfl) child
  rw [input,output] at run
  exact run

private theorem tierFromPacketLength (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length ≤
      2*(encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords).length := by
  have size := steinerUnaryForestOriginalTierPacketAnswer_length_le (steinerForestOriginalTierPacketInput h graph arrivals tape coords)
  change ((steinerForestOriginalTierPacket (steinerForestOriginalTierPacketHead h graph arrivals) (encodeSteinerForestSeedLegCoordinates coords)
    (steinerForestOriginalTierPacketTail graph tape)).map tierFromPacketWire).length ≤ _ at size
  rw [steinerForestOriginalTierPacket_eq,List.length_map] at size
  exact size

private theorem tierFromPacketPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

/-- The assembled worker input has at most twice the length of the single-coordinate packet. -/
noncomputable def steinerUnaryForestOriginalTierFromPacketClock (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 5*Polynomial.X+(steinerUnaryForestOriginalRankedTierClock h).comp (Polynomial.C 2*Polynomial.X)+Polynomial.C 1

noncomputable def steinerUnaryForestOriginalTierFromPacketMachine_run (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
    let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
    TM2OutputsInTime (steinerUnaryForestOriginalTierFromPacketMachine h) raw (some out)
      ((steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
  let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply
  let worker := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
  let host := steinerUnaryForestOriginalTierFromPacketMachine h
  have first := tierFromPacketAssemble h graph arrivals tape coords
  have second := tierFromPacketRunWorker h graph arrivals tape coords reply valid
  have finish : TierFromPacketRun (h := h) (tierFromPacketCfg h (some .finish) 0 out) (tierFromPacketCfg h none 0 out) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := tierFromPacketThen (tierFromPacketThen first second) finish
  have input : tierFromPacketCfg h (some tierFromPacketAssembleEntry) 0 raw = initList host raw := by
    apply congrArg (TM2.Cfg.mk (some tierFromPacketAssembleEntry) tierFromPacketInitial)
    funext slot
    by_cases zero : slot = 0
    · subst slot
      rfl
    · change Function.update tierFromPacketEmpty 0 raw slot = (initList host raw).stk slot
      rw [Function.update_of_ne zero]
      have different : slot ≠ host.k₀ := zero
      simp only [initList,dite_eq_right different,tierFromPacketEmpty]
  have output : tierFromPacketCfg h none 0 out = haltList host out := by
    apply congrArg (TM2.Cfg.mk none tierFromPacketInitial)
    funext slot
    by_cases zero : slot = 0
    · subst slot
      rfl
    · change Function.update tierFromPacketEmpty 0 out slot = (haltList host out).stk slot
      rw [Function.update_of_ne zero]
      have different : slot ≠ host.k₁ := zero
      simp only [haltList,dite_eq_right different,tierFromPacketEmpty]
  change TierFromPacketRun (h := h) (tierFromPacketCfg h (some tierFromPacketAssembleEntry) 0 raw) (tierFromPacketCfg h none 0 out) _ at run
  rw [input,output] at run
  have fits : worker.length ≤ 2*raw.length := tierFromPacketLength h graph arrivals tape coords
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 5*raw.length+(steinerUnaryForestOriginalRankedTierClock h).eval worker.length+1 ≤ (steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length
  simp only [steinerUnaryForestOriginalTierFromPacketClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.add_le_add_left (tierFromPacketPolyMono _ fits) _) _

/-- Every original leg runs with the exact decision and exhaustion behavior on every finite tape. -/
noncomputable def steinerUnaryForestOriginalTierFromPacketMachine_run_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let coords : SteinerForestSeedLegCoordinates := ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords
    let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords (steinerForestOriginalRankedDrawReply h graph tape trial root tier side node)
    TM2OutputsInTime (steinerUnaryForestOriginalTierFromPacketMachine h) raw (some out) ((steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length) :=
  steinerUnaryForestOriginalTierFromPacketMachine_run h graph arrivals tape _ _
    (steinerForestOriginalRankedDrawCorrespondence_original h graph tape trial root tier side node).choose_spec

/-- A complete decoded tape yields the original typed tier verdict and all later bits. -/
noncomputable def steinerUnaryForestOriginalTierFromPacketMachine_run_decoded (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) {fields}
    (decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields) :
    let coords : SteinerForestSeedLegCoordinates := ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let raw := encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals (List.ofFn seed++unread) coords
    Σ suffix : List SteinerGraphSeedStartSymbol,
      let out := steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords
        (.words (steinerForestRankedDrawJoinInputOfCells h graph.toFinset trial root tier side node (fields.1.map steinerSeedValueWord) suffix))
      TM2OutputsInTime (steinerUnaryForestOriginalTierFromPacketMachine h) raw (some out) ((steinerUnaryForestOriginalTierFromPacketClock h).eval raw.length) := by
  intro coords raw
  let original := steinerForestOriginalRankedDrawCorrespondence_words h graph seed unread trial root tier side node decoded
  exact ⟨original.choose,steinerUnaryForestOriginalTierFromPacketMachine_run h graph arrivals (List.ofFn seed++unread) coords _ original.choose_spec⟩

noncomputable def steinerUnaryForestOriginalTierFromPacketFrame (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestOriginalRankedTierFrame h).comp (Polynomial.C 2*Polynomial.X)

theorem steinerUnaryForestOriginalTierFromPacketAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    (steinerUnaryForestOriginalTierFromPacketAnswer h graph arrivals coords reply).length ≤
      (steinerUnaryForestOriginalTierFromPacketFrame h).eval (encodeSteinerUnaryForestOriginalTierFromPacket h graph arrivals tape coords).length := by
  simp only [steinerUnaryForestOriginalTierFromPacketAnswer,List.length_map,steinerUnaryForestOriginalTierFromPacketFrame,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact (steinerUnaryForestOriginalRankedTierAnswer_length_le h graph arrivals tape coords reply valid).trans
    (tierFromPacketPolyMono _ (tierFromPacketLength h graph arrivals tape coords))

end OnlineReachabilityPreservers
