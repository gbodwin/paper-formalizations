import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerUnarySeedCacheFrameMachine

/-! Start the exact keyed thin seed cache from the original graph and
a supplied finite fair-bit tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev KeyedSymbol := SteinerGraphSeedStartSymbol
private abbrev KeyedInit (h : ℕ) := steinerUnaryGraphSeedInitializationMachine h
private abbrev KeyedFrame := steinerUnarySeedCacheFrameMachine
private abbrev KeyedInitLabel := (KeyedInit 0).Λ
private abbrev KeyedInitRegister := (KeyedInit 0).σ

private instance : Fintype KeyedInitLabel := (KeyedInit 0).ΛFin
private instance : Fintype KeyedInitRegister := (KeyedInit 0).σFin
private instance : Fintype KeyedFrame.Λ := KeyedFrame.ΛFin
private instance : Fintype KeyedFrame.σ := KeyedFrame.σFin

private inductive KeyedLabel where
  | init (label : KeyedInitLabel)
  | frame (label : KeyedFrame.Λ)
  deriving Fintype

private abbrev KeyedRegister := KeyedInitRegister × KeyedFrame.σ
private abbrev KeyedCode := StackMachineTag.Program (Fin 34) KeyedSymbol KeyedLabel KeyedRegister

private def keyedInitial : KeyedRegister := ((KeyedInit 0).initialState,KeyedFrame.initialState)
private def keyedEntry : KeyedLabel := .frame KeyedFrame.main

private def keyedInitTag :
    StackMachineTag KeyedSymbol KeyedSymbol KeyedInitLabel KeyedLabel KeyedInitRegister KeyedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,KeyedFrame.initialState)
  readRegister := Prod.fst
  writeLabel := .init
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def keyedFrameTag :
    StackMachineTag KeyedSymbol KeyedSymbol KeyedFrame.Λ KeyedLabel KeyedFrame.σ KeyedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((KeyedInit 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def keyedFrameSlots : Fin 6 ↪ Fin 34 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 34 → ℕ) same)

private def keyedFrameCode : KeyedLabel → StackMachineTag.Program (Fin 6) KeyedSymbol KeyedLabel KeyedRegister
  | .frame label => keyedFrameTag.statement (KeyedFrame.m label)
  | _ => halt

private def keyedProgram (h : ℕ) : KeyedLabel → KeyedCode
  | .init label => keyedInitTag.returningStatement keyedEntry ((KeyedInit h).m label)
  | .frame label => StackIndexEmbedding.statement keyedFrameSlots (keyedFrameCode (.frame label))

/-- Run the graph initializer followed by keyed seed cache assembly on
its output stack. The postprocessor reuses the first six stacks. -/
abbrev steinerUnaryGraphSeedCacheMachine (h : ℕ) : FinTM2 where
  K := Fin 34
  k₀ := 5
  k₁ := 0
  Γ _ := KeyedSymbol
  Λ := KeyedLabel
  main := .init (KeyedInit h).main
  σ := KeyedRegister
  initialState := keyedInitial
  m := keyedProgram h

private abbrev KeyedDecoded {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :=
  (EarlyRoundSample G h × (Fin (completeSteinerHubCount (Fin n)) → Fin n) × ThinSample G) ×
    ((Fin (completeSteinerHubCount (Fin n)) → ℕ) × (G → ℕ)) × List Bool

private def keyedDecodedRecords {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (outcome : KeyedDecoded G h)
    (i : Fin G.card) : Fin G.card × ℕ :=
  let arc := (steinerArcIndex G).symm i
  (outcome.1.2.2 arc,outcome.2.1.2 arc)

private def keyedCanonicalDecode (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    Option (KeyedDecoded rows.toFinset h) :=
  decodeCompleteSteinerSeed rows.toFinset h (steinerEarlyCoordinateIndex rows.toFinset h)
    (steinerVertexIndex (Fin n)) (steinerArcIndex rows.toFinset) bits

private def keyedBit (b : Bool) : KeyedSymbol := steinerGraphSeedWordSymbol (some b)
private def keyedExternal (tail : List Bool) : List KeyedSymbol := Sum.inl ()::tail.map keyedBit

/-- Preserve the decoded early and hub fields, put each arc record on
its canonical graph row, and keep both unread tape suffixes. -/
def encodeSteinerUnaryGraphSeedCacheDecoded (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (outcome : KeyedDecoded rows.toFinset h) (external : List Bool) : List KeyedSymbol :=
  let G := rows.toFinset
  let fields := completeSteinerSeedFieldLists G h (steinerEarlyCoordinateIndex G h) (steinerVertexIndex (Fin n))
    (steinerArcIndex G) outcome
  encodeSteinerUnarySeedCacheAnswer rows fields.1 fields.2.1 (keyedDecodedRecords G h outcome)
    (fields.2.2.2.map keyedBit++keyedExternal external)

/-- Sample exactly the source budget, decode it in the canonical rank
orders, and assemble the ordered thin cache if decoding succeeds. -/
def steinerUnaryGraphSeedCacheAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    List KeyedSymbol :=
  match (readSteinerSeedWithWork (size := steinerBitBudget rows.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape with
  | none => encodeSteinerUnarySeedCacheFrame rows []
  | some ((seed,_),external) =>
    match keyedCanonicalDecode h rows seed.toList with
    | none => encodeSteinerUnarySeedCacheFrame rows (keyedExternal external)
    | some decoded => encodeSteinerUnaryGraphSeedCacheDecoded h rows decoded external

/-- A complete sample exposes the exact canonical source decoder on the
saved word, with the external tape still outside that word. -/
theorem steinerUnaryGraphSeedCacheAnswer_prefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (external : List Bool) :
    steinerUnaryGraphSeedCacheAnswer h rows (List.ofFn bits++external) =
      match decodeCompleteSteinerSeed rows.toFinset h (steinerEarlyCoordinateIndex rows.toFinset h)
          (steinerVertexIndex (Fin n)) (steinerArcIndex rows.toFinset) (List.ofFn bits) with
      | none => encodeSteinerUnarySeedCacheFrame rows (keyedExternal external)
      | some decoded => encodeSteinerUnaryGraphSeedCacheDecoded h rows decoded external := by
  rw [steinerUnaryGraphSeedCacheAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Vector.toList_ofFn]
  rfl

/-- A short supplied tape returns the original graph and canonical arc
table with the same sampling-shortage packet as the initializer. -/
theorem steinerUnaryGraphSeedCacheAnswer_short (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget rows.toFinset h) :
    steinerUnaryGraphSeedCacheAnswer h rows tape = encodeSteinerUnarySeedCacheFrame rows [] := by
  rw [steinerUnaryGraphSeedCacheAnswer,readSteinerSeedWithWork_tape_none _ _ short]

private noncomputable def keyedFrameFromPrefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (external : List Bool) :
    let tape := List.ofFn bits++external
    let input := steinerUnaryGraphSeedInitializationAnswer h rows tape
    TM2OutputsInTime KeyedFrame input (some (steinerUnaryGraphSeedCacheAnswer h rows tape)) (7*input.length) := by
  let G := rows.toFinset
  let E := steinerEarlyCoordinateIndex G h
  let V := steinerVertexIndex (Fin n)
  let A := steinerArcIndex G
  have before : steinerUnaryGraphSeedChoicesAnswer h rows (List.ofFn bits++external) =
      (((keyedCanonicalDecode h rows (List.ofFn bits)).map
        (fun outcome => encodeSteinerGraphSeedAllValuesPacket (completeSteinerSeedFieldLists G h E V A outcome)
          (keyedExternal external))).getD (keyedExternal external)) :=
    steinerUnaryGraphSeedChoicesAnswer_source h rows E V A bits external
  have after : steinerUnaryGraphSeedCacheAnswer h rows (List.ofFn bits++external) =
      (match keyedCanonicalDecode h rows (List.ofFn bits) with
      | none => encodeSteinerUnarySeedCacheFrame rows (keyedExternal external)
      | some outcome => encodeSteinerUnaryGraphSeedCacheDecoded h rows outcome external) :=
    steinerUnaryGraphSeedCacheAnswer_prefix h rows bits external
  dsimp only
  rw [steinerUnaryGraphSeedInitializationAnswer_cacheFrame,before,after]
  cases outcome : keyedCanonicalDecode h rows (List.ofFn bits) with
  | none => exact steinerUnarySeedCacheFrameMachine_failed rows (keyedExternal external) (Or.inr rfl)
  | some decoded =>
    let fields := completeSteinerSeedFieldLists G h E V A decoded
    exact steinerUnarySeedCacheFrameMachine_decoded rows fields.1 fields.2.1
      (keyedDecodedRecords G h decoded) fields.2.2.2 external

/-- The postprocessor uses the exact graph initializer output on each
finite input, in at most seven transitions per supplied packet symbol. -/
noncomputable def steinerUnaryGraphSeedCacheMachine_frame (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := steinerUnaryGraphSeedInitializationAnswer h rows tape
    TM2OutputsInTime KeyedFrame input (some (steinerUnaryGraphSeedCacheAnswer h rows tape)) (7*input.length) := by
  let B := steinerBitBudget rows.toFinset h
  by_cases short : tape.length < B
  · change TM2OutputsInTime KeyedFrame (steinerUnaryGraphSeedInitializationAnswer h rows tape)
      (some (steinerUnaryGraphSeedCacheAnswer h rows tape)) _
    rw [steinerUnaryGraphSeedInitializationAnswer_cacheFrame,steinerUnaryGraphSeedChoicesAnswer_short h rows tape short,
      steinerUnaryGraphSeedCacheAnswer_short h rows tape short]
    exact steinerUnarySeedCacheFrameMachine_failed rows [] (Or.inl rfl)
  · let saved := tape.take B
    have size : saved.length = B := by simp [saved,Nat.min_eq_left (Nat.le_of_not_gt short)]
    let bits (i : Fin B) := saved.get (Fin.cast size.symm i)
    have save : List.ofFn bits = saved := by
      apply List.ext_getElem
      · simp [size]
      · intro i iBits iSaved
        simp only [List.getElem_ofFn,bits,List.get_eq_getElem,Fin.val_cast]
    have whole : List.ofFn bits++tape.drop B = tape := by rw [save,List.take_append_drop]
    rw [← whole]
    exact keyedFrameFromPrefix h rows bits (tape.drop B)

private def keyedTapes (slot : Fin 34) (word : List KeyedSymbol) (i : Fin 34) : List KeyedSymbol :=
  if i = slot then word else []

private def keyedCfg (h : ℕ) (label : Option KeyedLabel) (slot : Fin 34) (word : List KeyedSymbol) :
    (steinerUnaryGraphSeedCacheMachine h).Cfg := ⟨label,keyedInitial,keyedTapes slot word⟩

private abbrev KeyedRun {h : ℕ} (a b : (steinerUnaryGraphSeedCacheMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedCacheMachine h).step a (some b) time

private theorem keyedInitStart (h : ℕ) (word : List KeyedSymbol) :
    keyedInitTag.returningConfiguration keyedEntry (initList (KeyedInit h) word) =
      keyedCfg h (some (.init (KeyedInit h).main)) 5 word := by
  apply congrArg (fun stk : Fin 34 → List KeyedSymbol =>
    (⟨some (.init (KeyedInit h).main),keyedInitial,stk⟩ : (steinerUnaryGraphSeedCacheMachine h).Cfg))
  funext i
  change ((initList (KeyedInit h) word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem keyedInitFinished (h : ℕ) (word : List KeyedSymbol) :
    keyedInitTag.returningConfiguration keyedEntry (haltList (KeyedInit h) word) =
      keyedCfg h (some keyedEntry) 0 word := by
  apply congrArg (fun stk : Fin 34 → List KeyedSymbol =>
    (⟨some keyedEntry,keyedInitial,stk⟩ : (steinerUnaryGraphSeedCacheMachine h).Cfg))
  funext i
  change ((haltList (KeyedInit h) word).stk i).map id = _
  rw [List.map_id]
  rfl

private def keyedInitRun (h : ℕ) {input output : List KeyedSymbol} {time : ℕ}
    (run : TM2OutputsInTime (KeyedInit h) input (some output) time) :
    KeyedRun (h := h) (initList (steinerUnaryGraphSeedCacheMachine h) input)
      (keyedCfg h (some keyedEntry) 0 output) time := by
  have native : EvalsToInTime (KeyedInit h).step (initList (KeyedInit h) input)
      (some (haltList (KeyedInit h) output)) time := run
  have lifted := keyedInitTag.evaluationReturning keyedEntry (base := (KeyedInit h).m)
    (host := keyedProgram h) (fun _ => rfl) native
  rw [keyedInitStart,keyedInitFinished] at lifted
  exact lifted

private noncomputable def keyedFrameMounted (h : ℕ) (c : KeyedFrame.Cfg) :
    (steinerUnaryGraphSeedCacheMachine h).Cfg :=
  StackIndexEmbedding.configuration keyedFrameSlots (fun _ => []) (keyedFrameTag.configuration c)

private theorem keyedFrameStep (h : ℕ) {a b : KeyedFrame.Cfg} (move : KeyedFrame.step a = some b) :
    (steinerUnaryGraphSeedCacheMachine h).step (keyedFrameMounted h a) = some (keyedFrameMounted h b) := by
  have tagged := keyedFrameTag.step_embedded (base := KeyedFrame.m) (host := keyedFrameCode) (fun _ => rfl) a
  change TM2.step KeyedFrame.m a = some b at move
  rw [move] at tagged
  change _ = some (keyedFrameTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on keyedFrameSlots (base := keyedFrameCode)
    (fun _ => []) (keyedFrameTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,reg,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem keyedFrameTapes (word : List KeyedSymbol) (active : Fin 6 → List KeyedSymbol)
    (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt keyedFrameSlots active (fun _ => []) = keyedTapes 0 word := by
  funext i
  by_cases mounted : ∃ j, keyedFrameSlots j = i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    have zero : keyedFrameSlots j = 0 ↔ j = 0 := by
      change keyedFrameSlots j = keyedFrameSlots 0 ↔ j = 0
      exact keyedFrameSlots.injective.eq_iff
    simp only [keyedTapes,zero]
  · have outside : ∀ j, keyedFrameSlots j ≠ i := fun j eq => mounted ⟨j,eq⟩
    have notZero : i ≠ 0 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [keyedTapes,notZero]

private theorem keyedFrameStart (h : ℕ) (word : List KeyedSymbol) :
    keyedFrameMounted h (initList KeyedFrame word) = keyedCfg h (some keyedEntry) 0 word := by
  apply congrArg (fun stk : Fin 34 → List KeyedSymbol =>
    (⟨some keyedEntry,keyedInitial,stk⟩ : (steinerUnaryGraphSeedCacheMachine h).Cfg))
  apply keyedFrameTapes
  intro i
  change ((initList KeyedFrame word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem keyedFrameFinished (h : ℕ) (word : List KeyedSymbol) :
    keyedFrameMounted h (haltList KeyedFrame word) = haltList (steinerUnaryGraphSeedCacheMachine h) word := by
  apply congrArg (fun stk : Fin 34 → List KeyedSymbol =>
    (⟨none,keyedInitial,stk⟩ : (steinerUnaryGraphSeedCacheMachine h).Cfg))
  apply keyedFrameTapes
  intro i
  change ((haltList KeyedFrame word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def keyedFrameRun (h : ℕ) {input output : List KeyedSymbol} {time : ℕ}
    (run : TM2OutputsInTime KeyedFrame input (some output) time) :
    KeyedRun (h := h) (keyedCfg h (some keyedEntry) 0 input)
      (haltList (steinerUnaryGraphSeedCacheMachine h) output) time := by
  have lifted := iterate_map_some (base := KeyedFrame.step) (keyedFrameMounted h)
    (fun move => keyedFrameStep h move) run.steps run.evals_in_steps
  change _ = some (keyedFrameMounted h (haltList KeyedFrame output)) at lifted
  rw [keyedFrameStart,keyedFrameFinished] at lifted
  exact ⟨⟨run.steps,lifted⟩,run.steps_le_m⟩

private noncomputable def keyedInitPushBound (h : ℕ) : ℕ := steinerFinTM2PushBound (KeyedInit h)

/-- Include all initializer transitions and the linear postprocessor on
the initializer's actual output length. -/
noncomputable def steinerUnaryGraphSeedCacheTime (h X : ℕ) : ℕ :=
  (1+7*keyedInitPushBound h)*steinerUnaryGraphSeedInitializationTime h X+7*X

/-- The original unary graph frame and supplied tape start the keyed
thin seed cache in one exact native run. -/
noncomputable def steinerUnaryGraphSeedCacheMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedCacheMachine h) input
      (some (steinerUnaryGraphSeedCacheAnswer h rows tape)) (steinerUnaryGraphSeedCacheTime h input.length) := by
  let input := encodeSteinerUnaryGraphSeedStart rows tape
  let X := input.length
  let T := steinerUnaryGraphSeedInitializationTime h X
  let mid := steinerUnaryGraphSeedInitializationAnswer h rows tape
  have first := steinerUnaryGraphSeedInitializationMachine_run h rows tape
  have last := steinerUnaryGraphSeedCacheMachine_frame h rows tape
  have result := EvalsToInTime.trans _ _ _ _ _ _ (keyedInitRun h first) (keyedFrameRun h last)
  have size := steinerFinTM2OutputLength_le (KeyedInit h) first
  change mid.length ≤ X+keyedInitPushBound h*T at size
  refine ⟨result.toEvalsTo,result.steps_le_m.trans ?_⟩
  have fee : 7*mid.length ≤ 7*(X+keyedInitPushBound h*T) := Nat.mul_le_mul_left 7 size
  have estimate : T+7*mid.length ≤ steinerUnaryGraphSeedCacheTime h X := calc
    T+7*mid.length ≤ T+7*(X+keyedInitPushBound h*T) := Nat.add_le_add_left fee T
    _ = steinerUnaryGraphSeedCacheTime h X := by unfold steinerUnaryGraphSeedCacheTime; ring
  simpa only [Nat.add_comm] using estimate

/-- At fixed height, the complete graph-to-cache run is polynomial in
the original framed graph and supplied finite tape length. -/
noncomputable def steinerUnaryGraphSeedCachePolynomial (h : ℕ) : Polynomial ℕ :=
  Polynomial.C (1+7*keyedInitPushBound h)*steinerUnaryGraphSeedInitializationPolynomial h+
    Polynomial.C 7*Polynomial.X

theorem steinerUnaryGraphSeedCachePolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedCachePolynomial h).eval X = steinerUnaryGraphSeedCacheTime h X := by
  simp only [steinerUnaryGraphSeedCachePolynomial,steinerUnaryGraphSeedCacheTime,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,steinerUnaryGraphSeedInitializationPolynomial_eval]

/-- Native polynomial time counts startup, packet copies, and cache assembly. -/
noncomputable def steinerUnaryGraphSeedCacheMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedCacheAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedCacheMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedCachePolynomial h
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphSeedCachePolynomial_eval] using
      steinerUnaryGraphSeedCacheMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
