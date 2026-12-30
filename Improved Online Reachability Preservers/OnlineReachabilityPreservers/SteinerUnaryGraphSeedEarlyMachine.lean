import OnlineReachabilityPreservers.SteinerSeedEarlyValuesMachine

/-! Preserve the native sampler and append the conversion of its early field. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphEarlySymbol := SteinerGraphSeedStartSymbol
private abbrev GraphEarlySample (h : ℕ) := steinerUnaryGraphSeedStartMachine h
private abbrev GraphEarlyConvert := steinerSeedEarlyValuesMachine
private abbrev GraphEarlySampleLabel := (GraphEarlySample 0).Λ
private abbrev GraphEarlySampleRegister := (GraphEarlySample 0).σ

private instance : Fintype GraphEarlySampleLabel := (GraphEarlySample 0).ΛFin
private instance : Fintype GraphEarlySampleRegister := (GraphEarlySample 0).σFin
private instance : Fintype GraphEarlyConvert.Λ := GraphEarlyConvert.ΛFin
private instance : Fintype GraphEarlyConvert.σ := GraphEarlyConvert.σFin

private inductive GraphEarlyLabel where
  | sample (label : GraphEarlySampleLabel)
  | convert (label : GraphEarlyConvert.Λ)
  deriving Fintype

private abbrev GraphEarlyRegister := GraphEarlySampleRegister × GraphEarlyConvert.σ
private abbrev GraphEarlyCode := StackMachineTag.Program (Fin 31) GraphEarlySymbol GraphEarlyLabel GraphEarlyRegister
private def graphEarlyInitial : GraphEarlyRegister := ((GraphEarlySample 0).initialState,GraphEarlyConvert.initialState)
private def graphEarlySampleStart : GraphEarlyLabel := .sample (GraphEarlySample 0).main
private def graphEarlyConvertStart : GraphEarlyLabel := .convert GraphEarlyConvert.main

private def graphEarlySampleTag :
    StackMachineTag GraphEarlySymbol GraphEarlySymbol GraphEarlySampleLabel GraphEarlyLabel
      GraphEarlySampleRegister GraphEarlyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,GraphEarlyConvert.initialState)
  readRegister := Prod.fst
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphEarlyConvertTag :
    StackMachineTag GraphEarlySymbol GraphEarlySymbol GraphEarlyConvert.Λ GraphEarlyLabel
      GraphEarlyConvert.σ GraphEarlyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((GraphEarlySample 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .convert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphEarlySlots : Fin 9 ↪ Fin 31 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) eq)

private def graphEarlyConvertCode : GraphEarlyLabel → StackMachineTag.Program (Fin 9) GraphEarlySymbol GraphEarlyLabel GraphEarlyRegister
  | .convert label => graphEarlyConvertTag.statement (GraphEarlyConvert.m label)
  | _ => halt

private def graphEarlyProgram (h : ℕ) : GraphEarlyLabel → GraphEarlyCode
  | .sample label => graphEarlySampleTag.returningStatement graphEarlyConvertStart ((GraphEarlySample h).m label)
  | .convert label => StackIndexEmbedding.statement graphEarlySlots (graphEarlyConvertCode (.convert label))

/-- On the original graph and tape, sample and decode the fixed fair
prefix, then put its early choices in exact unary form on stack zero. -/
abbrev steinerUnaryGraphSeedEarlyMachine (h : ℕ) : FinTM2 where
  K := Fin 31
  k₀ := 5
  k₁ := 0
  Γ _ := GraphEarlySymbol
  Λ := GraphEarlyLabel
  main := graphEarlySampleStart
  σ := GraphEarlyRegister
  initialState := graphEarlyInitial
  m := graphEarlyProgram h

/-- The three ordered decoded fields before assigning their typed coordinates. -/
def steinerGraphSeedFieldsOfTape (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    Option (SteinerSeedFieldLists ((forestScale rows.toFinset h).log2+1) (Fintype.card (Fin n)) rows.toFinset.card) :=
  decodeSteinerSeedFieldLists ((forestScale rows.toFinset h).log2+1)
    (Fintype.card (EarlySeedCoordinate rows.toFinset h)) (Fintype.card (Fin n))
    (completeSteinerHubCount (Fin n)) rows.toFinset.card bits

private def graphEarlyTrailer (tail : List Bool) : List GraphEarlySymbol :=
  Sum.inl ()::tail.map (fun b => steinerGraphSeedWordSymbol (some b))

/-- Preserve the distinction between sampling exhaustion and decoder
exhaustion. On success, only the early field changes representation. -/
def steinerUnaryGraphSeedEarlyAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    List GraphEarlySymbol :=
  ((((readSteinerSeedWithWork (size := steinerBitBudget rows.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape).map
    (fun ((seed,_),tail) =>
      let trailer := graphEarlyTrailer tail
      ((steinerGraphSeedFieldsOfTape h rows seed.toList).map
        (fun fields => encodeSteinerGraphSeedEarlyValuesPacket fields trailer)).getD trailer))).getD []

/-- Every choice of indexing orders gives the same projected fields. -/
theorem steinerGraphSeedFieldsOfTape_source (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate rows.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate rows.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : rows.toFinset ≃ Fin rows.toFinset.card) (bits : List Bool) :
    (decodeCompleteSteinerSeed rows.toFinset h coordinates vertices arcs bits).map
      (completeSteinerSeedFieldLists rows.toFinset h coordinates vertices arcs) = steinerGraphSeedFieldsOfTape h rows bits :=
  decodeCompleteSteinerSeed_fieldLists rows.toFinset h coordinates vertices arcs bits

private theorem graphEarlyDecoderFields (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    steinerUnaryGraphSeedDecoderAnswer h rows bits =
      ((steinerGraphSeedFieldsOfTape h rows bits).map encodeSteinerPreparedSeedFields).getD [] := by
  let G := rows.toFinset
  let E := steinerEarlyCoordinateIndex G h
  let V := steinerVertexIndex (Fin n)
  let A := steinerArcIndex G
  rw [steinerUnaryGraphSeedDecoderAnswer_source h rows E V A bits,
    ← steinerGraphSeedFieldsOfTape_source h rows E V A bits,Option.map_map]
  rfl

/-- The source decoder takes only the saved word and returns the external tape after its own marker. -/
theorem steinerUnaryGraphSeedEarlyAnswer_prefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget rows.toFinset h) → Bool) (tail : List Bool) :
    steinerUnaryGraphSeedEarlyAnswer h rows (List.ofFn seed++tail) =
      (((steinerGraphSeedFieldsOfTape h rows (List.ofFn seed)).map
        (fun fields => encodeSteinerGraphSeedEarlyValuesPacket fields (graphEarlyTrailer tail))).getD (graphEarlyTrailer tail)) := by
  rw [steinerUnaryGraphSeedEarlyAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,Vector.toList_ofFn]

/-- A shorter supplied tape exhausts the sampler before decoding. -/
theorem steinerUnaryGraphSeedEarlyAnswer_short (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget rows.toFinset h) :
    steinerUnaryGraphSeedEarlyAnswer h rows tape = [] := by
  rw [steinerUnaryGraphSeedEarlyAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private def graphEarlyTapes (active : Fin 31) (word : List GraphEarlySymbol) (i : Fin 31) : List GraphEarlySymbol :=
  if i = active then word else []

private def graphEarlyCfg (h : ℕ) (label : Option GraphEarlyLabel) (active : Fin 31) (word : List GraphEarlySymbol) :
    (steinerUnaryGraphSeedEarlyMachine h).Cfg := ⟨label,graphEarlyInitial,graphEarlyTapes active word⟩

private abbrev GraphEarlyRun {h : ℕ} (a b : (steinerUnaryGraphSeedEarlyMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedEarlyMachine h).step a (some b) time

private theorem graphEarlySampleInit (h : ℕ) (word : List GraphEarlySymbol) :
    graphEarlySampleTag.returningConfiguration graphEarlyConvertStart (initList (GraphEarlySample h) word) =
      initList (steinerUnaryGraphSeedEarlyMachine h) word := by
  apply congrArg (fun tapes : Fin 31 → List GraphEarlySymbol =>
    (⟨some graphEarlySampleStart,graphEarlyInitial,tapes⟩ : (steinerUnaryGraphSeedEarlyMachine h).Cfg))
  funext i
  change ((initList (GraphEarlySample h) word).stk i).map id = (initList (steinerUnaryGraphSeedEarlyMachine h) word).stk i
  rw [List.map_id]
  rfl

private theorem graphEarlySampleHalt (h : ℕ) (word : List GraphEarlySymbol) :
    graphEarlySampleTag.returningConfiguration graphEarlyConvertStart (haltList (GraphEarlySample h) word) =
      graphEarlyCfg h (some graphEarlyConvertStart) 0 word := by
  apply congrArg (fun tapes : Fin 31 → List GraphEarlySymbol =>
    (⟨some graphEarlyConvertStart,graphEarlyInitial,tapes⟩ : (steinerUnaryGraphSeedEarlyMachine h).Cfg))
  funext i
  change ((haltList (GraphEarlySample h) word).stk i).map id = graphEarlyTapes 0 word i
  rw [List.map_id]
  rfl

private theorem graphEarlySampleStep (h : ℕ) {a b : (GraphEarlySample h).Cfg} (move : (GraphEarlySample h).step a = some b) :
    (steinerUnaryGraphSeedEarlyMachine h).step (graphEarlySampleTag.returningConfiguration graphEarlyConvertStart a) =
      some (graphEarlySampleTag.returningConfiguration graphEarlyConvertStart b) := by
  exact graphEarlySampleTag.step_embedded_return graphEarlyConvertStart (base := (GraphEarlySample h).m)
    (host := graphEarlyProgram h) (fun _ => rfl) move

private noncomputable def graphEarlyMount (h : ℕ) (c : GraphEarlyConvert.Cfg) :
    (steinerUnaryGraphSeedEarlyMachine h).Cfg :=
  StackIndexEmbedding.configuration graphEarlySlots (fun _ => []) (graphEarlyConvertTag.configuration c)

private theorem graphEarlyMountedTapes (h : ℕ) (c : GraphEarlyConvert.Cfg) (word : List GraphEarlySymbol)
    (shape : ∀ i, c.stk i = if i = 0 then word else []) :
    (graphEarlyMount h c).stk = graphEarlyTapes 0 word := by
  change StackIndexEmbedding.tapesAt graphEarlySlots (fun i => (c.stk i).map id) (fun _ => []) = _
  funext j
  by_cases used : ∃ i, graphEarlySlots i = j
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    by_cases same : i = 0
    · subst i
      rfl
    · have nonzero : graphEarlySlots i ≠ 0 := fun eq => same (graphEarlySlots.injective eq)
      simp [graphEarlyTapes,same,nonzero]
  · have absent : ∀ i, graphEarlySlots i ≠ j := fun i eq => used ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ absent]
    have nonzero : j ≠ 0 := fun eq => absent 0 eq.symm
    simp [graphEarlyTapes,nonzero]

private theorem graphEarlyConvertInit (h : ℕ) (word : List GraphEarlySymbol) :
    graphEarlyMount h (initList GraphEarlyConvert word) = graphEarlyCfg h (some graphEarlyConvertStart) 0 word := by
  apply congrArg (fun tapes : Fin 31 → List GraphEarlySymbol =>
    (⟨some graphEarlyConvertStart,graphEarlyInitial,tapes⟩ : (steinerUnaryGraphSeedEarlyMachine h).Cfg))
  exact graphEarlyMountedTapes h _ word (by intro i; rfl)

private theorem graphEarlyConvertHalt (h : ℕ) (word : List GraphEarlySymbol) :
    graphEarlyMount h (haltList GraphEarlyConvert word) = haltList (steinerUnaryGraphSeedEarlyMachine h) word := by
  apply congrArg (fun tapes : Fin 31 → List GraphEarlySymbol =>
    (⟨none,graphEarlyInitial,tapes⟩ : (steinerUnaryGraphSeedEarlyMachine h).Cfg))
  exact graphEarlyMountedTapes h _ word (by intro i; rfl)

private theorem graphEarlyConvertStep (h : ℕ) {a b : GraphEarlyConvert.Cfg} (move : GraphEarlyConvert.step a = some b) :
    (steinerUnaryGraphSeedEarlyMachine h).step (graphEarlyMount h a) = some (graphEarlyMount h b) := by
  have tagged := graphEarlyConvertTag.step_embedded (base := GraphEarlyConvert.m) (host := graphEarlyConvertCode)
    (fun _ => rfl) a
  rw [show TM2.step GraphEarlyConvert.m a = some b from move] at tagged
  change _ = some (graphEarlyConvertTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on graphEarlySlots (base := graphEarlyConvertCode)
    (fun _ => []) (graphEarlyConvertTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private noncomputable def graphEarlyRunSample (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    GraphEarlyRun (h := h) (initList (steinerUnaryGraphSeedEarlyMachine h) input)
      (graphEarlyCfg h (some graphEarlyConvertStart) 0 (steinerUnaryGraphSeedStartAnswer h rows tape))
      (steinerUnaryGraphSeedStartTime h input.length) := by
  let input := encodeSteinerUnaryGraphSeedStart rows tape
  let output := steinerUnaryGraphSeedStartAnswer h rows tape
  let run := steinerUnaryGraphSeedStartMachine_run h rows tape
  let mount (c : (GraphEarlySample h).Cfg) : (steinerUnaryGraphSeedEarlyMachine h).Cfg :=
    graphEarlySampleTag.returningConfiguration graphEarlyConvertStart c
  have trace := iterate_map_some (base := (GraphEarlySample h).step) mount (fun move => graphEarlySampleStep h move)
    run.steps run.evals_in_steps
  change (flip bind (steinerUnaryGraphSeedEarlyMachine h).step)^[run.steps]
    (some (mount (initList (GraphEarlySample h) input))) = some (mount (haltList (GraphEarlySample h) output)) at trace
  rw [show mount (initList (GraphEarlySample h) input) = _ from graphEarlySampleInit h input,
    show mount (haltList (GraphEarlySample h) output) = _ from graphEarlySampleHalt h output] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def graphEarlyRunConvert (h : ℕ) {word out : List GraphEarlySymbol} {time : ℕ}
    (run : TM2OutputsInTime GraphEarlyConvert word (some out) time) :
    GraphEarlyRun (h := h) (graphEarlyCfg h (some graphEarlyConvertStart) 0 word)
      (haltList (steinerUnaryGraphSeedEarlyMachine h) out) time := by
  have trace := iterate_map_some (base := GraphEarlyConvert.step) (graphEarlyMount h)
    (fun move => graphEarlyConvertStep h move) run.steps run.evals_in_steps
  change (flip bind (steinerUnaryGraphSeedEarlyMachine h).step)^[run.steps]
    (some (graphEarlyMount h (initList GraphEarlyConvert word))) =
      some (graphEarlyMount h (haltList GraphEarlyConvert out)) at trace
  rw [graphEarlyConvertInit,graphEarlyConvertHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private def graphEarlyThen {h : ℕ} {a b c : (steinerUnaryGraphSeedEarlyMachine h).Cfg} {x y : ℕ}
    (first : GraphEarlyRun (h := h) a b x) (second : GraphEarlyRun (h := h) b c y) :
    GraphEarlyRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem graphEarlyGraphLength {n : ℕ} (rows : List (Fin n × Fin n)) :
    n ≤ (encodeSteinerUnaryGraphHopCodes rows).length := by
  simp only [encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame,List.length_append,
    encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
  omega

private theorem graphEarlyInputLength {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    (encodeSteinerUnaryGraphSeedStart rows bits).length = (encodeSteinerUnaryGraphHopCodes rows).length+bits.length+1 := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.length_map,List.length_append,List.length_cons]
  omega

/-- The start-up charge includes the whole native sampling and decoding
run and the conversion of each bounded early choice to unary. -/
noncomputable def steinerUnaryGraphSeedEarlyTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphSeedStartTime h X+
    4*(steinerUnaryGraphSeedDecoderCountBound h X+X)*(9+7*steinerForestSeedValueBound X h)+6

private theorem graphEarlyConversionBound (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (saved : List Bool) (X : ℕ) (graphFits : (encodeSteinerUnaryGraphHopCodes rows).length ≤ X)
    (wordFits : saved.length ≤ X)
    (fields : SteinerSeedFieldLists ((forestScale rows.toFinset h).log2+1) (Fintype.card (Fin n)) rows.toFinset.card)
    (decoded : steinerGraphSeedFieldsOfTape h rows saved = some fields) :
    9*((((forestScale rows.toFinset h).log2+1)+1)*fields.1.length)+7*(fields.1.map Fin.val).sum+6 ≤
      4*(steinerUnaryGraphSeedDecoderCountBound h X+X)*(9+7*steinerForestSeedValueBound X h)+6 := by
  let w := (forestScale rows.toFinset h).log2+1
  let frame := (w+1)*fields.1.length
  let maxFrame := 4*(steinerUnaryGraphSeedDecoderCountBound h X+X)
  let magnitude := steinerForestSeedValueBound X h
  have eq := graphEarlyDecoderFields h rows saved
  rw [decoded,Option.map_some,Option.getD_some] at eq
  have fLength : frame ≤ (steinerUnaryGraphSeedDecoderAnswer h rows saved).length := by
    have shape := congrArg List.length (encodeSteinerPreparedSeedFields_earlyPrefix fields)
    simp only [List.length_map,List.length_append,List.length_cons,encodeSteinerGraphSeedEarlyWords_length] at shape
    rw [eq]
    change (encodeSteinerPreparedSeedFields fields).length =
      frame+((List.drop _ ((encodeSteinerPreparedSeedFields fields).map Sum.inr)).length+1) at shape
    omega
  have counts := steinerUnaryGraphSeedDecoderCountBound_mono h graphFits
  have base := steinerUnaryGraphSeedDecoderAnswer_length_le h rows saved
  have fit : frame ≤ maxFrame := by
    change frame ≤ 4*(steinerUnaryGraphSeedDecoderCountBound h X+X)
    omega
  have vertexFits := (graphEarlyGraphLength rows).trans graphFits
  have mag : steinerForestSeedValueBound n h ≤ magnitude := by
    change 2*(1+2*n*(n+1)^(h+1)) ≤ 2*(1+2*X*(X+1)^(h+1))
    gcongr
  have addend : ∀ x ∈ fields.1.map Fin.val, x ≤ magnitude := by
    intro x inside
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inside
    exact (steinerForestSeedValueBound_lt rows.toFinset h v).le.trans mag
  have sum : (fields.1.map Fin.val).sum ≤ fields.1.length*magnitude := by
    simpa only [List.length_map,Nat.nsmul_eq_mul] using
      List.sum_le_length_nsmul (fields.1.map Fin.val) magnitude addend
  have q : fields.1.length ≤ frame := by
    change fields.1.length ≤ (w+1)*fields.1.length
    rw [Nat.add_mul,one_mul]
    omega
  change 9*frame+7*(fields.1.map Fin.val).sum+6 ≤ maxFrame*(9+7*magnitude)+6
  calc
    _ ≤ 9*frame+7*(frame*magnitude)+6 := by gcongr; exact sum.trans (Nat.mul_le_mul_right _ q)
    _ = frame*(9+7*magnitude)+6 := by ring
    _ ≤ _ := by gcongr

private noncomputable def graphEarlyRunPrefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget rows.toFinset h) → Bool) (tail : List Bool) :
    let bits := List.ofFn seed++tail
    let input := encodeSteinerUnaryGraphSeedStart rows bits
    TM2OutputsInTime (steinerUnaryGraphSeedEarlyMachine h) input (some (steinerUnaryGraphSeedEarlyAnswer h rows bits))
      (steinerUnaryGraphSeedEarlyTime h input.length) := by
  let saved := List.ofFn seed
  let tape := saved++tail
  let input := encodeSteinerUnaryGraphSeedStart rows tape
  let X := input.length
  let trailer := graphEarlyTrailer tail
  have length : X = (encodeSteinerUnaryGraphHopCodes rows).length+saved.length+tail.length+1 := by
    change (encodeSteinerUnaryGraphSeedStart rows (saved++tail)).length = _
    rw [graphEarlyInputLength,List.length_append]
    omega
  have sampled := graphEarlyRunSample h rows tape
  change GraphEarlyRun (h := h) (initList (steinerUnaryGraphSeedEarlyMachine h) input)
    (graphEarlyCfg h (some graphEarlyConvertStart) 0 (steinerUnaryGraphSeedStartAnswer h rows (List.ofFn seed++tail)))
    (steinerUnaryGraphSeedStartTime h X) at sampled
  rw [steinerUnaryGraphSeedStartAnswer_prefix,graphEarlyDecoderFields] at sampled
  change TM2OutputsInTime (steinerUnaryGraphSeedEarlyMachine h) input
    (some (steinerUnaryGraphSeedEarlyAnswer h rows (List.ofFn seed++tail))) (steinerUnaryGraphSeedEarlyTime h X)
  rw [steinerUnaryGraphSeedEarlyAnswer_prefix]
  cases decoded : steinerGraphSeedFieldsOfTape h rows (List.ofFn seed) with
  | none =>
    rw [decoded] at sampled
    simp only [Option.map_none,Option.getD_none,List.map_nil,List.nil_append] at sampled
    have converted := graphEarlyRunConvert h (steinerSeedEarlyValuesMachine_exhausted (tail.map fun bit =>
      steinerGraphSeedWordSymbol (some bit)))
    have all := graphEarlyThen sampled converted
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by unfold steinerUnaryGraphSeedEarlyTime; omega)⟩
  | some fields =>
    rw [decoded] at sampled
    simp only [Option.map_some,Option.getD_some] at sampled
    have converted := graphEarlyRunConvert h (steinerSeedEarlyValuesMachine_decoded fields trailer)
    have all := graphEarlyThen sampled converted
    have fits := graphEarlyConversionBound h rows saved X (by omega) (by omega) fields decoded
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    unfold steinerUnaryGraphSeedEarlyTime
    omega

private noncomputable def graphEarlyRunShort (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool)
    (short : tape.length < steinerBitBudget rows.toFinset h) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedEarlyMachine h) input (some (steinerUnaryGraphSeedEarlyAnswer h rows tape))
      (steinerUnaryGraphSeedEarlyTime h input.length) := by
  dsimp only
  have sampled := graphEarlyRunSample h rows tape
  rw [steinerUnaryGraphSeedStartAnswer_short h rows tape short] at sampled
  have converted := graphEarlyRunConvert h steinerSeedEarlyValuesMachine_empty
  have all := graphEarlyThen sampled converted
  rw [steinerUnaryGraphSeedEarlyAnswer_short h rows tape short]
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by unfold steinerUnaryGraphSeedEarlyTime; omega)⟩

/-- The same input graph and supplied tape now yield the startup packet
with numerical early choices, preserving all other fields and suffixes. -/
noncomputable def steinerUnaryGraphSeedEarlyMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedEarlyMachine h) input (some (steinerUnaryGraphSeedEarlyAnswer h rows tape))
      (steinerUnaryGraphSeedEarlyTime h input.length) := by
  let B := steinerBitBudget rows.toFinset h
  by_cases short : tape.length < B
  · exact graphEarlyRunShort h rows tape short
  · let savedList := tape.take B
    have size : savedList.length = B := by simp [savedList,Nat.min_eq_left (Nat.le_of_not_gt short)]
    let seed (i : Fin B) := savedList.get (Fin.cast size.symm i)
    have ofSeed : List.ofFn seed = savedList := by
      apply List.ext_getElem
      · simp [size]
      · intro i iSeed iSaved
        simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
    have whole : List.ofFn seed++tape.drop B = tape := by rw [ofSeed,List.take_append_drop]
    rw [← whole]
    exact graphEarlyRunPrefix h rows seed (tape.drop B)

private noncomputable def graphEarlyMagnitudePolynomial (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 2*(Polynomial.C 1+Polynomial.C 2*Polynomial.X*(Polynomial.X+Polynomial.C 1)^(h+1))

private theorem graphEarlyMagnitudePolynomial_eval (h X : ℕ) :
    (graphEarlyMagnitudePolynomial h).eval X = steinerForestSeedValueBound X h := by
  simp only [graphEarlyMagnitudePolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow,steinerForestSeedValueBound]

/-- The fixed-height transition polynomial includes writing every unary
choice, even when the original proposal words are much shorter. -/
noncomputable def steinerUnaryGraphSeedEarlyPolynomial (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedStartPolynomial h+
    Polynomial.C 4*(steinerUnaryGraphSeedDecoderCountPolynomial h+Polynomial.X)*
      (Polynomial.C 9+Polynomial.C 7*graphEarlyMagnitudePolynomial h)+Polynomial.C 6

theorem steinerUnaryGraphSeedEarlyPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedEarlyPolynomial h).eval X = steinerUnaryGraphSeedEarlyTime h X := by
  simp only [steinerUnaryGraphSeedEarlyPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryGraphSeedStartPolynomial_eval,steinerUnaryGraphSeedDecoderCountPolynomial_eval,
    graphEarlyMagnitudePolynomial_eval,steinerUnaryGraphSeedEarlyTime]

/-- One native machine performs sampling, decoding and early conversion
in polynomial time in the original framed graph and tape at fixed height. -/
noncomputable def steinerUnaryGraphSeedEarlyMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedEarlyAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedEarlyMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedEarlyPolynomial h
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphSeedEarlyPolynomial_eval] using
      steinerUnaryGraphSeedEarlyMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
