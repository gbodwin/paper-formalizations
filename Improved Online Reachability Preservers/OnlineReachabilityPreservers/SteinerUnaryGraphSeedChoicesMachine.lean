import OnlineReachabilityPreservers.SteinerSeedAllValuesMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedEarlyMachine

/-! Run startup and write all three ordered seed choice fields in unary. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphChoicesSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphChoicesSample (h : ℕ) := steinerUnaryGraphSeedEarlyMachine h
private abbrev GraphChoicesConvert := steinerSeedAllValuesMachine
private abbrev GraphChoicesSampleLabel := (GraphChoicesSample 0).Λ
private abbrev GraphChoicesSampleRegister := (GraphChoicesSample 0).σ

private instance : Fintype GraphChoicesSampleLabel := (GraphChoicesSample 0).ΛFin
private instance : Fintype GraphChoicesSampleRegister := (GraphChoicesSample 0).σFin
private instance : Fintype GraphChoicesConvert.Λ := GraphChoicesConvert.ΛFin
private instance : Fintype GraphChoicesConvert.σ := GraphChoicesConvert.σFin

private inductive GraphChoicesLabel where
  | sample (label : GraphChoicesSampleLabel)
  | convert (label : GraphChoicesConvert.Λ)
  deriving Fintype

private abbrev GraphChoicesRegister := GraphChoicesSampleRegister × GraphChoicesConvert.σ
private abbrev GraphChoicesCode := StackMachineTag.Program (Fin 31) GraphChoicesSymbol GraphChoicesLabel GraphChoicesRegister
private def graphChoicesInitial : GraphChoicesRegister := ((GraphChoicesSample 0).initialState,GraphChoicesConvert.initialState)
private def graphChoicesSampleStart : GraphChoicesLabel := .sample (GraphChoicesSample 0).main
private def graphChoicesConvertStart : GraphChoicesLabel := .convert GraphChoicesConvert.main

private def graphChoicesSampleTag :
    StackMachineTag GraphChoicesSymbol GraphChoicesSymbol GraphChoicesSampleLabel GraphChoicesLabel
      GraphChoicesSampleRegister GraphChoicesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,GraphChoicesConvert.initialState)
  readRegister := Prod.fst
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphChoicesConvertTag :
    StackMachineTag GraphChoicesSymbol GraphChoicesSymbol GraphChoicesConvert.Λ GraphChoicesLabel
      GraphChoicesConvert.σ GraphChoicesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((GraphChoicesSample 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .convert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphChoicesSlots : Fin 7 ↪ Fin 31 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) eq)

private def graphChoicesConvertCode : GraphChoicesLabel → StackMachineTag.Program (Fin 7) GraphChoicesSymbol GraphChoicesLabel GraphChoicesRegister
  | .convert label => graphChoicesConvertTag.statement (GraphChoicesConvert.m label)
  | _ => halt

private def graphChoicesProgram (h : ℕ) : GraphChoicesLabel → GraphChoicesCode
  | .sample label => graphChoicesSampleTag.returningStatement graphChoicesConvertStart ((GraphChoicesSample h).m label)
  | .convert label => StackIndexEmbedding.statement graphChoicesSlots (graphChoicesConvertCode (.convert label))

/-- On the original graph and tape, sample and decode the fixed fair
prefix, then put all three ordered choice fields in exact unary form. -/
abbrev steinerUnaryGraphSeedChoicesMachine (h : ℕ) : FinTM2 where
  K := Fin 31
  k₀ := 5
  k₁ := 0
  Γ _ := GraphChoicesSymbol
  Λ := GraphChoicesLabel
  main := graphChoicesSampleStart
  σ := GraphChoicesRegister
  initialState := graphChoicesInitial
  m := graphChoicesProgram h

private def graphChoicesTapes (active : Fin 31) (word : List GraphChoicesSymbol) (i : Fin 31) : List GraphChoicesSymbol :=
  if i = active then word else []

private def graphChoicesCfg (h : ℕ) (label : Option GraphChoicesLabel) (active : Fin 31) (word : List GraphChoicesSymbol) :
    (steinerUnaryGraphSeedChoicesMachine h).Cfg := ⟨label,graphChoicesInitial,graphChoicesTapes active word⟩

private abbrev GraphChoicesRun {h : ℕ} (a b : (steinerUnaryGraphSeedChoicesMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedChoicesMachine h).step a (some b) time

private theorem graphChoicesSampleInit (h : ℕ) (word : List GraphChoicesSymbol) :
    graphChoicesSampleTag.returningConfiguration graphChoicesConvertStart (initList (GraphChoicesSample h) word) =
      initList (steinerUnaryGraphSeedChoicesMachine h) word := by
  apply congrArg (fun tapes : Fin 31 → List GraphChoicesSymbol =>
    (⟨some graphChoicesSampleStart,graphChoicesInitial,tapes⟩ : (steinerUnaryGraphSeedChoicesMachine h).Cfg))
  funext i
  change ((initList (GraphChoicesSample h) word).stk i).map id = (initList (steinerUnaryGraphSeedChoicesMachine h) word).stk i
  rw [List.map_id]
  rfl

private theorem graphChoicesSampleHalt (h : ℕ) (word : List GraphChoicesSymbol) :
    graphChoicesSampleTag.returningConfiguration graphChoicesConvertStart (haltList (GraphChoicesSample h) word) =
      graphChoicesCfg h (some graphChoicesConvertStart) 0 word := by
  apply congrArg (fun tapes : Fin 31 → List GraphChoicesSymbol =>
    (⟨some graphChoicesConvertStart,graphChoicesInitial,tapes⟩ : (steinerUnaryGraphSeedChoicesMachine h).Cfg))
  funext i
  change ((haltList (GraphChoicesSample h) word).stk i).map id = graphChoicesTapes 0 word i
  rw [List.map_id]
  rfl

private theorem graphChoicesSampleStep (h : ℕ) {a b : (GraphChoicesSample h).Cfg} (move : (GraphChoicesSample h).step a = some b) :
    (steinerUnaryGraphSeedChoicesMachine h).step (graphChoicesSampleTag.returningConfiguration graphChoicesConvertStart a) =
      some (graphChoicesSampleTag.returningConfiguration graphChoicesConvertStart b) := by
  exact graphChoicesSampleTag.step_embedded_return graphChoicesConvertStart (base := (GraphChoicesSample h).m)
    (host := graphChoicesProgram h) (fun _ => rfl) move

private noncomputable def graphChoicesMount (h : ℕ) (c : GraphChoicesConvert.Cfg) :
    (steinerUnaryGraphSeedChoicesMachine h).Cfg :=
  StackIndexEmbedding.configuration graphChoicesSlots (fun _ => []) (graphChoicesConvertTag.configuration c)

private theorem graphChoicesMountedTapes (h : ℕ) (c : GraphChoicesConvert.Cfg) (word : List GraphChoicesSymbol)
    (shape : ∀ i, c.stk i = if i = 0 then word else []) :
    (graphChoicesMount h c).stk = graphChoicesTapes 0 word := by
  change StackIndexEmbedding.tapesAt graphChoicesSlots (fun i => (c.stk i).map id) (fun _ => []) = _
  funext j
  by_cases used : ∃ i, graphChoicesSlots i = j
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    by_cases same : i = 0
    · subst i
      rfl
    · have nonzero : graphChoicesSlots i ≠ 0 := fun eq => same (graphChoicesSlots.injective eq)
      simp [graphChoicesTapes,same,nonzero]
  · have absent : ∀ i, graphChoicesSlots i ≠ j := fun i eq => used ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ absent]
    have nonzero : j ≠ 0 := fun eq => absent 0 eq.symm
    simp [graphChoicesTapes,nonzero]

private theorem graphChoicesConvertInit (h : ℕ) (word : List GraphChoicesSymbol) :
    graphChoicesMount h (initList GraphChoicesConvert word) = graphChoicesCfg h (some graphChoicesConvertStart) 0 word := by
  apply congrArg (fun tapes : Fin 31 → List GraphChoicesSymbol =>
    (⟨some graphChoicesConvertStart,graphChoicesInitial,tapes⟩ : (steinerUnaryGraphSeedChoicesMachine h).Cfg))
  exact graphChoicesMountedTapes h _ word (by intro i; rfl)

private theorem graphChoicesConvertHalt (h : ℕ) (word : List GraphChoicesSymbol) :
    graphChoicesMount h (haltList GraphChoicesConvert word) = haltList (steinerUnaryGraphSeedChoicesMachine h) word := by
  apply congrArg (fun tapes : Fin 31 → List GraphChoicesSymbol =>
    (⟨none,graphChoicesInitial,tapes⟩ : (steinerUnaryGraphSeedChoicesMachine h).Cfg))
  exact graphChoicesMountedTapes h _ word (by intro i; rfl)

private theorem graphChoicesConvertStep (h : ℕ) {a b : GraphChoicesConvert.Cfg} (move : GraphChoicesConvert.step a = some b) :
    (steinerUnaryGraphSeedChoicesMachine h).step (graphChoicesMount h a) = some (graphChoicesMount h b) := by
  have tagged := graphChoicesConvertTag.step_embedded (base := GraphChoicesConvert.m) (host := graphChoicesConvertCode)
    (fun _ => rfl) a
  rw [show TM2.step GraphChoicesConvert.m a = some b from move] at tagged
  change _ = some (graphChoicesConvertTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on graphChoicesSlots (base := graphChoicesConvertCode)
    (fun _ => []) (graphChoicesConvertTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private noncomputable def graphChoicesRunSample (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    GraphChoicesRun (h := h) (initList (steinerUnaryGraphSeedChoicesMachine h) input)
      (graphChoicesCfg h (some graphChoicesConvertStart) 0 (steinerUnaryGraphSeedEarlyAnswer h rows tape))
      (steinerUnaryGraphSeedEarlyTime h input.length) := by
  let input := encodeSteinerUnaryGraphSeedStart rows tape
  let output := steinerUnaryGraphSeedEarlyAnswer h rows tape
  let run := steinerUnaryGraphSeedEarlyMachine_run h rows tape
  let mount (c : (GraphChoicesSample h).Cfg) : (steinerUnaryGraphSeedChoicesMachine h).Cfg :=
    graphChoicesSampleTag.returningConfiguration graphChoicesConvertStart c
  have trace := iterate_map_some (base := (GraphChoicesSample h).step) mount (fun move => graphChoicesSampleStep h move)
    run.steps run.evals_in_steps
  change (flip bind (steinerUnaryGraphSeedChoicesMachine h).step)^[run.steps]
    (some (mount (initList (GraphChoicesSample h) input))) = some (mount (haltList (GraphChoicesSample h) output)) at trace
  rw [show mount (initList (GraphChoicesSample h) input) = _ from graphChoicesSampleInit h input,
    show mount (haltList (GraphChoicesSample h) output) = _ from graphChoicesSampleHalt h output] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def graphChoicesRunConvert (h : ℕ) {word out : List GraphChoicesSymbol} {time : ℕ}
    (run : TM2OutputsInTime GraphChoicesConvert word (some out) time) :
    GraphChoicesRun (h := h) (graphChoicesCfg h (some graphChoicesConvertStart) 0 word)
      (haltList (steinerUnaryGraphSeedChoicesMachine h) out) time := by
  have trace := iterate_map_some (base := GraphChoicesConvert.step) (graphChoicesMount h)
    (fun move => graphChoicesConvertStep h move) run.steps run.evals_in_steps
  change (flip bind (steinerUnaryGraphSeedChoicesMachine h).step)^[run.steps]
    (some (graphChoicesMount h (initList GraphChoicesConvert word))) =
      some (graphChoicesMount h (haltList GraphChoicesConvert out)) at trace
  rw [graphChoicesConvertInit,graphChoicesConvertHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private def graphChoicesThen {h : ℕ} {a b c : (steinerUnaryGraphSeedChoicesMachine h).Cfg} {x y : ℕ}
    (first : GraphChoicesRun (h := h) a b x) (second : GraphChoicesRun (h := h) b c y) :
    GraphChoicesRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem graphChoicesGraphLength {n : ℕ} (rows : List (Fin n × Fin n)) :
    n ≤ (encodeSteinerUnaryGraphHopCodes rows).length := by
  simp only [encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame,List.length_append,
    encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
  omega

private theorem graphChoicesInputLength {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    (encodeSteinerUnaryGraphSeedStart rows bits).length = (encodeSteinerUnaryGraphHopCodes rows).length+bits.length+1 := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.length_map,List.length_append,List.length_cons]
  omega

private def graphChoicesTrailer (suffix : List Bool) : List GraphChoicesSymbol :=
  Sum.inl ()::suffix.map (fun bit => steinerGraphSeedWordSymbol (some bit))

/-- Sample the exact budget and encode all three source choice fields
in unary. Keep the rejection counts and the two distinct unread suffixes. -/
def steinerUnaryGraphSeedChoicesAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    List GraphChoicesSymbol :=
  ((((readSteinerSeedWithWork (size := steinerBitBudget rows.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape).map
    (fun ((seed,_),tail) =>
      let trailer := graphChoicesTrailer tail
      ((steinerGraphSeedFieldsOfTape h rows seed.toList).map
        (fun fields => encodeSteinerGraphSeedAllValuesPacket fields trailer)).getD trailer))).getD []

/-- Only the saved budget word goes to the source decoder. The remaining supplied tape stays separate. -/
theorem steinerUnaryGraphSeedChoicesAnswer_prefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (suffix : List Bool) :
    steinerUnaryGraphSeedChoicesAnswer h rows (List.ofFn bits++suffix) =
      (((steinerGraphSeedFieldsOfTape h rows (List.ofFn bits)).map
        (fun fields => encodeSteinerGraphSeedAllValuesPacket fields (graphChoicesTrailer suffix))).getD
          (graphChoicesTrailer suffix)) := by
  rw [steinerUnaryGraphSeedChoicesAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,Vector.toList_ofFn]

/-- A shorter supplied tape terminates before decoding. -/
theorem steinerUnaryGraphSeedChoicesAnswer_short (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget rows.toFinset h) :
    steinerUnaryGraphSeedChoicesAnswer h rows tape = [] := by
  rw [steinerUnaryGraphSeedChoicesAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private theorem graphChoicesDecoderFields (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    steinerUnaryGraphSeedDecoderAnswer h rows bits =
      ((steinerGraphSeedFieldsOfTape h rows bits).map encodeSteinerPreparedSeedFields).getD [] := by
  let G := rows.toFinset
  let E := steinerEarlyCoordinateIndex G h
  let V := steinerVertexIndex (Fin n)
  let A := steinerArcIndex G
  rw [steinerUnaryGraphSeedDecoderAnswer_source h rows E V A bits,
    ← steinerGraphSeedFieldsOfTape_source h rows E V A bits,Option.map_map]
  rfl

/-- The final conversion charge bounds all three unary fields by the
original framed input length, including all original arc rows. -/
noncomputable def steinerUnaryGraphSeedChoicesTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphSeedEarlyTime h X+
    (2*(steinerForestSeedValueBound X h+1)+(8+7*X)+(6+5*X^2))*
      (4*(steinerUnaryGraphSeedDecoderCountBound h X+X))+9

private theorem graphChoicesConversionBound (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (saved : List Bool) (X : ℕ) (graphFits : (encodeSteinerUnaryGraphHopCodes rows).length ≤ X)
    (wordFits : saved.length ≤ X)
    (fields : SteinerSeedFieldLists ((forestScale rows.toFinset h).log2+1) (Fintype.card (Fin n)) rows.toFinset.card)
    (decoded : steinerGraphSeedFieldsOfTape h rows saved = some fields) :
    steinerSeedAllValuesTime fields ≤
      (2*(steinerForestSeedValueBound X h+1)+(8+7*X)+(6+5*X^2))*
        (4*(steinerUnaryGraphSeedDecoderCountBound h X+X))+9 := by
  let K := steinerForestSeedValueBound X h
  let maxPacket := 4*(steinerUnaryGraphSeedDecoderCountBound h X+X)
  let O := (encodeSteinerPreparedSeedFields fields).length
  have eq := graphChoicesDecoderFields h rows saved
  rw [decoded,Option.map_some,Option.getD_some] at eq
  have counts := steinerUnaryGraphSeedDecoderCountBound_mono h graphFits
  have base := steinerUnaryGraphSeedDecoderAnswer_length_le h rows saved
  rw [eq] at base
  have fit : O ≤ maxPacket := by
    change O ≤ 4*(steinerUnaryGraphSeedDecoderCountBound h X+X)
    change O ≤ _ at base
    omega
  have vertexFits := (graphChoicesGraphLength rows).trans graphFits
  have vCap : Fintype.card (Fin n) ≤ X := by simpa using vertexFits
  have aCap : rows.toFinset.card ≤ X^2 := by
    calc
      _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _
      _ = n*n := by simp
      _ ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul vertexFits vertexFits
  have mag : steinerForestSeedValueBound n h ≤ K := by
    change 2*(1+2*n*(n+1)^(h+1)) ≤ 2*(1+2*X*(X+1)^(h+1))
    gcongr
  have addend : ∀ x ∈ fields.1.map Fin.val, x ≤ K := by
    intro x inside
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inside
    exact (steinerForestSeedValueBound_lt rows.toFinset h v).le.trans mag
  have sum : (fields.1.map Fin.val).sum ≤ fields.1.length*K := by
    simpa only [List.length_map,Nat.nsmul_eq_mul] using
      List.sum_le_length_nsmul (fields.1.map Fin.val) K addend
  have earlyFits : fields.1.length ≤ O := by
    have shape := congrArg List.length (encodeSteinerPreparedSeedFields_earlyPrefix fields)
    simp only [List.length_map,List.length_append,List.length_cons,encodeSteinerGraphSeedEarlyWords_length] at shape
    have q : fields.1.length ≤ (((forestScale rows.toFinset h).log2+1)+1)*fields.1.length := by
      rw [Nat.add_mul,one_mul]
      omega
    change O = (((forestScale rows.toFinset h).log2+1)+1)*fields.1.length+_ at shape
    omega
  have eLen : (encodeSteinerGraphSeedEarlyValues fields.1).length ≤ (K+1)*maxPacket := by
    rw [encodeSteinerGraphSeedEarlyValues_length]
    calc
      _ ≤ fields.1.length*K+fields.1.length := Nat.add_le_add_right sum _
      _ = (K+1)*fields.1.length := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (earlyFits.trans fit)
  have laterFits := steinerSeedIndexFields_length_le fields
  change (encodeSteinerSeedIndexHighField fields.2.1).length+
    (encodeSteinerSeedIndexHighField fields.2.2.1).length ≤ O at laterFits
  have hLen : (encodeSteinerSeedIndexHighField fields.2.1).length ≤ maxPacket := by omega
  have aLen : (encodeSteinerSeedIndexHighField fields.2.2.1).length ≤ maxPacket := by omega
  change steinerSeedAllValuesTime fields ≤ (2*(K+1)+(8+7*X)+(6+5*X^2))*maxPacket+9
  calc
    _ ≤ 2*((K+1)*maxPacket)+(8+7*X)*maxPacket+(6+5*X^2)*maxPacket+9 := by
      unfold steinerSeedAllValuesTime
      gcongr
    _ = _ := by ring

private noncomputable def graphChoicesRunPrefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (tail : List Bool) :
    let tape := List.ofFn bits++tail
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedChoicesMachine h) input (some (steinerUnaryGraphSeedChoicesAnswer h rows tape))
      (steinerUnaryGraphSeedChoicesTime h input.length) := by
  let saved := List.ofFn bits
  let tape := saved++tail
  let input := encodeSteinerUnaryGraphSeedStart rows tape
  let X := input.length
  let trailer := graphChoicesTrailer tail
  have length : X = (encodeSteinerUnaryGraphHopCodes rows).length+saved.length+tail.length+1 := by
    change (encodeSteinerUnaryGraphSeedStart rows (saved++tail)).length = _
    rw [graphChoicesInputLength,List.length_append]
    omega
  have sampled := graphChoicesRunSample h rows tape
  change GraphChoicesRun (h := h) (initList (steinerUnaryGraphSeedChoicesMachine h) input)
    (graphChoicesCfg h (some graphChoicesConvertStart) 0 (steinerUnaryGraphSeedEarlyAnswer h rows (List.ofFn bits++tail)))
    (steinerUnaryGraphSeedEarlyTime h X) at sampled
  rw [steinerUnaryGraphSeedEarlyAnswer_prefix] at sampled
  change TM2OutputsInTime (steinerUnaryGraphSeedChoicesMachine h) input
    (some (steinerUnaryGraphSeedChoicesAnswer h rows (List.ofFn bits++tail))) (steinerUnaryGraphSeedChoicesTime h X)
  rw [steinerUnaryGraphSeedChoicesAnswer_prefix]
  cases decoded : steinerGraphSeedFieldsOfTape h rows (List.ofFn bits) with
  | none =>
    rw [decoded] at sampled
    simp only [Option.map_none,Option.getD_none] at sampled
    have converted := graphChoicesRunConvert h (steinerSeedAllValuesMachine_exhausted (tail.map fun bit =>
      steinerGraphSeedWordSymbol (some bit)))
    have all := graphChoicesThen sampled converted
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by unfold steinerUnaryGraphSeedChoicesTime; omega)⟩
  | some fields =>
    rw [decoded] at sampled
    simp only [Option.map_some,Option.getD_some] at sampled
    have converted := graphChoicesRunConvert h (steinerSeedAllValuesMachine_run fields trailer)
    have all := graphChoicesThen sampled converted
    have fits := graphChoicesConversionBound h rows saved X (by omega) (by omega) fields decoded
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    unfold steinerUnaryGraphSeedChoicesTime
    omega

private noncomputable def graphChoicesRunShort (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool)
    (short : tape.length < steinerBitBudget rows.toFinset h) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedChoicesMachine h) input (some (steinerUnaryGraphSeedChoicesAnswer h rows tape))
      (steinerUnaryGraphSeedChoicesTime h input.length) := by
  dsimp only
  have sampled := graphChoicesRunSample h rows tape
  rw [steinerUnaryGraphSeedEarlyAnswer_short h rows tape short] at sampled
  have converted := graphChoicesRunConvert h steinerSeedAllValuesMachine_empty
  have all := graphChoicesThen sampled converted
  rw [steinerUnaryGraphSeedChoicesAnswer_short h rows tape short]
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by unfold steinerUnaryGraphSeedChoicesTime; omega)⟩

/-- From the original graph and finite tape, return the exact all-unary
choice packet, or the appropriate source exhaustion result. -/
noncomputable def steinerUnaryGraphSeedChoicesMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedChoicesMachine h) input (some (steinerUnaryGraphSeedChoicesAnswer h rows tape))
      (steinerUnaryGraphSeedChoicesTime h input.length) := by
  let B := steinerBitBudget rows.toFinset h
  by_cases short : tape.length < B
  · exact graphChoicesRunShort h rows tape short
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
    exact graphChoicesRunPrefix h rows seed (tape.drop B)

private noncomputable def graphChoicesMagnitudePolynomial (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 2*(Polynomial.C 1+Polynomial.C 2*Polynomial.X*(Polynomial.X+Polynomial.C 1)^(h+1))

private theorem graphChoicesMagnitudePolynomial_eval (h X : ℕ) :
    (graphChoicesMagnitudePolynomial h).eval X = steinerForestSeedValueBound X h := by
  simp only [graphChoicesMagnitudePolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow,steinerForestSeedValueBound]

/-- Fixed-height timing polynomial in the original graph and finite supplied tape. -/
noncomputable def steinerUnaryGraphSeedChoicesPolynomial (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryGraphSeedEarlyPolynomial h+
    (Polynomial.C 2*(graphChoicesMagnitudePolynomial h+Polynomial.C 1)+
      (Polynomial.C 8+Polynomial.C 7*X)+(Polynomial.C 6+Polynomial.C 5*X^2))*
    (Polynomial.C 4*(steinerUnaryGraphSeedDecoderCountPolynomial h+X))+Polynomial.C 9

theorem steinerUnaryGraphSeedChoicesPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedChoicesPolynomial h).eval X = steinerUnaryGraphSeedChoicesTime h X := by
  simp only [steinerUnaryGraphSeedChoicesPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,steinerUnaryGraphSeedEarlyPolynomial_eval,steinerUnaryGraphSeedDecoderCountPolynomial_eval,
    graphChoicesMagnitudePolynomial_eval,steinerUnaryGraphSeedChoicesTime]

/-- The native graph-to-choices computation is polynomial at each fixed height. -/
noncomputable def steinerUnaryGraphSeedChoicesMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedChoicesAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedChoicesMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedChoicesPolynomial h
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphSeedChoicesPolynomial_eval] using
      steinerUnaryGraphSeedChoicesMachine_run h input.2.1 input.2.2

/-- After a complete sample, the all-unary result encodes exactly the
original decoder for any rank orders, and preserves the external suffix. -/
theorem steinerUnaryGraphSeedChoicesAnswer_source (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate rows.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate rows.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : rows.toFinset ≃ Fin rows.toFinset.card)
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) (suffix : List Bool) :
    steinerUnaryGraphSeedChoicesAnswer h rows (List.ofFn bits++suffix) =
      ((decodeCompleteSteinerSeed rows.toFinset h coordinates vertices arcs (List.ofFn bits)).map
        (fun outcome => encodeSteinerGraphSeedAllValuesPacket
          (completeSteinerSeedFieldLists rows.toFinset h coordinates vertices arcs outcome)
          (graphChoicesTrailer suffix))).getD (graphChoicesTrailer suffix) := by
  rw [steinerUnaryGraphSeedChoicesAnswer_prefix,
    ← steinerGraphSeedFieldsOfTape_source h rows coordinates vertices arcs (List.ofFn bits),Option.map_map]
  rfl

end OnlineReachabilityPreservers
