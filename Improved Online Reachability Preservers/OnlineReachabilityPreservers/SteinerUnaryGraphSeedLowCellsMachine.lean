import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerSeedEarlyLowCellsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedEarlyMachine

/-! Obtain low-first early seed cells from the original graph and supplied fair tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphLowSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphLowStart (h : ℕ) := steinerUnaryGraphSeedStartMachine h
private abbrev GraphLowConvert := steinerSeedEarlyLowCellsMachine
private abbrev GraphLowStartLabel := (GraphLowStart 0).Λ
private abbrev GraphLowStartRegister := (GraphLowStart 0).σ

private instance : Fintype GraphLowStartLabel := (GraphLowStart 0).ΛFin
private instance : Fintype GraphLowStartRegister := (GraphLowStart 0).σFin
private instance : Fintype GraphLowConvert.Λ := GraphLowConvert.ΛFin
private instance : Fintype GraphLowConvert.σ := GraphLowConvert.σFin

private inductive GraphLowLabel where
  | sample (label : GraphLowStartLabel)
  | convert (label : GraphLowConvert.Λ)
  | finish
  deriving Fintype

private abbrev GraphLowRegister := GraphLowStartRegister × GraphLowConvert.σ
private abbrev GraphLowCode := StackMachineTag.Program (Fin 31) GraphLowSymbol GraphLowLabel GraphLowRegister

private def graphLowInitial : GraphLowRegister := ((GraphLowStart 0).initialState,GraphLowConvert.initialState)
private def graphLowStartLabel : GraphLowLabel := .sample (GraphLowStart 0).main
private def graphLowConvertLabel : GraphLowLabel := .convert GraphLowConvert.main

private def graphLowStartSlots : Fin 31 ↪ Fin 31 := Fin.castLEEmb (by decide)
private def graphLowConvertSlots : Fin 3 ↪ Fin 31 := Fin.castLEEmb (by decide)

private def graphLowStartTag : StackMachineTag GraphLowSymbol GraphLowSymbol GraphLowStartLabel GraphLowLabel
    GraphLowStartRegister GraphLowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,GraphLowConvert.initialState)
  readRegister := Prod.fst
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphLowConvertTag : StackMachineTag GraphLowSymbol GraphLowSymbol GraphLowConvert.Λ GraphLowLabel
    GraphLowConvert.σ GraphLowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((GraphLowStart 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .convert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphLowProgram (h : ℕ) : GraphLowLabel → GraphLowCode
  | .sample label => StackIndexEmbedding.statement graphLowStartSlots
      (graphLowStartTag.returningStatement graphLowConvertLabel ((GraphLowStart h).m label))
  | .convert label => StackIndexEmbedding.statement graphLowConvertSlots
      (graphLowConvertTag.returningStatement .finish (GraphLowConvert.m label))
  | .finish => halt

/-- Sample and decode on the original input, then convert only the early field on the result tape. -/
abbrev steinerUnaryGraphSeedLowCellsMachine (h : ℕ) : FinTM2 where
  K := Fin 31
  k₀ := 5
  k₁ := 0
  Γ _ := GraphLowSymbol
  Λ := GraphLowLabel
  σ := GraphLowRegister
  m := graphLowProgram h
  main := graphLowStartLabel
  initialState := graphLowInitial

private def graphLowTrailer (tail : List Bool) : List GraphLowSymbol :=
  Sum.inl ()::tail.map (fun bit => steinerGraphSeedWordSymbol (some bit))

/-- The successful seed packet keeps every field after the early divider exactly as decoded. -/
def encodeSteinerGraphSeedLowCellsPacket {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SteinerGraphSeedStartSymbol) : List SteinerGraphSeedStartSymbol :=
  let prepared : List SteinerGraphSeedStartSymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
  let early := encodeSteinerGraphSeedEarlyWords fields.1
  encodeSteinerSeedBinaryCells (fields.1.map steinerSeedValueWord)++
    steinerGraphSeedEarlyDivider::(prepared.drop (early.length+1)++trailer)

/-- Sample exhaustion returns empty. Decoder exhaustion keeps the external suffix marker and its bytes. -/
def steinerUnaryGraphSeedLowCellsAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    List SteinerGraphSeedStartSymbol :=
  (((readSteinerSeedWithWork (size := steinerBitBudget graph.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run tape).map
    (fun ((seed,_),tail) =>
      let trailer := graphLowTrailer tail
      ((steinerGraphSeedFieldsOfTape h graph seed.toList).map
        (fun fields => encodeSteinerGraphSeedLowCellsPacket fields trailer)).getD trailer)).getD []

theorem steinerUnaryGraphSeedLowCellsAnswer_prefix (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) :
    steinerUnaryGraphSeedLowCellsAnswer h graph (List.ofFn seed++tail) =
      ((steinerGraphSeedFieldsOfTape h graph (List.ofFn seed)).map
        (fun fields => encodeSteinerGraphSeedLowCellsPacket fields (graphLowTrailer tail))).getD (graphLowTrailer tail) := by
  rw [steinerUnaryGraphSeedLowCellsAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,Vector.toList_ofFn]

theorem steinerUnaryGraphSeedLowCellsAnswer_short (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (short : tape.length < steinerBitBudget graph.toFinset h) :
    steinerUnaryGraphSeedLowCellsAnswer h graph tape = [] := by
  rw [steinerUnaryGraphSeedLowCellsAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private theorem graphLowDecoderFields (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (seed : List Bool) :
    steinerUnaryGraphSeedDecoderAnswer h graph seed =
      ((steinerGraphSeedFieldsOfTape h graph seed).map encodeSteinerPreparedSeedFields).getD [] := by
  let G := graph.toFinset
  let E := steinerEarlyCoordinateIndex G h
  let V := steinerVertexIndex (Fin n)
  let A := steinerArcIndex G
  rw [steinerUnaryGraphSeedDecoderAnswer_source h graph E V A seed,
    ← steinerGraphSeedFieldsOfTape_source h graph E V A seed,Option.map_map]
  rfl

private def graphLowTapes (port : Fin 31) (word : List GraphLowSymbol) :
    Fin 31 → List GraphLowSymbol := Function.update (fun _ => []) port word

private def graphLowCfg (h : ℕ) (label : Option GraphLowLabel) (port : Fin 31) (word : List GraphLowSymbol) :
    (steinerUnaryGraphSeedLowCellsMachine h).Cfg := ⟨label,graphLowInitial,graphLowTapes port word⟩

private abbrev GraphLowRun {h : ℕ} (a b : (steinerUnaryGraphSeedLowCellsMachine h).Cfg) (clock : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedLowCellsMachine h).step a (some b) clock

private def graphLowThen {h : ℕ} {a b c : (steinerUnaryGraphSeedLowCellsMachine h).Cfg} {x y : ℕ}
    (first : GraphLowRun (h := h) a b x) (second : GraphLowRun (h := h) b c y) :
    GraphLowRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private noncomputable def graphLowRunStart (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    GraphLowRun (h := h) (initList (steinerUnaryGraphSeedLowCellsMachine h) raw)
      (graphLowCfg h (some graphLowConvertLabel) 0 (steinerUnaryGraphSeedStartAnswer h graph tape))
      (steinerUnaryGraphSeedStartTime h raw.length) := by
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let answer := steinerUnaryGraphSeedStartAnswer h graph tape
  let empty : Fin 31 → List GraphLowSymbol := fun _ => []
  have entered := StackIndexEmbedding.mountedReturn_singleton graphLowStartSlots graphLowStartTag graphLowConvertLabel
    empty (fun _ => rfl) rfl (initList (GraphLowStart h) raw) 5 raw graphLowStartLabel graphLowInitial
    rfl rfl (fun _ => rfl)
  have returned := StackIndexEmbedding.mountedReturn_singleton graphLowStartSlots graphLowStartTag graphLowConvertLabel
    empty (fun _ => rfl) rfl (haltList (GraphLowStart h) answer) 0 answer graphLowConvertLabel graphLowInitial
    rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (GraphLowStart h) raw (some answer) (steinerUnaryGraphSeedStartTime h raw.length) :=
    steinerUnaryGraphSeedStartMachine_run h graph tape
  have run := StackIndexEmbedding.mountedReturn_run graphLowStartSlots graphLowStartTag graphLowConvertLabel empty
    (base := (GraphLowStart h).m) (host := graphLowProgram h) (fun _ => rfl) child
  rw [entered,returned] at run
  have input : graphLowCfg h (some graphLowStartLabel) 5 raw =
      initList (steinerUnaryGraphSeedLowCellsMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some graphLowStartLabel) graphLowInitial)
    funext port
    by_cases atInput : port = 5
    · subst port
      rfl
    · simp [graphLowTapes,Function.update_of_ne,atInput,steinerUnaryGraphSeedLowCellsMachine]
  change GraphLowRun (h := h) (graphLowCfg h (some graphLowStartLabel) 5 raw)
    (graphLowCfg h (some graphLowConvertLabel) 0 answer) _ at run
  rw [input] at run
  exact run

private noncomputable def graphLowRunConvert (h : ℕ) {prepared answer : List GraphLowSymbol} {clock : ℕ}
    (child : TM2OutputsInTime GraphLowConvert prepared (some answer) clock) :
    GraphLowRun (h := h) (graphLowCfg h (some graphLowConvertLabel) 0 prepared)
      (haltList (steinerUnaryGraphSeedLowCellsMachine h) answer) (clock+1) := by
  let empty : Fin 31 → List GraphLowSymbol := fun _ => []
  have entered := StackIndexEmbedding.mountedReturn_singleton graphLowConvertSlots graphLowConvertTag .finish
    empty (fun _ => rfl) rfl (initList GraphLowConvert prepared) 0 prepared graphLowConvertLabel graphLowInitial
    rfl rfl (fun _ => rfl)
  have returned := StackIndexEmbedding.mountedReturn_singleton graphLowConvertSlots graphLowConvertTag .finish
    empty (fun _ => rfl) rfl (haltList GraphLowConvert answer) 0 answer .finish graphLowInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run graphLowConvertSlots graphLowConvertTag .finish empty
    (base := GraphLowConvert.m) (host := graphLowProgram h) (fun _ => rfl) child
  rw [entered,returned] at run
  change GraphLowRun (h := h) (graphLowCfg h (some graphLowConvertLabel) 0 prepared)
    (graphLowCfg h (some .finish) 0 answer) clock at run
  have finish : GraphLowRun (h := h) (graphLowCfg h (some .finish) 0 answer)
      (haltList (steinerUnaryGraphSeedLowCellsMachine h) answer) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (graphLowProgram h .finish) graphLowInitial (graphLowTapes 0 answer)) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none graphLowInitial)
    funext port
    by_cases atOutput : port = 0
    · subst port
      rfl
    · simp [graphLowTapes,Function.update_of_ne,atOutput,steinerUnaryGraphSeedLowCellsMachine]
  exact graphLowThen run finish

private theorem graphLowInputLength {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool) :
    (encodeSteinerUnaryGraphSeedStart graph bits).length =
      (encodeSteinerUnaryGraphHopCodes graph).length+bits.length+1 := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.length_map,List.length_append,List.length_cons]
  omega

private theorem graphLowDecoderLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (seed : List Bool) (X : ℕ)
    (graphFits : (encodeSteinerUnaryGraphHopCodes graph).length ≤ X) (seedFits : seed.length ≤ X) :
    (steinerUnaryGraphSeedDecoderAnswer h graph seed).length ≤ 4*(steinerUnaryGraphSeedDecoderCountBound h X+X) := by
  have original := steinerUnaryGraphSeedDecoderAnswer_length_le h graph seed
  have counts := steinerUnaryGraphSeedDecoderCountBound_mono h graphFits
  change steinerUnaryGraphSeedDecoderCountBound h (encodeSteinerUnaryGraphHopCodes graph).length ≤
    steinerUnaryGraphSeedDecoderCountBound h X at counts
  omega

private theorem graphLowEarlyLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (seed : List Bool)
    (fields : SteinerSeedFieldLists ((forestScale graph.toFinset h).log2+1) (Fintype.card (Fin n)) graph.toFinset.card)
    (decoded : steinerGraphSeedFieldsOfTape h graph seed = some fields) :
    (encodeSteinerGraphSeedEarlyWords fields.1).length ≤ (steinerUnaryGraphSeedDecoderAnswer h graph seed).length := by
  have exactFields := graphLowDecoderFields h graph seed
  rw [decoded,Option.map_some,Option.getD_some] at exactFields
  rw [exactFields]
  have parts := congrArg List.length (encodeSteinerPreparedSeedFields_earlyPrefix fields)
  simp only [List.length_map,List.length_append,List.length_cons] at parts
  omega

/-- The new phase costs three passes over the early bytes and a constant, within the decoder's output bound. -/
noncomputable def steinerUnaryGraphSeedLowCellsClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedStartPolynomial h+
    Polynomial.C 12*(steinerUnaryGraphSeedDecoderCountPolynomial h+Polynomial.X)+Polynomial.C 3

private theorem graphLowClock_eval (h X : ℕ) :
    (steinerUnaryGraphSeedLowCellsClock h).eval X =
      steinerUnaryGraphSeedStartTime h X+12*(steinerUnaryGraphSeedDecoderCountBound h X+X)+3 := by
  simp only [steinerUnaryGraphSeedLowCellsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryGraphSeedStartPolynomial_eval,steinerUnaryGraphSeedDecoderCountPolynomial_eval]

private noncomputable def graphLowRunPrefix (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) :
    let tape := List.ofFn seed++tail
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    TM2OutputsInTime (steinerUnaryGraphSeedLowCellsMachine h) raw
      (some (steinerUnaryGraphSeedLowCellsAnswer h graph tape)) ((steinerUnaryGraphSeedLowCellsClock h).eval raw.length) := by
  let saved := List.ofFn seed
  let raw := encodeSteinerUnaryGraphSeedStart graph (saved++tail)
  let X := raw.length
  let trailer := graphLowTrailer tail
  have len : X = (encodeSteinerUnaryGraphHopCodes graph).length+saved.length+tail.length+1 := by
    change (encodeSteinerUnaryGraphSeedStart graph (saved++tail)).length = _
    rw [graphLowInputLength,List.length_append]
    omega
  have sampled := graphLowRunStart h graph (saved++tail)
  change GraphLowRun (h := h) (initList (steinerUnaryGraphSeedLowCellsMachine h) raw)
    (graphLowCfg h (some graphLowConvertLabel) 0 (steinerUnaryGraphSeedStartAnswer h graph (List.ofFn seed++tail)))
    (steinerUnaryGraphSeedStartTime h X) at sampled
  rw [steinerUnaryGraphSeedStartAnswer_prefix,graphLowDecoderFields] at sampled
  change TM2OutputsInTime (steinerUnaryGraphSeedLowCellsMachine h) raw
    (some (steinerUnaryGraphSeedLowCellsAnswer h graph (List.ofFn seed++tail)))
    ((steinerUnaryGraphSeedLowCellsClock h).eval X)
  rw [steinerUnaryGraphSeedLowCellsAnswer_prefix,graphLowClock_eval]
  cases decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
  | none =>
    rw [decoded] at sampled
    simp only [Option.map_none,Option.getD_none,List.map_nil,List.nil_append] at sampled ⊢
    have convert := graphLowRunConvert h (steinerSeedEarlyLowCellsMachine_exhausted trailer rfl)
    have all := graphLowThen sampled convert
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
  | some fields =>
    rw [decoded] at sampled
    simp only [Option.map_some,Option.getD_some] at sampled ⊢
    have convert := graphLowRunConvert h (steinerSeedEarlyLowCellsMachine_prepared fields trailer)
    have all := graphLowThen sampled convert
    have earlyFits := graphLowEarlyLength h graph saved fields decoded
    have packetFits := graphLowDecoderLength h graph saved X (by omega) (by omega)
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    omega

private def graphLowTapePrefix (size : ℕ) (tape : List Bool) (fits : size ≤ tape.length) :
    Σ seed : Fin size → Bool, {tail : List Bool // tape = List.ofFn seed++tail} := by
  let saved := tape.take size
  have length : saved.length = size := by simp [saved,Nat.min_eq_left fits]
  let seed (i : Fin size) := saved.get (Fin.cast length.symm i)
  have exactWord : List.ofFn seed = saved := by
    apply List.ext_getElem
    · simp [length]
    · intro i i₁ i₂
      simp only [List.getElem_ofFn,seed,List.get_eq_getElem,Fin.val_cast]
  exact ⟨seed,tape.drop size,by rw [exactWord,List.take_append_drop]⟩

/-- The original graph and tape produce one exact low-first seed packet in fixed-height polynomial time. -/
noncomputable def steinerUnaryGraphSeedLowCellsMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    TM2OutputsInTime (steinerUnaryGraphSeedLowCellsMachine h) raw
      (some (steinerUnaryGraphSeedLowCellsAnswer h graph tape)) ((steinerUnaryGraphSeedLowCellsClock h).eval raw.length) := by
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · have sampled := graphLowRunStart h graph tape
    rw [steinerUnaryGraphSeedStartAnswer_short h graph tape short] at sampled
    have converted := graphLowRunConvert h (steinerSeedEarlyLowCellsMachine_exhausted [] rfl)
    have all := graphLowThen sampled converted
    dsimp only
    rw [steinerUnaryGraphSeedLowCellsAnswer_short h graph tape short,graphLowClock_eval]
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
  · obtain ⟨seed,tail,rfl⟩ := graphLowTapePrefix (steinerBitBudget graph.toFinset h) tape (Nat.le_of_not_gt short)
    exact graphLowRunPrefix h graph seed tail

noncomputable def steinerUnaryGraphSeedLowCellsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedLowCellsAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedLowCellsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedLowCellsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryGraphSeedLowCellsMachine_run h input.2.1 input.2.2

private theorem graphLowPacketLength {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SteinerGraphSeedStartSymbol) :
    (encodeSteinerGraphSeedLowCellsPacket fields trailer).length = (encodeSteinerPreparedSeedFields fields).length+trailer.length := by
  let values := fields.1
  let early := encodeSteinerGraphSeedEarlyWords values
  let words := values.map (fun value => List.ofFn ((uniformBitsEquiv w).symm value))
  have same :
      encodeSteinerSeedBinaryCells (values.map steinerSeedValueWord) = encodeSteinerSeedBinaryCells (words.map List.reverse) := by
    simp only [words,List.map_map,Function.comp_def]
    rfl
  have length : (encodeSteinerSeedBinaryCells (values.map steinerSeedValueWord)).length = early.length := by
    rw [same,encodeSteinerSeedBinaryCells_reverse_length,encodeSteinerSeedBinaryCells_high values]
  have shape := congrArg List.length (encodeSteinerPreparedSeedFields_earlyPrefix fields)
  simp only [List.length_map,List.length_append,List.length_cons] at shape
  simp only [encodeSteinerGraphSeedLowCellsPacket,List.length_append,List.length_cons]
  change (encodeSteinerSeedBinaryCells (values.map steinerSeedValueWord)).length+(_+trailer.length+1) =
    (encodeSteinerPreparedSeedFields fields).length+trailer.length
  rw [length]
  change (encodeSteinerPreparedSeedFields fields).length = early.length+(_+1) at shape
  omega

/-- The output has the original decoder's size plus the external tape and its marker. -/
noncomputable def steinerUnaryGraphSeedLowCellsFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 4*(steinerUnaryGraphSeedDecoderCountPolynomial h+Polynomial.X)+Polynomial.X+Polynomial.C 1

theorem steinerUnaryGraphSeedLowCellsAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) :
    (steinerUnaryGraphSeedLowCellsAnswer h graph tape).length ≤
      (steinerUnaryGraphSeedLowCellsFrame h).eval (encodeSteinerUnaryGraphSeedStart graph tape).length := by
  by_cases short : tape.length < steinerBitBudget graph.toFinset h
  · rw [steinerUnaryGraphSeedLowCellsAnswer_short h graph tape short]
    exact Nat.zero_le _
  · obtain ⟨seed,tail,rfl⟩ := graphLowTapePrefix (steinerBitBudget graph.toFinset h) tape (Nat.le_of_not_gt short)
    let saved := List.ofFn seed
    let X := (encodeSteinerUnaryGraphSeedStart graph (saved++tail)).length
    have raw : X = (encodeSteinerUnaryGraphHopCodes graph).length+saved.length+tail.length+1 := by
      change (encodeSteinerUnaryGraphSeedStart graph (saved++tail)).length = _
      rw [graphLowInputLength,List.length_append]
      omega
    have trail : (graphLowTrailer tail).length = tail.length+1 := by
      simp only [graphLowTrailer,List.length_cons,List.length_map]
    have packetFits := graphLowDecoderLength h graph saved X (by omega) (by omega)
    change _ ≤ (steinerUnaryGraphSeedLowCellsFrame h).eval X
    rw [steinerUnaryGraphSeedLowCellsAnswer_prefix]
    simp only [steinerUnaryGraphSeedLowCellsFrame,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryGraphSeedDecoderCountPolynomial_eval]
    cases decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) with
    | none =>
      simp only [Option.map_none,Option.getD_none,trail]
      omega
    | some fields =>
      simp only [Option.map_some,Option.getD_some,graphLowPacketLength,trail]
      have same := graphLowDecoderFields h graph saved
      change steinerGraphSeedFieldsOfTape h graph saved = some fields at decoded
      rw [decoded,Option.map_some,Option.getD_some] at same
      rw [same] at packetFits
      omega

/-- The low-first packet represents precisely the fields of the original typed seed decoder. -/
theorem steinerUnaryGraphSeedLowCellsAnswer_source (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate graph.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate graph.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : graph.toFinset ≃ Fin graph.toFinset.card)
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (tail : List Bool) :
    steinerUnaryGraphSeedLowCellsAnswer h graph (List.ofFn seed++tail) =
      ((decodeCompleteSteinerSeed graph.toFinset h coordinates vertices arcs (List.ofFn seed)).map
        (fun decoded => encodeSteinerGraphSeedLowCellsPacket
          (completeSteinerSeedFieldLists graph.toFinset h coordinates vertices arcs decoded) (graphLowTrailer tail))).getD
        (graphLowTrailer tail) := by
  rw [steinerUnaryGraphSeedLowCellsAnswer_prefix,← steinerGraphSeedFieldsOfTape_source h graph coordinates vertices arcs,
    Option.map_map]
  rfl

end OnlineReachabilityPreservers
