import OnlineReachabilityPreservers.SteinerUnaryForestPriceInputMachine
import OnlineReachabilityPreservers.SteinerUnaryForestPriceRowsMachine

/-! Compute every canonical copied forest weight directly from the original graph and dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ForestWeightsInput := steinerUnaryForestPriceInputMachine
private abbrev ForestWeightsFrames := steinerUnaryForestPriceFramesMachine
private abbrev ForestWeightsRows := steinerUnaryForestPriceRowsMachine
private abbrev ForestWeightsSymbol := SteinerForestPriceFramesSymbol

private instance : Fintype ForestWeightsInput.Λ := ForestWeightsInput.ΛFin
private instance : Fintype ForestWeightsInput.σ := ForestWeightsInput.σFin
private instance : Fintype ForestWeightsFrames.Λ := ForestWeightsFrames.ΛFin
private instance : Fintype ForestWeightsFrames.σ := ForestWeightsFrames.σFin
private instance : Fintype ForestWeightsRows.Λ := ForestWeightsRows.ΛFin
private instance : Fintype ForestWeightsRows.σ := ForestWeightsRows.σFin

private inductive ForestWeightsLabel where
  | prepare (state : ForestWeightsInput.Λ)
  | frame (state : ForestWeightsFrames.Λ)
  | evaluate (state : ForestWeightsRows.Λ)
  | finish
  deriving Fintype

private abbrev ForestWeightsRegister := ForestWeightsInput.σ × ForestWeightsFrames.σ × ForestWeightsRows.σ
private abbrev ForestWeightsTapes := Fin 35 → List ForestWeightsSymbol
private abbrev ForestWeightsCode :=
  StackMachineTag.Program (Fin 35) ForestWeightsSymbol ForestWeightsLabel ForestWeightsRegister

private def forestWeightsInitial : ForestWeightsRegister :=
  (ForestWeightsInput.initialState,ForestWeightsFrames.initialState,ForestWeightsRows.initialState)

private def forestWeightsInputSlots : Fin 16 ↪ Fin 35 := Fin.castLEEmb (by decide)
private def forestWeightsFramesSlots : Fin 6 ↪ Fin 35 where
  toFun := ![4,0,1,2,3,31]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all
private def forestWeightsRowsSlots : Fin 35 ↪ Fin 35 := (Equiv.refl (Fin 35)).toEmbedding

private def forestWeightsInputTag :
    StackMachineTag ForestWeightsSymbol ForestWeightsSymbol ForestWeightsInput.Λ ForestWeightsLabel
      ForestWeightsInput.σ ForestWeightsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .prepare
  writeRegister state := (state,ForestWeightsFrames.initialState,ForestWeightsRows.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestWeightsFramesTag :
    StackMachineTag ForestWeightsSymbol ForestWeightsSymbol ForestWeightsFrames.Λ ForestWeightsLabel
      ForestWeightsFrames.σ ForestWeightsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister state := (ForestWeightsInput.initialState,state,ForestWeightsRows.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestWeightsRowsTag :
    StackMachineTag ForestWeightsSymbol ForestWeightsSymbol ForestWeightsRows.Λ ForestWeightsLabel
      ForestWeightsRows.σ ForestWeightsRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .evaluate
  writeRegister state := (ForestWeightsInput.initialState,ForestWeightsFrames.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestWeightsProgram : ForestWeightsLabel → ForestWeightsCode
  | .prepare state => StackIndexEmbedding.statement forestWeightsInputSlots
      (forestWeightsInputTag.returningStatement (.frame ForestWeightsFrames.main) (ForestWeightsInput.m state))
  | .frame state => StackIndexEmbedding.statement forestWeightsFramesSlots
      (forestWeightsFramesTag.returningStatement (.evaluate ForestWeightsRows.main) (ForestWeightsFrames.m state))
  | .evaluate state => StackIndexEmbedding.statement forestWeightsRowsSlots
      (forestWeightsRowsTag.returningStatement .finish (ForestWeightsRows.m state))
  | .finish => load (fun _ => forestWeightsInitial) halt

/-- The native preparation, framing and evaluation stages pass their exact words on live tapes. -/
abbrev steinerUnaryForestWeightsMachine : FinTM2 where
  K := Fin 35
  k₀ := 11
  k₁ := 34
  Γ _ := ForestWeightsSymbol
  Λ := ForestWeightsLabel
  σ := ForestWeightsRegister
  m := forestWeightsProgram
  main := .prepare ForestWeightsInput.main
  initialState := forestWeightsInitial

private def forestWeightsEmpty : ForestWeightsTapes := fun _ => []
private def forestWeightsCfg (state : Option ForestWeightsLabel) (slot : Fin 35) (word : List ForestWeightsSymbol) :
    steinerUnaryForestWeightsMachine.Cfg := ⟨state,forestWeightsInitial,Function.update forestWeightsEmpty slot word⟩

private abbrev ForestWeightsRun (a b : steinerUnaryForestWeightsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestWeightsMachine.step a (some b) clock

private def forestWeightsThen {a b c : steinerUnaryForestWeightsMachine.Cfg} {x y : ℕ}
    (first : ForestWeightsRun a b x) (next : ForestWeightsRun b c y) : ForestWeightsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem forestWeightsInit (word : List ForestWeightsSymbol) :
    initList steinerUnaryForestWeightsMachine word = forestWeightsCfg (some (.prepare ForestWeightsInput.main)) 11 word := by
  apply congrArg (fun stk : ForestWeightsTapes =>
    (⟨some (.prepare ForestWeightsInput.main),forestWeightsInitial,stk⟩ : steinerUnaryForestWeightsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem forestWeightsHalt (word : List ForestWeightsSymbol) :
    haltList steinerUnaryForestWeightsMachine word = forestWeightsCfg none 34 word := by
  apply congrArg (fun stk : ForestWeightsTapes => (⟨none,forestWeightsInitial,stk⟩ : steinerUnaryForestWeightsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private noncomputable def forestWeightsPrepareRun {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceInput height graph
    let ready := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)
    ForestWeightsRun (forestWeightsCfg (some (.prepare ForestWeightsInput.main)) 11 raw)
      (forestWeightsCfg (some (.frame ForestWeightsFrames.main)) 4 ready)
      (steinerUnaryForestPriceInputTime height raw.length) := by
  let raw := encodeSteinerUnaryForestPriceInput height graph
  let ready := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)
  let returnTo := ForestWeightsLabel.frame ForestWeightsFrames.main
  have vacant (slot : Fin 16) : forestWeightsEmpty (forestWeightsInputSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton forestWeightsInputSlots forestWeightsInputTag returnTo
    forestWeightsEmpty vacant rfl (initList ForestWeightsInput raw) 11 raw (.prepare ForestWeightsInput.main)
    forestWeightsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton forestWeightsInputSlots forestWeightsInputTag returnTo
    forestWeightsEmpty vacant rfl (haltList ForestWeightsInput ready) 4 ready returnTo forestWeightsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestWeightsInputSlots forestWeightsInputTag returnTo forestWeightsEmpty
    (base := ForestWeightsInput.m) (host := forestWeightsProgram) (fun _ => rfl)
    (steinerUnaryForestPriceInputMachine_run height graph)
  rw [first,last] at run
  exact run

private noncomputable def forestWeightsFramesRun {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let input := steinerUnaryForestPriceFramesForGraph height graph
    let prepared := encodeSteinerUnaryForestPriceFrames input
    let packets := steinerUnaryForestPriceFramesAnswer input
    ForestWeightsRun (forestWeightsCfg (some (.frame ForestWeightsFrames.main)) 4 prepared)
      (forestWeightsCfg (some (.evaluate ForestWeightsRows.main)) 31 packets) (steinerUnaryForestPriceFramesTime prepared.length) := by
  let input := steinerUnaryForestPriceFramesForGraph height graph
  let prepared := encodeSteinerUnaryForestPriceFrames input
  let packets := steinerUnaryForestPriceFramesAnswer input
  let returnTo := ForestWeightsLabel.evaluate ForestWeightsRows.main
  have vacant (slot : Fin 6) : forestWeightsEmpty (forestWeightsFramesSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton forestWeightsFramesSlots forestWeightsFramesTag returnTo
    forestWeightsEmpty vacant rfl (initList ForestWeightsFrames prepared) 0 prepared (.frame ForestWeightsFrames.main)
    forestWeightsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton forestWeightsFramesSlots forestWeightsFramesTag returnTo
    forestWeightsEmpty vacant rfl (haltList ForestWeightsFrames packets) 5 packets returnTo forestWeightsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestWeightsFramesSlots forestWeightsFramesTag returnTo forestWeightsEmpty
    (base := ForestWeightsFrames.m) (host := forestWeightsProgram) (fun _ => rfl)
    (steinerUnaryForestPriceFramesMachine_run input)
  rw [first,last] at run
  exact run

private noncomputable def forestWeightsRowsRun {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let packets := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph)
    let result := steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)
    ForestWeightsRun (forestWeightsCfg (some (.evaluate ForestWeightsRows.main)) 31 packets)
      (forestWeightsCfg (some .finish) 34 result) (steinerUnaryForestPriceRowsTime height packets.length) := by
  let packets := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph)
  let result := steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)
  have vacant (slot : Fin 35) : forestWeightsEmpty (forestWeightsRowsSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton forestWeightsRowsSlots forestWeightsRowsTag .finish
    forestWeightsEmpty vacant rfl (initList ForestWeightsRows packets) 31 packets (.evaluate ForestWeightsRows.main)
    forestWeightsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton forestWeightsRowsSlots forestWeightsRowsTag .finish
    forestWeightsEmpty vacant rfl (haltList ForestWeightsRows result) 34 result .finish forestWeightsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestWeightsRowsSlots forestWeightsRowsTag .finish forestWeightsEmpty
    (base := ForestWeightsRows.m) (host := forestWeightsProgram) (fun _ => rfl)
    (steinerUnaryForestPriceRowsMachine_run_graph height graph)
  rw [first,last] at run
  exact run

private def forestWeightsFinish (word : List ForestWeightsSymbol) :
    ForestWeightsRun (forestWeightsCfg (some .finish) 34 word) (forestWeightsCfg none 34 word) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem forestWeightsFramesTime_mono : Monotone steinerUnaryForestPriceFramesTime := by
  intro a b fits
  unfold steinerUnaryForestPriceFramesTime
  gcongr

private theorem forestWeightsRowsTime_mono (height : ℕ) : Monotone (steinerUnaryForestPriceRowsTime height) := by
  intro a b fits
  unfold steinerUnaryForestPriceRowsTime
  refine Nat.add_le_add_right (Nat.mul_le_mul fits (Nat.add_le_add_right ?_ _)) _
  have pair := steinerUnaryForestRankPairTime_mono height fits
  have decoded := steinerUnaryForestDecodedPriceTime_mono (Nat.add_le_add_right fits 1)
  unfold steinerUnaryForestRankPriceTime
  omega

private theorem forestWeightsRowsSize {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceInput height graph).length
    let B := steinerUnaryForestPriceInputSizeBound height X
    (steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph)).length ≤ B^2+B := by
  have prepared := steinerUnaryForestPriceInputAnswer_length_le height graph
  exact (steinerUnaryForestPriceFramesAnswer_length_le (steinerUnaryForestPriceFramesForGraph height graph)).trans (by gcongr)

/-- The whole machine charges each later stage at its proved polynomial input size. -/
def steinerUnaryForestWeightsTime (height X : ℕ) : ℕ :=
  let B := steinerUnaryForestPriceInputSizeBound height X
  steinerUnaryForestPriceInputTime height X+steinerUnaryForestPriceFramesTime B+
    steinerUnaryForestPriceRowsTime height (B^2+B)+1

/-- The output is linear in the packet bound after native input preparation and framing. -/
theorem steinerUnaryForestWeightsAnswer_length_le {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceInput height graph).length
    let B := steinerUnaryForestPriceInputSizeBound height X
    (steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)).length ≤ B^2+B := by
  have size := steinerUnaryForestPriceRowsAnswer_length_le (steinerUnaryForestPriceRowsForGraph height graph)
  rw [encodeSteinerUnaryForestPriceRowsForGraph_eq] at size
  exact size.trans (forestWeightsRowsSize height graph)

/-- All canonical weights are produced in one native run on the original graph and dimensions. -/
noncomputable def steinerUnaryForestWeightsMachine_run {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceInput height graph
    TM2OutputsInTime steinerUnaryForestWeightsMachine raw
      (some (steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)))
      (steinerUnaryForestWeightsTime height raw.length) := by
  let raw := encodeSteinerUnaryForestPriceInput height graph
  let output := steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph)
  let prepared := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)
  let packets := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestPriceFramesForGraph height graph)
  have prep := forestWeightsPrepareRun height graph
  have frame := forestWeightsFramesRun height graph
  have price := forestWeightsRowsRun height graph
  have finish := forestWeightsFinish output
  have run := forestWeightsThen (forestWeightsThen (forestWeightsThen prep frame) price) finish
  change ForestWeightsRun (initList _ raw) (haltList _ output) _
  rw [forestWeightsInit,forestWeightsHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have frameTime := forestWeightsFramesTime_mono (steinerUnaryForestPriceInputAnswer_length_le height graph)
  have priceTime := forestWeightsRowsTime_mono height (forestWeightsRowsSize height graph)
  change steinerUnaryForestPriceInputTime height raw.length+steinerUnaryForestPriceFramesTime prepared.length+
    steinerUnaryForestPriceRowsTime height packets.length+1 ≤ steinerUnaryForestWeightsTime height raw.length
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left frameTime _) priceTime) _

private theorem forestWeightsFrameTime_eval (X : ℕ) :
    steinerUnaryForestPriceFramesMachine_polytime.time.eval X = steinerUnaryForestPriceFramesTime X := by
  simp only [steinerUnaryForestPriceFramesMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryForestPriceFramesTime]

private theorem forestWeightsRowsTime_eval (height X : ℕ) :
    (steinerUnaryForestPriceRowsMachine_polytime height).time.eval X = steinerUnaryForestPriceRowsTime height X := by
  simp only [steinerUnaryForestPriceRowsMachine_polytime,steinerUnaryForestRankPriceMachine_polytime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerUnaryForestRankPairTime_eval,steinerUnaryForestDecodedPriceTime_eval,steinerUnaryForestPriceRowsTime,
    steinerUnaryForestRankPriceTime]

/-- The original-input weight construction has a single native polynomial at each fixed height. -/
noncomputable def steinerUnaryForestWeightsMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun graph : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryForestPriceInput height graph.2)
      id (fun graph => steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph.2)) where
  tm := steinerUnaryForestWeightsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let M := Polynomial.C 6*X*(X+Polynomial.C 1)^height
    let B := Polynomial.C 3*X+Polynomial.C 11+M^3+M^2
    (steinerUnaryForestPriceInputMachine_polytime height).time+
      steinerUnaryForestPriceFramesMachine_polytime.time.comp B+
      (steinerUnaryForestPriceRowsMachine_polytime height).time.comp (B^2+B)+Polynomial.C 1
  outputsFun graph := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestPriceInputTime_eval,
      forestWeightsRowsTime_eval,forestWeightsFrameTime_eval,steinerUnaryForestWeightsTime,
      steinerUnaryForestPriceInputSizeBound] using steinerUnaryForestWeightsMachine_run height graph.2

/-- The indexed copied weights associate every ordered pair with its original forest price or absence. -/
noncomputable def steinerForestOrderedCopiedWeights {n : ℕ} (G : Arcs (Fin n)) (height : ℕ) :
    List ((Fin (steinerForestNetworkSize n height) × Fin (steinerForestNetworkSize n height)) × Option ℕ) :=
  let labels := steinerForestNetworkIndex n height
  (steinerAllArcQueries (steinerForestNetworkSize n height)).map fun ranks =>
    let arc := (labels.symm ranks.1,labels.symm ranks.2)
    (ranks, if arc ∈ (heightForest G height).map (forestNetworkCopy.prodMap forestNetworkCopy)
      then some (forestNetworkWeight G arc) else none)

/-- Encode the price column, keeping one outer boundary for each complete classified result. -/
def encodeSteinerUnaryForestWeightValues (weights : List (Option ℕ)) : List ForestWeightsSymbol :=
  weights.flatMap fun weight =>
    (encodeSteinerUnaryMetricPriceResult weight).map (fun symbol => Sum.inr (Sum.inr (Sum.inr symbol)))++[Sum.inl ()]

/-- The price values produced by the native phases are the exact indexed forest weights. -/
theorem steinerUnaryForestWeightsAnswer_eq {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    steinerUnaryForestPriceRowsAnswer (steinerUnaryForestPriceRowsForGraph height graph) =
      encodeSteinerUnaryForestWeightValues ((steinerForestOrderedCopiedWeights graph.toFinset height).map Prod.snd) := by
  rw [steinerUnaryForestPriceRowsAnswer_graph]
  simp only [encodeSteinerUnaryForestWeightValues,steinerForestOrderedCopiedWeights,List.flatMap_map]

/-- The complete native run returns the exact classified weights in the same order as the indexed pairs. -/
noncomputable def steinerUnaryForestWeightsMachine_run_weight {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceInput height graph
    TM2OutputsInTime steinerUnaryForestWeightsMachine raw
      (some (encodeSteinerUnaryForestWeightValues ((steinerForestOrderedCopiedWeights graph.toFinset height).map Prod.snd)))
      (steinerUnaryForestWeightsTime height raw.length) := by
  have run := steinerUnaryForestWeightsMachine_run height graph
  rw [steinerUnaryForestWeightsAnswer_eq] at run
  exact run

end OnlineReachabilityPreservers
