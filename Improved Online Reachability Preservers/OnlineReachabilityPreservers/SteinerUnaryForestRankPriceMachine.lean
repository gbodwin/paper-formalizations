import OnlineReachabilityPreservers.SteinerUnaryForestDecodedPriceMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankPairMachine

/-! Compute a copied forest arc price from one original graph and two canonical rank words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RankPriceSymbol := SteinerForestArcPriceSymbol
private def rankPriceSeparator : RankPriceSymbol := Sum.inl false

private def rankPriceRanks (input : SteinerForestDecodedPriceInput) : ℕ × ℕ × ℕ :=
  (input.vertices,input.left.val,input.right.val)

/-- The input contains one graph frame and the two original rank words. -/
def encodeSteinerUnaryForestRankPrice (input : SteinerForestDecodedPriceInput) : List SteinerForestArcPriceSymbol :=
  encodeSteinerUnaryForestPriceGraph input++rankPriceSeparator::
    ((encodeSteinerUnaryForestRankPair input.height (rankPriceRanks input)).map embedSteinerUnaryForestRankSymbol)

private abbrev RankPricePair := steinerUnaryForestRankPairMachine
private abbrev RankPriceLookup := steinerUnaryForestDecodedPriceMachine
private instance : Fintype RankPricePair.Λ := RankPricePair.ΛFin
private instance : Fintype RankPricePair.σ := RankPricePair.σFin
private instance : Fintype RankPriceLookup.Λ := RankPriceLookup.ΛFin
private instance : Fintype RankPriceLookup.σ := RankPriceLookup.σFin

private inductive RankPriceLabel where
  | readGraph | ranks (label : RankPricePair.Λ) | attachGraph | price (label : RankPriceLookup.Λ) | finish
  deriving Fintype

private abbrev RankPriceRegister := Option RankPriceSymbol × RankPricePair.σ × RankPriceLookup.σ
private abbrev RankPriceTapes := Fin 31 → List RankPriceSymbol
private abbrev RankPriceCode :=
  StackMachineTag.Program (Fin 31) RankPriceSymbol RankPriceLabel RankPriceRegister

private def rankPriceRecord (symbol : Option RankPriceSymbol) : RankPriceRegister :=
  (symbol,RankPricePair.initialState,RankPriceLookup.initialState)

private def rankPriceInitial : RankPriceRegister := rankPriceRecord none

private def rankPriceInputSwap : Fin 31 ≃ Fin 31 := Equiv.swap 22 29
private def rankPriceOutputSwap : Fin 31 ≃ Fin 31 := Equiv.swap 21 27

private def rankPricePairSlots : Fin 25 ↪ Fin 31 where
  toFun slot := rankPriceInputSwap (rankPriceOutputSwap (slot.castLE (by decide)))
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ)
    (rankPriceOutputSwap.injective (rankPriceInputSwap.injective same)))

private def rankPriceLookupSlots : Fin 29 ↪ Fin 31 where
  toFun slot := slot.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) same)

private def rankPricePairTag :
    StackMachineTag SteinerForestArcHeaderSymbol RankPriceSymbol RankPricePair.Λ RankPriceLabel
      RankPricePair.σ RankPriceRegister where
  writeSymbol := embedSteinerUnaryForestRankSymbol
  readSymbol := readSteinerUnaryForestRankSymbol
  writeLabel := .ranks
  writeRegister register := (none,register,RankPriceLookup.initialState)
  readRegister register := register.2.1
  read_written_symbol := read_embedSteinerUnaryForestRankSymbol
  read_written_register _ := rfl

private def rankPriceLookupTag :
    StackMachineTag RankPriceSymbol RankPriceSymbol RankPriceLookup.Λ RankPriceLabel RankPriceLookup.σ RankPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .price
  writeRegister register := (none,RankPricePair.initialState,register)
  readRegister register := register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rankPriceReadGraph : StackPrefixMove (Fin 31) RankPriceSymbol RankPriceLabel RankPriceRegister where
  source := 29
  destination := 30
  apart := by decide
  delimiter := some rankPriceSeparator
  insert := []
  again := .readGraph
  after := some (.ranks RankPricePair.main)
  initial := rankPriceInitial
  record := rankPriceRecord
  read := Prod.fst
  read_record _ := rfl

private def rankPriceAttachGraph : StackPrefixMove (Fin 31) RankPriceSymbol RankPriceLabel RankPriceRegister where
  source := 30
  destination := 27
  apart := by decide
  delimiter := none
  insert := []
  again := .attachGraph
  after := some (.price RankPriceLookup.main)
  initial := rankPriceInitial
  record := rankPriceRecord
  read := Prod.fst
  read_record _ := rfl

private def rankPriceProgram : RankPriceLabel → RankPriceCode
  | .readGraph => rankPriceReadGraph.code
  | .ranks label => StackIndexEmbedding.statement rankPricePairSlots
      (rankPricePairTag.returningStatement .attachGraph (RankPricePair.m label))
  | .attachGraph => rankPriceAttachGraph.code
  | .price label => StackIndexEmbedding.statement rankPriceLookupSlots
      (rankPriceLookupTag.returningStatement .finish (RankPriceLookup.m label))
  | .finish => load (fun _ => rankPriceInitial) halt

/-- Decode both original indices, restore the original graph before them, and price the typed arc. -/
abbrev steinerUnaryForestRankPriceMachine : FinTM2 where
  K := Fin 31
  k₀ := 29
  k₁ := 22
  Γ _ := RankPriceSymbol
  Λ := RankPriceLabel
  σ := RankPriceRegister
  m := rankPriceProgram
  main := .readGraph
  initialState := rankPriceInitial

private def rankPriceArchive (graph : List RankPriceSymbol) : RankPriceTapes :=
  Function.update (fun _ => []) 30 graph

private def rankPriceTapes (slot : Fin 31) (word graph : List RankPriceSymbol) : RankPriceTapes :=
  Function.update (rankPriceArchive graph) slot word

private def rankPriceCfg (label : Option RankPriceLabel) (slot : Fin 31) (word graph : List RankPriceSymbol) :
    steinerUnaryForestRankPriceMachine.Cfg :=
  ⟨label,rankPriceInitial,rankPriceTapes slot word graph⟩

private abbrev RankPriceRun (a b : steinerUnaryForestRankPriceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestRankPriceMachine.step a (some b) time

private def rankPriceThen {a b c : steinerUnaryForestRankPriceMachine.Cfg} {x y : ℕ}
    (first : RankPriceRun a b x) (next : RankPriceRun b c y) : RankPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def rankPriceWithin {a b : steinerUnaryForestRankPriceMachine.Cfg} {x y : ℕ}
    (run : RankPriceRun a b x) (fits : x ≤ y) : RankPriceRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem rankPriceInit (word : List RankPriceSymbol) :
    initList steinerUnaryForestRankPriceMachine word = rankPriceCfg (some .readGraph) 29 word [] := by
  apply congrArg (fun tapes : RankPriceTapes =>
    (⟨some .readGraph,rankPriceInitial,tapes⟩ : steinerUnaryForestRankPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem rankPriceDone (word : List RankPriceSymbol) :
    haltList steinerUnaryForestRankPriceMachine word = rankPriceCfg none 22 word [] := by
  apply congrArg (fun tapes : RankPriceTapes => (⟨none,rankPriceInitial,tapes⟩ : steinerUnaryForestRankPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def rankPriceInputRanks (input : SteinerForestDecodedPriceInput) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestRankPair input.height (rankPriceRanks input)

private def rankPriceDecodedRanks (input : SteinerForestDecodedPriceInput) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestArcHeader
    (steinerForestRankFields input.vertices input.height input.left.val,
      steinerForestRankFields input.vertices input.height input.right.val)

private def rankPriceReadRun (input : SteinerForestDecodedPriceInput) :
    let graph := encodeSteinerUnaryForestPriceGraph input
    let ranks := (rankPriceInputRanks input).map embedSteinerUnaryForestRankSymbol
    RankPriceRun (rankPriceCfg (some .readGraph) 29 (encodeSteinerUnaryForestRankPrice input) [])
      (rankPriceCfg (some (.ranks RankPricePair.main)) 29 ranks graph.reverse) (graph.length+1) := by
  let graph := encodeSteinerUnaryForestPriceGraph input
  let ranks := (rankPriceInputRanks input).map embedSteinerUnaryForestRankSymbol
  let raw := rankPriceTapes 29 (encodeSteinerUnaryForestRankPrice input) []
  let stored := rankPriceTapes 29 ranks graph.reverse
  have allowed (symbol : RankPriceSymbol) (present : symbol ∈ graph) :
      rankPriceReadGraph.accept (some symbol) = true := by
    have different := encodeSteinerUnaryForestPriceGraph_ne_flag input present false
    simp [rankPriceReadGraph,StackPrefixMove.accept,rankPriceSeparator,different]
  have run := rankPriceReadGraph.run (host := rankPriceProgram) rfl graph (rankPriceSeparator::ranks) raw rfl allowed rfl
  have tapes : rankPriceReadGraph.afterTapes graph (rankPriceSeparator::ranks) raw = stored := by
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  rw [tapes] at run
  exact run

private def rankPriceAttachRun (input : SteinerForestDecodedPriceInput) :
    let graph := encodeSteinerUnaryForestPriceGraph input
    let ranks := (rankPriceDecodedRanks input).map embedSteinerUnaryForestRankSymbol
    RankPriceRun (rankPriceCfg (some .attachGraph) 27 ranks graph.reverse)
      (rankPriceCfg (some (.price RankPriceLookup.main)) 27 (encodeSteinerUnaryForestDecodedPrice input) [])
      (graph.length+1) := by
  let graph := encodeSteinerUnaryForestPriceGraph input
  let ranks := (rankPriceDecodedRanks input).map embedSteinerUnaryForestRankSymbol
  let first := rankPriceTapes 27 ranks graph.reverse
  let last := rankPriceTapes 27 (encodeSteinerUnaryForestDecodedPrice input) []
  have move := rankPriceAttachGraph.runAll (host := rankPriceProgram) rfl graph.reverse first rfl rfl
  have place : rankPriceAttachGraph.afterTapes graph.reverse [] first = last := by
    funext i
    fin_cases i <;> first | rfl | exact congrArg (·++ranks) (List.reverse_reverse _)
  rw [place,List.length_reverse] at move
  exact move

private def rankPriceFinish (word : List RankPriceSymbol) :
    RankPriceRun (rankPriceCfg (some .finish) 22 word []) (rankPriceCfg none 22 word []) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def rankPriceRunPair (input : SteinerForestDecodedPriceInput) :
    let raw := rankPriceInputRanks input
    let result := rankPriceDecodedRanks input
    let graph := (encodeSteinerUnaryForestPriceGraph input).reverse
    RankPriceRun
      (rankPriceCfg (some (.ranks RankPricePair.main)) 29 (raw.map embedSteinerUnaryForestRankSymbol) graph)
      (rankPriceCfg (some .attachGraph) 27 (result.map embedSteinerUnaryForestRankSymbol) graph)
      (steinerUnaryForestRankPairTime input.height raw.length) := by
  let raw := rankPriceInputRanks input
  let result := rankPriceDecodedRanks input
  let graph := (encodeSteinerUnaryForestPriceGraph input).reverse
  let extra := rankPriceArchive graph
  have vacant (i : Fin 25) : extra (rankPricePairSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton rankPricePairSlots rankPricePairTag .attachGraph
    extra vacant (initList RankPricePair raw) 22 raw (.ranks RankPricePair.main)
    rankPriceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton rankPricePairSlots rankPricePairTag .attachGraph
    extra vacant (haltList RankPricePair result) 21 result .attachGraph rankPriceInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime RankPricePair raw (some result) (steinerUnaryForestRankPairTime input.height raw.length) :=
    steinerUnaryForestRankPairMachine_run_index input.left input.right
  have run := StackIndexEmbedding.mountedReturn_run rankPricePairSlots rankPricePairTag .attachGraph extra
    (base := RankPricePair.m) (host := rankPriceProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private noncomputable def rankPriceRunLookup (input : SteinerForestDecodedPriceInput) :
    let raw := encodeSteinerUnaryForestDecodedPrice input
    let result := steinerUnaryForestDecodedPriceAnswer input
    RankPriceRun (rankPriceCfg (some (.price RankPriceLookup.main)) 27 raw [])
      (rankPriceCfg (some .finish) 22 result []) (steinerUnaryForestDecodedPriceTime raw.length) := by
  let raw := encodeSteinerUnaryForestDecodedPrice input
  let result := steinerUnaryForestDecodedPriceAnswer input
  let extra := rankPriceArchive []
  have vacant (i : Fin 29) : extra (rankPriceLookupSlots i) = [] := by
    have apart : rankPriceLookupSlots i ≠ 30 := by
      intro equal
      have impossible : i.val = 30 := congrArg (Fin.val : Fin 31 → ℕ) equal
      omega
    exact Function.update_of_ne apart _ _
  have first := StackIndexEmbedding.mountedReturn_singleton rankPriceLookupSlots rankPriceLookupTag .finish extra
    vacant rfl (initList RankPriceLookup raw) 27 raw (.price RankPriceLookup.main) rankPriceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton rankPriceLookupSlots rankPriceLookupTag .finish extra
    vacant rfl (haltList RankPriceLookup result) 22 result .finish rankPriceInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime RankPriceLookup raw (some result) (steinerUnaryForestDecodedPriceTime raw.length) :=
    steinerUnaryForestDecodedPriceMachine_run input
  have run := StackIndexEmbedding.mountedReturn_run rankPriceLookupSlots rankPriceLookupTag .finish extra
    (base := RankPriceLookup.m) (host := rankPriceProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private theorem rankPriceInputLength (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestRankPrice input).length =
      (encodeSteinerUnaryForestPriceGraph input).length+(rankPriceInputRanks input).length+1 := by
  simp only [encodeSteinerUnaryForestRankPrice,rankPriceInputRanks,List.length_append,List.length_cons,List.length_map]
  omega

/-- At a fixed height the graph and canonical rank frame has polynomial size in the original graph. -/
theorem encodeSteinerUnaryForestRankPrice_length_le (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestRankPrice input).length ≤
      input.vertices+(encodeSteinerUnaryGraphHopCodes input.graph).length+
        2*(input.vertices+input.height+6*input.vertices*(input.vertices+1)^input.height+2)+5 := by
  rw [rankPriceInputLength,encodeSteinerUnaryForestPriceGraph_length]
  have ranks : (rankPriceInputRanks input).length ≤
      2*(input.vertices+input.height+6*input.vertices*(input.vertices+1)^input.height+2)+1 :=
    encodeSteinerUnaryForestRankPair_index_length_le input.left input.right
  omega

private theorem rankPriceDecodedLength (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestDecodedPrice input).length ≤ (encodeSteinerUnaryForestRankPrice input).length+1 := by
  have ranks := steinerUnaryForestRankPairAnswer_length_le input.height (rankPriceRanks input)
  change (steinerUnaryForestRankPairAnswer input.height (input.vertices,input.left.val,input.right.val)).length ≤
    (rankPriceInputRanks input).length+2 at ranks
  rw [steinerUnaryForestRankPairAnswer_index input.left input.right] at ranks
  change (rankPriceDecodedRanks input).length ≤ _ at ranks
  rw [encodeSteinerUnaryForestDecodedPrice_eq,rankPriceInputLength,List.length_append,List.length_map]
  change (encodeSteinerUnaryForestPriceGraph input).length+(rankPriceDecodedRanks input).length ≤ _
  omega

/-- Restore the shared graph around the pair decode and then use the exact native pricing clock. -/
def steinerUnaryForestRankPriceTime (height X : ℕ) : ℕ :=
  2*X+3+steinerUnaryForestRankPairTime height X+steinerUnaryForestDecodedPriceTime (X+1)

/-- A single native run prices every typed candidate from the original graph and its two canonical indices. -/
noncomputable def steinerUnaryForestRankPriceMachine_run (input : SteinerForestDecodedPriceInput) :
    let word := encodeSteinerUnaryForestRankPrice input
    TM2OutputsInTime steinerUnaryForestRankPriceMachine word (some (steinerUnaryForestDecodedPriceAnswer input))
      (steinerUnaryForestRankPriceTime input.height word.length) := by
  let word := encodeSteinerUnaryForestRankPrice input
  let X := word.length
  let graph := encodeSteinerUnaryForestPriceGraph input
  let ranks := rankPriceInputRanks input
  let priced := encodeSteinerUnaryForestDecodedPrice input
  have original : X = graph.length+ranks.length+1 := rankPriceInputLength input
  have read := rankPriceReadRun input
  have decode := rankPriceRunPair input
  have join := rankPriceAttachRun input
  have solve := rankPriceRunLookup input
  have finish := rankPriceFinish (steinerUnaryForestDecodedPriceAnswer input)
  have stages := rankPriceThen (rankPriceThen (rankPriceThen (rankPriceThen read decode) join) solve) finish
  have decodeTime := steinerUnaryForestRankPairTime_mono input.height (show ranks.length ≤ X by omega)
  have priceTime := steinerUnaryForestDecodedPriceTime_mono (rankPriceDecodedLength input)
  change RankPriceRun (initList _ word) (haltList _ _) (steinerUnaryForestRankPriceTime input.height X)
  rw [rankPriceInit,rankPriceDone]
  apply rankPriceWithin stages
  change graph.length+1+steinerUnaryForestRankPairTime input.height ranks.length+
    (graph.length+1)+steinerUnaryForestDecodedPriceTime priced.length+1 ≤ _
  change steinerUnaryForestDecodedPriceTime priced.length ≤ steinerUnaryForestDecodedPriceTime (X+1) at priceTime
  unfold steinerUnaryForestRankPriceTime
  omega

/-- The native result is the exact copied forest weight, including zero and absence. -/
noncomputable def steinerUnaryForestRankPriceMachine_run_weight (input : SteinerForestDecodedPriceInput) :
    let arc := ((steinerForestNetworkIndex input.vertices input.height).symm input.left,
      (steinerForestNetworkIndex input.vertices input.height).symm input.right)
    let weight := if arc ∈ (heightForest input.graph.toFinset input.height).map (forestNetworkCopy.prodMap forestNetworkCopy)
      then some (forestNetworkWeight input.graph.toFinset arc) else none
    let word := encodeSteinerUnaryForestRankPrice input
    TM2OutputsInTime steinerUnaryForestRankPriceMachine word
      (some ((encodeSteinerUnaryMetricPriceResult weight).map (fun symbol => Sum.inr (Sum.inr symbol))))
      (steinerUnaryForestRankPriceTime input.height word.length) := by
  have run := steinerUnaryForestRankPriceMachine_run input
  rw [steinerUnaryForestDecodedPriceAnswer_weight input] at run
  exact run

/-- At every fixed forest height the graph-to-candidate computation has a uniform polynomial. -/
noncomputable def steinerUnaryForestRankPriceMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (fun input : {source : SteinerForestDecodedPriceInput // source.height = height} =>
      encodeSteinerUnaryForestRankPrice input.val) id (fun input => steinerUnaryForestDecodedPriceAnswer input.val) where
  tm := steinerUnaryForestRankPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    Polynomial.C 2*X+Polynomial.C 3+(steinerUnaryForestRankPairMachine_polytime height).time+
      steinerUnaryForestDecodedPriceMachine_polytime.time.comp (X+Polynomial.C 1)
  outputsFun input := by
    have run := steinerUnaryForestRankPriceMachine_run input.val
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestRankPairTime_eval,steinerUnaryForestDecodedPriceTime_eval,
      steinerUnaryForestRankPriceTime,input.property] using run

end OnlineReachabilityPreservers
