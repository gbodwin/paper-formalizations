import OnlineReachabilityPreservers.SteinerUnaryForestPriceFramesMachine

/-! Generate the shared price input from the original graph and its dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriceInputSymbol := SteinerForestPriceFramesSymbol
private def priceInputBoundary : PriceInputSymbol := .inl ()
private def priceInputRankMark : PriceInputSymbol := steinerForestPriceFramesRowSymbol (some false)
private def priceInputRankTally : PriceInputSymbol := steinerForestPriceFramesRowSymbol (some true)
private def priceInputGraphMark : PriceInputSymbol := .inr (.inl false)
private def priceInputPairMark : PriceInputSymbol := .inr (embedSteinerUnaryForestRankSymbol (.inl ()))
private def priceInputUnary (value : ℕ) : List PriceInputSymbol := List.replicate value priceInputRankTally
private def priceInputGraph {n : ℕ} (graph : List (Fin n × Fin n)) : List PriceInputSymbol :=
  (encodeSteinerUnaryForestPriceGraphShared graph).map Sum.inr
private def priceInputDimensions (vertices height : ℕ) : List PriceInputSymbol :=
  priceInputUnary vertices++priceInputRankMark::(priceInputUnary height++[priceInputRankMark])

/-- The input carries the original dimensions and one graph word. -/
def encodeSteinerUnaryForestPriceInput {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) : List PriceInputSymbol :=
  (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceFramesRowSymbol++
    priceInputBoundary::priceInputGraph graph

private theorem priceInputCardShape (height n : ℕ) :
    (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceFramesRowSymbol =
      priceInputUnary height++priceInputRankMark::priceInputUnary n := by
  change (((List.replicate height true++false::List.replicate n true).map some).map steinerForestPriceFramesRowSymbol) = _
  simp only [List.map_append,List.map_cons,List.map_replicate,priceInputUnary,priceInputRankMark,priceInputRankTally]

private theorem priceInputRankDimensions (vertices height : ℕ) :
    (encodeSteinerUnaryForestVertexInput height vertices 0).map steinerForestPriceFramesRowSymbol =
      priceInputDimensions vertices height := by
  change (List.replicate vertices (some true)++some false::(List.replicate height (some true)++[some false])).map
    steinerForestPriceFramesRowSymbol = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.map_nil,priceInputDimensions,priceInputUnary,
    priceInputRankMark,priceInputRankTally]

private theorem priceInputPreparedShape {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let dims := priceInputDimensions n height
    let rows := (steinerUnaryForestPairEnumerationAnswer height n).map steinerForestPriceFramesRowSymbol
    encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph) =
      priceInputGraph graph++priceInputGraphMark::(dims++priceInputBoundary::
        priceInputPairMark::(dims++priceInputBoundary::rows)) := by
  have dimensions : ((encodeSteinerUnaryForestVertexInput height n 0).map
      (fun symbol => embedSteinerUnaryForestRankSymbol (.inr symbol))).map
      (Sum.inr : SteinerForestArcPriceSymbol → PriceInputSymbol) = priceInputDimensions n height := by
    rw [List.map_map]
    exact priceInputRankDimensions n height
  rw [encodeSteinerUnaryForestPriceFramesForGraph_eq]
  simp only [steinerUnaryForestPriceSharedPrefixes,List.map_append,List.map_cons,List.cons_append]
  erw [dimensions]
  simp only [priceInputGraph,priceInputGraphMark,priceInputPairMark,priceInputBoundary,List.append_assoc,List.cons_append]

private abbrev PriceInputEnum := steinerUnaryForestPairEnumerationMachine
private instance : Fintype PriceInputEnum.Λ := PriceInputEnum.ΛFin
private instance : Fintype PriceInputEnum.σ := PriceInputEnum.σFin

private inductive PriceInputLabel where
  | height | vertices | copyVertices | keepVertices | countMark | copyHeight | keepHeight
  | enumerate (state : PriceInputEnum.Λ) | dimensionsStart | dimensionsHeight | dimensionsVertices
  | graph | copyDimensions | keepDimensions | separators | lastDimensions | attach
  deriving Fintype

private abbrev PriceInputRegister := Option PriceInputSymbol × PriceInputEnum.σ
private abbrev PriceInputTapes := Fin 16 → List PriceInputSymbol
private abbrev PriceInputCode := StackMachineTag.Program (Fin 16) PriceInputSymbol PriceInputLabel PriceInputRegister

private def priceInputInitial : PriceInputRegister := (none,PriceInputEnum.initialState)
private def priceInputSlots : Fin 11 ↪ Fin 16 := Fin.castLEEmb (by decide)

private def priceInputReadSymbol : PriceInputSymbol → Option (Option Bool)
  | .inl _ => none
  | .inr symbol => (readSteinerUnaryForestRankSymbol symbol).bind Sum.getRight?

private def priceInputTag : StackMachineTag (Option Bool) PriceInputSymbol PriceInputEnum.Λ PriceInputLabel
    PriceInputEnum.σ PriceInputRegister where
  writeSymbol := steinerForestPriceFramesRowSymbol
  readSymbol := priceInputReadSymbol
  writeLabel := .enumerate
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priceInputMove (source destination : Fin 16) (apart : source ≠ destination)
    (delimiter : Option PriceInputSymbol) (insert : List PriceInputSymbol)
    (again : PriceInputLabel) (after : Option PriceInputLabel) :
    StackPrefixMove (Fin 16) PriceInputSymbol PriceInputLabel PriceInputRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := priceInputInitial
  record := fun symbol => (symbol,PriceInputEnum.initialState)
  read := Prod.fst
  read_record _ := rfl

private def priceInputReadHeight := priceInputMove 11 12 (by decide) (some priceInputRankMark) [] .height (some .vertices)
private def priceInputReadVertices := priceInputMove 11 13 (by decide) (some priceInputBoundary) [] .vertices (some .copyVertices)
private def priceInputDimensionHeight := priceInputMove 12 15 (by decide) none [priceInputRankMark]
  .dimensionsHeight (some .dimensionsVertices)
private def priceInputDimensionVertices := priceInputMove 13 15 (by decide) none [] .dimensionsVertices (some .graph)
private def priceInputMoveGraph := priceInputMove 11 12 (by decide) none [priceInputGraphMark] .graph (some .copyDimensions)
private def priceInputLastDimensions := priceInputMove 15 12 (by decide) none [priceInputBoundary]
  .lastDimensions (some .attach)
private def priceInputAttach := priceInputMove 12 4 (by decide) none [] .attach none

private def priceInputCopy (source destination : Fin 16) (apart : source ≠ destination) (sourceScratch : source ≠ 14)
    (scratchDestination : (14 : Fin 16) ≠ destination) (scan restore after : PriceInputLabel) :
    StackWordCopy (Fin 16) PriceInputSymbol PriceInputLabel PriceInputRegister where
  source := source
  scratch := 14
  destination := destination
  source_scratch := sourceScratch
  source_destination := apart
  scratch_destination := scratchDestination
  scan := scan
  restore := restore
  after := some after
  initial := priceInputInitial
  record := fun symbol => (symbol,PriceInputEnum.initialState)
  read := Prod.fst
  read_record _ := rfl

private def priceInputCopyVertices := priceInputCopy 13 8 (by decide) (by decide) (by decide)
  .copyVertices .keepVertices .countMark
private def priceInputCopyHeight := priceInputCopy 12 8 (by decide) (by decide) (by decide)
  .copyHeight .keepHeight (.enumerate PriceInputEnum.main)
private def priceInputCopyDimensions := priceInputCopy 15 12 (by decide) (by decide) (by decide)
  .copyDimensions .keepDimensions .separators

private def priceInputGoto (state : PriceInputLabel) : PriceInputCode :=
  load (fun _ => priceInputInitial) (goto fun _ => state)

private def priceInputProgram : PriceInputLabel → PriceInputCode
  | .height => priceInputReadHeight.code
  | .vertices => priceInputReadVertices.code
  | .copyVertices => priceInputCopyVertices.scanCode
  | .keepVertices => priceInputCopyVertices.restorePart.code
  | .countMark => push 8 (fun _ => priceInputRankMark) (priceInputGoto .copyHeight)
  | .copyHeight => priceInputCopyHeight.scanCode
  | .keepHeight => priceInputCopyHeight.restorePart.code
  | .enumerate state => StackIndexEmbedding.statement priceInputSlots
      (priceInputTag.returningStatement .dimensionsStart (PriceInputEnum.m state))
  | .dimensionsStart => push 15 (fun _ => priceInputRankMark) (priceInputGoto .dimensionsHeight)
  | .dimensionsHeight => priceInputDimensionHeight.code
  | .dimensionsVertices => priceInputDimensionVertices.code
  | .graph => priceInputMoveGraph.code
  | .copyDimensions => priceInputCopyDimensions.scanCode
  | .keepDimensions => priceInputCopyDimensions.restorePart.code
  | .separators => push 12 (fun _ => priceInputBoundary) <|
    push 12 (fun _ => priceInputPairMark) (priceInputGoto .lastDimensions)
  | .lastDimensions => priceInputLastDimensions.code
  | .attach => priceInputAttach.code

/-- Generate and attach the reusable prefixes directly to the native enumeration's rank rows. -/
abbrev steinerUnaryForestPriceInputMachine : FinTM2 where
  K := Fin 16
  k₀ := 11
  k₁ := 4
  Γ _ := PriceInputSymbol
  Λ := PriceInputLabel
  σ := PriceInputRegister
  m := priceInputProgram
  main := .height
  initialState := priceInputInitial

private structure PriceInputWords where
  raw : List PriceInputSymbol := []
  tallHeight : List PriceInputSymbol := []
  tallVertices : List PriceInputSymbol := []
  dimensions : List PriceInputSymbol := []
  card : List PriceInputSymbol := []
  rows : List PriceInputSymbol := []

private def priceInputTapes (words : PriceInputWords) : PriceInputTapes :=
  ![[],[],[],[],words.rows,[],[],[],words.card,[],[],words.raw,words.tallHeight,words.tallVertices,[],words.dimensions]

private def priceInputCfg (state : Option PriceInputLabel) (words : PriceInputWords) : steinerUnaryForestPriceInputMachine.Cfg :=
  ⟨state,priceInputInitial,priceInputTapes words⟩

private abbrev PriceInputRun (first last : steinerUnaryForestPriceInputMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPriceInputMachine.step first (some last) clock

private def priceInputOne {a b : steinerUnaryForestPriceInputMachine.Cfg}
    (step : steinerUnaryForestPriceInputMachine.step a = some b) : PriceInputRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def priceInputThen {a b c : steinerUnaryForestPriceInputMachine.Cfg} {x y : ℕ}
    (first : PriceInputRun a b x) (next : PriceInputRun b c y) : PriceInputRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem priceInputInit (word : List PriceInputSymbol) :
    initList steinerUnaryForestPriceInputMachine word = priceInputCfg (some .height) {raw := word} := by
  apply congrArg (fun stk : PriceInputTapes =>
    (⟨some .height,priceInputInitial,stk⟩ : steinerUnaryForestPriceInputMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem priceInputHalt (word : List PriceInputSymbol) :
    haltList steinerUnaryForestPriceInputMachine word = priceInputCfg none {rows := word} := by
  apply congrArg (fun stk : PriceInputTapes => (⟨none,priceInputInitial,stk⟩ : steinerUnaryForestPriceInputMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem priceInputUnary_reverse (count : ℕ) : (priceInputUnary count).reverse = priceInputUnary count :=
  List.reverse_replicate

private theorem priceInputUnary_length (count : ℕ) : (priceInputUnary count).length = count := by
  exact List.length_replicate

private def priceInputSplit (height n : ℕ) (graph : List PriceInputSymbol) :
    PriceInputRun (priceInputCfg (some .height) {raw := priceInputUnary height++priceInputRankMark::
        (priceInputUnary n++priceInputBoundary::graph)})
      (priceInputCfg (some .copyVertices) {raw := graph,tallHeight := priceInputUnary height,tallVertices := priceInputUnary n})
      (height+n+2) := by
  let H := priceInputUnary height
  let N := priceInputUnary n
  let rest := N++priceInputBoundary::graph
  let initial : PriceInputWords := {raw := H++priceInputRankMark::rest}
  let middle : PriceInputWords := {raw := rest,tallHeight := H}
  let ready : PriceInputWords := {raw := graph,tallHeight := H,tallVertices := N}
  have first := priceInputReadHeight.runUnary (host := priceInputProgram) rfl priceInputRankTally height
    (priceInputRankMark::rest) (priceInputTapes initial) rfl rfl rfl
  have splitHeight : priceInputReadHeight.afterTapes H (priceInputRankMark::rest) (priceInputTapes initial) =
      priceInputTapes middle := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputReadHeight,priceInputMove,initial,middle,priceInputTapes,H,
      priceInputUnary_reverse]
  change PriceInputRun (priceInputCfg (some .height) initial)
    ⟨some .vertices,priceInputInitial,priceInputReadHeight.afterTapes H (priceInputRankMark::rest) (priceInputTapes initial)⟩
    (height+1) at first
  rw [splitHeight] at first
  have second := priceInputReadVertices.runUnary (host := priceInputProgram) rfl priceInputRankTally n
    (priceInputBoundary::graph) (priceInputTapes middle) rfl rfl rfl
  have splitVertices : priceInputReadVertices.afterTapes N (priceInputBoundary::graph) (priceInputTapes middle) =
      priceInputTapes ready := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputReadVertices,priceInputMove,middle,ready,priceInputTapes,N,
      priceInputUnary_reverse]
  change PriceInputRun (priceInputCfg (some .vertices) middle)
    ⟨some .copyVertices,priceInputInitial,priceInputReadVertices.afterTapes N (priceInputBoundary::graph) (priceInputTapes middle)⟩
    (n+1) at second
  rw [splitVertices] at second
  have result := priceInputThen first second
  change PriceInputRun (priceInputCfg (some .height) initial) (priceInputCfg (some .copyVertices) ready) (height+1+(n+1)) at result
  simpa only [initial,rest,H,N,ready,show height+1+(n+1) = height+n+2 by omega] using result

private def priceInputEnumPrepare (height n : ℕ) (graph : List PriceInputSymbol) :
    let words : PriceInputWords := {raw := graph,tallHeight := priceInputUnary height,tallVertices := priceInputUnary n}
    PriceInputRun (priceInputCfg (some .copyVertices) words)
      (priceInputCfg (some (.enumerate PriceInputEnum.main))
        {words with card := (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceFramesRowSymbol})
      (2*(height+n)+5) := by
  let H := priceInputUnary height
  let N := priceInputUnary n
  let words : PriceInputWords := {raw := graph,tallHeight := H,tallVertices := N}
  let copied : PriceInputWords := {words with card := N}
  let marked : PriceInputWords := {words with card := priceInputRankMark::N}
  let ready : PriceInputWords := {words with card := H++priceInputRankMark::N}
  have first := priceInputCopyVertices.run (host := priceInputProgram) rfl rfl N (priceInputTapes words) rfl rfl
  have tapesFirst : Function.update (priceInputTapes words) 8 (N.reverse++[]) = priceInputTapes copied := by
    rw [List.append_nil,priceInputUnary_reverse]
    funext slot
    fin_cases slot <;> rfl
  change PriceInputRun (priceInputCfg (some .copyVertices) words)
    ⟨some .countMark,priceInputInitial,Function.update (priceInputTapes words) 8 (N.reverse++[])⟩ (2*N.length+2) at first
  rw [tapesFirst] at first
  have mark : PriceInputRun (priceInputCfg (some .countMark) copied) (priceInputCfg (some .copyHeight) marked) 1 := by
    apply priceInputOne
    change some (⟨some .copyHeight,priceInputInitial,Function.update (priceInputTapes copied) 8 (priceInputRankMark::N)⟩ :
      steinerUnaryForestPriceInputMachine.Cfg) = some ⟨some .copyHeight,priceInputInitial,priceInputTapes marked⟩
    congr 2
    funext slot
    fin_cases slot <;> rfl
  have second := priceInputCopyHeight.run (host := priceInputProgram) rfl rfl H (priceInputTapes marked) rfl rfl
  have tapesSecond : Function.update (priceInputTapes marked) 8 (H.reverse++priceInputRankMark::N) = priceInputTapes ready := by
    rw [priceInputUnary_reverse]
    funext slot
    fin_cases slot <;> rfl
  change PriceInputRun (priceInputCfg (some .copyHeight) marked)
    ⟨some (.enumerate PriceInputEnum.main),priceInputInitial,
      Function.update (priceInputTapes marked) 8 (H.reverse++priceInputRankMark::N)⟩ (2*H.length+2) at second
  rw [tapesSecond] at second
  have both := priceInputThen (priceInputThen first mark) second
  change PriceInputRun (priceInputCfg (some .copyVertices) words)
    (priceInputCfg (some (.enumerate PriceInputEnum.main)) ready) (2*N.length+2+1+(2*H.length+2)) at both
  simpa only [priceInputCardShape,words,ready,H,N,priceInputUnary_length,
    show 2*n+2+1+(2*height+2) = 2*(height+n)+5 by omega] using both

private noncomputable def priceInputEnumRun (height n : ℕ) (graph : List PriceInputSymbol) :
    let words : PriceInputWords := {raw := graph,tallHeight := priceInputUnary height,tallVertices := priceInputUnary n}
    let card := encodeSteinerUnaryForestCardinality height n
    let output := steinerUnaryForestPairEnumerationAnswer height n
    PriceInputRun (priceInputCfg (some (.enumerate PriceInputEnum.main))
        {words with card := card.map steinerForestPriceFramesRowSymbol})
      (priceInputCfg (some .dimensionsStart) {words with rows := output.map steinerForestPriceFramesRowSymbol})
      (steinerUnaryForestPairEnumerationTime height card.length) := by
  let words : PriceInputWords := {raw := graph,tallHeight := priceInputUnary height,tallVertices := priceInputUnary n}
  let card := encodeSteinerUnaryForestCardinality height n
  let output := steinerUnaryForestPairEnumerationAnswer height n
  let passive := priceInputTapes words
  have vacant (slot : Fin 11) : passive (priceInputSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton priceInputSlots priceInputTag .dimensionsStart passive
    vacant (initList PriceInputEnum card) 8 card (.enumerate PriceInputEnum.main) priceInputInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton priceInputSlots priceInputTag .dimensionsStart passive
    vacant (haltList PriceInputEnum output) 4 output .dimensionsStart priceInputInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run priceInputSlots priceInputTag .dimensionsStart passive
    (base := PriceInputEnum.m) (host := priceInputProgram) (fun _ => rfl)
    (steinerUnaryForestPairEnumerationMachine_run height n)
  have putCard : Function.update passive 8 (card.map steinerForestPriceFramesRowSymbol) =
      priceInputTapes {words with card := card.map steinerForestPriceFramesRowSymbol} := by
    funext slot
    fin_cases slot <;> rfl
  have putRows : Function.update passive 4 (output.map steinerForestPriceFramesRowSymbol) =
      priceInputTapes {words with rows := output.map steinerForestPriceFramesRowSymbol} := by
    funext slot
    fin_cases slot <;> rfl
  rw [first,last] at run
  change PriceInputRun ⟨some (.enumerate PriceInputEnum.main),priceInputInitial,
      Function.update passive 8 (card.map steinerForestPriceFramesRowSymbol)⟩
    ⟨some .dimensionsStart,priceInputInitial,Function.update passive 4 (output.map steinerForestPriceFramesRowSymbol)⟩ _ at run
  rw [putCard,putRows] at run
  exact run

private def priceInputBuildDimensions (height n : ℕ) (graph rows : List PriceInputSymbol) :
    PriceInputRun (priceInputCfg (some .dimensionsStart)
        {raw := graph,tallHeight := priceInputUnary height,tallVertices := priceInputUnary n,rows := rows})
      (priceInputCfg (some .graph) {raw := graph,dimensions := priceInputDimensions n height,rows := rows})
      (height+n+3) := by
  let H := priceInputUnary height
  let N := priceInputUnary n
  let base : PriceInputWords := {raw := graph,tallHeight := H,tallVertices := N,rows := rows}
  let seeded : PriceInputWords := {base with dimensions := [priceInputRankMark]}
  let cap : PriceInputWords := {seeded with tallHeight := [],dimensions := priceInputRankMark::(H++[priceInputRankMark])}
  let ready : PriceInputWords := {raw := graph,dimensions := priceInputDimensions n height,rows := rows}
  have seed : PriceInputRun (priceInputCfg (some .dimensionsStart) base)
      (priceInputCfg (some .dimensionsHeight) seeded) 1 := by
    apply priceInputOne
    change some (⟨some .dimensionsHeight,priceInputInitial,Function.update (priceInputTapes base) 15 [priceInputRankMark]⟩ :
      steinerUnaryForestPriceInputMachine.Cfg) = some ⟨some .dimensionsHeight,priceInputInitial,priceInputTapes seeded⟩
    congr 2
    funext slot
    fin_cases slot <;> rfl
  have heightRun := priceInputDimensionHeight.runAll (host := priceInputProgram) rfl H (priceInputTapes seeded) rfl rfl
  have heightTapes : priceInputDimensionHeight.afterTapes H [] (priceInputTapes seeded) = priceInputTapes cap := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputDimensionHeight,priceInputMove,seeded,cap,base,priceInputTapes,
      H,priceInputUnary_reverse]
  rw [heightTapes] at heightRun
  have verticesRun := priceInputDimensionVertices.runAll (host := priceInputProgram) rfl N (priceInputTapes cap) rfl rfl
  have verticesTapes : priceInputDimensionVertices.afterTapes N [] (priceInputTapes cap) = priceInputTapes ready := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputDimensionVertices,priceInputMove,cap,ready,seeded,base,
      priceInputTapes,priceInputDimensions,H,N,priceInputUnary_reverse]
  rw [verticesTapes] at verticesRun
  have both := priceInputThen (priceInputThen seed heightRun) verticesRun
  change PriceInputRun (priceInputCfg (some .dimensionsStart) base) (priceInputCfg (some .graph) ready)
    (1+(H.length+1)+(N.length+1)) at both
  simpa only [base,ready,H,N,priceInputUnary_length,show 1+(height+1)+(n+1) = height+n+3 by omega] using both

private def priceInputWritePrefixes (graph dimensions rows : List PriceInputSymbol) :
    PriceInputRun (priceInputCfg (some .graph) {raw := graph,dimensions := dimensions,rows := rows})
      (priceInputCfg none {rows := graph++priceInputGraphMark::(dimensions++priceInputBoundary::
          priceInputPairMark::(dimensions++priceInputBoundary::rows))})
      (2*graph.length+5*dimensions.length+10) := by
  let base : PriceInputWords := {raw := graph,dimensions := dimensions,rows := rows}
  let reversedGraph := priceInputGraphMark::graph.reverse
  let one : PriceInputWords := {tallHeight := reversedGraph,dimensions := dimensions,rows := rows}
  let throughFirst := dimensions.reverse++reversedGraph
  let two : PriceInputWords := {one with tallHeight := throughFirst}
  let throughMarks := priceInputPairMark::priceInputBoundary::throughFirst
  let three : PriceInputWords := {two with tallHeight := throughMarks}
  let reversedPrefix := priceInputBoundary::(dimensions.reverse++throughMarks)
  let four : PriceInputWords := {tallHeight := reversedPrefix,rows := rows}
  let out := graph++priceInputGraphMark::(dimensions++priceInputBoundary::priceInputPairMark::(dimensions++priceInputBoundary::rows))
  have graphRun := priceInputMoveGraph.runAll (host := priceInputProgram) rfl graph (priceInputTapes base) rfl rfl
  have graphTapes : priceInputMoveGraph.afterTapes graph [] (priceInputTapes base) = priceInputTapes one := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputMoveGraph,priceInputMove,priceInputTapes,base,one,reversedGraph]
  rw [graphTapes] at graphRun
  have first := priceInputCopyDimensions.run (host := priceInputProgram) rfl rfl dimensions (priceInputTapes one) rfl rfl
  have firstTapes : Function.update (priceInputTapes one) 12 throughFirst = priceInputTapes two := by
    funext slot
    fin_cases slot <;> rfl
  change PriceInputRun (priceInputCfg (some .copyDimensions) one)
    ⟨some .separators,priceInputInitial,Function.update (priceInputTapes one) 12 throughFirst⟩ (2*dimensions.length+2) at first
  rw [firstTapes] at first
  have mark : PriceInputRun (priceInputCfg (some .separators) two) (priceInputCfg (some .lastDimensions) three) 1 := by
    apply priceInputOne
    change some (⟨some .lastDimensions,priceInputInitial,
      Function.update (Function.update (priceInputTapes two) 12 (priceInputBoundary::throughFirst)) 12 throughMarks⟩ :
      steinerUnaryForestPriceInputMachine.Cfg) = some ⟨some .lastDimensions,priceInputInitial,priceInputTapes three⟩
    rw [Function.update_idem]
    apply congrArg (fun stk : PriceInputTapes =>
      some (⟨some .lastDimensions,priceInputInitial,stk⟩ : steinerUnaryForestPriceInputMachine.Cfg))
    funext slot
    fin_cases slot <;> rfl
  have last := priceInputLastDimensions.runAll (host := priceInputProgram) rfl dimensions (priceInputTapes three) rfl rfl
  have lastTapes : priceInputLastDimensions.afterTapes dimensions [] (priceInputTapes three) = priceInputTapes four := by
    funext slot
    fin_cases slot <;> rfl
  rw [lastTapes] at last
  have attach := priceInputAttach.runAll (host := priceInputProgram) rfl reversedPrefix (priceInputTapes four) rfl rfl
  have detach : reversedPrefix.reverse++rows = out := by
    simp only [reversedPrefix,throughMarks,throughFirst,reversedGraph,out,List.reverse_cons,List.reverse_append,
      List.reverse_reverse,List.append_assoc,List.cons_append,List.nil_append]
  have attachTapes : priceInputAttach.afterTapes reversedPrefix [] (priceInputTapes four) = priceInputTapes {rows := out} := by
    funext slot
    fin_cases slot <;> simp [StackPrefixMove.afterTapes,priceInputAttach,priceInputMove,four,priceInputTapes,detach]
  rw [attachTapes] at attach
  have run := priceInputThen (priceInputThen (priceInputThen (priceInputThen graphRun first) mark) last) attach
  have count : reversedPrefix.length = graph.length+2*dimensions.length+4 := by
    simp only [reversedPrefix,throughMarks,throughFirst,reversedGraph,List.length_cons,List.length_append,List.length_reverse]
    omega
  change PriceInputRun (priceInputCfg (some .graph) base) (priceInputCfg none {rows := out})
    (graph.length+1+(2*dimensions.length+2)+1+(dimensions.length+1)+(reversedPrefix.length+1)) at run
  rw [count] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

private theorem priceInputDimensions_length (n height : ℕ) : (priceInputDimensions n height).length = n+height+2 := by
  simp only [priceInputDimensions,List.length_append,List.length_cons,List.length_nil,priceInputUnary_length]
  omega

private theorem priceInputLength {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnaryForestPriceInput height graph).length = height+n+(priceInputGraph graph).length+2 := by
  simp only [encodeSteinerUnaryForestPriceInput,priceInputCardShape,List.length_append,List.length_cons,priceInputUnary_length]
  omega

/-- The prepared word has a polynomial bound in the original input length at fixed height. -/
def steinerUnaryForestPriceInputSizeBound (height X : ℕ) : ℕ :=
  let N := 6*X*(X+1)^height
  3*X+11+N^3+N^2

/-- The shared input size includes one graph, two dimensions and every ordered rank pair. -/
theorem steinerUnaryForestPriceInputAnswer_length_le {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestPriceInput height graph).length
    (encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)).length ≤
      steinerUnaryForestPriceInputSizeBound height X := by
  let X := (encodeSteinerUnaryForestPriceInput height graph).length
  let C := (encodeSteinerUnaryForestCardinality height n).length
  let N := steinerForestNetworkSize n height
  let M := 6*X*(X+1)^height
  have graphSize : (priceInputGraph graph).length = n+(encodeSteinerUnaryGraphHopCodes graph).length+3 := by
    simp only [priceInputGraph,List.length_map,encodeSteinerUnaryForestPriceGraphShared_length]
  have inputSize : X = height+n+(priceInputGraph graph).length+2 := priceInputLength height graph
  have cardFits : C ≤ X := by
    simp only [C,X,encodeSteinerUnaryForestPriceInput,List.length_append,List.length_cons,List.length_map]
    omega
  have bound := steinerUnaryForestPairEnumerationAnswer_length_le height n
  rw [steinerUnaryForestPairEnumerationAnswer_length] at bound
  change N^3+N^2 ≤ (6*C*(C+1)^height)^3+(6*C*(C+1)^height)^2 at bound
  have rowsFit : N^3+N^2 ≤ M^3+M^2 := bound.trans (by dsimp only [M]; gcongr)
  rw [encodeSteinerUnaryForestPriceFramesForGraph_length]
  change 3*n+2*height+(encodeSteinerUnaryGraphHopCodes graph).length+11+N^3+N^2 ≤ 3*X+11+M^3+M^2
  omega

private theorem priceInputEnumTime_mono (height : ℕ) : Monotone (steinerUnaryForestPairEnumerationTime height) := by
  intro a b fits
  unfold steinerUnaryForestPairEnumerationTime steinerUnaryForestCardinalityTime steinerUnaryHistoryCountTime
  dsimp only
  gcongr

/-- Enumerating pairs is the only nonlinear stage required to prepare the shared input. -/
def steinerUnaryForestPriceInputTime (height X : ℕ) : ℕ :=
  steinerUnaryForestPairEnumerationTime height X+9*X+12

/-- The cardinality frame and one common prefix are supplied once. -/
def encodeSteinerUnaryForestSharedPrefixInput (height n : ℕ) (word : List SteinerForestPriceFramesSymbol) :
    List SteinerForestPriceFramesSymbol :=
  (encodeSteinerUnaryForestCardinality height n).map steinerForestPriceFramesRowSymbol++Sum.inl ()::word

/-- Prefix the canonically ordered rows with two copies of the dimensions and the supplied word. -/
def steinerUnaryForestSharedPrefixAnswer (height n : ℕ) (word : List SteinerForestPriceFramesSymbol) :
    List SteinerForestPriceFramesSymbol :=
  let dims := priceInputDimensions n height
  let ranks := (steinerUnaryForestPairEnumerationAnswer height n).map steinerForestPriceFramesRowSymbol
  word++Sum.inr (Sum.inl false)::(dims++Sum.inl ()::
    Sum.inr (embedSteinerUnaryForestRankSymbol (.inl ()))::(dims++Sum.inl ()::ranks))

/-- The reusable dimension fields are exactly the zero-rank vertex prefix. -/
theorem steinerUnaryForestSharedPrefixAnswer_fields (height n : ℕ) (word : List SteinerForestPriceFramesSymbol) :
    let dims := (encodeSteinerUnaryForestVertexInput height n 0).map steinerForestPriceFramesRowSymbol
    let ranks := (steinerUnaryForestPairEnumerationAnswer height n).map steinerForestPriceFramesRowSymbol
    steinerUnaryForestSharedPrefixAnswer height n word =
      word++Sum.inr (Sum.inl false)::(dims++Sum.inl ()::
        Sum.inr (embedSteinerUnaryForestRankSymbol (.inl ()))::(dims++Sum.inl ()::ranks)) := by
  simp only [steinerUnaryForestSharedPrefixAnswer,priceInputRankDimensions]

/-- The dimension, pair and prefix computation also accepts a common request word. -/
noncomputable def steinerUnaryForestSharedPrefixMachine_run (height n : ℕ) (g : List SteinerForestPriceFramesSymbol) :
    let raw := encodeSteinerUnaryForestSharedPrefixInput height n g
    TM2OutputsInTime steinerUnaryForestPriceInputMachine raw (some (steinerUnaryForestSharedPrefixAnswer height n g))
      (steinerUnaryForestPriceInputTime height raw.length) := by
  let raw := encodeSteinerUnaryForestSharedPrefixInput height n g
  let rows := (steinerUnaryForestPairEnumerationAnswer height n).map steinerForestPriceFramesRowSymbol
  let D := priceInputDimensions n height
  let C := encodeSteinerUnaryForestCardinality height n
  let X := raw.length
  have split := priceInputSplit height n g
  have copy := priceInputEnumPrepare height n g
  have enumerated := priceInputEnumRun height n g
  have dimensions := priceInputBuildDimensions height n g rows
  have written := priceInputWritePrefixes g D rows
  have stages := priceInputThen (priceInputThen (priceInputThen (priceInputThen split copy) enumerated) dimensions) written
  change PriceInputRun (initList _ raw) (haltList _ _) _
  rw [priceInputInit,priceInputHalt]
  have rawShape : raw = priceInputUnary height++priceInputRankMark::(priceInputUnary n++priceInputBoundary::g) := by
    simp only [raw,encodeSteinerUnaryForestSharedPrefixInput,priceInputCardShape,priceInputBoundary,List.append_assoc,List.cons_append]
  rw [rawShape]
  refine ⟨stages.toEvalsTo,stages.steps_le_m.trans ?_⟩
  have dimensionLength : D.length = n+height+2 := priceInputDimensions_length n height
  have inputLength : X = height+n+g.length+2 := by
    simp only [X,raw,encodeSteinerUnaryForestSharedPrefixInput,priceInputCardShape,List.length_append,List.length_cons,
      priceInputUnary_length]
    omega
  have cardLength : C.length ≤ X := by
    simp only [X,raw,encodeSteinerUnaryForestSharedPrefixInput,List.length_append,List.length_map,C]
    omega
  have clock := priceInputEnumTime_mono height cardLength
  change height+n+2+(2*(height+n)+5)+steinerUnaryForestPairEnumerationTime height C.length+(height+n+3)+
    (2*g.length+5*D.length+10) ≤ steinerUnaryForestPriceInputTime height X
  unfold steinerUnaryForestPriceInputTime
  omega

/-- The native preprocessor needs only the original graph and its dimensions. -/
noncomputable def steinerUnaryForestPriceInputMachine_run {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestPriceInput height graph
    let output := encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph)
    TM2OutputsInTime steinerUnaryForestPriceInputMachine raw (some output) (steinerUnaryForestPriceInputTime height raw.length) := by
  have run := steinerUnaryForestSharedPrefixMachine_run height n (priceInputGraph graph)
  have output : encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph) =
      steinerUnaryForestSharedPrefixAnswer height n (priceInputGraph graph) := priceInputPreparedShape height graph
  rw [output]
  exact run

private theorem priceInputEnumTime_eval (height X : ℕ) :
    (steinerUnaryForestPairEnumerationMachine_polytime height).time.eval X = steinerUnaryForestPairEnumerationTime height X := by
  simp only [steinerUnaryForestPairEnumerationMachine_polytime,steinerUnaryForestCardinalityMachine_polytime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryHistoryCountTime_eval,steinerUnaryForestPairEnumerationTime,steinerUnaryForestCardinalityTime]

/-- Shared forest input construction has a native transition polynomial at every fixed height. -/
noncomputable def steinerUnaryForestPriceInputMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun graph : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryForestPriceInput height graph.2)
      id (fun graph => encodeSteinerUnaryForestPriceFrames (steinerUnaryForestPriceFramesForGraph height graph.2)) where
  tm := steinerUnaryForestPriceInputMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (steinerUnaryForestPairEnumerationMachine_polytime height).time+Polynomial.C 9*Polynomial.X+Polynomial.C 12
  outputsFun graph := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,priceInputEnumTime_eval,steinerUnaryForestPriceInputTime]
      using steinerUnaryForestPriceInputMachine_run height graph.2

/-- Evaluate the preprocessing polynomial at the concrete length of an input word. -/
theorem steinerUnaryForestPriceInputTime_eval (height X : ℕ) :
    (steinerUnaryForestPriceInputMachine_polytime height).time.eval X = steinerUnaryForestPriceInputTime height X := by
  simp only [steinerUnaryForestPriceInputMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,priceInputEnumTime_eval,steinerUnaryForestPriceInputTime]

end OnlineReachabilityPreservers
