import OnlineReachabilityPreservers.SteinerUnaryForestOriginalStartupMachine
import OnlineReachabilityPreservers.SteinerUnaryForestChronologicalRequestsMachine

/-! Build the entire native weighted input from one original graph and chronological original labels. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalWeightedInputSymbol := SteinerForestWeightedStartupSymbol
private abbrev originalWeightedOuter := steinerForestWeightedStartupBoundary
private def originalWeightedSeparator : OriginalWeightedInputSymbol := steinerForestWeightedStartupSymbol (.inl ())
private def originalWeightedField (value : Option Bool) : OriginalWeightedInputSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol value)
private abbrev originalWeightedTally := originalWeightedField (some true)
private def originalWeightedUnary (count : ℕ) : List OriginalWeightedInputSymbol := List.replicate count originalWeightedTally
private def originalWeightedGraphMarker : OriginalWeightedInputSymbol :=
  steinerForestOriginalStartupPriceSymbol (steinerForestPriceTableInputSymbol (.inl ()))
private def originalWeightedGraphBody {n : ℕ} (edges : List (Fin n × Fin n)) : List OriginalWeightedInputSymbol :=
  (encodeSteinerUnaryForestPriceGraphShared edges).map
    (steinerForestOriginalStartupPriceSymbol ∘ steinerForestPriceTableInputSymbol ∘ Sum.inr)
private def originalWeightedDims (h n : ℕ) : List OriginalWeightedInputSymbol :=
  originalWeightedUnary h++originalWeightedSeparator::(originalWeightedUnary n++[originalWeightedSeparator])
private def originalWeightedTerminal {n : ℕ} (request : Fin n × Fin n) : List OriginalWeightedInputSymbol :=
  originalWeightedUnary request.1.val++originalWeightedSeparator::(originalWeightedUnary request.2.val++[originalWeightedSeparator])
private def originalWeightedMask (flags : List Bool) : List OriginalWeightedInputSymbol := flags.map (originalWeightedField ∘ some)

/-- One graph with its original dimensions, then each arrival's original source and sink. -/
def encodeSteinerUnaryForestOriginalWeightedInput {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) : List OriginalWeightedInputSymbol :=
  encodeSteinerUnaryForestOriginalStartup h edges++originalWeightedOuter::requests.flatMap originalWeightedTerminal

/-- Exactly the native weighted solver input for this original graph and arrival list. -/
noncomputable def steinerUnaryForestOriginalWeightedInputAnswer {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    List OriginalWeightedInputSymbol :=
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests).map steinerForestWeightedStartupSymbol

private theorem originalWeightedGraph_words {n : ℕ} (h : ℕ) (edges : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestOriginalStartup h edges = originalWeightedUnary h++originalWeightedField (some false)::
      (originalWeightedUnary n++originalWeightedGraphMarker::originalWeightedGraphBody edges) := by
  simp only [encodeSteinerUnaryForestOriginalStartup,encodeSteinerUnaryForestPriceFields,encodeSteinerUnaryForestPriceInput,
    List.map_map,List.map_cons,List.map_append]
  let tag := steinerForestOriginalStartupPriceSymbol ∘ steinerForestPriceTableInputSymbol
  let card := tag ∘ steinerForestPriceFramesRowSymbol
  let body := (encodeSteinerUnaryForestPriceGraphShared edges).map (Sum.inr : _ → SteinerForestPriceFramesSymbol)
  change ((encodeSteinerUnaryForestCardinality h n).map card)++originalWeightedGraphMarker::(body.map tag) = _
  have cardWord : (encodeSteinerUnaryForestCardinality h n).map card =
      originalWeightedUnary h++originalWeightedField (some false)::originalWeightedUnary n := by
    change ((List.replicate h true++false::List.replicate n true).map some).map card = _
    simp only [List.map_append,List.map_cons,List.map_replicate]
    rfl
  have graphWord : body.map tag = originalWeightedGraphBody edges := by
    dsimp only [body,tag,originalWeightedGraphBody]
    rw [List.map_map]
    rfl
  rw [cardWord,graphWord]
  simp only [List.append_assoc,List.cons_append]

private abbrev OriginalWeightedStartup := steinerUnaryForestOriginalStartupMachine
private abbrev OriginalWeightedChronology := steinerUnaryForestChronologicalRequestsMachine
private instance : Fintype OriginalWeightedStartup.Λ := OriginalWeightedStartup.ΛFin
private instance : Fintype OriginalWeightedStartup.σ := OriginalWeightedStartup.σFin
private instance : Fintype OriginalWeightedChronology.Λ := OriginalWeightedChronology.ΛFin
private instance : Fintype OriginalWeightedChronology.σ := OriginalWeightedChronology.σFin

private inductive OriginalWeightedInputLabel where
  | dimensions (vertices : Bool) | readGraph | feedGraph | startUp (state : OriginalWeightedStartup.Λ)
  | splitFixed | reverseRequests | packRequests | reverseMask | packMask | packDimensions
  | chronology (state : OriginalWeightedChronology.Λ) | packFixed
  deriving Fintype
private abbrev OriginalWeightedInputRegister := Option OriginalWeightedInputSymbol × OriginalWeightedStartup.σ × OriginalWeightedChronology.σ
private abbrev OriginalWeightedInputCode := StackMachineTag.Program (Fin 50) OriginalWeightedInputSymbol OriginalWeightedInputLabel OriginalWeightedInputRegister
private abbrev OriginalWeightedInputTapes := Fin 50 → List OriginalWeightedInputSymbol

private def originalWeightedInputRecord (seen : Option OriginalWeightedInputSymbol) : OriginalWeightedInputRegister :=
  (seen,OriginalWeightedStartup.initialState,OriginalWeightedChronology.initialState)
private def originalWeightedInputInitial := originalWeightedInputRecord none
private def originalWeightedInputNext (label : OriginalWeightedInputLabel) : OriginalWeightedInputCode :=
  load (fun _ => originalWeightedInputInitial) (goto fun _ => label)
private def originalWeightedInputStartupSlots : Fin 42 ↪ Fin 50 := Fin.castLEEmb (by decide)
private def originalWeightedInputChronologySlots : Fin 45 ↪ Fin 50 := Fin.castLEEmb (by decide)

private def originalWeightedInputStartupTag : StackMachineTag OriginalWeightedInputSymbol OriginalWeightedInputSymbol
    OriginalWeightedStartup.Λ OriginalWeightedInputLabel OriginalWeightedStartup.σ OriginalWeightedInputRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .startUp
  writeRegister state := (none,state,OriginalWeightedChronology.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalWeightedInputChronologyTag : StackMachineTag SteinerForestRequestPacketSymbol OriginalWeightedInputSymbol
    OriginalWeightedChronology.Λ OriginalWeightedInputLabel OriginalWeightedChronology.σ OriginalWeightedInputRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeLabel := .chronology
  writeRegister state := (none,OriginalWeightedStartup.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalWeightedInputMove (source destination : Fin 50) (apart : source ≠ destination)
    (delimiter : Option OriginalWeightedInputSymbol) (insert : List OriginalWeightedInputSymbol)
    (again : OriginalWeightedInputLabel) (after : Option OriginalWeightedInputLabel) :
    StackPrefixMove (Fin 50) OriginalWeightedInputSymbol OriginalWeightedInputLabel OriginalWeightedInputRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := originalWeightedInputInitial
  record := originalWeightedInputRecord
  read := Prod.fst
  read_record _ := rfl

private def originalWeightedInputReadGraph := originalWeightedInputMove 45 46 (by decide) (some originalWeightedOuter) [] .readGraph (some .feedGraph)
private def originalWeightedInputFeedGraph := originalWeightedInputMove 46 38 (by decide) none [] .feedGraph (some (.startUp OriginalWeightedStartup.main))
private def originalWeightedInputSplitFixed := originalWeightedInputMove 4 48 (by decide) (some originalWeightedOuter) [] .splitFixed (some .reverseRequests)
private def originalWeightedInputReverseRequests := originalWeightedInputMove 45 49 (by decide) none [] .reverseRequests (some .packRequests)
private def originalWeightedInputPackRequests := originalWeightedInputMove 49 38 (by decide) none [originalWeightedSeparator] .packRequests (some .reverseMask)
private def originalWeightedInputReverseMask := originalWeightedInputMove 4 49 (by decide) none [] .reverseMask (some .packMask)
private def originalWeightedInputPackMask := originalWeightedInputMove 49 38 (by decide) none [] .packMask (some .packDimensions)
private def originalWeightedInputPackDimensions := originalWeightedInputMove 47 38 (by decide) none [] .packDimensions (some (.chronology OriginalWeightedChronology.main))
private def originalWeightedInputPackFixed := originalWeightedInputMove 48 44 (by decide) none [] .packFixed none

private def originalWeightedInputDimensionMark (vertices : Bool) : OriginalWeightedInputSymbol :=
  if vertices then originalWeightedGraphMarker else originalWeightedField (some false)
private def originalWeightedInputDimensionAfter (vertices : Bool) : OriginalWeightedInputLabel := if vertices then .readGraph else .dimensions true

private def originalWeightedInputProgram : OriginalWeightedInputLabel → OriginalWeightedInputCode
  | .dimensions vertices => pop 45 (fun _ => originalWeightedInputRecord) <|
    branch (fun seen => decide (seen.1 = some originalWeightedTally))
      (push 46 (fun _ => originalWeightedTally) <| push 47 (fun _ => originalWeightedTally) (originalWeightedInputNext (.dimensions vertices)))
      (push 46 (fun _ => originalWeightedInputDimensionMark vertices) <|
        push 47 (fun _ => originalWeightedSeparator) (originalWeightedInputNext (originalWeightedInputDimensionAfter vertices)))
  | .readGraph => originalWeightedInputReadGraph.code
  | .feedGraph => originalWeightedInputFeedGraph.code
  | .startUp state => StackIndexEmbedding.statement originalWeightedInputStartupSlots
    (originalWeightedInputStartupTag.returningStatement .splitFixed (OriginalWeightedStartup.m state))
  | .splitFixed => originalWeightedInputSplitFixed.code
  | .reverseRequests => originalWeightedInputReverseRequests.code
  | .packRequests => originalWeightedInputPackRequests.code
  | .reverseMask => originalWeightedInputReverseMask.code
  | .packMask => originalWeightedInputPackMask.code
  | .packDimensions => originalWeightedInputPackDimensions.code
  | .chronology state => StackIndexEmbedding.statement originalWeightedInputChronologySlots
    (originalWeightedInputChronologyTag.returningStatement .packFixed (OriginalWeightedChronology.m state))
  | .packFixed => originalWeightedInputPackFixed.code

/-- Share the original dimensions, then join the actual native startup and request suffix. -/
abbrev steinerUnaryForestOriginalWeightedInputMachine : FinTM2 where
  K := Fin 50
  k₀ := 45
  k₁ := 44
  Γ _ := OriginalWeightedInputSymbol
  Λ := OriginalWeightedInputLabel
  σ := OriginalWeightedInputRegister
  m := originalWeightedInputProgram
  main := .dimensions false
  initialState := originalWeightedInputInitial

private structure OriginalWeightedInputWords where
  startup : List OriginalWeightedInputSymbol := []
  input : List OriginalWeightedInputSymbol := []
  output : List OriginalWeightedInputSymbol := []
  raw : List OriginalWeightedInputSymbol := []
  graphArchive : List OriginalWeightedInputSymbol := []
  dims : List OriginalWeightedInputSymbol := []
  fixed : List OriginalWeightedInputSymbol := []
  scratch : List OriginalWeightedInputSymbol := []

private def originalWeightedInputTapes (words : OriginalWeightedInputWords) (slot : Fin 50) : List OriginalWeightedInputSymbol :=
  match slot.val with
  | 4 => words.startup
  | 38 => words.input
  | 44 => words.output
  | 45 => words.raw
  | 46 => words.graphArchive
  | 47 => words.dims
  | 48 => words.fixed
  | 49 => words.scratch
  | _ => []

private def originalWeightedInputCfg (label : Option OriginalWeightedInputLabel) (words : OriginalWeightedInputWords) : steinerUnaryForestOriginalWeightedInputMachine.Cfg :=
  ⟨label,originalWeightedInputInitial,originalWeightedInputTapes words⟩
private abbrev OriginalWeightedInputRun (a b : steinerUnaryForestOriginalWeightedInputMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalWeightedInputMachine.step a (some b) clock
private def originalWeightedInputOne {a b : steinerUnaryForestOriginalWeightedInputMachine.Cfg}
    (step : steinerUnaryForestOriginalWeightedInputMachine.step a = some b) : OriginalWeightedInputRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩
private def originalWeightedInputThen {a b c : steinerUnaryForestOriginalWeightedInputMachine.Cfg} {x y : ℕ}
    (first : OriginalWeightedInputRun a b x) (next : OriginalWeightedInputRun b c y) : OriginalWeightedInputRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def originalWeightedInputWithin {a b : steinerUnaryForestOriginalWeightedInputMachine.Cfg} {x y : ℕ}
    (run : OriginalWeightedInputRun a b x) (fits : x ≤ y) : OriginalWeightedInputRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩
private theorem originalWeightedInputCfg_ext {a b : steinerUnaryForestOriginalWeightedInputMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ slot, a.stk slot = b.stk slot) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem originalWeightedInputDimensionsStep (vertices : Bool) (remaining graph dims : List OriginalWeightedInputSymbol) :
    steinerUnaryForestOriginalWeightedInputMachine.step
      (originalWeightedInputCfg (some (.dimensions vertices)) {raw := originalWeightedTally::remaining,graphArchive := graph,dims := dims}) =
      some (originalWeightedInputCfg (some (.dimensions vertices))
        {raw := remaining,graphArchive := originalWeightedTally::graph,dims := originalWeightedTally::dims}) := by
  apply congrArg some
  apply originalWeightedInputCfg_ext <;> first | rfl | (intro slot; fin_cases slot <;> rfl)

private theorem originalWeightedInputDimensionsEnd (vertices : Bool) (remaining graph dims : List OriginalWeightedInputSymbol) :
    steinerUnaryForestOriginalWeightedInputMachine.step
      (originalWeightedInputCfg (some (.dimensions vertices))
        {raw := originalWeightedInputDimensionMark vertices::remaining,graphArchive := graph,dims := dims}) =
      some (originalWeightedInputCfg (some (originalWeightedInputDimensionAfter vertices))
        {raw := remaining,graphArchive := originalWeightedInputDimensionMark vertices::graph,dims := originalWeightedSeparator::dims}) := by
  cases vertices <;> apply congrArg some <;> apply originalWeightedInputCfg_ext <;> first | rfl | (intro slot; fin_cases slot <;> rfl)

private def originalWeightedInputReadDimension (vertices : Bool) (count : ℕ) (remaining graph dims : List OriginalWeightedInputSymbol) :
    OriginalWeightedInputRun (originalWeightedInputCfg (some (.dimensions vertices))
        {raw := originalWeightedUnary count++originalWeightedInputDimensionMark vertices::remaining,graphArchive := graph,dims := dims})
      (originalWeightedInputCfg (some (originalWeightedInputDimensionAfter vertices))
        {raw := remaining,graphArchive := originalWeightedInputDimensionMark vertices::(originalWeightedUnary count++graph),
          dims := originalWeightedSeparator::(originalWeightedUnary count++dims)}) (count+1) := by
  induction count generalizing graph dims with
  | zero => exact originalWeightedInputOne (originalWeightedInputDimensionsEnd vertices remaining graph dims)
  | succ count ih =>
    have step := originalWeightedInputOne (originalWeightedInputDimensionsStep vertices
      (originalWeightedUnary count++originalWeightedInputDimensionMark vertices::remaining) graph dims)
    have rest := ih (originalWeightedTally::graph) (originalWeightedTally::dims)
    have append (word : List OriginalWeightedInputSymbol) : originalWeightedUnary count++originalWeightedTally::word =
        originalWeightedUnary (count+1)++word := by
      unfold originalWeightedUnary
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [append graph,append dims] at rest
    exact originalWeightedInputWithin (originalWeightedInputThen step rest) (by omega)

private def originalWeightedInputWholeMove
    (part : StackPrefixMove (Fin 50) OriginalWeightedInputSymbol OriginalWeightedInputLabel OriginalWeightedInputRegister)
    (code : originalWeightedInputProgram part.again = part.code) (plain : part.delimiter = none) (reset : part.initial = originalWeightedInputInitial)
    (word : List OriginalWeightedInputSymbol) (before after : OriginalWeightedInputWords)
    (source : originalWeightedInputTapes before part.source = word)
    (arranged : part.afterTapes word [] (originalWeightedInputTapes before) = originalWeightedInputTapes after) :
    OriginalWeightedInputRun (originalWeightedInputCfg (some part.again) before) (originalWeightedInputCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := originalWeightedInputProgram) code word (originalWeightedInputTapes before) source plain
  rw [arranged,reset] at run
  exact run

private def originalWeightedInputFieldMove
    (part : StackPrefixMove (Fin 50) OriginalWeightedInputSymbol OriginalWeightedInputLabel OriginalWeightedInputRegister)
    (code : originalWeightedInputProgram part.again = part.code) (boundary : part.delimiter = some originalWeightedOuter)
    (reset : part.initial = originalWeightedInputInitial)
    (word remaining : List OriginalWeightedInputSymbol) (before after : OriginalWeightedInputWords)
    (source : originalWeightedInputTapes before part.source = word++originalWeightedOuter::remaining)
    (inside : ∀ value ∈ word, value ≠ originalWeightedOuter)
    (arranged : part.afterTapes word (originalWeightedOuter::remaining) (originalWeightedInputTapes before) = originalWeightedInputTapes after) :
    OriginalWeightedInputRun (originalWeightedInputCfg (some part.again) before) (originalWeightedInputCfg part.after after) (word.length+1) := by
  have allowed (value : OriginalWeightedInputSymbol) (present : value ∈ word) : part.accept (some value) = true := by
    simp [StackPrefixMove.accept,boundary,inside value present]
  have stop : part.accept (originalWeightedOuter::remaining).head? = false := by
    simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := originalWeightedInputProgram) code word (originalWeightedOuter::remaining)
    (originalWeightedInputTapes before) source allowed stop
  rw [arranged,reset] at run
  exact run

private theorem originalWeightedInputGraph_nonboundary {n : ℕ} (edges : List (Fin n × Fin n)) (value : OriginalWeightedInputSymbol)
    (present : value ∈ originalWeightedGraphBody edges) : value ≠ originalWeightedOuter := by
  obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp present
  change steinerForestOriginalStartupPriceSymbol (.inr (.inl (.inr symbol))) ≠ .inr (.inl ())
  unfold steinerForestOriginalStartupPriceSymbol
  split <;> intro wrong <;> cases wrong

private def originalWeightedInputPrepare {n : ℕ} (h : ℕ) (edges : List (Fin n × Fin n)) (remaining : List OriginalWeightedInputSymbol) :
    let startup := encodeSteinerUnaryForestOriginalStartup h edges
    OriginalWeightedInputRun
      (originalWeightedInputCfg (some (.dimensions false)) {raw := startup++originalWeightedOuter::remaining})
      (originalWeightedInputCfg (some (.startUp OriginalWeightedStartup.main))
        {input := startup,raw := remaining,dims := (originalWeightedDims h n).reverse}) (2*startup.length+2) := by
  let startup := encodeSteinerUnaryForestOriginalStartup h edges
  let H := originalWeightedUnary h
  let N := originalWeightedUnary n
  let F := originalWeightedField (some false)
  let G := originalWeightedGraphBody edges
  let M := originalWeightedGraphMarker
  let D := originalWeightedSeparator
  let graphTail := G++originalWeightedOuter::remaining
  let vertexTail := N++M::graphTail
  let graphHead := H++F::(N++[M])
  let raw : OriginalWeightedInputWords := {raw := graphTail,graphArchive := graphHead.reverse,dims := (originalWeightedDims h n).reverse}
  let readGraph : OriginalWeightedInputWords := {raw with raw := remaining,graphArchive := G.reverse++graphHead.reverse}
  let ready : OriginalWeightedInputWords := {readGraph with graphArchive := [],input := startup}
  have first := originalWeightedInputReadDimension false h vertexTail [] []
  have second := originalWeightedInputReadDimension true n graphTail (F::H++[]) (D::H++[])
  have writtenGraph : graphHead.reverse = M::(N++F::H) := by
    simp only [graphHead,H,N,F,M,originalWeightedUnary,List.reverse_append,List.reverse_cons,List.reverse_replicate,
      List.reverse_nil,List.append_assoc,List.nil_append,List.cons_append]
  have writtenDims : (originalWeightedDims h n).reverse = D::(N++D::H) := by
    simp only [originalWeightedDims,H,N,D,originalWeightedUnary,List.reverse_append,List.reverse_cons,List.reverse_replicate,
      List.reverse_nil,List.append_assoc,List.nil_append,List.cons_append]
  have read := originalWeightedInputThen first second
  have graphPrefix : M::(N++(F::H++[])) = graphHead.reverse := by simp only [writtenGraph,List.append_nil]
  have dimsPrefix : D::(N++(D::H++[])) = (originalWeightedDims h n).reverse := by simp only [writtenDims,List.append_nil]
  change OriginalWeightedInputRun (originalWeightedInputCfg (some (.dimensions false)) {raw := H++F::vertexTail})
    (originalWeightedInputCfg (some .readGraph) {raw := graphTail,graphArchive := M::(N++(F::H++[])),dims := D::(N++(D::H++[]))}) _ at read
  rw [graphPrefix,dimsPrefix] at read
  have readBody := originalWeightedInputFieldMove originalWeightedInputReadGraph rfl rfl rfl G remaining raw readGraph rfl
    (originalWeightedInputGraph_nonboundary edges) (by funext slot; fin_cases slot <;> rfl)
  have graphWord : startup = graphHead++G := by
    change encodeSteinerUnaryForestOriginalStartup h edges = graphHead++G
    rw [originalWeightedGraph_words]
    simp only [graphHead,H,N,F,M,G,List.append_assoc,List.cons_append,List.nil_append]
  have original : startup++originalWeightedOuter::remaining = H++F::vertexTail := by
    rw [graphWord]
    simp only [graphHead,graphTail,vertexTail,List.append_assoc,List.cons_append,List.nil_append]
  have restored : (G.reverse++graphHead.reverse).reverse = startup := by
    rw [← List.reverse_append, List.reverse_reverse,graphWord]
  have feed := originalWeightedInputWholeMove originalWeightedInputFeedGraph rfl rfl rfl (G.reverse++graphHead.reverse) readGraph ready rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact (List.append_nil _).trans restored)
  rw [← original] at read
  have run := originalWeightedInputThen (originalWeightedInputThen read readBody) feed
  apply originalWeightedInputWithin run
  have restoreSize : (G.reverse++graphHead.reverse).length = startup.length := by rw [← restored,List.length_reverse]
  have total : startup.length = h+n+G.length+2 := by
    rw [graphWord]
    simp only [graphHead,H,N,originalWeightedUnary,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
    omega
  change h+1+(n+1)+(G.length+1)+((G.reverse++graphHead.reverse).length+1) ≤ 2*startup.length+2
  rw [restoreSize]
  omega

private noncomputable def originalWeightedInputRunStartup {n : ℕ} (h : ℕ) (edges : List (Fin n × Fin n))
    (remaining : List OriginalWeightedInputSymbol) :
    let raw := encodeSteinerUnaryForestOriginalStartup h edges
    let answer := steinerUnaryForestOriginalStartupAnswer h edges
    let dims := (originalWeightedDims h n).reverse
    OriginalWeightedInputRun (originalWeightedInputCfg (some (.startUp OriginalWeightedStartup.main)) {input := raw,raw := remaining,dims := dims})
      (originalWeightedInputCfg (some .splitFixed) {startup := answer,raw := remaining,dims := dims})
      ((steinerUnaryForestOriginalStartupClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalStartup h edges
  let answer := steinerUnaryForestOriginalStartupAnswer h edges
  let dims := (originalWeightedDims h n).reverse
  let extra := originalWeightedInputTapes {raw := remaining,dims := dims}
  have vacant (port : Fin 42) : extra (originalWeightedInputStartupSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalWeightedInputStartupSlots originalWeightedInputStartupTag .splitFixed
    extra vacant rfl (initList OriginalWeightedStartup raw) 38 raw (.startUp OriginalWeightedStartup.main)
    originalWeightedInputInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalWeightedInputStartupSlots originalWeightedInputStartupTag .splitFixed
    extra vacant rfl (haltList OriginalWeightedStartup answer) 4 answer .splitFixed originalWeightedInputInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalWeightedInputStartupSlots originalWeightedInputStartupTag .splitFixed extra
    (base := OriginalWeightedStartup.m) (host := originalWeightedInputProgram) (fun _ => rfl) (steinerUnaryForestOriginalStartupMachine_run h edges)
  rw [first,last] at run
  have firstWord : Function.update extra (originalWeightedInputStartupSlots 38) raw =
      originalWeightedInputTapes {input := raw,raw := remaining,dims := dims} := by
    funext slot
    fin_cases slot <;> rfl
  have lastWord : Function.update extra (originalWeightedInputStartupSlots 4) answer =
      originalWeightedInputTapes {startup := answer,raw := remaining,dims := dims} := by
    funext slot
    fin_cases slot <;> rfl
  rw [firstWord,lastWord] at run
  exact run

private def originalWeightedInputRoute (dims fixed flags requests : List OriginalWeightedInputSymbol)
    (separate : ∀ value ∈ fixed, value ≠ originalWeightedOuter) :
    OriginalWeightedInputRun (originalWeightedInputCfg (some .splitFixed)
      {startup := fixed++originalWeightedOuter::flags,raw := requests,dims := dims.reverse})
      (originalWeightedInputCfg (some (.chronology OriginalWeightedChronology.main))
        {input := dims++(flags++originalWeightedSeparator::requests),fixed := fixed.reverse})
      (fixed.length+2*requests.length+2*flags.length+dims.length+6) := by
  let first : OriginalWeightedInputWords := {startup := fixed++originalWeightedOuter::flags,raw := requests,dims := dims.reverse}
  let readFixed : OriginalWeightedInputWords := {first with startup := flags,fixed := fixed.reverse}
  let reversedRequests : OriginalWeightedInputWords := {readFixed with raw := [],scratch := requests.reverse}
  let requestsReady : OriginalWeightedInputWords := {reversedRequests with scratch := [],input := originalWeightedSeparator::requests}
  let reversedFlags : OriginalWeightedInputWords := {requestsReady with startup := [],scratch := flags.reverse}
  let flagsReady : OriginalWeightedInputWords := {reversedFlags with scratch := [],input := flags++originalWeightedSeparator::requests}
  let complete : OriginalWeightedInputWords := {flagsReady with dims := [],input := dims++(flags++originalWeightedSeparator::requests)}
  have split := originalWeightedInputFieldMove originalWeightedInputSplitFixed rfl rfl rfl fixed flags first readFixed rfl separate (by
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _)
  have readRequests := originalWeightedInputWholeMove originalWeightedInputReverseRequests rfl rfl rfl requests readFixed reversedRequests rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _)
  have putRequests := originalWeightedInputWholeMove originalWeightedInputPackRequests rfl rfl rfl requests.reverse reversedRequests requestsReady rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact congrArg (List.cons originalWeightedSeparator) ((List.append_nil _).trans (List.reverse_reverse _)))
  have readFlags := originalWeightedInputWholeMove originalWeightedInputReverseMask rfl rfl rfl flags requestsReady reversedFlags rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact List.append_nil _)
  have putFlags := originalWeightedInputWholeMove originalWeightedInputPackMask rfl rfl rfl flags.reverse reversedFlags flagsReady rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact congrArg (· ++ originalWeightedSeparator::requests) (List.reverse_reverse flags))
  have putDims := originalWeightedInputWholeMove originalWeightedInputPackDimensions rfl rfl rfl dims.reverse flagsReady complete rfl (by
    funext slot
    fin_cases slot <;> first | rfl | exact congrArg (· ++ (flags++originalWeightedSeparator::requests)) (List.reverse_reverse dims))
  have firstPart := originalWeightedInputThen (originalWeightedInputThen split readRequests) putRequests
  have lastPart := originalWeightedInputThen (originalWeightedInputThen readFlags putFlags) putDims
  apply originalWeightedInputWithin (originalWeightedInputThen firstPart lastPart)
  simp only [List.length_reverse]
  omega

private theorem originalWeightedInputChronology_word {n : ℕ} (h : ℕ) (requests : List (Fin n × Fin n)) (flags : List Bool) :
    (encodeSteinerUnaryForestChronologicalFields h requests flags).map (Sum.inl : _ → OriginalWeightedInputSymbol) =
      originalWeightedDims h n++(originalWeightedMask flags++originalWeightedSeparator::requests.flatMap originalWeightedTerminal) := by
  let field (value : Option Bool) : SteinerForestRequestPacketSymbol := Sum.inl (steinerWeightedSharedTraceFieldSymbol value)
  let mark : SteinerForestRequestPacketSymbol := Sum.inl (Sum.inl ())
  let tally (count : ℕ) := List.replicate count (field (some true))
  let terminal (request : Fin n × Fin n) := tally request.1.val++mark::(tally request.2.val++[mark])
  change ((tally h++mark::(tally n++[mark]))++((flags.map (field ∘ some))++mark::requests.flatMap terminal)).map Sum.inl = _
  have terminalWord (request : Fin n × Fin n) : (terminal request).map (Sum.inl : _ → OriginalWeightedInputSymbol) =
      originalWeightedTerminal request := by
    simp only [terminal,tally,originalWeightedTerminal,originalWeightedUnary,List.map_append,List.map_cons,List.map_replicate,List.map_nil]
    rfl
  simp only [tally,originalWeightedDims,originalWeightedMask,originalWeightedUnary,terminalWord,List.map_append,List.map_cons,
     List.map_replicate,List.map_nil,List.map_map,List.map_flatMap]
  rfl

private noncomputable def originalWeightedInputRunChronology {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (requests : List (Fin n × Fin n))
    (fixed : List OriginalWeightedInputSymbol) :
    let raw := encodeSteinerUnaryForestChronologicalRequests G h requests
    let answer := steinerUnaryForestChronologicalRequestsAnswer G h requests
    OriginalWeightedInputRun (originalWeightedInputCfg (some (.chronology OriginalWeightedChronology.main)) {input := raw.map Sum.inl,fixed := fixed.reverse})
      (originalWeightedInputCfg (some .packFixed) {output := answer.map Sum.inl,fixed := fixed.reverse})
      ((steinerUnaryForestChronologicalRequestsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestChronologicalRequests G h requests
  let answer := steinerUnaryForestChronologicalRequestsAnswer G h requests
  let extra := originalWeightedInputTapes {fixed := fixed.reverse}
  let tag := originalWeightedInputChronologyTag
  have vacant (port : Fin 45) : extra (originalWeightedInputChronologySlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalWeightedInputChronologySlots tag .packFixed
    extra vacant (initList OriginalWeightedChronology raw) 38 raw (.chronology OriginalWeightedChronology.main)
    originalWeightedInputInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalWeightedInputChronologySlots tag .packFixed
    extra vacant (haltList OriginalWeightedChronology answer) 44 answer .packFixed originalWeightedInputInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalWeightedInputChronologySlots tag .packFixed extra
    (base := OriginalWeightedChronology.m) (host := originalWeightedInputProgram) (fun _ => rfl)
    (steinerUnaryForestChronologicalRequestsMachine_run G h requests)
  rw [first,last] at run
  have firstWord : Function.update extra (originalWeightedInputChronologySlots 38) (raw.map tag.writeSymbol) =
      originalWeightedInputTapes {input := raw.map Sum.inl,fixed := fixed.reverse} := by
    funext slot
    fin_cases slot <;> rfl
  have lastWord : Function.update extra (originalWeightedInputChronologySlots 44) (answer.map tag.writeSymbol) =
      originalWeightedInputTapes {output := answer.map Sum.inl,fixed := fixed.reverse} := by
    funext slot
    fin_cases slot <;> rfl
  rw [firstWord,lastWord] at run
  exact run

private def originalWeightedInputFinish (fixed requests : List OriginalWeightedInputSymbol) :
    OriginalWeightedInputRun (originalWeightedInputCfg (some .packFixed) {output := requests,fixed := fixed.reverse})
      (originalWeightedInputCfg none {output := fixed++requests}) (fixed.length+1) := by
  have run := originalWeightedInputWholeMove originalWeightedInputPackFixed rfl rfl rfl fixed.reverse
    {output := requests,fixed := fixed.reverse} {output := fixed++requests} rfl (by
      funext slot
      fin_cases slot <;> first | rfl | exact congrArg (· ++ requests) (List.reverse_reverse fixed))
  change OriginalWeightedInputRun (originalWeightedInputCfg (some .packFixed) {output := requests,fixed := fixed.reverse})
    (originalWeightedInputCfg none {output := fixed++requests}) (fixed.reverse.length+1) at run
  rw [List.length_reverse] at run
  exact run

private noncomputable def originalWeightedInputFixed {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) : List OriginalWeightedInputSymbol :=
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid []).map steinerForestWeightedStartupSymbol
private noncomputable def originalWeightedInputFlags {n : ℕ} (h : ℕ) (edges : List (Fin n × Fin n)) : List Bool :=
  steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights edges.toFinset h)

private theorem originalWeightedInputStartup_parts {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    steinerUnaryForestOriginalStartupAnswer h edges = originalWeightedInputFixed h edges requests++
      originalWeightedOuter::originalWeightedMask (originalWeightedInputFlags h edges) :=
  steinerUnaryForestOriginalStartupAnswer_requests h edges requests

private theorem originalWeightedInputAnswer_parts {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    steinerUnaryForestOriginalWeightedInputAnswer h edges requests = originalWeightedInputFixed h edges requests++
      (steinerUnaryForestChronologicalRequestsAnswer edges.toFinset h requests).map Sum.inl := by
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  have suffix := congrArg (List.map (Sum.inl : SteinerForestRequestPacketSymbol → OriginalWeightedInputSymbol))
    (steinerUnaryForestChronologicalRequestsAnswer_suffix edges.toFinset h requests)
  simp only [List.map_append,List.map_map] at suffix
  change (encodeSteinerUnaryWeightedSharedTraceSuffix prepared.paid prepared.requests).map steinerForestWeightedStartupSymbol =
    (encodeSteinerUnaryWeightedSharedTraceSuffix prepared.paid []).map steinerForestWeightedStartupSymbol++
      (steinerUnaryForestChronologicalRequestsAnswer edges.toFinset h requests).map Sum.inl at suffix
  simp only [steinerUnaryForestOriginalWeightedInputAnswer,originalWeightedInputFixed,encodeSteinerUnaryWeightedNativeTrace,List.map_append]
  change _++(encodeSteinerUnaryWeightedSharedTraceSuffix prepared.paid prepared.requests).map steinerForestWeightedStartupSymbol = _
  rw [suffix,List.append_assoc]

private theorem originalWeightedInputDimensions_fit {n : ℕ} (h : ℕ) (edges : List (Fin n × Fin n)) :
    (originalWeightedDims h n).length ≤ (encodeSteinerUnaryForestOriginalStartup h edges).length := by
  rw [originalWeightedGraph_words]
  simp only [originalWeightedDims,originalWeightedUnary,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

/-- Fixed startup and the mask fit within this polynomial in the original input size. -/
def steinerUnaryForestOriginalWeightedFixedBound (h X : ℕ) : ℕ :=
  let N := 6*X*(X+1)^h
  let B := steinerUnaryForestPriceInputSizeBound h X
  N+3*(B+(B^2+B)+1)+2

private theorem originalWeightedFixedBound_mono (h : ℕ) : Monotone (steinerUnaryForestOriginalWeightedFixedBound h) := by
  intro a b ordered
  unfold steinerUnaryForestOriginalWeightedFixedBound steinerUnaryForestPriceInputSizeBound
  dsimp only
  gcongr

private theorem originalWeightedInputSizes {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
    let S := (encodeSteinerUnaryForestOriginalStartup h edges).length
    let R := (requests.flatMap originalWeightedTerminal).length
    let D := (originalWeightedDims h n).length
    let W := (originalWeightedInputFixed h edges requests).length
    let Z := (originalWeightedMask (originalWeightedInputFlags h edges)).length
    let A := steinerUnaryForestOriginalWeightedFixedBound h X
    X = S+R+1 ∧ D ≤ S ∧ W+Z+1 ≤ A ∧
      (encodeSteinerUnaryForestChronologicalRequests edges.toFinset h requests).length ≤ X+A := by
  let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
  let S := (encodeSteinerUnaryForestOriginalStartup h edges).length
  let R := (requests.flatMap originalWeightedTerminal).length
  let D := (originalWeightedDims h n).length
  let W := (originalWeightedInputFixed h edges requests).length
  let Z := (originalWeightedMask (originalWeightedInputFlags h edges)).length
  let A := steinerUnaryForestOriginalWeightedFixedBound h X
  have inputSize : X = S+R+1 := by
    simp only [X,S,R,encodeSteinerUnaryForestOriginalWeightedInput,List.length_append,List.length_cons]
    omega
  have dimsSize : D ≤ S := originalWeightedInputDimensions_fit h edges
  have startupSize : (steinerUnaryForestOriginalStartupAnswer h edges).length ≤ steinerUnaryForestOriginalWeightedFixedBound h S :=
    steinerUnaryForestOriginalStartupAnswer_length_le h edges
  have fixedM := startupSize.trans (originalWeightedFixedBound_mono h (show S ≤ X by omega))
  have fixedEq := congrArg List.length (originalWeightedInputStartup_parts h edges requests)
  simp only [List.length_append,List.length_cons] at fixedEq
  change (steinerUnaryForestOriginalStartupAnswer h edges).length = W+(Z+1) at fixedEq
  change (steinerUnaryForestOriginalStartupAnswer h edges).length ≤ A at fixedM
  have fixedSize : W+Z+1 ≤ A := by omega
  have chronologyEq := congrArg List.length (originalWeightedInputChronology_word h requests (originalWeightedInputFlags h edges))
  simp only [List.length_map,List.length_append,List.length_cons] at chronologyEq
  change (encodeSteinerUnaryForestChronologicalRequests edges.toFinset h requests).length = D+(Z+(R+1)) at chronologyEq
  have chronoSize : (encodeSteinerUnaryForestChronologicalRequests edges.toFinset h requests).length ≤ X+A := by omega
  exact ⟨inputSize,dimsSize,fixedSize,chronoSize⟩

private theorem originalWeightedChronologyBound_mono (h : ℕ) : Monotone (fun X => X*steinerUnaryForestChronologicalPacketBound h X) := by
  intro a b ordered
  unfold steinerUnaryForestChronologicalPacketBound
  dsimp only
  gcongr

/-- The exact native weighted solver input has polynomial length in the original trace. -/
theorem steinerUnaryForestOriginalWeightedInputAnswer_length_le {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
    let A := steinerUnaryForestOriginalWeightedFixedBound h X
    let Y := X+A
    (steinerUnaryForestOriginalWeightedInputAnswer h edges requests).length ≤ A+Y*steinerUnaryForestChronologicalPacketBound h Y := by
  let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
  let A := steinerUnaryForestOriginalWeightedFixedBound h X
  let Y := X+A
  let W := (originalWeightedInputFixed h edges requests).length
  obtain ⟨_,_,fixedSize,chronoSize⟩ := originalWeightedInputSizes h edges requests
  have fixed : W ≤ A := by
    change W+(originalWeightedMask (originalWeightedInputFlags h edges)).length+1 ≤ A at fixedSize
    omega
  have output := (steinerUnaryForestChronologicalRequestsAnswer_length_le edges.toFinset h requests).trans
    (originalWeightedChronologyBound_mono h chronoSize)
  rw [originalWeightedInputAnswer_parts]
  simp only [List.length_append,List.length_map]
  exact Nat.add_le_add fixed output

private theorem originalWeightedInputPoly_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro a b ordered
  change clock.eval a ≤ clock.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

/-- A fixed-height polynomial for startup, chronological requests, and linear transfers. -/
noncomputable def steinerUnaryForestOriginalWeightedInputClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let N := Polynomial.C 6*X*(X+Polynomial.C 1)^h
  let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
  let A := N+Polynomial.C 3*(B+(B^2+B)+Polynomial.C 1)+Polynomial.C 2
  steinerUnaryForestOriginalStartupClock h+(steinerUnaryForestChronologicalRequestsClock h).comp (X+A)+
    Polynomial.C 3*X+Polynomial.C 2*A+Polynomial.C 6

private theorem originalWeightedInputClock_eval (h X : ℕ) :
    let A := steinerUnaryForestOriginalWeightedFixedBound h X
    (steinerUnaryForestOriginalWeightedInputClock h).eval X = (steinerUnaryForestOriginalStartupClock h).eval X+
      (steinerUnaryForestChronologicalRequestsClock h).eval (X+A)+3*X+2*A+6 := by
  simp only [steinerUnaryForestOriginalWeightedInputClock,steinerUnaryForestOriginalWeightedFixedBound,steinerUnaryForestPriceInputSizeBound,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]

/-- Execute the startup and chronological field construction on one original trace. -/
noncomputable def steinerUnaryForestOriginalWeightedInputMachine_run {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
    TM2OutputsInTime steinerUnaryForestOriginalWeightedInputMachine raw (some (steinerUnaryForestOriginalWeightedInputAnswer h edges requests))
      ((steinerUnaryForestOriginalWeightedInputClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
  let answer := steinerUnaryForestOriginalWeightedInputAnswer h edges requests
  let G := edges.toFinset
  let S := encodeSteinerUnaryForestOriginalStartup h edges
  let R := requests.flatMap originalWeightedTerminal
  let D := originalWeightedDims h n
  let W := originalWeightedInputFixed h edges requests
  let flags := originalWeightedInputFlags h edges
  let Z := originalWeightedMask flags
  let C := encodeSteinerUnaryForestChronologicalRequests G h requests
  let Q := (steinerUnaryForestChronologicalRequestsAnswer G h requests).map (Sum.inl : _ → OriginalWeightedInputSymbol)
  have prepare := originalWeightedInputPrepare h edges R
  have startup := originalWeightedInputRunStartup h edges R
  have split : steinerUnaryForestOriginalStartupAnswer h edges = W++originalWeightedOuter::Z := originalWeightedInputStartup_parts h edges requests
  change OriginalWeightedInputRun _ (originalWeightedInputCfg (some .splitFixed)
    {startup := steinerUnaryForestOriginalStartupAnswer h edges,raw := R,dims := D.reverse}) _ at startup
  rw [split] at startup
  have separate (value : OriginalWeightedInputSymbol) (present : value ∈ W) : value ≠ originalWeightedOuter := by
    obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp present
    intro wrong
    cases wrong
  have route := originalWeightedInputRoute D W Z R separate
  have exactChronology : C.map (Sum.inl : _ → OriginalWeightedInputSymbol) = D++(Z++originalWeightedSeparator::R) :=
    originalWeightedInputChronology_word h requests flags
  change OriginalWeightedInputRun _ (originalWeightedInputCfg (some (.chronology OriginalWeightedChronology.main))
    {input := D++(Z++originalWeightedSeparator::R),fixed := W.reverse}) _ at route
  rw [← exactChronology] at route
  have chronology := originalWeightedInputRunChronology G h requests W
  have finish := originalWeightedInputFinish W Q
  have exactAnswer : answer = W++Q := originalWeightedInputAnswer_parts h edges requests
  rw [← exactAnswer] at finish
  have prefixRun := originalWeightedInputThen prepare startup
  have requestsRun := originalWeightedInputThen route chronology
  have run := originalWeightedInputThen (originalWeightedInputThen prefixRun requestsRun) finish
  change OriginalWeightedInputRun (originalWeightedInputCfg (some (.dimensions false)) {raw := raw})
    (originalWeightedInputCfg none {output := answer}) _ at run
  have first : initList steinerUnaryForestOriginalWeightedInputMachine raw = originalWeightedInputCfg (some (.dimensions false)) {raw := raw} := by
    apply originalWeightedInputCfg_ext <;> first | rfl | (intro slot; fin_cases slot <;> rfl)
  have last : haltList steinerUnaryForestOriginalWeightedInputMachine answer = originalWeightedInputCfg none {output := answer} := by
    apply originalWeightedInputCfg_ext <;> first | rfl | (intro slot; fin_cases slot <;> rfl)
  rw [← first,← last] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  let A := steinerUnaryForestOriginalWeightedFixedBound h X
  obtain ⟨input,dims,fixed,chrono⟩ := originalWeightedInputSizes h edges requests
  change X = S.length+R.length+1 at input
  change D.length ≤ S.length at dims
  change W.length+Z.length+1 ≤ A at fixed
  change C.length ≤ X+A at chrono
  have startupTime : (steinerUnaryForestOriginalStartupClock h).eval S.length ≤ (steinerUnaryForestOriginalStartupClock h).eval X :=
    originalWeightedInputPoly_mono (steinerUnaryForestOriginalStartupClock h) (by omega)
  have requestTime : (steinerUnaryForestChronologicalRequestsClock h).eval C.length ≤
      (steinerUnaryForestChronologicalRequestsClock h).eval (X+A) :=
    originalWeightedInputPoly_mono (steinerUnaryForestChronologicalRequestsClock h) chrono
  change 2*S.length+2+(steinerUnaryForestOriginalStartupClock h).eval S.length+
    (W.length+2*R.length+2*Z.length+D.length+6+(steinerUnaryForestChronologicalRequestsClock h).eval C.length)+(W.length+1) ≤
    (steinerUnaryForestOriginalWeightedInputClock h).eval X
  rw [originalWeightedInputClock_eval]
  change _ ≤ (steinerUnaryForestOriginalStartupClock h).eval X+
    (steinerUnaryForestChronologicalRequestsClock h).eval (X+A)+3*X+2*A+6
  omega

/-- The exact weighted input from one original graph and arrival list has a uniform fixed-height native polynomial. -/
noncomputable def steinerUnaryForestOriginalWeightedInputMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalWeightedInput h input.2.1 input.2.2)
      id (fun input => steinerUnaryForestOriginalWeightedInputAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryForestOriginalWeightedInputMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalWeightedInputClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalWeightedInputMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
