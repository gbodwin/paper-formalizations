import OnlineReachabilityPreservers.SteinerUnaryForestDecodedQueriesMachine
import OnlineReachabilityPreservers.SteinerUnaryForestSharedPriceMachine

/-! Evaluate a forest candidate directly from one original graph and its two decoded records. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The input supplies one original graph and the decoded records of two canonical forest ranks. -/
structure SteinerForestDecodedPriceInput where
  vertices : ℕ
  height : ℕ
  graph : List (Fin vertices × Fin vertices)
  left : Fin (steinerForestNetworkSize vertices height)
  right : Fin (steinerForestNetworkSize vertices height)

private abbrev DecodedPriceSymbol := SteinerForestArcPriceSymbol
private def decodedPriceRaw (value : SteinerUnaryCappedRowsSymbol) : DecodedPriceSymbol := Sum.inr (Sum.inr value)
private def decodedPriceSeparator : DecodedPriceSymbol := Sum.inr (Sum.inl ())
private def decodedPriceAbsent : DecodedPriceSymbol := decodedPriceRaw (Sum.inl false)
private def decodedPriceWrite (value : SteinerForestArcHeaderSymbol) : DecodedPriceSymbol :=
  decodedPriceRaw (value.elim (fun _ => Sum.inl false) Sum.inr)
private def decodedPriceRead : DecodedPriceSymbol → Option SteinerForestArcHeaderSymbol
  | .inr (.inr (.inl false)) => some (Sum.inl ())
  | .inr (.inr (.inr value)) => some (Sum.inr value)
  | _ => none

private def decodedPriceCap (vertices : ℕ) : List DecodedPriceSymbol :=
  (encodeSteinerUnaryRoundCap vertices).map decodedPriceRaw
private def decodedPriceGraph {vertices : ℕ} (graph : List (Fin vertices × Fin vertices)) : List DecodedPriceSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map decodedPriceRaw
private def decodedPricePrefix {vertices : ℕ} (graph : List (Fin vertices × Fin vertices)) : List DecodedPriceSymbol :=
  decodedPriceCap vertices++decodedPriceSeparator::(decodedPriceGraph graph++[decodedPriceSeparator])
private def decodedPriceFields (input : SteinerForestDecodedPriceInput) : SteinerForestRankFields × SteinerForestRankFields :=
  (steinerForestRankFields input.vertices input.height input.left.val,
    steinerForestRankFields input.vertices input.height input.right.val)

private noncomputable def decodedPriceArc (input : SteinerForestDecodedPriceInput) :
    ForestNetworkVertex (Fin input.vertices) input.height × ForestNetworkVertex (Fin input.vertices) input.height :=
  ((steinerForestNetworkIndex input.vertices input.height).symm input.left,
    (steinerForestNetworkIndex input.vertices input.height).symm input.right)

/-- One original cap and graph precede the two decoded vertex words. -/
def encodeSteinerUnaryForestDecodedPrice (input : SteinerForestDecodedPriceInput) : List SteinerForestArcPriceSymbol :=
  decodedPricePrefix input.graph++(encodeSteinerUnaryForestArcHeader (decodedPriceFields input)).map decodedPriceWrite

/-- Return the exact classified original-graph price on the corresponding typed network arc. -/
noncomputable def steinerUnaryForestDecodedPriceAnswer (input : SteinerForestDecodedPriceInput) :
    List SteinerForestArcPriceSymbol :=
  (encodeSteinerUnaryMetricPriceResult
    (forestMetricArcPriceFromHops (fun e => hops input.graph.toFinset e.1 e.2) (decodedPriceArc input))).map decodedPriceRaw

private abbrev DecodedPriceQueries := steinerUnaryForestDecodedQueriesMachine
private abbrev DecodedPriceLookup := steinerUnaryForestSharedPriceMachine
private instance : Fintype DecodedPriceQueries.Λ := DecodedPriceQueries.ΛFin
private instance : Fintype DecodedPriceQueries.σ := DecodedPriceQueries.σFin
private instance : Fintype DecodedPriceLookup.Λ := DecodedPriceLookup.ΛFin
private instance : Fintype DecodedPriceLookup.σ := DecodedPriceLookup.σFin

private inductive DecodedPriceLabel where
  | cap | graph | queries (label : DecodedPriceQueries.Λ) | dispatch | attach
  | lookup (label : DecodedPriceLookup.Λ) | finish | reject
  deriving Fintype

private abbrev DecodedPriceRegister := Option DecodedPriceSymbol × DecodedPriceQueries.σ × DecodedPriceLookup.σ
private abbrev DecodedPriceTapes := Fin 29 → List DecodedPriceSymbol
private abbrev DecodedPriceCode :=
  StackMachineTag.Program (Fin 29) DecodedPriceSymbol DecodedPriceLabel DecodedPriceRegister

private def decodedPriceRecord (seen : Option DecodedPriceSymbol) : DecodedPriceRegister :=
  (seen,DecodedPriceQueries.initialState,DecodedPriceLookup.initialState)

private def decodedPriceInitial : DecodedPriceRegister := decodedPriceRecord none
private def decodedPriceGoto (next : DecodedPriceLabel) : DecodedPriceCode :=
  load (fun _ => decodedPriceInitial) (goto fun _ => next)

private def decodedPriceQuerySlots : Fin 10 ↪ Fin 29 where
  toFun := ![27,0,1,2,3,4,26,5,6,7]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def decodedPriceLookupSlots : Fin 27 ↪ Fin 29 where
  toFun slot := slot.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 29 → ℕ) same)

private def decodedPriceQueryTag :
    StackMachineTag SteinerForestArcHeaderSymbol DecodedPriceSymbol DecodedPriceQueries.Λ DecodedPriceLabel
      DecodedPriceQueries.σ DecodedPriceRegister where
  writeSymbol := decodedPriceWrite
  readSymbol := decodedPriceRead
  writeLabel := .queries
  writeRegister register := (none,register,DecodedPriceLookup.initialState)
  readRegister register := register.2.1
  read_written_symbol value := by cases value <;> rfl
  read_written_register _ := rfl

private def decodedPriceLookupTag :
    StackMachineTag DecodedPriceSymbol DecodedPriceSymbol DecodedPriceLookup.Λ DecodedPriceLabel
      DecodedPriceLookup.σ DecodedPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .lookup
  writeRegister register := (none,DecodedPriceQueries.initialState,register)
  readRegister register := register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedPriceArchiveMove (cap : Bool) :
    StackPrefixMove (Fin 29) DecodedPriceSymbol DecodedPriceLabel DecodedPriceRegister where
  source := 27
  destination := 28
  apart := by decide
  delimiter := some decodedPriceSeparator
  insert := [decodedPriceSeparator]
  again := if cap then .cap else .graph
  after := some (if cap then .graph else .queries DecodedPriceQueries.main)
  initial := decodedPriceInitial
  record := decodedPriceRecord
  read := Prod.fst
  read_record _ := rfl

private def decodedPriceAttach :
    StackPrefixMove (Fin 29) DecodedPriceSymbol DecodedPriceLabel DecodedPriceRegister where
  source := 28
  destination := 26
  apart := by decide
  delimiter := none
  insert := []
  again := .attach
  after := some (.lookup DecodedPriceLookup.main)
  initial := decodedPriceInitial
  record := decodedPriceRecord
  read := Prod.fst
  read_record _ := rfl

private def decodedPriceDrain : StackTapeDrain (Fin 29) DecodedPriceSymbol DecodedPriceLabel DecodedPriceRegister where
  ports := List.finRange 29
  complete := List.mem_finRange
  output := 22
  mark := decodedPriceAbsent
  again := .reject
  initial := decodedPriceInitial
  record := decodedPriceRecord
  read := Prod.fst
  read_record _ := rfl

private def decodedPriceProgram : DecodedPriceLabel → DecodedPriceCode
  | .cap => (decodedPriceArchiveMove true).code
  | .graph => (decodedPriceArchiveMove false).code
  | .queries label => StackIndexEmbedding.statement decodedPriceQuerySlots
      (decodedPriceQueryTag.returningStatement .dispatch (DecodedPriceQueries.m label))
  | .dispatch =>
    peek 26 (fun _ => decodedPriceRecord) <|
      branch (fun register => decide (register.1 = some decodedPriceAbsent))
        (decodedPriceGoto .reject) (decodedPriceGoto .attach)
  | .attach => decodedPriceAttach.code
  | .lookup label => StackIndexEmbedding.statement decodedPriceLookupSlots
      (decodedPriceLookupTag.returningStatement .finish (DecodedPriceLookup.m label))
  | .finish => load (fun _ => decodedPriceInitial) halt
  | .reject => decodedPriceDrain.code

/-- Compute the exact metric forest price from one graph and the canonical decoded pair. -/
abbrev steinerUnaryForestDecodedPriceMachine : FinTM2 where
  K := Fin 29
  k₀ := 27
  k₁ := 22
  Γ _ := DecodedPriceSymbol
  Λ := DecodedPriceLabel
  σ := DecodedPriceRegister
  m := decodedPriceProgram
  main := .cap
  initialState := decodedPriceInitial

private def decodedPriceEmpty : DecodedPriceTapes := fun _ => []
private def decodedPriceArchived (archive : List DecodedPriceSymbol) : DecodedPriceTapes :=
  Function.update decodedPriceEmpty 28 archive
private def decodedPriceTapes (port : Fin 29) (word archive : List DecodedPriceSymbol) : DecodedPriceTapes :=
  Function.update (decodedPriceArchived archive) port word

private def decodedPriceCfg (label : Option DecodedPriceLabel) (port : Fin 29) (word archive : List DecodedPriceSymbol) :
    steinerUnaryForestDecodedPriceMachine.Cfg :=
  ⟨label,decodedPriceInitial,decodedPriceTapes port word archive⟩

private abbrev DecodedPriceRun (a b : steinerUnaryForestDecodedPriceMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryForestDecodedPriceMachine.step a (some b) time

private def decodedPriceOne {a b : steinerUnaryForestDecodedPriceMachine.Cfg}
    (step : steinerUnaryForestDecodedPriceMachine.step a = some b) : DecodedPriceRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def decodedPriceThen {a b c : steinerUnaryForestDecodedPriceMachine.Cfg} {x y : ℕ}
    (first : DecodedPriceRun a b x) (next : DecodedPriceRun b c y) : DecodedPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def decodedPriceWithin {a b : steinerUnaryForestDecodedPriceMachine.Cfg} {x y : ℕ}
    (run : DecodedPriceRun a b x) (fits : x ≤ y) : DecodedPriceRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem decodedPriceInit (word : List DecodedPriceSymbol) :
    initList steinerUnaryForestDecodedPriceMachine word = decodedPriceCfg (some .cap) 27 word [] := by
  apply congrArg (fun tapes : DecodedPriceTapes =>
    (⟨some .cap,decodedPriceInitial,tapes⟩ : steinerUnaryForestDecodedPriceMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private theorem decodedPriceDone (word : List DecodedPriceSymbol) :
    haltList steinerUnaryForestDecodedPriceMachine word = decodedPriceCfg none 22 word [] := by
  apply congrArg (fun tapes : DecodedPriceTapes =>
    (⟨none,decodedPriceInitial,tapes⟩ : steinerUnaryForestDecodedPriceMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private theorem decodedPriceAllowed (cap : Bool) (word : List SteinerUnaryCappedRowsSymbol)
    (value : DecodedPriceSymbol) (present : value ∈ word.map decodedPriceRaw) :
    (decodedPriceArchiveMove cap).accept (some value) = true := by
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp present
  rfl

private theorem decodedPricePrefixLength (input : SteinerForestDecodedPriceInput) :
    (decodedPricePrefix input.graph).length = (decodedPriceCap input.vertices).length+(decodedPriceGraph input.graph).length+2 := by
  simp only [decodedPricePrefix,List.length_cons,List.length_append,List.length_nil]
  omega

private theorem decodedPriceInputLength (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestDecodedPrice input).length =
      (decodedPricePrefix input.graph).length+(encodeSteinerUnaryForestArcHeader (decodedPriceFields input)).length := by
  simp only [encodeSteinerUnaryForestDecodedPrice,List.length_append,List.length_map]

private def decodedPricePairWord (input : SteinerForestDecodedPriceInput) : List SteinerForestArcHeaderSymbol :=
  encodeSteinerUnaryForestArcHeader (decodedPriceFields input)

private def decodedPricePrepare (input : SteinerForestDecodedPriceInput) :
    let word := encodeSteinerUnaryForestDecodedPrice input
    let front := decodedPricePrefix input.graph
    DecodedPriceRun (decodedPriceCfg (some .cap) 27 word [])
      (decodedPriceCfg (some (.queries DecodedPriceQueries.main)) 27
        ((decodedPricePairWord input).map decodedPriceWrite) front.reverse) front.length := by
  let C := decodedPriceCap input.vertices
  let G := decodedPriceGraph input.graph
  let D := (decodedPricePairWord input).map decodedPriceWrite
  let E := decodedPriceSeparator
  let P := decodedPricePrefix input.graph
  let tail := G++E::D
  let raw := encodeSteinerUnaryForestDecodedPrice input
  let initial := decodedPriceTapes 27 raw []
  let staged := decodedPriceTapes 27 tail (E::C.reverse)
  let archived := decodedPriceTapes 27 D P.reverse
  let capPart := decodedPriceArchiveMove true
  let graphPart := decodedPriceArchiveMove false
  have original : raw = C++E::tail := by
    simp only [raw,encodeSteinerUnaryForestDecodedPrice,decodedPricePrefix,C,G,D,decodedPricePairWord,tail,E,
      List.append_assoc,List.cons_append,List.nil_append]
  have capRead := capPart.run (host := decodedPriceProgram) rfl C (E::tail) initial
    (by change raw = _; exact original) (decodedPriceAllowed true _)
    rfl
  have capTape : capPart.afterTapes C (E::tail) initial = staged := by
    funext slot
    fin_cases slot <;> first | rfl | exact congrArg (List.cons E) (List.append_nil _)
  rw [capTape] at capRead
  have graphRead := graphPart.run (host := decodedPriceProgram) rfl G (E::D) staged rfl
    (decodedPriceAllowed false _) rfl
  have prefixWord : E::(G.reverse++E::C.reverse) = P.reverse := by
    simp only [P,decodedPricePrefix,C,G,E,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
      List.cons_append]
  have graphTape : graphPart.afterTapes G (E::D) staged = archived := by
    funext slot
    fin_cases slot <;> first | rfl | exact prefixWord
  rw [graphTape] at graphRead
  have size : P.length = C.length+G.length+2 := decodedPricePrefixLength input
  apply decodedPriceWithin (decodedPriceThen capRead graphRead)
  change C.length+1+(G.length+1) ≤ P.length
  omega

private theorem decodedPriceDispatchStep (rows archive : List DecodedPriceSymbol) :
    steinerUnaryForestDecodedPriceMachine.step (decodedPriceCfg (some .dispatch) 26 rows archive) =
      some (decodedPriceCfg (some (if rows.head? = some decodedPriceAbsent then .reject else .attach))
        26 rows archive) := by
  change some (TM2.stepAux (decodedPriceProgram .dispatch) decodedPriceInitial (decodedPriceTapes 26 rows archive)) = _
  have atRows : decodedPriceTapes 26 rows archive 26 = rows := Function.update_self ..
  by_cases test : rows.head? = some decodedPriceAbsent
  · simp only [decodedPriceProgram,TM2.stepAux,atRows,decodedPriceRecord,test,decide_true,Bool.cond_true,
      decodedPriceGoto,ite_true]
    rfl
  · simp only [decodedPriceProgram,TM2.stepAux,atRows,decodedPriceRecord,test,decide_false,Bool.cond_false,
      decodedPriceGoto,ite_false]
    rfl

private def decodedPriceAttachRun (front rows : List DecodedPriceSymbol) :
    DecodedPriceRun (decodedPriceCfg (some .attach) 26 rows front.reverse)
      (decodedPriceCfg (some (.lookup DecodedPriceLookup.main)) 26 (front++rows) []) (front.length+1) := by
  let first := decodedPriceTapes 26 rows front.reverse
  let last := decodedPriceTapes 26 (front++rows) []
  have move := decodedPriceAttach.runAll (host := decodedPriceProgram) rfl front.reverse first rfl rfl
  have place : decodedPriceAttach.afterTapes front.reverse [] first = last := by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (·++rows) (List.reverse_reverse _)
  rw [place,List.length_reverse] at move
  exact move

private noncomputable def decodedPriceRejectRun (archive : List DecodedPriceSymbol) :
    DecodedPriceRun (decodedPriceCfg (some .reject) 26 [decodedPriceAbsent] archive)
      (decodedPriceCfg none 22 [decodedPriceAbsent] []) (archive.length+2) := by
  let before := decodedPriceTapes 26 [decodedPriceAbsent] archive
  have run := decodedPriceDrain.run (host := decodedPriceProgram) rfl before
  have size : StackTapeDrain.mass before = archive.length+1 := by
    let rest := (Finset.univ : Finset (Fin 29)).erase 26
    let length : Fin 29 → ℕ := fun slot => (before slot).length
    have archived : (28 : Fin 29) ∈ rest := by decide
    have once := Finset.sum_erase_add Finset.univ length (Finset.mem_univ (26 : Fin 29))
    have twice := Finset.sum_erase_add rest length archived
    have vacant : ∑ slot ∈ rest.erase 28, length slot = 0 := by
      refine Finset.sum_eq_zero fun slot member => ?_
      have notArchive := Finset.ne_of_mem_erase member
      have notResult := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase member)
      change slot ≠ (26 : Fin 29) at notResult
      simp only [length,before,decodedPriceTapes,Function.update_of_ne notResult,decodedPriceArchived,
        Function.update_of_ne notArchive,decodedPriceEmpty,List.length_nil]
    have rows : length 26 = 1 := rfl
    have retained : length 28 = archive.length := rfl
    change rest.sum length+length 26 = _ at once
    change _ = ∑ slot : Fin 29, length slot at once
    change (∑ slot : Fin 29, length slot) = _
    rw [← once,← twice,vacant,rows,retained]
    omega
  have atOutput : Function.update (fun _ : Fin 29 => []) 22 [decodedPriceAbsent] =
      decodedPriceTapes 22 [decodedPriceAbsent] [] := by
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime steinerUnaryForestDecodedPriceMachine.step _
    (some (⟨none,decodedPriceInitial,Function.update (fun _ : Fin 29 => []) 22 [decodedPriceAbsent]⟩ :
      steinerUnaryForestDecodedPriceMachine.Cfg)) _ at run
  rw [size,atOutput] at run
  exact decodedPriceWithin run (by omega)

private def decodedPriceFinish (word : List DecodedPriceSymbol) :
    DecodedPriceRun (decodedPriceCfg (some .finish) 22 word []) (decodedPriceCfg none 22 word []) 1 :=
  decodedPriceOne rfl

private noncomputable def decodedPriceRowFrame (input : SteinerForestDecodedPriceInput)
    (history : List (Fin input.vertices × Fin input.vertices)) : SteinerForestArcQueryFrame :=
  let endpoints := forestMetricArcEndpoints (decodedPriceArc input)
  ⟨history.map (fun edge => (edge.1.val,edge.2.val)),(endpoints.1.val,endpoints.2.val)⟩

private theorem decodedPriceQueries_exact (input : SteinerForestDecodedPriceInput) :
    steinerUnaryForestDecodedQueriesAnswer (decodedPriceFields input) =
      encodeSteinerUnaryForestArcQueryFrame
        ((forestMetricArcQueries (decodedPriceArc input)).map (decodedPriceRowFrame input)) :=
  steinerUnaryForestDecodedQueriesAnswer_index input.left input.right

private theorem decodedPricePackShared (input : SteinerForestDecodedPriceInput)
    (history : List (Fin input.vertices × Fin input.vertices)) :
    decodedPricePrefix input.graph++(encodeSteinerUnaryForestArcQueryFrame (some (decodedPriceRowFrame input history))).map
      decodedPriceWrite =
      encodeSteinerUnaryForestSharedPrice input.graph history (forestMetricArcEndpoints (decodedPriceArc input)) := by
  let frame := decodedPriceRowFrame input history
  let rows := encodeSteinerUnaryArcRows frame.history++some false::encodeSteinerUnaryArcRows [frame.price]
  let C := decodedPriceCap input.vertices
  let G := decodedPriceGraph input.graph
  let S := decodedPriceSeparator
  change (C++S::(G++[S]))++((rows.map Sum.inr).map decodedPriceWrite) =
    C++S::(G++S::rows.map (fun value => decodedPriceRaw (Sum.inr value)))
  simp only [List.map_map,Function.comp_def,decodedPriceWrite,Sum.elim_inr,List.append_assoc,List.cons_append,List.nil_append]

private theorem decodedPriceRows_notAbsent (frame : SteinerForestArcQueryFrame) :
    ((encodeSteinerUnaryForestArcQueryFrame (some frame)).map decodedPriceWrite).head? ≠ some decodedPriceAbsent := by
  let rows := encodeSteinerUnaryArcRows frame.history++some false::encodeSteinerUnaryArcRows [frame.price]
  change ((rows.map Sum.inr).map decodedPriceWrite).head? ≠ some decodedPriceAbsent
  rw [List.map_map]
  cases rows <;> simp [decodedPriceWrite,decodedPriceAbsent,decodedPriceRaw]

private noncomputable def decodedPriceRunQueries (input : SteinerForestDecodedPriceInput) :
    let raw := decodedPricePairWord input
    let result := steinerUnaryForestDecodedQueriesAnswer (decodedPriceFields input)
    let archive := (decodedPricePrefix input.graph).reverse
    DecodedPriceRun
      (decodedPriceCfg (some (.queries DecodedPriceQueries.main)) 27 (raw.map decodedPriceWrite) archive)
      (decodedPriceCfg (some .dispatch) 26 (result.map decodedPriceWrite) archive) (35*raw.length+43) := by
  let raw := decodedPricePairWord input
  let result := steinerUnaryForestDecodedQueriesAnswer (decodedPriceFields input)
  let archive := (decodedPricePrefix input.graph).reverse
  let extra := decodedPriceArchived archive
  have vacant (i : Fin 10) : extra (decodedPriceQuerySlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton decodedPriceQuerySlots decodedPriceQueryTag
    .dispatch extra vacant (initList DecodedPriceQueries raw) 0 raw (.queries DecodedPriceQueries.main)
    decodedPriceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton decodedPriceQuerySlots decodedPriceQueryTag
    .dispatch extra vacant (haltList DecodedPriceQueries result) 6 result .dispatch decodedPriceInitial rfl rfl (fun _ => rfl)
  have phase : TM2OutputsInTime DecodedPriceQueries raw (some result) (35*raw.length+43) :=
    steinerUnaryForestDecodedQueriesMachine_run (decodedPriceFields input)
  have run := StackIndexEmbedding.mountedReturn_run decodedPriceQuerySlots decodedPriceQueryTag .dispatch extra
    (base := DecodedPriceQueries.m) (host := decodedPriceProgram) (fun _ => rfl) phase
  rw [first,last] at run
  exact run

private noncomputable def decodedPriceRunLookup (input : SteinerForestDecodedPriceInput)
    (history : List (Fin input.vertices × Fin input.vertices))
    (selected : forestMetricArcQueries (decodedPriceArc input) = some history) :
    let raw := encodeSteinerUnaryForestSharedPrice input.graph history (forestMetricArcEndpoints (decodedPriceArc input))
    let answer := steinerUnaryForestDecodedPriceAnswer input
    DecodedPriceRun (decodedPriceCfg (some (.lookup DecodedPriceLookup.main)) 26 raw [])
      (decodedPriceCfg (some .finish) 22 answer []) (steinerUnaryForestSharedPriceTime raw.length) := by
  let raw := encodeSteinerUnaryForestSharedPrice input.graph history (forestMetricArcEndpoints (decodedPriceArc input))
  let answer := steinerUnaryForestDecodedPriceAnswer input
  let extra := decodedPriceArchived []
  have vacant (i : Fin 27) : extra (decodedPriceLookupSlots i) = [] := by
    have apart : decodedPriceLookupSlots i ≠ 28 := by
      intro same
      have impossible : i.val = 28 := congrArg (Fin.val : Fin 29 → ℕ) same
      omega
    exact Function.update_of_ne apart _ _
  have first := StackIndexEmbedding.mountedReturn_singleton decodedPriceLookupSlots decodedPriceLookupTag .finish
    extra vacant rfl (initList DecodedPriceLookup raw) 26 raw (.lookup DecodedPriceLookup.main) decodedPriceInitial
    rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedPriceLookupSlots decodedPriceLookupTag .finish
    extra vacant rfl (haltList DecodedPriceLookup answer) 22 answer .finish decodedPriceInitial rfl rfl (fun _ => rfl)
  have phase : TM2OutputsInTime DecodedPriceLookup raw (some answer) (steinerUnaryForestSharedPriceTime raw.length) :=
    steinerUnaryForestSharedPriceMachine_run_forest input.graph (decodedPriceArc input) history selected
  have run := StackIndexEmbedding.mountedReturn_run decodedPriceLookupSlots decodedPriceLookupTag .finish extra
    (base := DecodedPriceLookup.m) (host := decodedPriceProgram) (fun _ => rfl) phase
  rw [first,last] at run
  exact run

private theorem decodedPriceSharedTime_mono : Monotone steinerUnaryForestSharedPriceTime := by
  intro a b sizes
  have square : a^2 ≤ b^2 := by gcongr
  have packetSizes : a^2+3*a ≤ b^2+3*b := by omega
  have prices := steinerUnaryForestArcPriceTime_mono packetSizes
  unfold steinerUnaryForestSharedPriceTime
  omega

private theorem decodedPriceSharedTime_eval (X : ℕ) :
    steinerUnaryForestSharedPriceMachine_polytime.time.eval X = steinerUnaryForestSharedPriceTime X := by
  simp only [steinerUnaryForestSharedPriceMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryForestArcPriceTime_eval,
    steinerUnaryForestSharedPriceTime]

private theorem decodedPriceFieldLength {n h : ℕ} (rank : Fin (steinerForestNetworkSize n h)) :
    (encodeSteinerUnaryForestVertexFields (steinerForestRankFields n h rank.val)).length ≤ rank.val+3 := by
  rw [steinerForestRankFields_decode rank,← steinerUnaryForestVertexAnswer_index rank]
  exact steinerUnaryForestVertexAnswer_length_le h n rank.val

/-- The two decoded words and one graph frame have polynomial size at a fixed forest height. -/
theorem encodeSteinerUnaryForestDecodedPrice_length_le (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestDecodedPrice input).length ≤
      (encodeSteinerUnaryGraphHopCodes input.graph).length+input.vertices+
        2*(6*input.vertices*(input.vertices+1)^input.height)+10 := by
  rw [decodedPriceInputLength,decodedPricePrefixLength]
  simp only [decodedPriceCap,decodedPriceGraph,encodeSteinerUnaryRoundCap,encodeSteinerUnaryForestArcHeader,
    decodedPriceFields,List.length_append,List.length_cons,List.length_map,List.length_nil,List.length_replicate]
  have left := decodedPriceFieldLength input.left
  have right := decodedPriceFieldLength input.right
  have leftIndex := input.left.isLt.trans_le (steinerForestNetworkSize_le input.vertices input.height)
  have rightIndex := input.right.isLt.trans_le (steinerForestNetworkSize_le input.vertices input.height)
  omega

private theorem decodedPriceValue_le (input : SteinerForestDecodedPriceInput) {value : ℕ}
    (found : forestMetricArcPriceFromHops
      (fun e => hops input.graph.toFinset e.1 e.2) (decodedPriceArc input) = some value) :
    value ≤ input.vertices := by
  unfold forestMetricArcPriceFromHops at found
  split at found
  · contradiction
  · split at found
    · unfold steinerBoundedMetricPrice at found
      have checked := (Option.filter_eq_some_iff.mp found).2
      simpa only [Fintype.card_fin] using of_decide_eq_true checked
    · contradiction

/-- Absent and free results need one symbol, and positive prices use at most the unary vertex cap. -/
theorem steinerUnaryForestDecodedPriceAnswer_length_le (input : SteinerForestDecodedPriceInput) :
    (steinerUnaryForestDecodedPriceAnswer input).length ≤ input.vertices+1 := by
  let value := forestMetricArcPriceFromHops (fun e => hops input.graph.toFinset e.1 e.2) (decodedPriceArc input)
  change ((encodeSteinerUnaryMetricPriceResult value).map decodedPriceRaw).length ≤ _
  cases found : value with
  | none => simp [encodeSteinerUnaryMetricPriceResult]
  | some cost =>
    have bound := decodedPriceValue_le input found
    cases cost with
    | zero => simp [encodeSteinerUnaryMetricPriceResult]
    | succ cost =>
      change ((Sum.inr (some false)::List.replicate (cost+1) (Sum.inr (some true))).map decodedPriceRaw).length ≤ _
      simp only [List.length_map,List.length_cons,List.length_replicate]
      omega

/-- Linear framing followed by the original-graph price clock on the resulting frame. -/
def steinerUnaryForestDecodedPriceTime (X : ℕ) : ℕ :=
  35*X+46+steinerUnaryForestSharedPriceTime (6*X+1)

/-- The native computation returns the exact price for every pair of canonical decoded ranks. -/
noncomputable def steinerUnaryForestDecodedPriceMachine_run (input : SteinerForestDecodedPriceInput) :
    let word := encodeSteinerUnaryForestDecodedPrice input
    TM2OutputsInTime steinerUnaryForestDecodedPriceMachine word (some (steinerUnaryForestDecodedPriceAnswer input))
      (steinerUnaryForestDecodedPriceTime word.length) := by
  let word := encodeSteinerUnaryForestDecodedPrice input
  let X := word.length
  let P := decodedPricePrefix input.graph
  let D := decodedPricePairWord input
  let Q := steinerUnaryForestDecodedQueriesAnswer (decodedPriceFields input)
  have inputSize : X = P.length+D.length := decodedPriceInputLength input
  have framed := decodedPricePrepare input
  have selected := decodedPriceRunQueries input
  have before := decodedPriceThen framed selected
  change DecodedPriceRun (decodedPriceCfg (some .cap) 27 word [])
    (decodedPriceCfg (some .dispatch) 26 (Q.map decodedPriceWrite) P.reverse) (P.length+(35*D.length+43)) at before
  have outputSize : Q.length ≤ 6*D.length+1 := steinerUnaryForestDecodedQueriesAnswer_length_le (decodedPriceFields input)
  have typed : Q = encodeSteinerUnaryForestArcQueryFrame
      ((forestMetricArcQueries (decodedPriceArc input)).map (decodedPriceRowFrame input)) := decodedPriceQueries_exact input
  rw [typed] at before outputSize
  change DecodedPriceRun (initList _ word) (haltList _ (steinerUnaryForestDecodedPriceAnswer input))
    (steinerUnaryForestDecodedPriceTime X)
  rw [decodedPriceInit,decodedPriceDone]
  cases selectedShape : forestMetricArcQueries (decodedPriceArc input) with
  | none =>
    rw [selectedShape] at before
    change DecodedPriceRun (decodedPriceCfg (some .cap) 27 word [])
      (decodedPriceCfg (some .dispatch) 26 [decodedPriceAbsent] P.reverse) _ at before
    have decision : steinerUnaryForestDecodedPriceMachine.step
        (decodedPriceCfg (some .dispatch) 26 [decodedPriceAbsent] P.reverse) =
        some (decodedPriceCfg (some .reject) 26 [decodedPriceAbsent] P.reverse) :=
      decodedPriceDispatchStep [decodedPriceAbsent] P.reverse
    have clear := decodedPriceRejectRun P.reverse
    rw [List.length_reverse] at clear
    have missing : steinerUnaryForestDecodedPriceAnswer input = [decodedPriceAbsent] := by
      simp only [steinerUnaryForestDecodedPriceAnswer,forestMetricArcPriceFromHops,selectedShape,
        encodeSteinerUnaryMetricPriceResult,List.map_cons,List.map_nil,decodedPriceAbsent]
    rw [missing]
    apply decodedPriceWithin (decodedPriceThen (decodedPriceThen before (decodedPriceOne decision)) clear)
    unfold steinerUnaryForestDecodedPriceTime
    omega
  | some history =>
    let rowFrame := decodedPriceRowFrame input history
    let rows := (encodeSteinerUnaryForestArcQueryFrame (some rowFrame)).map decodedPriceWrite
    let lookup := encodeSteinerUnaryForestSharedPrice input.graph history (forestMetricArcEndpoints (decodedPriceArc input))
    rw [selectedShape,Option.map_some] at before outputSize
    change DecodedPriceRun (decodedPriceCfg (some .cap) 27 word [])
      (decodedPriceCfg (some .dispatch) 26 rows P.reverse) _ at before
    have different : rows.head? ≠ some decodedPriceAbsent := decodedPriceRows_notAbsent rowFrame
    have decision := decodedPriceOne (decodedPriceDispatchStep rows P.reverse)
    simp only [different,ite_false] at decision
    have attach := decodedPriceAttachRun P rows
    have assembled : P++rows = lookup := decodedPricePackShared input history
    rw [assembled] at attach
    have price := decodedPriceRunLookup input history selectedShape
    have final := decodedPriceFinish (steinerUnaryForestDecodedPriceAnswer input)
    have time := decodedPriceThen (decodedPriceThen (decodedPriceThen (decodedPriceThen before decision) attach) price) final
    have rowsSize : rows.length ≤ 6*D.length+1 := by
      change ((encodeSteinerUnaryForestArcQueryFrame (some rowFrame)).map decodedPriceWrite).length ≤ _
      rwa [List.length_map]
    have packedSize : lookup.length ≤ 6*X+1 := by
      rw [← assembled,List.length_append]
      omega
    have priced := decodedPriceSharedTime_mono packedSize
    apply decodedPriceWithin time
    change P.length+(35*D.length+43)+1+(P.length+1)+steinerUnaryForestSharedPriceTime lookup.length+1 ≤ _
    unfold steinerUnaryForestDecodedPriceTime
    omega

/-- The price equals the weight in the copied forest when the edge is present, and absence otherwise. -/
theorem steinerUnaryForestDecodedPriceAnswer_weight (input : SteinerForestDecodedPriceInput) :
    let arc := ((steinerForestNetworkIndex input.vertices input.height).symm input.left,
      (steinerForestNetworkIndex input.vertices input.height).symm input.right)
    steinerUnaryForestDecodedPriceAnswer input =
      (encodeSteinerUnaryMetricPriceResult
        (if arc ∈ (heightForest input.graph.toFinset input.height).map (forestNetworkCopy.prodMap forestNetworkCopy)
          then some (forestNetworkWeight input.graph.toFinset arc) else none)).map decodedPriceRaw := by
  have price := forestMetricArcPriceFromHops_refines input.graph.toFinset
    (fun e => hops input.graph.toFinset e.1 e.2) (fun _ => rfl) (decodedPriceArc input)
  exact congrArg (fun result => (encodeSteinerUnaryMetricPriceResult result).map decodedPriceRaw) price

/-- Pricing from the shared graph and canonical decoded records has a uniform transition polynomial. -/
noncomputable def steinerUnaryForestDecodedPriceMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestDecodedPrice id steinerUnaryForestDecodedPriceAnswer where
  tm := steinerUnaryForestDecodedPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    Polynomial.C 35*X+Polynomial.C 46+
      steinerUnaryForestSharedPriceMachine_polytime.time.comp (Polynomial.C 6*X+Polynomial.C 1)
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,decodedPriceSharedTime_eval,steinerUnaryForestDecodedPriceTime]
      using steinerUnaryForestDecodedPriceMachine_run input


/-- The cap and original graph words that precede a priced forest candidate. -/
def encodeSteinerUnaryForestPriceGraph (input : SteinerForestDecodedPriceInput) : List SteinerForestArcPriceSymbol :=
  decodedPricePrefix input.graph

/-- Embed a symbol of the decoded pair format in the original graph pricing format. -/
def embedSteinerUnaryForestRankSymbol (symbol : SteinerForestArcHeaderSymbol) : SteinerForestArcPriceSymbol :=
  decodedPriceWrite symbol

/-- Recover the smaller alphabet on a tape reserved for rank frames. -/
def readSteinerUnaryForestRankSymbol (symbol : SteinerForestArcPriceSymbol) : Option SteinerForestArcHeaderSymbol :=
  decodedPriceRead symbol

theorem read_embedSteinerUnaryForestRankSymbol (symbol : SteinerForestArcHeaderSymbol) :
    readSteinerUnaryForestRankSymbol (embedSteinerUnaryForestRankSymbol symbol) = some symbol := by
  cases symbol <;> rfl

theorem encodeSteinerUnaryForestDecodedPrice_eq (input : SteinerForestDecodedPriceInput) :
    encodeSteinerUnaryForestDecodedPrice input =
      encodeSteinerUnaryForestPriceGraph input++
        (encodeSteinerUnaryForestArcHeader
          (steinerForestRankFields input.vertices input.height input.left.val,
            steinerForestRankFields input.vertices input.height input.right.val)).map embedSteinerUnaryForestRankSymbol :=
  rfl

theorem encodeSteinerUnaryForestPriceGraph_length (input : SteinerForestDecodedPriceInput) :
    (encodeSteinerUnaryForestPriceGraph input).length = input.vertices+(encodeSteinerUnaryGraphHopCodes input.graph).length+3 := by
  rw [encodeSteinerUnaryForestPriceGraph,decodedPricePrefixLength]
  simp only [decodedPriceCap,decodedPriceGraph,encodeSteinerUnaryRoundCap,List.length_map,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
  omega

theorem encodeSteinerUnaryForestPriceGraph_ne_flag (input : SteinerForestDecodedPriceInput)
    {symbol : SteinerForestArcPriceSymbol} (present : symbol ∈ encodeSteinerUnaryForestPriceGraph input) (flag : Bool) :
    symbol ≠ Sum.inl flag := by
  simp only [encodeSteinerUnaryForestPriceGraph,decodedPricePrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with member | rfl | member | rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    simp [decodedPriceRaw]
  · simp [decodedPriceSeparator]
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    simp [decodedPriceRaw]
  · simp [decodedPriceSeparator]

theorem steinerUnaryForestDecodedPriceTime_mono : Monotone steinerUnaryForestDecodedPriceTime := by
  intro a b lengths
  have shared := decodedPriceSharedTime_mono (show 6*a+1 ≤ 6*b+1 by omega)
  unfold steinerUnaryForestDecodedPriceTime
  omega

theorem steinerUnaryForestDecodedPriceTime_eval (X : ℕ) :
    steinerUnaryForestDecodedPriceMachine_polytime.time.eval X = steinerUnaryForestDecodedPriceTime X := by
  simp only [steinerUnaryForestDecodedPriceMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,decodedPriceSharedTime_eval,steinerUnaryForestDecodedPriceTime]

/-- The reusable cap and graph prefix needs no candidate ranks. -/
def encodeSteinerUnaryForestPriceGraphShared {vertices : ℕ} (graph : List (Fin vertices × Fin vertices)) :
    List SteinerForestArcPriceSymbol :=
  decodedPricePrefix graph

/-- This shared graph word is exactly the prefix of each ranked price input. -/
theorem encodeSteinerUnaryForestPriceGraph_eq_shared (input : SteinerForestDecodedPriceInput) :
    encodeSteinerUnaryForestPriceGraph input = encodeSteinerUnaryForestPriceGraphShared input.graph := rfl

/-- The original graph word includes its unary cap and two boundaries. -/
theorem encodeSteinerUnaryForestPriceGraphShared_length {vertices : ℕ} (graph : List (Fin vertices × Fin vertices)) :
    (encodeSteinerUnaryForestPriceGraphShared graph).length = vertices+(encodeSteinerUnaryGraphHopCodes graph).length+3 := by
  simp only [encodeSteinerUnaryForestPriceGraphShared,decodedPricePrefix,decodedPriceCap,decodedPriceGraph,
    encodeSteinerUnaryRoundCap,List.length_map,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end OnlineReachabilityPreservers
