import OnlineReachabilityPreservers.SteinerUnaryForestWeightedStartupMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Compute the complete fixed weighted startup and its intrinsic flags from one original graph word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ForestOriginalStartupSymbol := SteinerForestWeightedStartupSymbol
private def originalStartupCardWrite (value : Option Bool) : ForestOriginalStartupSymbol :=
  steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol value)

/-- Put dimension and rank fields in their shared alphabet while keeping the priced output fields distinct. -/
def steinerForestOriginalStartupPriceSymbol : SteinerForestPriceTableSymbol → ForestOriginalStartupSymbol
  | .inr (.inl (.inr (.inr (.inr (.inr value))))) => originalStartupCardWrite value
  | symbol => Sum.inr symbol

private abbrev originalStartupPriceWrite := steinerForestOriginalStartupPriceSymbol
private def originalStartupReadCardSymbol : ForestOriginalStartupSymbol → Option (Option Bool)
  | .inl (.inl (.inr (.inl (.inr (.inr value))))) => some value
  | _ => none
private def originalStartupReadPrice : ForestOriginalStartupSymbol → Option SteinerForestPriceTableSymbol
  | .inr symbol => some symbol
  | symbol => (originalStartupReadCardSymbol symbol).map steinerForestPriceTableRankSymbol

private theorem originalStartupReadPrice_write (value : SteinerForestPriceTableSymbol) :
    originalStartupReadPrice (originalStartupPriceWrite value) = some value := by
  change originalStartupReadPrice (steinerForestOriginalStartupPriceSymbol value) = some value
  unfold steinerForestOriginalStartupPriceSymbol
  split <;> rfl

private def originalStartupCardWord (h n : ℕ) : List ForestOriginalStartupSymbol :=
  (encodeSteinerUnaryForestCardinality h n).map originalStartupCardWrite
private def originalStartupGraphMark : ForestOriginalStartupSymbol := Sum.inr (steinerForestPriceTableInputSymbol (.inl ()))
private def originalStartupGraphWord {n : ℕ} (graph : List (Fin n × Fin n)) : List ForestOriginalStartupSymbol :=
  (encodeSteinerUnaryForestPriceGraphShared graph).map
    (originalStartupPriceWrite ∘ steinerForestPriceTableInputSymbol ∘ Sum.inr)

/-- The original graph, original vertex count, and forest height are supplied in one word. -/
def encodeSteinerUnaryForestOriginalStartup {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) : List ForestOriginalStartupSymbol :=
  (encodeSteinerUnaryForestPriceFields h graph).map originalStartupPriceWrite

/-- The exact weighted trace prefix with a separate intrinsic mask ready for the chronological phase. -/
noncomputable def steinerUnaryForestOriginalStartupAnswer {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    List ForestOriginalStartupSymbol :=
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h []
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  steinerUnaryForestWeightedStartupAnswer prepared.prices prepared.paid flags

private theorem originalStartupInput_words {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    encodeSteinerUnaryForestOriginalStartup h graph = originalStartupCardWord h n++originalStartupGraphMark::originalStartupGraphWord graph := by
  simp only [encodeSteinerUnaryForestOriginalStartup,encodeSteinerUnaryForestPriceFields,encodeSteinerUnaryForestPriceInput,
    List.map_map,List.map_cons,List.map_append]
  change originalStartupCardWord h n++originalStartupGraphMark::
    (((encodeSteinerUnaryForestPriceGraphShared graph).map (Sum.inr : _ → SteinerForestPriceFramesSymbol)).map
      (originalStartupPriceWrite ∘ steinerForestPriceTableInputSymbol)) = _
  simp only [List.map_map,originalStartupGraphWord]
  rfl

private theorem originalStartupPriceAnswer_word {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestPriceFieldsAnswer h graph).map originalStartupPriceWrite =
      (steinerUnaryForestPriceFieldsAnswer h graph).map Sum.inr := by
  rw [steinerUnaryForestPriceFieldsAnswer_requests h graph []]
  simp only [encodeSteinerUnaryForestWeightedFields,List.map_append,List.map_cons,List.map_map]
  rfl

private abbrev ForestOriginalStartupCard := steinerUnaryForestCardinalityMachine
private abbrev ForestOriginalStartupPrice := steinerUnaryForestPriceFieldsMachine
private abbrev ForestOriginalStartupAdapter := steinerUnaryForestWeightedStartupMachine
private instance : Fintype ForestOriginalStartupCard.Λ := ForestOriginalStartupCard.ΛFin
private instance : Fintype ForestOriginalStartupCard.σ := ForestOriginalStartupCard.σFin
private instance : Fintype ForestOriginalStartupPrice.Λ := ForestOriginalStartupPrice.ΛFin
private instance : Fintype ForestOriginalStartupPrice.σ := ForestOriginalStartupPrice.σFin
private instance : Fintype ForestOriginalStartupAdapter.Λ := ForestOriginalStartupAdapter.ΛFin
private instance : Fintype ForestOriginalStartupAdapter.σ := ForestOriginalStartupAdapter.σFin

private inductive ForestOriginalStartupLabel where
  | readCard | reverseGraph | restoreGraph | copyCard | restoreCard | feedCard
  | cardinality (state : ForestOriginalStartupCard.Λ) | saveSize
  | prices (state : ForestOriginalStartupPrice.Λ) | reversePrices | packPrices | packSize
  | adapt (state : ForestOriginalStartupAdapter.Λ) | finish
  deriving Fintype
private abbrev ForestOriginalStartupRegister := Option ForestOriginalStartupSymbol × ForestOriginalStartupCard.σ ×
  ForestOriginalStartupPrice.σ × ForestOriginalStartupAdapter.σ
private abbrev ForestOriginalStartupCode := StackMachineTag.Program (Fin 42) ForestOriginalStartupSymbol
  ForestOriginalStartupLabel ForestOriginalStartupRegister
private abbrev ForestOriginalStartupTapes := Fin 42 → List ForestOriginalStartupSymbol

private def originalStartupRecord (seen : Option ForestOriginalStartupSymbol) : ForestOriginalStartupRegister :=
  (seen,ForestOriginalStartupCard.initialState,ForestOriginalStartupPrice.initialState,ForestOriginalStartupAdapter.initialState)
private def originalStartupInitial := originalStartupRecord none
private def originalStartupCardSlots : Fin 11 ↪ Fin 42 := Fin.castLEEmb (by decide)
private def originalStartupPriceSlots : Fin 38 ↪ Fin 42 := Fin.castLEEmb (by decide)
private def originalStartupAdapterSlots : Fin 5 ↪ Fin 42 := Fin.castLEEmb (by decide)

private def originalStartupCardTag : StackMachineTag (Option Bool) ForestOriginalStartupSymbol
    ForestOriginalStartupCard.Λ ForestOriginalStartupLabel ForestOriginalStartupCard.σ ForestOriginalStartupRegister where
  writeSymbol := originalStartupCardWrite
  readSymbol := originalStartupReadCardSymbol
  writeLabel := .cardinality
  writeRegister state := (none,state,ForestOriginalStartupPrice.initialState,ForestOriginalStartupAdapter.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalStartupPriceTag : StackMachineTag SteinerForestPriceTableSymbol ForestOriginalStartupSymbol
    ForestOriginalStartupPrice.Λ ForestOriginalStartupLabel ForestOriginalStartupPrice.σ ForestOriginalStartupRegister where
  writeSymbol := originalStartupPriceWrite
  readSymbol := originalStartupReadPrice
  writeLabel := .prices
  writeRegister state := (none,ForestOriginalStartupCard.initialState,state,ForestOriginalStartupAdapter.initialState)
  readRegister state := state.2.2.1
  read_written_symbol := originalStartupReadPrice_write
  read_written_register _ := rfl

private def originalStartupAdapterTag : StackMachineTag ForestOriginalStartupSymbol ForestOriginalStartupSymbol
    ForestOriginalStartupAdapter.Λ ForestOriginalStartupLabel ForestOriginalStartupAdapter.σ ForestOriginalStartupRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .adapt
  writeRegister state := (none,ForestOriginalStartupCard.initialState,ForestOriginalStartupPrice.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalStartupMove (source destination : Fin 42) (apart : source ≠ destination)
    (delimiter : Option ForestOriginalStartupSymbol) (insert : List ForestOriginalStartupSymbol)
    (again after : ForestOriginalStartupLabel) :
    StackPrefixMove (Fin 42) ForestOriginalStartupSymbol ForestOriginalStartupLabel ForestOriginalStartupRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := originalStartupInitial
  record := originalStartupRecord
  read := Prod.fst
  read_record _ := rfl

private def originalStartupReadCard := originalStartupMove 38 39 (by decide)
  (some originalStartupGraphMark) [] .readCard .reverseGraph
private def originalStartupReverseGraph := originalStartupMove 38 41 (by decide) none [] .reverseGraph .restoreGraph
private def originalStartupRestoreGraph := originalStartupMove 41 11 (by decide) none [originalStartupGraphMark] .restoreGraph .copyCard
private def originalStartupFeedCard := originalStartupMove 39 8 (by decide) none [] .feedCard (.cardinality ForestOriginalStartupCard.main)
private def originalStartupSaveSize := originalStartupMove 4 40 (by decide) none [] .saveSize (.prices ForestOriginalStartupPrice.main)
private def originalStartupReversePrices := originalStartupMove 6 41 (by decide) none [] .reversePrices .packPrices
private def originalStartupPackPrices := originalStartupMove 41 0 (by decide) none [steinerForestWeightedStartupBoundary] .packPrices .packSize
private def originalStartupPackSize := originalStartupMove 40 0 (by decide) none [] .packSize (.adapt ForestOriginalStartupAdapter.main)
private def originalStartupCopyCard : StackWordCopy (Fin 42) ForestOriginalStartupSymbol ForestOriginalStartupLabel ForestOriginalStartupRegister where
  source := 39
  scratch := 41
  destination := 11
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyCard
  restore := .restoreCard
  after := some .feedCard
  initial := originalStartupInitial
  record := originalStartupRecord
  read := Prod.fst
  read_record _ := rfl

private def originalStartupProgram : ForestOriginalStartupLabel → ForestOriginalStartupCode
  | .readCard => originalStartupReadCard.code
  | .reverseGraph => originalStartupReverseGraph.code
  | .restoreGraph => originalStartupRestoreGraph.code
  | .copyCard => originalStartupCopyCard.scanCode
  | .restoreCard => originalStartupCopyCard.restorePart.code
  | .feedCard => originalStartupFeedCard.code
  | .cardinality state => StackIndexEmbedding.statement originalStartupCardSlots
    (originalStartupCardTag.returningStatement .saveSize (ForestOriginalStartupCard.m state))
  | .saveSize => originalStartupSaveSize.code
  | .prices state => StackIndexEmbedding.statement originalStartupPriceSlots
    (originalStartupPriceTag.returningStatement .reversePrices (ForestOriginalStartupPrice.m state))
  | .reversePrices => originalStartupReversePrices.code
  | .packPrices => originalStartupPackPrices.code
  | .packSize => originalStartupPackSize.code
  | .adapt state => StackIndexEmbedding.statement originalStartupAdapterSlots
    (originalStartupAdapterTag.returningStatement .finish (ForestOriginalStartupAdapter.m state))
  | .finish => load (fun _ => originalStartupInitial) halt

/-- Compute the original graph's cardinality, boot price rows, paid keys and reusable intrinsic flags. -/
abbrev steinerUnaryForestOriginalStartupMachine : FinTM2 where
  K := Fin 42
  k₀ := 38
  k₁ := 4
  Γ _ := ForestOriginalStartupSymbol
  Λ := ForestOriginalStartupLabel
  σ := ForestOriginalStartupRegister
  m := originalStartupProgram
  main := .readCard
  initialState := originalStartupInitial

private structure ForestOriginalStartupWords where
  adapter : List ForestOriginalStartupSymbol := []
  result : List ForestOriginalStartupSymbol := []
  calculated : List ForestOriginalStartupSymbol := []
  card : List ForestOriginalStartupSymbol := []
  graph : List ForestOriginalStartupSymbol := []
  raw : List ForestOriginalStartupSymbol := []
  cardArchive : List ForestOriginalStartupSymbol := []
  sizeArchive : List ForestOriginalStartupSymbol := []
  scratch : List ForestOriginalStartupSymbol := []

private def originalStartupTapes (words : ForestOriginalStartupWords) (port : Fin 42) : List ForestOriginalStartupSymbol :=
  match port.val with
  | 0 => words.adapter
  | 4 => words.result
  | 6 => words.calculated
  | 8 => words.card
  | 11 => words.graph
  | 38 => words.raw
  | 39 => words.cardArchive
  | 40 => words.sizeArchive
  | 41 => words.scratch
  | _ => []

private def originalStartupCfg (label : Option ForestOriginalStartupLabel) (words : ForestOriginalStartupWords) :
    steinerUnaryForestOriginalStartupMachine.Cfg := ⟨label,originalStartupInitial,originalStartupTapes words⟩
private abbrev ForestOriginalStartupRun (a b : steinerUnaryForestOriginalStartupMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalStartupMachine.step a (some b) clock
private def originalStartupThen {a b c : steinerUnaryForestOriginalStartupMachine.Cfg} {x y : ℕ}
    (first : ForestOriginalStartupRun a b x) (next : ForestOriginalStartupRun b c y) : ForestOriginalStartupRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def originalStartupWithin {a b : steinerUnaryForestOriginalStartupMachine.Cfg} {x y : ℕ}
    (run : ForestOriginalStartupRun a b x) (fits : x ≤ y) : ForestOriginalStartupRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩
private theorem originalStartupCfg_ext {a b : steinerUnaryForestOriginalStartupMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ port, a.stk port = b.stk port) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private def originalStartupWholeMove
    (part : StackPrefixMove (Fin 42) ForestOriginalStartupSymbol ForestOriginalStartupLabel ForestOriginalStartupRegister)
    (code : originalStartupProgram part.again = part.code) (plain : part.delimiter = none) (reset : part.initial = originalStartupInitial)
    (word : List ForestOriginalStartupSymbol) (before after : ForestOriginalStartupWords)
    (source : originalStartupTapes before part.source = word)
    (arranged : part.afterTapes word [] (originalStartupTapes before) = originalStartupTapes after) :
    ForestOriginalStartupRun (originalStartupCfg (some part.again) before) (originalStartupCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := originalStartupProgram) code word (originalStartupTapes before) source plain
  rw [arranged,reset] at run
  exact run

private def originalStartupPrepare {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalStartup h graph
    ForestOriginalStartupRun (originalStartupCfg (some .readCard) {raw := raw})
      (originalStartupCfg (some (.cardinality ForestOriginalStartupCard.main)) {card := originalStartupCardWord h n,graph := raw})
      (4*raw.length+2) := by
  let raw := encodeSteinerUnaryForestOriginalStartup h graph
  let C := originalStartupCardWord h n
  let G := originalStartupGraphWord graph
  let D := originalStartupGraphMark
  let initial : ForestOriginalStartupWords := {raw := C++D::G}
  let read : ForestOriginalStartupWords := {raw := G,cardArchive := C.reverse}
  let moved : ForestOriginalStartupWords := {cardArchive := C.reverse,scratch := G.reverse}
  let withGraph : ForestOriginalStartupWords := {cardArchive := C.reverse,graph := D::G}
  let copied : ForestOriginalStartupWords := {cardArchive := C.reverse,graph := raw}
  let final : ForestOriginalStartupWords := {card := C,graph := raw}
  have allowed (symbol : ForestOriginalStartupSymbol) (present : symbol ∈ C) : originalStartupReadCard.accept (some symbol) = true := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    cases value with
    | none => rfl
    | some bit => cases bit <;> rfl
  have first := originalStartupReadCard.run (host := originalStartupProgram) rfl C (D::G) (originalStartupTapes initial) rfl allowed rfl
  have readEq : originalStartupReadCard.afterTapes C (D::G) (originalStartupTapes initial) = originalStartupTapes read := by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _
  rw [readEq] at first
  have reverse := originalStartupWholeMove originalStartupReverseGraph rfl rfl rfl G read moved rfl (by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _)
  have restore := originalStartupWholeMove originalStartupRestoreGraph rfl rfl rfl G.reverse moved withGraph rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (List.cons D) ((List.append_nil _).trans (List.reverse_reverse G)))
  have copy := originalStartupCopyCard.run (host := originalStartupProgram) rfl rfl C.reverse (originalStartupTapes withGraph) rfl rfl
  have word : raw = C++D::G := originalStartupInput_words h graph
  have copyEq : Function.update (originalStartupTapes withGraph) originalStartupCopyCard.destination
      (C.reverse.reverse++originalStartupTapes withGraph originalStartupCopyCard.destination) = originalStartupTapes copied := by
    funext port
    fin_cases port <;> first | rfl | exact (congrArg (· ++ D::G) (List.reverse_reverse C)).trans word.symm
  rw [copyEq] at copy
  have feed := originalStartupWholeMove originalStartupFeedCard rfl rfl rfl C.reverse copied final rfl (by
    funext port
    fin_cases port <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse C))
  have run := originalStartupThen (originalStartupThen (originalStartupThen (originalStartupThen first reverse) restore) copy) feed
  change ForestOriginalStartupRun (originalStartupCfg (some .readCard) {raw := C++D::G})
    (originalStartupCfg (some (.cardinality ForestOriginalStartupCard.main)) final) _ at run
  rw [← word] at run
  apply originalStartupWithin run
  simp only [List.length_reverse]
  have size : raw.length = C.length+G.length+1 := by
    rw [word]
    simp only [List.length_append,List.length_cons]
    omega
  change C.length+1+(G.length+1)+(G.length+1)+(2*C.length+2)+(C.length+1) ≤ 4*raw.length+2
  omega

private noncomputable def originalStartupCardClock (h : ℕ) : Polynomial ℕ := (steinerUnaryForestCardinalityMachine_polytime h).time
private noncomputable def originalStartupPriceClock (h : ℕ) : Polynomial ℕ := (steinerUnaryForestPriceFieldsMachine_polytime h).time

private noncomputable def originalStartupCardRun (h n : ℕ) (graphWord : List ForestOriginalStartupSymbol) :
    let raw := encodeSteinerUnaryForestCardinality h n
    let output := (steinerUnaryForestCardinalityAnswer h n).map originalStartupCardWrite
    ForestOriginalStartupRun
      (originalStartupCfg (some (.cardinality ForestOriginalStartupCard.main)) {card := originalStartupCardWord h n,graph := graphWord})
      (originalStartupCfg (some .saveSize) {result := output,graph := graphWord}) ((originalStartupCardClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestCardinality h n
  let output := steinerUnaryForestCardinalityAnswer h n
  let extra := originalStartupTapes {graph := graphWord}
  have vacant (port : Fin 11) : extra (originalStartupCardSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalStartupCardSlots originalStartupCardTag .saveSize
    extra vacant (initList ForestOriginalStartupCard raw) 8 raw (.cardinality ForestOriginalStartupCard.main)
    originalStartupInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalStartupCardSlots originalStartupCardTag .saveSize
    extra vacant (haltList ForestOriginalStartupCard output) 4 output .saveSize originalStartupInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime ForestOriginalStartupCard raw (some output) ((originalStartupCardClock h).eval raw.length) := by
    simpa only [originalStartupCardClock,steinerUnaryForestCardinalityMachine_polytime,Equiv.refl,id_eq,List.map_id_fun] using
      (steinerUnaryForestCardinalityMachine_polytime h).outputsFun n
  have run := StackIndexEmbedding.mountedReturn_run originalStartupCardSlots originalStartupCardTag .saveSize extra
    (base := ForestOriginalStartupCard.m) (host := originalStartupProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have source : Function.update extra (originalStartupCardSlots 8) (raw.map originalStartupCardTag.writeSymbol) =
      originalStartupTapes {card := originalStartupCardWord h n,graph := graphWord} := by
    funext port
    fin_cases port <;> rfl
  have target : Function.update extra (originalStartupCardSlots 4) (output.map originalStartupCardTag.writeSymbol) =
      originalStartupTapes {result := output.map originalStartupCardWrite,graph := graphWord} := by
    funext port
    fin_cases port <;> rfl
  rw [source,target] at run
  exact run

private def originalStartupArchiveSize (result graphWord : List ForestOriginalStartupSymbol) :
    ForestOriginalStartupRun (originalStartupCfg (some .saveSize) {result := result,graph := graphWord})
      (originalStartupCfg (some (.prices ForestOriginalStartupPrice.main)) {graph := graphWord,sizeArchive := result.reverse}) (result.length+1) := by
  apply originalStartupWholeMove originalStartupSaveSize rfl rfl rfl result _ _ rfl
  funext port
  fin_cases port <;> first | rfl | exact List.append_nil _

private noncomputable def originalStartupPriceRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (sizeArchive : List ForestOriginalStartupSymbol) :
    let raw := encodeSteinerUnaryForestPriceFields h graph
    let output := steinerUnaryForestPriceFieldsAnswer h graph
    ForestOriginalStartupRun
      (originalStartupCfg (some (.prices ForestOriginalStartupPrice.main)) {graph := encodeSteinerUnaryForestOriginalStartup h graph,sizeArchive := sizeArchive})
      (originalStartupCfg (some .reversePrices) {calculated := output.map Sum.inr,sizeArchive := sizeArchive})
      ((originalStartupPriceClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestPriceFields h graph
  let output := steinerUnaryForestPriceFieldsAnswer h graph
  let extra := originalStartupTapes {sizeArchive := sizeArchive}
  have vacant (port : Fin 38) : extra (originalStartupPriceSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalStartupPriceSlots originalStartupPriceTag .reversePrices
    extra vacant (initList ForestOriginalStartupPrice raw) 11 raw (.prices ForestOriginalStartupPrice.main) originalStartupInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalStartupPriceSlots originalStartupPriceTag .reversePrices
    extra vacant (haltList ForestOriginalStartupPrice output) 6 output .reversePrices originalStartupInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime ForestOriginalStartupPrice raw (some output) ((originalStartupPriceClock h).eval raw.length) := by
    simpa only [originalStartupPriceClock,steinerUnaryForestPriceFieldsMachine_polytime,Equiv.refl,id_eq,List.map_id_fun] using
      (steinerUnaryForestPriceFieldsMachine_polytime h).outputsFun ⟨n,graph⟩
  have run := StackIndexEmbedding.mountedReturn_run originalStartupPriceSlots originalStartupPriceTag .reversePrices extra
    (base := ForestOriginalStartupPrice.m) (host := originalStartupProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have same : output.map originalStartupPriceTag.writeSymbol = output.map Sum.inr := originalStartupPriceAnswer_word h graph
  rw [same] at run
  have source : Function.update extra (originalStartupPriceSlots 11) (raw.map originalStartupPriceTag.writeSymbol) =
      originalStartupTapes {graph := encodeSteinerUnaryForestOriginalStartup h graph,sizeArchive := sizeArchive} := by
    funext port
    fin_cases port <;> rfl
  have target : Function.update extra (originalStartupPriceSlots 6) (output.map Sum.inr) =
      originalStartupTapes {calculated := output.map Sum.inr,sizeArchive := sizeArchive} := by
    funext port
    fin_cases port <;> rfl
  rw [source,target] at run
  exact run

private def originalStartupPack (size fields : List ForestOriginalStartupSymbol) :
    ForestOriginalStartupRun (originalStartupCfg (some .reversePrices) {calculated := fields,sizeArchive := size.reverse})
      (originalStartupCfg (some (.adapt ForestOriginalStartupAdapter.main)) {adapter := size++steinerForestWeightedStartupBoundary::fields})
      (2*fields.length+size.length+3) := by
  let D := steinerForestWeightedStartupBoundary
  let raw : ForestOriginalStartupWords := {calculated := fields,sizeArchive := size.reverse}
  let marked : ForestOriginalStartupWords := {sizeArchive := size.reverse,scratch := fields.reverse}
  let partialFields : ForestOriginalStartupWords := {sizeArchive := size.reverse,adapter := D::fields}
  let final : ForestOriginalStartupWords := {adapter := size++D::fields}
  have reverse := originalStartupWholeMove originalStartupReversePrices rfl rfl rfl fields raw marked rfl (by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _)
  have packFields := originalStartupWholeMove originalStartupPackPrices rfl rfl rfl fields.reverse marked partialFields rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (List.cons D) ((List.append_nil _).trans (List.reverse_reverse fields)))
  have packSize := originalStartupWholeMove originalStartupPackSize rfl rfl rfl size.reverse partialFields final rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (· ++ D::fields) (List.reverse_reverse size))
  apply originalStartupWithin (originalStartupThen (originalStartupThen reverse packFields) packSize)
  simp only [List.length_reverse]
  omega

private noncomputable def originalStartupAdapterRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let prepared := steinerUnaryWeightedForestInput G h []
    let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    let raw := encodeSteinerUnaryForestWeightedStartup prepared.prices prepared.paid flags
    ForestOriginalStartupRun (originalStartupCfg (some (.adapt ForestOriginalStartupAdapter.main)) {adapter := raw})
      (originalStartupCfg (some .finish) {result := steinerUnaryForestOriginalStartupAnswer h graph}) (steinerUnaryForestWeightedStartupTime raw.length) := by
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h []
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let raw := encodeSteinerUnaryForestWeightedStartup prepared.prices prepared.paid flags
  let output := steinerUnaryForestOriginalStartupAnswer h graph
  let extra := originalStartupTapes {}
  have vacant (port : Fin 5) : extra (originalStartupAdapterSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalStartupAdapterSlots originalStartupAdapterTag .finish
    extra vacant rfl (initList ForestOriginalStartupAdapter raw) 0 raw (.adapt ForestOriginalStartupAdapter.main)
    originalStartupInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalStartupAdapterSlots originalStartupAdapterTag .finish
    extra vacant rfl (haltList ForestOriginalStartupAdapter output) 4 output .finish originalStartupInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime ForestOriginalStartupAdapter raw (some output) (steinerUnaryForestWeightedStartupTime raw.length) :=
    steinerUnaryForestWeightedStartupMachine_run prepared.prices prepared.paid flags
  have run := StackIndexEmbedding.mountedReturn_run originalStartupAdapterSlots originalStartupAdapterTag .finish extra
    (base := ForestOriginalStartupAdapter.m) (host := originalStartupProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have source : Function.update extra (originalStartupAdapterSlots 0) raw = originalStartupTapes {adapter := raw} := by
    funext port
    fin_cases port <;> rfl
  have target : Function.update extra (originalStartupAdapterSlots 4) output = originalStartupTapes {result := output} := by
    funext port
    fin_cases port <;> rfl
  rw [source,target] at run
  exact run

private def originalStartupFinishRun (output : List ForestOriginalStartupSymbol) :
    ForestOriginalStartupRun (originalStartupCfg (some .finish) {result := output}) (originalStartupCfg none {result := output}) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private def originalStartupSizeBound (h X : ℕ) : ℕ := 6*X*(X+1)^h
private def originalStartupPriceBound (h X : ℕ) : ℕ :=
  let B := steinerUnaryForestPriceInputSizeBound h X
  3*(B+(B^2+B)+1)

private theorem originalStartupCardInput_fit {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnaryForestCardinality h n).length ≤ (encodeSteinerUnaryForestOriginalStartup h graph).length := by
  rw [originalStartupInput_words]
  simp only [originalStartupCardWord,List.length_append,List.length_cons,List.length_map]
  omega

private theorem originalStartupCardOutput_fit {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestCardinalityAnswer h n).length ≤ originalStartupSizeBound h (encodeSteinerUnaryForestOriginalStartup h graph).length := by
  have fits := originalStartupCardInput_fit h graph
  apply (steinerUnaryForestCardinalityAnswer_length_le h n).trans
  unfold originalStartupSizeBound
  gcongr

private theorem originalStartupPriceInput_size {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnaryForestPriceFields h graph).length = (encodeSteinerUnaryForestOriginalStartup h graph).length := (List.length_map ..).symm

private theorem originalStartupPriceOutput_fit {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestPriceFieldsAnswer h graph).length ≤ originalStartupPriceBound h (encodeSteinerUnaryForestOriginalStartup h graph).length := by
  rw [← originalStartupPriceInput_size]
  exact steinerUnaryForestPriceFieldsAnswer_length_le h graph

/-- The complete fixed weighted prefix and mask have a polynomial length at fixed forest height. -/
theorem steinerUnaryForestOriginalStartupAnswer_length_le {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestOriginalStartup h graph).length
    let N := 6*X*(X+1)^h
    let B := steinerUnaryForestPriceInputSizeBound h X
    (steinerUnaryForestOriginalStartupAnswer h graph).length ≤ N+3*(B+(B^2+B)+1)+2 := by
  let X := (encodeSteinerUnaryForestOriginalStartup h graph).length
  let B := steinerUnaryForestPriceInputSizeBound h X
  have card : (steinerUnaryForestCardinalityAnswer h n).length ≤ 6*X*(X+1)^h := originalStartupCardOutput_fit h graph
  have prices : (steinerUnaryForestPriceFieldsAnswer h graph).length ≤ 3*(B+(B^2+B)+1) := originalStartupPriceOutput_fit h graph
  unfold steinerUnaryForestOriginalStartupAnswer
  rw [steinerUnaryForestWeightedStartupAnswer_length,encodeSteinerUnaryForestWeightedStartup_graph h graph []]
  simp only [List.length_append,List.length_cons,List.length_map]
  change (steinerUnaryForestCardinalityAnswer h n).length+((steinerUnaryForestPriceFieldsAnswer h graph).length+1)+1 ≤
    6*X*(X+1)^h+3*(B+(B^2+B)+1)+2
  omega

private theorem originalStartupPoly_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro a b ordered
  change clock.eval a ≤ clock.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

/-- Count, price and frame the fixed startup with one polynomial at each height. -/
noncomputable def steinerUnaryForestOriginalStartupClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let N := Polynomial.C 6*X*(X+Polynomial.C 1)^h
  let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
  originalStartupCardClock h+originalStartupPriceClock h+Polynomial.C 4*X+Polynomial.C 5*N+
    Polynomial.C 15*(B+(B^2+B)+Polynomial.C 1)+Polynomial.C 11

private theorem originalStartupClock_eval (h X : ℕ) :
    (steinerUnaryForestOriginalStartupClock h).eval X = (originalStartupCardClock h).eval X+(originalStartupPriceClock h).eval X+
      4*X+5*originalStartupSizeBound h X+5*originalStartupPriceBound h X+11 := by
  simp only [steinerUnaryForestOriginalStartupClock,originalStartupSizeBound,originalStartupPriceBound,steinerUnaryForestPriceInputSizeBound,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  ring

/-- The fixed original-graph output initializes the weighted solver for every chronological request list. -/
theorem steinerUnaryForestOriginalStartupAnswer_requests {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (requests : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let prepared := steinerUnaryWeightedForestInput G h requests
    let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    steinerUnaryForestOriginalStartupAnswer h graph =
      (encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid []).map steinerForestWeightedStartupSymbol++
        steinerForestWeightedStartupBoundary::flags.map
          (fun flag => steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceFieldSymbol (some flag))) :=
  steinerUnaryForestWeightedStartupAnswer_graph h graph requests

/-- Starting from one original graph word, compute the exact fixed weighted startup and intrinsic flags. -/
noncomputable def steinerUnaryForestOriginalStartupMachine_run {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalStartup h graph
    TM2OutputsInTime steinerUnaryForestOriginalStartupMachine raw (some (steinerUnaryForestOriginalStartupAnswer h graph))
      ((steinerUnaryForestOriginalStartupClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalStartup h graph
  let output := steinerUnaryForestOriginalStartupAnswer h graph
  let X := raw.length
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h []
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let adapterInput := encodeSteinerUnaryForestWeightedStartup prepared.prices prepared.paid flags
  let size := (steinerUnaryForestCardinalityAnswer h n).map originalStartupCardWrite
  let fields := (steinerUnaryForestPriceFieldsAnswer h graph).map (Sum.inr : _ → ForestOriginalStartupSymbol)
  have openGraph := originalStartupPrepare h graph
  have count := originalStartupCardRun h n raw
  have save := originalStartupArchiveSize size raw
  have price := originalStartupPriceRun h graph size.reverse
  have pack := originalStartupPack size fields
  have exactInput : adapterInput = size++steinerForestWeightedStartupBoundary::fields :=
    encodeSteinerUnaryForestWeightedStartup_graph h graph []
  rw [← exactInput] at pack
  have adapt := originalStartupAdapterRun h graph
  have finish := originalStartupFinishRun output
  have setup := originalStartupThen (originalStartupThen openGraph count) save
  have assemble := originalStartupThen (originalStartupThen price pack) adapt
  have run := originalStartupThen (originalStartupThen setup assemble) finish
  change ForestOriginalStartupRun (originalStartupCfg (some .readCard) {raw := raw}) (originalStartupCfg none {result := output}) _ at run
  have first : initList steinerUnaryForestOriginalStartupMachine raw = originalStartupCfg (some .readCard) {raw := raw} := by
    apply originalStartupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have last : haltList steinerUnaryForestOriginalStartupMachine output = originalStartupCfg none {result := output} := by
    apply originalStartupCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  rw [← first,← last] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have countTime : (originalStartupCardClock h).eval (encodeSteinerUnaryForestCardinality h n).length ≤ (originalStartupCardClock h).eval X :=
    originalStartupPoly_mono (originalStartupCardClock h) (originalStartupCardInput_fit h graph)
  have countSize : size.length ≤ originalStartupSizeBound h X := by
    simpa only [size,List.length_map] using originalStartupCardOutput_fit h graph
  have priceSize : fields.length ≤ originalStartupPriceBound h X := by
    simpa only [fields,List.length_map] using originalStartupPriceOutput_fit h graph
  have adapterSize : adapterInput.length = size.length+fields.length+1 := by
    rw [exactInput]
    simp only [List.length_append,List.length_cons]
    omega
  change 4*X+2+(originalStartupCardClock h).eval (encodeSteinerUnaryForestCardinality h n).length+(size.length+1)+
    ((originalStartupPriceClock h).eval (encodeSteinerUnaryForestPriceFields h graph).length+
      (2*fields.length+size.length+3)+steinerUnaryForestWeightedStartupTime adapterInput.length)+1 ≤
    (steinerUnaryForestOriginalStartupClock h).eval X
  have priceInputSize : (encodeSteinerUnaryForestPriceFields h graph).length = X := originalStartupPriceInput_size h graph
  rw [priceInputSize,adapterSize,originalStartupClock_eval]
  unfold steinerUnaryForestWeightedStartupTime
  omega

/-- The original graph startup has a uniform native polynomial at fixed height. -/
noncomputable def steinerUnaryForestOriginalStartupMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalStartup h input.2)
      id (fun input => steinerUnaryForestOriginalStartupAnswer h input.2) where
  tm := steinerUnaryForestOriginalStartupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalStartupClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalStartupMachine_run h input.2

end OnlineReachabilityPreservers
