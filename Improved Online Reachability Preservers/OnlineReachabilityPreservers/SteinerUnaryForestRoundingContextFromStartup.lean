import OnlineReachabilityPreservers.SteinerUnaryWeightedRoundingContextMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Build the permanent capacity context from the actual weighted forest startup result. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ForestRoundingContextSymbol := SteinerWeightedRoundingContextSymbol
private def forestRoundingStartupMark : ForestRoundingContextSymbol := .inl (steinerForestCapacityStartupFreeSymbol (.inl ()))
private def forestRoundingStartupFree (value : SteinerForestArcHeaderSymbol) : ForestRoundingContextSymbol :=
  .inl (steinerForestCapacityStartupFreeSymbol value)
private def forestRoundingStartupBoot (value : SteinerWeightedBootSymbol) : ForestRoundingContextSymbol :=
  .inl (steinerForestCapacityStartupBootSymbol value)
private def forestRoundingStartupValue (value : Option Bool) : ForestRoundingContextSymbol := forestRoundingStartupFree (.inr value)
private def forestRoundingStartupCount (n : ℕ) : List ForestRoundingContextSymbol := (encodeSteinerUnaryArcEnumerationInput n).map forestRoundingStartupValue
private def forestRoundingStartupMask (mask : List Bool) : List ForestRoundingContextSymbol := mask.map (forestRoundingStartupValue ∘ some)

/-- The input is the original-graph startup output, with its original byte order. -/
noncomputable def encodeSteinerUnaryForestRoundingContextFromStartup {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    List ForestRoundingContextSymbol := (steinerUnaryForestOriginalStartupAnswer h graph).map Sum.inl

/-- The rounding prefix has exactly the original graph's permanent free keys and paid scale. -/
def steinerUnaryForestRoundingContextFromStartupAnswer {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    List SteinerWeightedCapacityTableSymbol :=
  steinerUnaryWeightedRoundingContextAnswer (steinerForestIndexedIntrinsicFreeRows graph.toFinset h) (forestScale graph.toFinset h)

private theorem forestRoundingStartupMaskShape (n : ℕ) (mask : List Bool) :
    (encodeSteinerUnaryForestIntrinsicFreeInput n mask).map forestRoundingStartupFree =
      forestRoundingStartupCount n++forestRoundingStartupMark::forestRoundingStartupMask mask := by
  change (((encodeSteinerUnaryArcEnumerationInput n).map (Sum.inr : Option Bool → SteinerForestArcHeaderSymbol))++
    Sum.inl ()::mask.map (fun bit => Sum.inr (some bit))).map forestRoundingStartupFree = _
  simp only [List.map_append,List.map_cons,List.map_map,forestRoundingStartupCount,forestRoundingStartupMask]
  rfl

private theorem forestRoundingStartupCountReverse (n : ℕ) : (forestRoundingStartupCount n).reverse = forestRoundingStartupCount n := by
  simp [forestRoundingStartupCount,encodeSteinerUnaryArcEnumerationInput,List.map_replicate]

private theorem forestRoundingStartupOperands {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (mask : List Bool) :
    (steinerUnaryForestCapacityStartupFieldsAnswer prices mask).map Sum.inl =
      (encodeSteinerUnaryWeightedBoot prices).map forestRoundingStartupBoot ++ forestRoundingStartupMark ::
        (forestRoundingStartupCount n++forestRoundingStartupMark::forestRoundingStartupMask mask) := by
  simp only [steinerUnaryForestCapacityStartupFieldsAnswer,List.map_append,List.map_cons,List.map_map]
  change ((encodeSteinerUnaryWeightedBoot prices).map steinerForestCapacityStartupBootSymbol).map Sum.inl ++
    forestRoundingStartupMark :: (encodeSteinerUnaryForestIntrinsicFreeInput n mask).map forestRoundingStartupFree = _
  rw [List.map_map]
  change (encodeSteinerUnaryWeightedBoot prices).map forestRoundingStartupBoot ++ forestRoundingStartupMark ::
    (encodeSteinerUnaryForestIntrinsicFreeInput n mask).map forestRoundingStartupFree = _
  rw [forestRoundingStartupMaskShape]

private theorem forestRoundingContextOperands {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    encodeSteinerUnaryWeightedRoundingContext free scale =
      forestRoundingStartupCount n++forestRoundingStartupMark::
        ((encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue++forestRoundingStartupMark::
          (encodeSteinerUnaryWeightedRoundingControls scale).map forestRoundingStartupBoot) := rfl

private abbrev ForestRoundingFields := steinerUnaryForestCapacityStartupFieldsMachine
private abbrev ForestRoundingFree := steinerUnaryForestIntrinsicFreeMachine
private abbrev ForestRoundingControls := steinerUnaryWeightedRoundingControlsMachine
private abbrev ForestRoundingSerialize := steinerUnaryWeightedRoundingContextMachine
private instance : Fintype ForestRoundingFields.Λ := ForestRoundingFields.ΛFin
private instance : Fintype ForestRoundingFields.σ := ForestRoundingFields.σFin
private instance : Fintype ForestRoundingFree.Λ := ForestRoundingFree.ΛFin
private instance : Fintype ForestRoundingFree.σ := ForestRoundingFree.σFin
private instance : Fintype ForestRoundingControls.Λ := ForestRoundingControls.ΛFin
private instance : Fintype ForestRoundingControls.σ := ForestRoundingControls.σFin
private instance : Fintype ForestRoundingSerialize.Λ := ForestRoundingSerialize.ΛFin
private instance : Fintype ForestRoundingSerialize.σ := ForestRoundingSerialize.σFin

private inductive ForestRoundingContextMove where
  | openBoot | readCount | feedCount | feedBoot | parkFree | prependFree | prependCount
  deriving DecidableEq

private instance : Fintype ForestRoundingContextMove where
  elems := {.openBoot,.readCount,.feedCount,.feedBoot,.parkFree,.prependFree,.prependCount}
  complete := by intro part; cases part <;> simp

private inductive ForestRoundingContextLabel where
  | fields (state : ForestRoundingFields.Λ) | move (part : ForestRoundingContextMove) | copyCount | restoreCopy | markMask
  | free (state : ForestRoundingFree.Λ) | controls (state : ForestRoundingControls.Λ) | markControls
  | serialize (state : ForestRoundingSerialize.Λ) | finish
  deriving Fintype

private abbrev ForestRoundingContextRegister := Option ForestRoundingContextSymbol × ForestRoundingFields.σ ×
  ForestRoundingFree.σ × ForestRoundingControls.σ × ForestRoundingSerialize.σ
private abbrev ForestRoundingContextTapes := Fin 26 → List ForestRoundingContextSymbol
private abbrev ForestRoundingContextCode := StackMachineTag.Program (Fin 26) ForestRoundingContextSymbol
  ForestRoundingContextLabel ForestRoundingContextRegister

private def forestRoundingContextRegister (seen : Option ForestRoundingContextSymbol) : ForestRoundingContextRegister :=
  (seen,ForestRoundingFields.initialState,ForestRoundingFree.initialState,ForestRoundingControls.initialState,ForestRoundingSerialize.initialState)
private def forestRoundingContextInitial := forestRoundingContextRegister none

private def forestRoundingFieldsSlots : Fin 3 ↪ Fin 26 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 26) 17).toEmbedding).trans (Equiv.swap (2 : Fin 26) 18).toEmbedding
private def forestRoundingFreeSlots : Fin 12 ↪ Fin 26 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (7 : Fin 26) 18).toEmbedding).trans (Equiv.swap (6 : Fin 26) 24).toEmbedding
private def forestRoundingControlsSlots : Fin 17 ↪ Fin 26 := Fin.castLEEmb (by decide)
private def forestRoundingSerializeSlots : Fin 3 ↪ Fin 26 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 26) 16).toEmbedding).trans (Equiv.swap (2 : Fin 26) 25).toEmbedding

private def forestRoundingFieldsTag : StackMachineTag SteinerForestWeightedStartupSymbol ForestRoundingContextSymbol
    ForestRoundingFields.Λ ForestRoundingContextLabel ForestRoundingFields.σ ForestRoundingContextRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeLabel := .fields
  writeRegister s := (none,s,ForestRoundingFree.initialState,ForestRoundingControls.initialState,ForestRoundingSerialize.initialState)
  readRegister s := s.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestRoundingFreeTag : StackMachineTag SteinerForestArcHeaderSymbol ForestRoundingContextSymbol
    ForestRoundingFree.Λ ForestRoundingContextLabel ForestRoundingFree.σ ForestRoundingContextRegister where
  writeSymbol := forestRoundingStartupFree
  readSymbol value := value.getLeft?.bind steinerForestCapacityStartupReadFree
  writeLabel := .free
  writeRegister s := (none,ForestRoundingFields.initialState,s,ForestRoundingControls.initialState,ForestRoundingSerialize.initialState)
  readRegister s := s.2.2.1
  read_written_symbol value := steinerForestCapacityStartupReadFree_symbol value
  read_written_register _ := rfl

private def forestRoundingControlsTag : StackMachineTag SteinerWeightedBootSymbol ForestRoundingContextSymbol
    ForestRoundingControls.Λ ForestRoundingContextLabel ForestRoundingControls.σ ForestRoundingContextRegister where
  writeSymbol := forestRoundingStartupBoot
  readSymbol value := value.getLeft?.bind steinerForestCapacityStartupReadBoot
  writeLabel := .controls
  writeRegister s := (none,ForestRoundingFields.initialState,ForestRoundingFree.initialState,s,ForestRoundingSerialize.initialState)
  readRegister s := s.2.2.2.1
  read_written_symbol value := steinerForestCapacityStartupReadBoot_symbol value
  read_written_register _ := rfl

private def forestRoundingSerializeTag : StackMachineTag ForestRoundingContextSymbol ForestRoundingContextSymbol
    ForestRoundingSerialize.Λ ForestRoundingContextLabel ForestRoundingSerialize.σ ForestRoundingContextRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .serialize
  writeRegister s := (none,ForestRoundingFields.initialState,ForestRoundingFree.initialState,ForestRoundingControls.initialState,s)
  readRegister s := s.2.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestRoundingMove (source target : Fin 26) (apart : source ≠ target) (delimiter : Option ForestRoundingContextSymbol)
    (inserted : List ForestRoundingContextSymbol) (part : ForestRoundingContextMove) (after : ForestRoundingContextLabel) :
    StackPrefixMove (Fin 26) ForestRoundingContextSymbol ForestRoundingContextLabel ForestRoundingContextRegister where
  source := source
  destination := target
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := some after
  initial := forestRoundingContextInitial
  record := forestRoundingContextRegister
  read := Prod.fst
  read_record _ := rfl

private def forestRoundingTransfers : ForestRoundingContextMove →
    StackPrefixMove (Fin 26) ForestRoundingContextSymbol ForestRoundingContextLabel ForestRoundingContextRegister
  | .openBoot => forestRoundingMove 18 20 (by decide) (some forestRoundingStartupMark) [] .openBoot (.move .readCount)
  | .readCount => forestRoundingMove 18 21 (by decide) (some forestRoundingStartupMark) [] .readCount .copyCount
  | .feedCount => forestRoundingMove 21 18 (by decide) none [] .feedCount (.free ForestRoundingFree.main)
  | .feedBoot => forestRoundingMove 20 4 (by decide) none [] .feedBoot (.controls ForestRoundingControls.main)
  | .parkFree => forestRoundingMove 24 20 (by decide) none [] .parkFree .markControls
  | .prependFree => forestRoundingMove 20 16 (by decide) none [forestRoundingStartupMark] .prependFree (.move .prependCount)
  | .prependCount => forestRoundingMove 23 16 (by decide) none [] .prependCount (.serialize ForestRoundingSerialize.main)

private def forestRoundingCountCopy : StackWordCopy (Fin 26) ForestRoundingContextSymbol ForestRoundingContextLabel ForestRoundingContextRegister where
  source := 21
  scratch := 22
  destination := 23
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyCount
  restore := .restoreCopy
  after := some .markMask
  initial := forestRoundingContextInitial
  record := forestRoundingContextRegister
  read := Prod.fst
  read_record _ := rfl

private def forestRoundingPutMark (slot : Fin 26) (next : ForestRoundingContextLabel) : ForestRoundingContextCode :=
  push slot (fun _ => forestRoundingStartupMark) (load (fun _ => forestRoundingContextInitial) (goto fun _ => next))

private instance : DecidableEq ForestRoundingContextSymbol :=
  @instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))

private def forestRoundingContextProgram : ForestRoundingContextLabel → ForestRoundingContextCode
  | .fields state => StackIndexEmbedding.statement forestRoundingFieldsSlots
    (forestRoundingFieldsTag.returningStatement (.move .openBoot) (ForestRoundingFields.m state))
  | .move part => (forestRoundingTransfers part).code
  | .copyCount => forestRoundingCountCopy.scanCode
  | .restoreCopy => forestRoundingCountCopy.restorePart.code
  | .markMask => forestRoundingPutMark 18 (.move .feedCount)
  | .free state => StackIndexEmbedding.statement forestRoundingFreeSlots
    (forestRoundingFreeTag.returningStatement (.move .feedBoot) (ForestRoundingFree.m state))
  | .controls state => StackIndexEmbedding.statement forestRoundingControlsSlots
    (forestRoundingControlsTag.returningStatement (.move .parkFree) (ForestRoundingControls.m state))
  | .markControls => forestRoundingPutMark 16 (.move .prependFree)
  | .serialize state => StackIndexEmbedding.statement forestRoundingSerializeSlots
    (forestRoundingSerializeTag.returningStatement .finish (ForestRoundingSerialize.m state))
  | .finish => load (fun _ => forestRoundingContextInitial) halt

/-- The native pipeline reads the startup result once and prepares a single exact capacity context. -/
abbrev steinerUnaryForestRoundingContextFromStartupMachine : FinTM2 where
  K := Fin 26
  k₀ := 17
  k₁ := 25
  Γ _ := ForestRoundingContextSymbol
  Λ := ForestRoundingContextLabel
  σ := ForestRoundingContextRegister
  m := forestRoundingContextProgram
  main := .fields ForestRoundingFields.main
  initialState := forestRoundingContextInitial

private def forestRoundingTape (fields : List (Fin 26 × List ForestRoundingContextSymbol)) : ForestRoundingContextTapes :=
  fields.foldr (fun field tapes => Function.update tapes field.1 field.2) (fun _ => [])

private def forestRoundingCfg (label : Option ForestRoundingContextLabel) (tapes : ForestRoundingContextTapes) :
    steinerUnaryForestRoundingContextFromStartupMachine.Cfg := ⟨label,forestRoundingContextInitial,tapes⟩
private abbrev ForestRoundingContextRun (a b : steinerUnaryForestRoundingContextFromStartupMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRoundingContextFromStartupMachine.step a (some b) clock

private def forestRoundingOne {a b : steinerUnaryForestRoundingContextFromStartupMachine.Cfg}
    (transition : steinerUnaryForestRoundingContextFromStartupMachine.step a = some b) : ForestRoundingContextRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def forestRoundingThen {a b c : steinerUnaryForestRoundingContextFromStartupMachine.Cfg} {x y : ℕ}
    (first : ForestRoundingContextRun a b x) (last : ForestRoundingContextRun b c y) : ForestRoundingContextRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def forestRoundingTransfer (part :
      StackPrefixMove (Fin 26) ForestRoundingContextSymbol ForestRoundingContextLabel ForestRoundingContextRegister)
    (on : forestRoundingContextProgram part.again = part.code) (word boundary : List ForestRoundingContextSymbol)
    (before after : ForestRoundingContextTapes) (shape : before part.source = word++boundary)
    (allowed : ∀ symbol ∈ word, part.accept (some symbol) = true) (stop : part.accept boundary.head? = false)
    (tapes : part.afterTapes word boundary before = after) (reset : part.initial = forestRoundingContextInitial) :
    ForestRoundingContextRun (forestRoundingCfg (some part.again) before) (forestRoundingCfg part.after after) (word.length+1) := by
  have moved := part.run on word boundary before shape allowed stop
  rw [tapes,reset] at moved
  exact moved

private def forestRoundingTransferAll (part :
      StackPrefixMove (Fin 26) ForestRoundingContextSymbol ForestRoundingContextLabel ForestRoundingContextRegister)
    (on : forestRoundingContextProgram part.again = part.code) (word : List ForestRoundingContextSymbol)
    (before after : ForestRoundingContextTapes) (shape : before part.source = word) (openEnded : part.delimiter = none)
    (tapes : part.afterTapes word [] before = after) (reset : part.initial = forestRoundingContextInitial) :
    ForestRoundingContextRun (forestRoundingCfg (some part.again) before) (forestRoundingCfg part.after after) (word.length+1) := by
  have moved := part.runAll on word before shape openEnded
  rw [tapes,reset] at moved
  exact moved

private noncomputable def forestRoundingFieldsRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let input := steinerUnaryForestOriginalStartupAnswer h graph
    let prepared := steinerUnaryWeightedForestInput graph.toFinset h []
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights graph.toFinset h)
    let output := steinerUnaryForestCapacityStartupFieldsAnswer prepared.prices mask
    ForestRoundingContextRun (forestRoundingCfg (some (.fields ForestRoundingFields.main)) (forestRoundingTape [(17,input.map Sum.inl)]))
      (forestRoundingCfg (some (.move .openBoot)) (forestRoundingTape [(18,output.map Sum.inl)])) (2*input.length+2) := by
  let input := steinerUnaryForestOriginalStartupAnswer h graph
  let prepared := steinerUnaryWeightedForestInput graph.toFinset h []
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights graph.toFinset h)
  let output := steinerUnaryForestCapacityStartupFieldsAnswer prepared.prices mask
  let spare := forestRoundingTape []
  have vacant (slot : Fin 3) : spare (forestRoundingFieldsSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingFieldsSlots forestRoundingFieldsTag (.move .openBoot)
    spare vacant (initList ForestRoundingFields input) 0 input (.fields ForestRoundingFields.main) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingFieldsSlots forestRoundingFieldsTag (.move .openBoot)
    spare vacant (haltList ForestRoundingFields output) 2 output (.move .openBoot) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestRoundingFieldsSlots forestRoundingFieldsTag (.move .openBoot) spare
    (base := ForestRoundingFields.m) (host := forestRoundingContextProgram) (fun _ => rfl)
    (steinerUnaryForestCapacityStartupFieldsMachine_fromOriginal h graph)
  rw [first,last] at run
  exact run

private def forestRoundingPrepareOperands {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (mask : List Bool) :
    let B := (encodeSteinerUnaryWeightedBoot prices).map forestRoundingStartupBoot
    let C := forestRoundingStartupCount n
    let F := forestRoundingStartupMask mask
    let input := (steinerUnaryForestCapacityStartupFieldsAnswer prices mask).map Sum.inl
    ForestRoundingContextRun (forestRoundingCfg (some (.move .openBoot)) (forestRoundingTape [(18,input)]))
      (forestRoundingCfg (some (.free ForestRoundingFree.main)) (forestRoundingTape [(18,C++forestRoundingStartupMark::F),(20,B.reverse),(23,C)]))
      (B.length+1+(C.length+1)+(2*C.length+2)+1+(C.length+1)) := by
  let B := (encodeSteinerUnaryWeightedBoot prices).map forestRoundingStartupBoot
  let C := forestRoundingStartupCount n
  let F := forestRoundingStartupMask mask
  let raw := B++forestRoundingStartupMark::(C++forestRoundingStartupMark::F)
  let T₀ := forestRoundingTape [(18,raw)]
  let T₁ := forestRoundingTape [(18,C++forestRoundingStartupMark::F),(20,B.reverse)]
  let T₂ := forestRoundingTape [(18,F),(20,B.reverse),(21,C)]
  let T₃ := forestRoundingTape [(18,F),(20,B.reverse),(21,C),(23,C)]
  let T₄ := forestRoundingTape [(18,forestRoundingStartupMark::F),(20,B.reverse),(21,C),(23,C)]
  let T₅ := forestRoundingTape [(18,C++forestRoundingStartupMark::F),(20,B.reverse),(23,C)]
  have lengthOrder : C.reverse = C := forestRoundingStartupCountReverse n
  let boot := forestRoundingTransfers .openBoot
  let count := forestRoundingTransfers .readCount
  let feed := forestRoundingTransfers .feedCount
  have bootAllowed (symbol : ForestRoundingContextSymbol) (present : symbol ∈ B) : boot.accept (some symbol) = true := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    rfl
  have countAllowed (symbol : ForestRoundingContextSymbol) (present : symbol ∈ C) : count.accept (some symbol) = true := by
    obtain ⟨value,_,rfl⟩ := List.mem_map.mp present
    rfl
  have firstTapes : boot.afterTapes B (forestRoundingStartupMark::(C++forestRoundingStartupMark::F)) T₀ = T₁ := by
    funext slot
    fin_cases slot <;> simp [boot,T₀,T₁,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,forestRoundingTape,
      Function.update]
  have first := forestRoundingTransfer boot rfl B (forestRoundingStartupMark::(C++forestRoundingStartupMark::F)) T₀ T₁
    rfl bootAllowed rfl firstTapes rfl
  have secondTapes : count.afterTapes C (forestRoundingStartupMark::F) T₁ = T₂ := by
    funext slot
    fin_cases slot <;> simp [count,T₁,T₂,lengthOrder,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,
      forestRoundingTape,Function.update]
  have second := forestRoundingTransfer count rfl C (forestRoundingStartupMark::F) T₁ T₂ rfl countAllowed rfl secondTapes rfl
  have copied := forestRoundingCountCopy.run (host := forestRoundingContextProgram) rfl rfl C T₂ rfl rfl
  have thirdTapes : Function.update T₂ (23 : Fin 26) (C.reverse++T₂ 23) = T₃ := by
    rw [lengthOrder]
    funext slot
    fin_cases slot <;> simp [T₂,T₃,forestRoundingTape,Function.update]
  change ForestRoundingContextRun (forestRoundingCfg (some .copyCount) T₂)
    (forestRoundingCfg (some .markMask) (Function.update T₂ 23 (C.reverse++T₂ 23))) (2*C.length+2) at copied
  rw [thirdTapes] at copied
  have stamped : ForestRoundingContextRun (forestRoundingCfg (some .markMask) T₃)
      (forestRoundingCfg (some (.move .feedCount)) T₄) 1 := by
    apply forestRoundingOne
    change some (forestRoundingCfg (some (.move .feedCount)) (Function.update T₃ 18 (forestRoundingStartupMark::T₃ 18))) =
      some (forestRoundingCfg (some (.move .feedCount)) T₄)
    congr 2
    funext slot
    fin_cases slot <;> simp [T₃,T₄,forestRoundingTape,Function.update]
  have fourthTapes : feed.afterTapes C [] T₄ = T₅ := by
    funext slot
    fin_cases slot <;> simp [feed,T₄,T₅,lengthOrder,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,
      forestRoundingTape,Function.update]
  have fourth := forestRoundingTransferAll feed rfl C T₄ T₅ rfl rfl fourthTapes rfl
  rw [forestRoundingStartupOperands]
  exact forestRoundingThen (forestRoundingThen (forestRoundingThen (forestRoundingThen first second) copied) stamped) fourth

private noncomputable def forestRoundingFreeRun {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (parkedBoot : List ForestRoundingContextSymbol) :
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    let count := steinerForestNetworkSize n h
    let input := encodeSteinerUnaryForestIntrinsicFreeInput count mask
    let output := steinerUnaryForestIntrinsicFreeAnswer G h
    ForestRoundingContextRun (forestRoundingCfg (some (.free ForestRoundingFree.main))
      (forestRoundingTape [(18,input.map forestRoundingStartupFree),(20,parkedBoot),(23,forestRoundingStartupCount count)]))
      (forestRoundingCfg (some (.move .feedBoot))
        (forestRoundingTape [(24,output.map forestRoundingStartupFree),(20,parkedBoot),(23,forestRoundingStartupCount count)]))
      (steinerUnaryForestIntrinsicFreeTime input.length) := by
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let count := steinerForestNetworkSize n h
  let input := encodeSteinerUnaryForestIntrinsicFreeInput count mask
  let output := steinerUnaryForestIntrinsicFreeAnswer G h
  let spare := forestRoundingTape [(20,parkedBoot),(23,forestRoundingStartupCount count)]
  have vacant (slot : Fin 12) : spare (forestRoundingFreeSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingFreeSlots forestRoundingFreeTag (.move .feedBoot)
    spare vacant (initList ForestRoundingFree input) 7 input (.free ForestRoundingFree.main) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingFreeSlots forestRoundingFreeTag (.move .feedBoot)
    spare vacant (haltList ForestRoundingFree output) 6 output (.move .feedBoot) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestRoundingFreeSlots forestRoundingFreeTag (.move .feedBoot) spare
    (base := ForestRoundingFree.m) (host := forestRoundingContextProgram) (fun _ => rfl) (steinerUnaryForestIntrinsicFreeMachine_run G h)
  rw [first,last] at run
  exact run

private def forestRoundingFeedBoot (word count keys : List ForestRoundingContextSymbol) :
    ForestRoundingContextRun (forestRoundingCfg (some (.move .feedBoot)) (forestRoundingTape [(24,keys),(20,word.reverse),(23,count)]))
      (forestRoundingCfg (some (.controls ForestRoundingControls.main)) (forestRoundingTape [(4,word),(24,keys),(23,count)]))
      (word.length+1) := by
  let move := forestRoundingTransfers .feedBoot
  let source := forestRoundingTape [(24,keys),(20,word.reverse),(23,count)]
  let target := forestRoundingTape [(4,word),(24,keys),(23,count)]
  have tapes : move.afterTapes word.reverse [] source = target := by
    funext slot
    fin_cases slot <;> simp [move,source,target,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,
      forestRoundingTape,Function.update]
  have run := forestRoundingTransferAll move rfl word.reverse source target rfl rfl tapes rfl
  rw [List.length_reverse] at run
  exact run

private noncomputable def forestRoundingControlsRun {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (keys count : List ForestRoundingContextSymbol) :
    let input := encodeSteinerUnaryWeightedBoot prices
    let output := steinerUnaryWeightedRoundingControlsAnswer prices
    ForestRoundingContextRun (forestRoundingCfg (some (.controls ForestRoundingControls.main))
      (forestRoundingTape [(4,input.map forestRoundingStartupBoot),(24,keys),(23,count)]))
      (forestRoundingCfg (some (.move .parkFree)) (forestRoundingTape [(16,output.map forestRoundingStartupBoot),(24,keys),(23,count)]))
      (steinerUnaryWeightedRoundingControlsClock.eval input.length) := by
  let input := encodeSteinerUnaryWeightedBoot prices
  let output := steinerUnaryWeightedRoundingControlsAnswer prices
  let spare := forestRoundingTape [(24,keys),(23,count)]
  have vacant (slot : Fin 17) : spare (forestRoundingControlsSlots slot) = [] := by fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingControlsSlots forestRoundingControlsTag (.move .parkFree)
    spare vacant (initList ForestRoundingControls input) 4 input (.controls ForestRoundingControls.main) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton forestRoundingControlsSlots forestRoundingControlsTag (.move .parkFree)
    spare vacant (haltList ForestRoundingControls output) 16 output (.move .parkFree) forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestRoundingControlsSlots forestRoundingControlsTag (.move .parkFree) spare
    (base := ForestRoundingControls.m) (host := forestRoundingContextProgram) (fun _ => rfl)
    (steinerUnaryWeightedRoundingControlsMachine_run prices)
  rw [first,last] at run
  exact run

private def forestRoundingAssemble {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    let C := forestRoundingStartupCount n
    let F := (encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue
    let V := (encodeSteinerUnaryWeightedRoundingControls scale).map forestRoundingStartupBoot
    ForestRoundingContextRun (forestRoundingCfg (some (.move .parkFree)) (forestRoundingTape [(16,V),(24,F),(23,C)]))
      (forestRoundingCfg (some (.serialize ForestRoundingSerialize.main))
        (forestRoundingTape [(16,encodeSteinerUnaryWeightedRoundingContext free scale)]))
      (F.length+1+1+(F.length+1)+(C.length+1)) := by
  let C := forestRoundingStartupCount n
  let F := (encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue
  let V := (encodeSteinerUnaryWeightedRoundingControls scale).map forestRoundingStartupBoot
  let T₀ := forestRoundingTape [(16,V),(24,F),(23,C)]
  let T₁ := forestRoundingTape [(16,V),(20,F.reverse),(23,C)]
  let T₂ := forestRoundingTape [(16,forestRoundingStartupMark::V),(20,F.reverse),(23,C)]
  let T₃ := forestRoundingTape [(16,forestRoundingStartupMark::(F++forestRoundingStartupMark::V)),(23,C)]
  let T₄ := forestRoundingTape [(16,C++forestRoundingStartupMark::(F++forestRoundingStartupMark::V))]
  let park := forestRoundingTransfers .parkFree
  let putFree := forestRoundingTransfers .prependFree
  let putCount := forestRoundingTransfers .prependCount
  have parkTapes : park.afterTapes F [] T₀ = T₁ := by
    funext slot
    fin_cases slot <;> simp [park,T₀,T₁,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,forestRoundingTape,Function.update]
  have parked := forestRoundingTransferAll park rfl F T₀ T₁ rfl rfl parkTapes rfl
  have stamped : ForestRoundingContextRun (forestRoundingCfg (some .markControls) T₁)
      (forestRoundingCfg (some (.move .prependFree)) T₂) 1 := by
    apply forestRoundingOne
    change some (forestRoundingCfg (some (.move .prependFree)) (Function.update T₁ 16 (forestRoundingStartupMark::T₁ 16))) =
      some (forestRoundingCfg (some (.move .prependFree)) T₂)
    congr 2
    funext slot
    fin_cases slot <;> simp [T₁,T₂,forestRoundingTape,Function.update]
  have freeTapes : putFree.afterTapes F.reverse [] T₂ = T₃ := by
    funext slot
    fin_cases slot <;> simp [putFree,T₂,T₃,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,
      forestRoundingTape,Function.update]
  have freeRun := forestRoundingTransferAll putFree rfl F.reverse T₂ T₃ rfl rfl freeTapes rfl
  rw [List.length_reverse] at freeRun
  have mirrored : C.reverse = C := forestRoundingStartupCountReverse n
  have countTapes : putCount.afterTapes C [] T₃ = T₄ := by
    funext slot
    fin_cases slot <;> simp [putCount,T₃,T₄,mirrored,StackPrefixMove.afterTapes,forestRoundingTransfers,forestRoundingMove,
      forestRoundingTape,Function.update]
  have counted := forestRoundingTransferAll putCount rfl C T₃ T₄ rfl rfl countTapes rfl
  rw [forestRoundingContextOperands]
  exact forestRoundingThen (forestRoundingThen (forestRoundingThen parked stamped) freeRun) counted

private noncomputable def forestRoundingSerializeRun {n : ℕ} (free : List (Fin n × Fin n)) (scale : ℕ) :
    let input := encodeSteinerUnaryWeightedRoundingContext free scale
    let output := (steinerUnaryWeightedRoundingContextAnswer free scale).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
    ForestRoundingContextRun (forestRoundingCfg (some (.serialize ForestRoundingSerialize.main)) (forestRoundingTape [(16,input)]))
      (forestRoundingCfg (some .finish) (forestRoundingTape [(25,output)])) (2*input.length+6) := by
  let input := encodeSteinerUnaryWeightedRoundingContext free scale
  let output := (steinerUnaryWeightedRoundingContextAnswer free scale).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := forestRoundingTape []
  have vacant (slot : Fin 3) : spare (forestRoundingSerializeSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton forestRoundingSerializeSlots forestRoundingSerializeTag .finish
    spare vacant rfl (initList ForestRoundingSerialize input) 0 input (.serialize ForestRoundingSerialize.main)
    forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton forestRoundingSerializeSlots forestRoundingSerializeTag .finish
    spare vacant rfl (haltList ForestRoundingSerialize output) 2 output .finish forestRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run forestRoundingSerializeSlots forestRoundingSerializeTag .finish spare
    (base := ForestRoundingSerialize.m) (host := forestRoundingContextProgram) (fun _ => rfl)
    (steinerUnaryWeightedRoundingContextMachine_run free scale)
  rw [first,last] at run
  exact run

private def forestRoundingFinish (word : List ForestRoundingContextSymbol) :
    ForestRoundingContextRun (forestRoundingCfg (some .finish) (forestRoundingTape [(25,word)]))
      (haltList steinerUnaryForestRoundingContextFromStartupMachine word) 1 := by
  apply forestRoundingOne
  change some (forestRoundingCfg none (forestRoundingTape [(25,word)])) = _
  congr 2
  funext slot
  fin_cases slot <;> rfl

/-- Bound the complete serializer input in terms of the weighted startup word. -/
def steinerUnaryForestRoundingContextFrameBound (size : ℕ) : ℕ := size+(size^3+size^2)+(size^2+5*size+6)+2

private theorem forestRoundingContextSizes {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let G := graph.toFinset
    let prepared := steinerUnaryWeightedForestInput G h []
    let N := steinerForestNetworkSize n h
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    let X := (encodeSteinerUnaryForestRoundingContextFromStartup h graph).length
    let free := steinerForestIndexedIntrinsicFreeRows G h
    let scale := forestScale G h
    (encodeSteinerUnaryWeightedBoot prepared.prices).length ≤ X ∧ (forestRoundingStartupCount N).length ≤ X ∧
      (encodeSteinerUnaryForestIntrinsicFreeInput N mask).length ≤ X ∧
      ((encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue).length ≤ X^3+X^2 ∧
      (encodeSteinerUnaryWeightedRoundingContext free scale).length ≤ steinerUnaryForestRoundingContextFrameBound X := by
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h []
  let N := steinerForestNetworkSize n h
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let X := (encodeSteinerUnaryForestRoundingContextFromStartup h graph).length
  let free := steinerForestIndexedIntrinsicFreeRows G h
  let scale := forestScale G h
  let B := encodeSteinerUnaryWeightedBoot prepared.prices
  let C := forestRoundingStartupCount N
  let I := encodeSteinerUnaryForestIntrinsicFreeInput N mask
  let F := (encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue
  let V := encodeSteinerUnaryWeightedRoundingControls scale
  let retained := (steinerUnaryForestCapacityStartupFieldsAnswer prepared.prices mask).map (Sum.inl (β := SteinerWeightedCapacityTableSymbol))
  have retainedSize : retained.length ≤ X := by
    simp only [retained,X,encodeSteinerUnaryForestRoundingContextFromStartup,List.length_map]
    exact steinerUnaryForestCapacityStartupFieldsAnswer_length_le prepared.prices prepared.paid mask
  have retainedShape : retained = B.map forestRoundingStartupBoot++forestRoundingStartupMark::I.map forestRoundingStartupFree := by
    change (steinerUnaryForestCapacityStartupFieldsAnswer prepared.prices mask).map Sum.inl = _
    rw [forestRoundingStartupOperands,show I.map forestRoundingStartupFree = _ from forestRoundingStartupMaskShape N mask]
  rw [retainedShape] at retainedSize
  simp only [List.length_append,List.length_cons,List.length_map] at retainedSize
  have maskSize := congrArg List.length (forestRoundingStartupMaskShape N mask)
  simp only [List.length_map,List.length_append,List.length_cons] at maskSize
  have countMeasure : C.length = N := by
    simp only [C,forestRoundingStartupCount,encodeSteinerUnaryArcEnumerationInput,List.length_map,List.length_replicate]
  have bootSize : B.length ≤ X := by omega
  have inSize : I.length ≤ X := by omega
  have countSize : C.length ≤ X := by change I.length = C.length+((forestRoundingStartupMask mask).length+1) at maskSize; omega
  have vertices : N ≤ X := countMeasure ▸ countSize
  have freeRaw := steinerUnaryForestIntrinsicFreeAnswer_length_le G h
  simp only [steinerUnaryForestIntrinsicFreeAnswer,List.length_map] at freeRaw
  have freeSize : F.length ≤ X^3+X^2 := by
    unfold F
    rw [List.length_map]
    exact freeRaw.trans (Nat.add_le_add (Nat.pow_le_pow_left vertices 3) (Nat.pow_le_pow_left vertices 2))
  have controlsRaw := steinerUnaryWeightedRoundingControlsAnswer_length_le prepared.prices
  rw [steinerUnaryWeightedRoundingControlsAnswer_forestScale G h []] at controlsRaw
  have controlsSize : V.length ≤ X^2+5*X+6 := controlsRaw.trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left bootSize 2) (Nat.mul_le_mul_left 5 bootSize)) 6)
  refine ⟨bootSize,countSize,inSize,freeSize,?_⟩
  change (encodeSteinerUnaryWeightedRoundingContext free scale).length ≤ steinerUnaryForestRoundingContextFrameBound X
  have measure : (encodeSteinerUnaryWeightedRoundingContext free scale).length = C.length+F.length+V.length+2 := by
    rw [forestRoundingContextOperands]
    change (C++forestRoundingStartupMark::(F++forestRoundingStartupMark::V.map forestRoundingStartupBoot)).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  rw [measure,steinerUnaryForestRoundingContextFrameBound]
  omega

/-- The sized startup word also bounds the produced capacity prefix at every height. -/
theorem steinerUnaryForestRoundingContextFromStartupAnswer_length_le {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestRoundingContextFromStartup h graph
    (steinerUnaryForestRoundingContextFromStartupAnswer h graph).length ≤ steinerUnaryForestRoundingContextFrameBound input.length+4 := by
  unfold steinerUnaryForestRoundingContextFromStartupAnswer
  rw [steinerUnaryWeightedRoundingContextAnswer_length]
  exact Nat.add_le_add_right (forestRoundingContextSizes h graph).2.2.2.2 4

private theorem forestRoundingContextPolynomial_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b lower
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _))

/-- The startup size bounds each child input and every native handoff. -/
noncomputable def steinerUnaryForestRoundingContextFromStartupClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let F := X^3+X^2
  let Y := X+F+(X^2+Polynomial.C 5*X+Polynomial.C 6)+Polynomial.C 2
  let free := Polynomial.C 8*X^3+Polynomial.C 11*X^2+Polynomial.C 23*X+Polynomial.C 23
  steinerUnaryWeightedRoundingControlsClock+free+Polynomial.C 9*X+Polynomial.C 2*F+Polynomial.C 2*Y+Polynomial.C 20

/-- Execute the actual price and permanent-link computations on the original startup result. -/
noncomputable def steinerUnaryForestRoundingContextFromStartupMachine_run {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestRoundingContextFromStartup h graph
    TM2OutputsInTime steinerUnaryForestRoundingContextFromStartupMachine raw
      (some ((steinerUnaryForestRoundingContextFromStartupAnswer h graph).map Sum.inr))
      (steinerUnaryForestRoundingContextFromStartupClock.eval raw.length) := by
  let G := graph.toFinset
  let prepared := steinerUnaryWeightedForestInput G h []
  let N := steinerForestNetworkSize n h
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let raw := encodeSteinerUnaryForestRoundingContextFromStartup h graph
  let P := encodeSteinerUnaryWeightedBoot prepared.prices
  let B := P.map forestRoundingStartupBoot
  let C := forestRoundingStartupCount N
  let I := encodeSteinerUnaryForestIntrinsicFreeInput N mask
  let free := steinerForestIndexedIntrinsicFreeRows G h
  let F := (encodeSteinerUnaryArcRows (free.map steinerUnaryArcValues)).map forestRoundingStartupValue
  let scale := forestScale G h
  let context := encodeSteinerUnaryWeightedRoundingContext free scale
  let output := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  have extract := forestRoundingFieldsRun h graph
  have before := forestRoundingPrepareOperands prepared.prices mask
  have keys := forestRoundingFreeRun G h B.reverse
  have exactFree : (steinerUnaryForestIntrinsicFreeAnswer G h).map forestRoundingStartupFree = F := by
    simp only [steinerUnaryForestIntrinsicFreeAnswer,F,List.map_map]
    rfl
  dsimp only at keys
  rw [forestRoundingStartupMaskShape,exactFree] at keys
  have sendBoot := forestRoundingFeedBoot B C F
  have controls := forestRoundingControlsRun prepared.prices F C
  dsimp only at controls
  rw [show steinerUnaryWeightedRoundingControlsAnswer prepared.prices = _ from steinerUnaryWeightedRoundingControlsAnswer_forestScale G h []] at controls
  have collect := forestRoundingAssemble free scale
  have serialize := forestRoundingSerializeRun free scale
  have finish := forestRoundingFinish output
  have run := forestRoundingThen (forestRoundingThen (forestRoundingThen (forestRoundingThen (forestRoundingThen (forestRoundingThen
    (forestRoundingThen extract before) keys) sendBoot) controls) collect) serialize) finish
  have initial : initList steinerUnaryForestRoundingContextFromStartupMachine raw =
      forestRoundingCfg (some (.fields ForestRoundingFields.main)) (forestRoundingTape [(17,raw)]) := by
    apply congrArg (TM2.Cfg.mk (some (ForestRoundingContextLabel.fields ForestRoundingFields.main)) forestRoundingContextInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestRoundingContextFromStartupMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  obtain ⟨priceSize,countSize,inputSize,freeSize,contextSize⟩ := forestRoundingContextSizes h graph
  change P.length ≤ X at priceSize
  change C.length ≤ X at countSize
  change I.length ≤ X at inputSize
  change F.length ≤ X^3+X^2 at freeSize
  change context.length ≤ steinerUnaryForestRoundingContextFrameBound X at contextSize
  have startupSize : (steinerUnaryForestOriginalStartupAnswer h graph).length = X := (List.length_map ..).symm
  have priceWord : B.length = P.length := List.length_map _
  have freeTime : steinerUnaryForestIntrinsicFreeTime I.length ≤ steinerUnaryForestIntrinsicFreeTime X := by
    unfold steinerUnaryForestIntrinsicFreeTime
    gcongr
  have controlsTime : steinerUnaryWeightedRoundingControlsClock.eval P.length ≤ steinerUnaryWeightedRoundingControlsClock.eval X :=
    forestRoundingContextPolynomial_mono _ priceSize
  change 2*(steinerUnaryForestOriginalStartupAnswer h graph).length+2+
    (B.length+1+(C.length+1)+(2*C.length+2)+1+(C.length+1)) + steinerUnaryForestIntrinsicFreeTime I.length +
    (B.length+1)+steinerUnaryWeightedRoundingControlsClock.eval P.length + (F.length+1+1+(F.length+1)+(C.length+1))+
    (2*context.length+6)+1 ≤ steinerUnaryForestRoundingContextFromStartupClock.eval X
  rw [startupSize,priceWord]
  simp only [steinerUnaryForestRoundingContextFromStartupClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  unfold steinerUnaryForestIntrinsicFreeTime at freeTime ⊢
  unfold steinerUnaryForestRoundingContextFrameBound at contextSize
  omega

/-- One polynomial bounds the native capacity context from the supplied startup result. -/
noncomputable def steinerUnaryForestRoundingContextFromStartupMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, ℕ × List (Fin n × Fin n) => encodeSteinerUnaryForestRoundingContextFromStartup input.2.1 input.2.2)
      id (fun input => (steinerUnaryForestRoundingContextFromStartupAnswer input.2.1 input.2.2).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → ForestRoundingContextSymbol)) where
  tm := steinerUnaryForestRoundingContextFromStartupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRoundingContextFromStartupClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRoundingContextFromStartupMachine_run input.2.1 input.2.2

end OnlineReachabilityPreservers
