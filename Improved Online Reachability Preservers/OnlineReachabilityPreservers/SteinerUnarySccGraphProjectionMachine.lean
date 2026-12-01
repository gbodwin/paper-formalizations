import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnarySccOriginalProjectionMachine

/-! Project an original graph's own arc occurrences through its canonical component table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccGraphProjectionSymbol := SteinerGraphSeedStartSymbol
private abbrev SccGraphProjectionWord := List SccGraphProjectionSymbol
private abbrev SccGraphProjectionChild := steinerUnarySccOriginalProjectionMachine
private def sccGraphProjectionDivider : SccGraphProjectionSymbol := steinerGraphSeedEarlyDivider
private def sccGraphProjectionDimensionEnd : SccGraphProjectionSymbol := steinerGraphSeedWordSymbol none

/-- A single original graph, its boundary, and the following opaque word. -/
def encodeSteinerUnarySccGraphProjection {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphProjectionWord) : SccGraphProjectionWord :=
  encodeSteinerUnarySccLabelTable graph suffix

private instance : DecidableEq SccGraphProjectionSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccGraphProjectionSymbol := SccGraphProjectionChild.Γk₀Fin
private instance : Fintype SccGraphProjectionChild.Λ := SccGraphProjectionChild.ΛFin
private instance : Fintype SccGraphProjectionChild.σ := SccGraphProjectionChild.σFin

private inductive SccGraphProjectionTransfer where
  | readDimension | readArcs | placeArcs | placeDimension
  deriving DecidableEq

private instance : Fintype SccGraphProjectionTransfer where
  elems := {.readDimension,.readArcs,.placeArcs,.placeDimension}
  complete phase := by cases phase <;> decide

private inductive SccGraphProjectionLabel where
  | transfer (phase : SccGraphProjectionTransfer)
  | markPairs | copyArcs | restoreArcs | markGraph | markDimension
  | project (state : SccGraphProjectionChild.Λ)
  | finish
  deriving Fintype

private abbrev SccGraphProjectionRegister := Option SccGraphProjectionSymbol × SccGraphProjectionChild.σ
private abbrev SccGraphProjectionCode :=
  StackMachineTag.Program (Fin 63) SccGraphProjectionSymbol SccGraphProjectionLabel SccGraphProjectionRegister
private def sccGraphProjectionInitial : SccGraphProjectionRegister := (none,SccGraphProjectionChild.initialState)
private def sccGraphProjectionRecord (seen : Option SccGraphProjectionSymbol) : SccGraphProjectionRegister :=
  (seen,SccGraphProjectionChild.initialState)
private def sccGraphProjectionNext (label : SccGraphProjectionLabel) : SccGraphProjectionCode :=
  load (fun _ => sccGraphProjectionInitial) (goto fun _ => label)

private def sccGraphProjectionSlots : Fin 60 ↪ Fin 63 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 63 → ℕ) equal)

private def sccGraphProjectionTag : StackMachineTag SccGraphProjectionSymbol SccGraphProjectionSymbol
    SccGraphProjectionChild.Λ SccGraphProjectionLabel SccGraphProjectionChild.σ SccGraphProjectionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .project
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccGraphProjectionMove (source destination : Fin 63) (apart : source ≠ destination)
    (delimiter : Option SccGraphProjectionSymbol) (phase : SccGraphProjectionTransfer)
    (after : SccGraphProjectionLabel) :
    StackPrefixMove (Fin 63) SccGraphProjectionSymbol SccGraphProjectionLabel SccGraphProjectionRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .transfer phase
  after := some after
  initial := sccGraphProjectionInitial
  record := sccGraphProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def sccGraphProjectionPart : SccGraphProjectionTransfer →
    StackPrefixMove (Fin 63) SccGraphProjectionSymbol SccGraphProjectionLabel SccGraphProjectionRegister
  | .readDimension => sccGraphProjectionMove 52 60 (by decide)
      (some sccGraphProjectionDimensionEnd) .readDimension (.transfer .readArcs)
  | .readArcs => sccGraphProjectionMove 52 61 (by decide) (some sccGraphProjectionDivider) .readArcs .markPairs
  | .placeArcs => sccGraphProjectionMove 61 52 (by decide) none .placeArcs .markDimension
  | .placeDimension => sccGraphProjectionMove 60 52 (by decide) none .placeDimension (.project SccGraphProjectionChild.main)

private def sccGraphProjectionCopy :
    StackWordCopy (Fin 63) SccGraphProjectionSymbol SccGraphProjectionLabel SccGraphProjectionRegister where
  source := 61
  scratch := 62
  destination := 52
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyArcs
  restore := .restoreArcs
  after := some .markGraph
  initial := sccGraphProjectionInitial
  record := sccGraphProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def sccGraphProjectionMark (symbol : SccGraphProjectionSymbol)
    (next : SccGraphProjectionLabel) : SccGraphProjectionCode :=
  push 52 (fun _ => symbol) (sccGraphProjectionNext next)

private def sccGraphProjectionProgram : SccGraphProjectionLabel → SccGraphProjectionCode
  | .transfer phase => (sccGraphProjectionPart phase).code
  | .markPairs => sccGraphProjectionMark sccGraphProjectionDivider .copyArcs
  | .copyArcs => sccGraphProjectionCopy.scanCode
  | .restoreArcs => sccGraphProjectionCopy.restorePart.code
  | .markGraph => sccGraphProjectionMark sccGraphProjectionDivider (.transfer .placeArcs)
  | .markDimension => sccGraphProjectionMark sccGraphProjectionDimensionEnd (.transfer .placeDimension)
  | .project state => StackIndexEmbedding.statement sccGraphProjectionSlots
      (sccGraphProjectionTag.returningStatement .finish (SccGraphProjectionChild.m state))
  | .finish => load (fun _ => sccGraphProjectionInitial) halt

/-- Copy the input's arc rows in order and project them using the original graph. -/
abbrev steinerUnarySccGraphProjectionMachine : FinTM2 where
  K := Fin 63
  k₀ := 52
  k₁ := 1
  Γ _ := SccGraphProjectionSymbol
  Λ := SccGraphProjectionLabel
  σ := SccGraphProjectionRegister
  main := .transfer .readDimension
  initialState := sccGraphProjectionInitial
  m := sccGraphProjectionProgram

private abbrev SccGraphProjectionHost := steinerUnarySccGraphProjectionMachine
private abbrev SccGraphProjectionTapes := Fin 63 → SccGraphProjectionWord

private def sccGraphProjectionTapes (records live graph dimension arcs : SccGraphProjectionWord) :
    SccGraphProjectionTapes :=
  fun port => if port=1 then records else if port=52 then live else if port=53 then graph
    else if port=60 then dimension else if port=61 then arcs else []

private def sccGraphProjectionCfg (label : Option SccGraphProjectionLabel) (tapes : SccGraphProjectionTapes) :
    SccGraphProjectionHost.Cfg :=
  ⟨label,sccGraphProjectionInitial,tapes⟩

private abbrev SccGraphProjectionRun (first last : SccGraphProjectionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccGraphProjectionHost.step first (some last) ticks

/-- The source arc records, table and opaque suffix, and reversed graph remain on tapes 1, 52, and 53. -/
def steinerUnarySccGraphProjectionHalted (records live graph : SccGraphProjectionWord) :
    steinerUnarySccGraphProjectionMachine.Cfg :=
  sccGraphProjectionCfg none (sccGraphProjectionTapes records live graph [] [])

private def sccGraphProjectionOne {first last : SccGraphProjectionHost.Cfg}
    (step : SccGraphProjectionHost.step first = some last) : SccGraphProjectionRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccGraphProjectionThen {first middle last : SccGraphProjectionHost.Cfg} {x y : ℕ}
    (before : SccGraphProjectionRun first middle x) (after : SccGraphProjectionRun middle last y) :
    SccGraphProjectionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccGraphProjectionSetLive (records live graph dimension arcs word : SccGraphProjectionWord) :
    Function.update (sccGraphProjectionTapes records live graph dimension arcs) 52 word =
      sccGraphProjectionTapes records word graph dimension arcs := by
  funext port
  by_cases same : port = 52
  · subst port; rfl
  · simp [sccGraphProjectionTapes,same]

private theorem sccGraphProjectionSetDimension (records live graph dimension arcs word : SccGraphProjectionWord) :
    Function.update (sccGraphProjectionTapes records live graph dimension arcs) 60 word =
      sccGraphProjectionTapes records live graph word arcs := by
  funext port
  by_cases same : port = 60
  · subst port; rfl
  · simp [sccGraphProjectionTapes,same]

private theorem sccGraphProjectionSetArcs (records live graph dimension arcs word : SccGraphProjectionWord) :
    Function.update (sccGraphProjectionTapes records live graph dimension arcs) 61 word =
      sccGraphProjectionTapes records live graph dimension word := by
  funext port
  by_cases same : port = 61
  · subst port; rfl
  · simp [sccGraphProjectionTapes,same]

private def sccGraphProjectionMarkStep (label next : SccGraphProjectionLabel)
    (marker : SccGraphProjectionSymbol) (tapes : SccGraphProjectionTapes)
    (instruction : sccGraphProjectionProgram label = sccGraphProjectionMark marker next) :
    SccGraphProjectionRun (sccGraphProjectionCfg (some label) tapes)
      (sccGraphProjectionCfg (some next) (Function.update tapes 52 (marker::tapes 52))) 1 := by
  apply sccGraphProjectionOne
  change some (TM2.stepAux (sccGraphProjectionProgram label) sccGraphProjectionInitial tapes) = _
  rw [instruction]
  rfl

private def sccGraphProjectionFrame (dimension arcs suffix : SccGraphProjectionWord)
    (safeDimension : sccGraphProjectionDimensionEnd ∉ dimension)
    (safeArcs : sccGraphProjectionDivider ∉ arcs) :
    let input := dimension++sccGraphProjectionDimensionEnd::(arcs++sccGraphProjectionDivider::suffix)
    let request := dimension++sccGraphProjectionDimensionEnd::(arcs++sccGraphProjectionDivider::
      (arcs++sccGraphProjectionDivider::suffix))
    SccGraphProjectionRun (initList SccGraphProjectionHost input)
      (sccGraphProjectionCfg (some (.project SccGraphProjectionChild.main))
        (sccGraphProjectionTapes [] request [] [] [])) (2*dimension.length+4*arcs.length+9) := by
  intro input request
  let before := sccGraphProjectionTapes [] input [] [] []
  have start : initList SccGraphProjectionHost input =
      sccGraphProjectionCfg (some (.transfer .readDimension)) before := by
    apply congrArg (fun tapes : SccGraphProjectionTapes =>
      sccGraphProjectionCfg (some (.transfer .readDimension)) tapes)
    funext port
    change (if port=52 then input else []) = before port
    by_cases same : port=52
    · subst port; rfl
    · simp [before,sccGraphProjectionTapes,same]
  have dimensionAccept (symbol : SccGraphProjectionSymbol) (present : symbol ∈ dimension) :
      (sccGraphProjectionPart .readDimension).accept (some symbol) = true := by
    change decide (some symbol ≠ some sccGraphProjectionDimensionEnd) = true
    exact decide_eq_true fun same => safeDimension (Option.some.inj same ▸ present)
  have arcAccept (symbol : SccGraphProjectionSymbol) (present : symbol ∈ arcs) :
      (sccGraphProjectionPart .readArcs).accept (some symbol) = true := by
    change decide (some symbol ≠ some sccGraphProjectionDivider) = true
    exact decide_eq_true fun same => safeArcs (Option.some.inj same ▸ present)
  let rawArcs := arcs++sccGraphProjectionDivider::suffix
  have dimensionStep := (sccGraphProjectionPart .readDimension).run
    (host := sccGraphProjectionProgram) rfl dimension (sccGraphProjectionDimensionEnd::rawArcs)
    before rfl dimensionAccept rfl
  change SccGraphProjectionRun (sccGraphProjectionCfg (some (.transfer .readDimension)) before)
    (sccGraphProjectionCfg (some (.transfer .readArcs))
      (Function.update (Function.update before 60 ([]++dimension.reverse++[])) 52 rawArcs))
    (dimension.length+1) at dimensionStep
  simp only [before,List.nil_append,List.append_nil,sccGraphProjectionSetDimension,sccGraphProjectionSetLive] at dimensionStep
  let arcTapes := sccGraphProjectionTapes [] rawArcs [] dimension.reverse []
  have arcStep := (sccGraphProjectionPart .readArcs).run
    (host := sccGraphProjectionProgram) rfl arcs (sccGraphProjectionDivider::suffix) arcTapes rfl arcAccept rfl
  change SccGraphProjectionRun (sccGraphProjectionCfg (some (.transfer .readArcs)) arcTapes)
    (sccGraphProjectionCfg (some .markPairs)
      (Function.update (Function.update arcTapes 61 ([]++arcs.reverse++[])) 52 suffix))
    (arcs.length+1) at arcStep
  simp only [arcTapes,List.nil_append,List.append_nil,sccGraphProjectionSetArcs,sccGraphProjectionSetLive] at arcStep
  let pairMarkTapes := sccGraphProjectionTapes [] suffix [] dimension.reverse arcs.reverse
  have pairMark := sccGraphProjectionMarkStep .markPairs .copyArcs sccGraphProjectionDivider pairMarkTapes rfl
  change SccGraphProjectionRun _ (sccGraphProjectionCfg (some .copyArcs)
    (Function.update pairMarkTapes 52 (sccGraphProjectionDivider::suffix))) 1 at pairMark
  simp only [pairMarkTapes,sccGraphProjectionSetLive] at pairMark
  let copyTapes := sccGraphProjectionTapes [] (sccGraphProjectionDivider::suffix) [] dimension.reverse arcs.reverse
  have copied := sccGraphProjectionCopy.run (host := sccGraphProjectionProgram) rfl rfl arcs.reverse copyTapes rfl rfl
  change SccGraphProjectionRun (sccGraphProjectionCfg (some .copyArcs) copyTapes)
    (sccGraphProjectionCfg (some .markGraph)
      (Function.update copyTapes 52 (arcs.reverse.reverse++sccGraphProjectionDivider::suffix)))
    (2*arcs.reverse.length+2) at copied
  simp only [copyTapes,List.reverse_reverse,List.length_reverse,sccGraphProjectionSetLive] at copied
  let graphMarkTapes := sccGraphProjectionTapes [] rawArcs [] dimension.reverse arcs.reverse
  have graphMark := sccGraphProjectionMarkStep .markGraph (.transfer .placeArcs) sccGraphProjectionDivider graphMarkTapes rfl
  change SccGraphProjectionRun _ (sccGraphProjectionCfg (some (.transfer .placeArcs))
    (Function.update graphMarkTapes 52 (sccGraphProjectionDivider::rawArcs))) 1 at graphMark
  simp only [graphMarkTapes,sccGraphProjectionSetLive] at graphMark
  let placeArcsTapes := sccGraphProjectionTapes [] (sccGraphProjectionDivider::rawArcs) [] dimension.reverse arcs.reverse
  have placeArcs := (sccGraphProjectionPart .placeArcs).runAll (host := sccGraphProjectionProgram)
    rfl arcs.reverse placeArcsTapes rfl rfl
  change SccGraphProjectionRun (sccGraphProjectionCfg (some (.transfer .placeArcs)) placeArcsTapes)
    (sccGraphProjectionCfg (some .markDimension)
      (Function.update (Function.update placeArcsTapes 52 ([]++arcs.reverse.reverse++sccGraphProjectionDivider::rawArcs)) 61 []))
    (arcs.reverse.length+1) at placeArcs
  simp only [placeArcsTapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccGraphProjectionSetLive,sccGraphProjectionSetArcs] at placeArcs
  let twoArcs := arcs++sccGraphProjectionDivider::rawArcs
  let dimensionMarkTapes := sccGraphProjectionTapes [] twoArcs [] dimension.reverse []
  have dimensionMark := sccGraphProjectionMarkStep .markDimension (.transfer .placeDimension)
    sccGraphProjectionDimensionEnd dimensionMarkTapes rfl
  change SccGraphProjectionRun _ (sccGraphProjectionCfg (some (.transfer .placeDimension))
    (Function.update dimensionMarkTapes 52 (sccGraphProjectionDimensionEnd::twoArcs))) 1 at dimensionMark
  simp only [dimensionMarkTapes,sccGraphProjectionSetLive] at dimensionMark
  let placeDimensionTapes := sccGraphProjectionTapes [] (sccGraphProjectionDimensionEnd::twoArcs) [] dimension.reverse []
  have placeDimension := (sccGraphProjectionPart .placeDimension).runAll (host := sccGraphProjectionProgram)
    rfl dimension.reverse placeDimensionTapes rfl rfl
  change SccGraphProjectionRun (sccGraphProjectionCfg (some (.transfer .placeDimension)) placeDimensionTapes)
    (sccGraphProjectionCfg (some (.project SccGraphProjectionChild.main))
      (Function.update (Function.update placeDimensionTapes 52 ([]++dimension.reverse.reverse++
        sccGraphProjectionDimensionEnd::twoArcs)) 60 []))
    (dimension.reverse.length+1) at placeDimension
  simp only [placeDimensionTapes,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccGraphProjectionSetLive,sccGraphProjectionSetDimension] at placeDimension
  have opened := sccGraphProjectionThen (sccGraphProjectionThen dimensionStep arcStep) pairMark
  have duplicated := sccGraphProjectionThen (sccGraphProjectionThen opened copied) graphMark
  have placed := sccGraphProjectionThen (sccGraphProjectionThen duplicated placeArcs) dimensionMark
  have run := sccGraphProjectionThen placed placeDimension
  have time : dimension.length+1+(arcs.length+1)+1+(2*arcs.length+2)+1+(arcs.length+1)+1+(dimension.length+1) =
      2*dimension.length+4*arcs.length+9 := by omega
  rw [time] at run
  rw [start]
  exact run

private theorem sccGraphProjectionMountedTapes (records live graph : SccGraphProjectionWord)
    (source : Fin 60 → SccGraphProjectionWord)
    (shape : ∀ i, source i = if i=1 then records else if i=52 then live else if i=53 then graph else []) :
    StackIndexEmbedding.tapesAt sccGraphProjectionSlots (fun i => (source i).map id) (fun _ => []) =
      sccGraphProjectionTapes records live graph [] [] := by
  funext port
  by_cases mounted : ∃ i, sccGraphProjectionSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccGraphProjectionSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notRecords : port ≠ 1 := (outside 1).symm
    have notLive : port ≠ 52 := (outside 52).symm
    have notGraph : port ≠ 53 := (outside 53).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [sccGraphProjectionTapes,notRecords,notLive,notGraph]

private noncomputable def sccGraphProjectionRunChild {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphProjectionWord) :
    let input := encodeSteinerUnarySccOriginalProjection graph graph suffix
    let size := (encodeSteinerUnarySccOriginalProjection graph graph []).length
    let records := steinerUnarySccProjectionStreamAnswer graph graph
    let live := steinerUnarySccLabelTableAnswer graph++sccGraphProjectionDivider::suffix
    let saved := (steinerUnaryOriginalLateGraph graph).reverse
    SccGraphProjectionRun (sccGraphProjectionCfg (some (.project SccGraphProjectionChild.main))
      (sccGraphProjectionTapes [] input [] [] []))
      (steinerUnarySccGraphProjectionHalted records live saved) (steinerUnarySccOriginalProjectionClock.eval size+1) := by
  intro input size records live saved
  let childStart := initList SccGraphProjectionChild input
  let childStop := steinerUnarySccOriginalProjectionHalted records live saved
  let mount := StackIndexEmbedding.mountedReturn sccGraphProjectionSlots sccGraphProjectionTag .finish (fun _ => [])
  have native := steinerUnarySccOriginalProjectionMachine_run graph graph suffix
  have traced := StackIndexEmbedding.mountedReturn_run sccGraphProjectionSlots sccGraphProjectionTag .finish
    (fun _ => []) (base := SccGraphProjectionChild.m) (host := sccGraphProjectionProgram) (fun _ => rfl) native
  have entered : mount childStart = sccGraphProjectionCfg (some (.project SccGraphProjectionChild.main))
      (sccGraphProjectionTapes [] input [] [] []) := by
    apply congrArg (sccGraphProjectionCfg (some (.project SccGraphProjectionChild.main)))
    apply sccGraphProjectionMountedTapes
    intro i
    change (if i=52 then input else []) = if i=1 then [] else if i=52 then input else if i=53 then [] else []
    by_cases atInput : i=52
    · subst i; rfl
    · simp [atInput]
  have finished : mount childStop =
      sccGraphProjectionCfg (some .finish) (sccGraphProjectionTapes records live saved [] []) := by
    apply congrArg (sccGraphProjectionCfg (some .finish))
    apply sccGraphProjectionMountedTapes
    intro i
    fin_cases i <;> rfl
  change SccGraphProjectionRun (mount childStart) (mount childStop)
    (steinerUnarySccOriginalProjectionClock.eval size) at traced
  rw [entered,finished] at traced
  have halt : SccGraphProjectionRun
      (sccGraphProjectionCfg (some .finish) (sccGraphProjectionTapes records live saved [] []))
      (steinerUnarySccGraphProjectionHalted records live saved) 1 := sccGraphProjectionOne rfl
  exact sccGraphProjectionThen traced halt

private theorem sccGraphProjectionClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y size
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)

/-- The graph frame is copied in linear time and expands to at most twice its original length. -/
noncomputable def steinerUnarySccGraphProjectionClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccOriginalProjectionClock.comp (Polynomial.C 2*X)+Polynomial.C 4*X+Polynomial.C 2

set_option maxHeartbeats 1400000 in
/-- Project the original arc stream of one graph word, retaining every
directed occurrence, the canonical SCC table, and the original graph archive. -/
noncomputable def steinerUnarySccGraphProjectionMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphProjectionWord) :
    let input := encodeSteinerUnarySccGraphProjection graph suffix
    let size := (encodeSteinerUnarySccGraphProjection graph []).length
    let records := steinerUnarySccProjectionStreamAnswer graph graph
    let live := steinerUnarySccLabelTableAnswer graph++sccGraphProjectionDivider::suffix
    SccGraphProjectionRun (initList steinerUnarySccGraphProjectionMachine input)
      (steinerUnarySccGraphProjectionHalted records live (steinerUnaryOriginalLateGraph graph).reverse)
      (steinerUnarySccGraphProjectionClock.eval size) := by
  intro input size records live
  let dimension := encodeSteinerUnaryAllVertexCandidates n
  let arcs := encodeSteinerUnaryCutRowStream graph
  let graphWord := steinerUnaryOriginalLateGraph graph
  let childInput := encodeSteinerUnarySccOriginalProjection graph graph suffix
  let childSize := (encodeSteinerUnarySccOriginalProjection graph graph []).length
  have graphShape : graphWord = dimension++sccGraphProjectionDimensionEnd::arcs :=
    steinerUnaryOriginalLateGraph_dimension_and_rows graph
  have safeDimension : sccGraphProjectionDimensionEnd ∉ dimension := by
    intro found
    have same := List.eq_of_mem_replicate found
    cases same
  have safeArcs : sccGraphProjectionDivider ∉ arcs := by
    intro found
    rcases List.mem_map.mp found with ⟨code,_,same⟩
    cases same
  have inputShape : input = dimension++sccGraphProjectionDimensionEnd::(arcs++sccGraphProjectionDivider::suffix) := by
    change graphWord++sccGraphProjectionDivider::suffix = _
    rw [graphShape]
    simp only [List.append_assoc,List.cons_append]
  have childShape : childInput = dimension++sccGraphProjectionDimensionEnd::(arcs++sccGraphProjectionDivider::
      (arcs++sccGraphProjectionDivider::suffix)) := by
    change graphWord++sccGraphProjectionDivider::(arcs++sccGraphProjectionDivider::suffix) = _
    rw [graphShape]
    simp only [List.append_assoc,List.cons_append]
  have framed := sccGraphProjectionFrame dimension arcs suffix safeDimension safeArcs
  rw [← inputShape,← childShape] at framed
  have projected := sccGraphProjectionRunChild graph suffix
  have run := sccGraphProjectionThen framed projected
  have inputLength : size = dimension.length+arcs.length+2 := by
    change (graphWord++sccGraphProjectionDivider::[]).length = _
    rw [graphShape]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have childLength : childSize = dimension.length+2*arcs.length+3 := by
    change (graphWord++sccGraphProjectionDivider::(arcs++sccGraphProjectionDivider::[])).length = _
    rw [graphShape]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have childBound := sccGraphProjectionClockMono steinerUnarySccOriginalProjectionClock (show childSize ≤ 2*size by omega)
  change steinerUnarySccOriginalProjectionClock.eval childSize ≤
    steinerUnarySccOriginalProjectionClock.eval (2*size) at childBound
  change SccGraphProjectionRun (initList SccGraphProjectionHost input)
    (steinerUnarySccGraphProjectionHalted records live graphWord.reverse)
    (2*dimension.length+4*arcs.length+9+(steinerUnarySccOriginalProjectionClock.eval childSize+1)) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccGraphProjectionClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
