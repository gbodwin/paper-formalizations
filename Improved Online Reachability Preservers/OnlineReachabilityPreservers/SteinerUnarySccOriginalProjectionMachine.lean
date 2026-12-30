import OnlineReachabilityPreservers.SteinerUnarySccProjectionStreamMachine

/-! Build and use the component table from the original graph and pair stream. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccOriginalSymbol := SteinerGraphSeedStartSymbol
private abbrev SccOriginalWord := List SccOriginalSymbol
private abbrev SccOriginalTable := steinerUnarySccLabelTableMachine
private abbrev SccOriginalProjection := steinerUnarySccProjectionStreamMachine
private def sccOriginalDivider : SccOriginalSymbol := steinerGraphSeedEarlyDivider

/-- The original graph precedes the original pairs and their opaque following word. -/
def encodeSteinerUnarySccOriginalProjection {n : ℕ} (graph pairs : List (Fin n × Fin n))
    (suffix : SccOriginalWord) : SccOriginalWord :=
  encodeSteinerUnarySccLabelTable graph (encodeSteinerUnaryCutRowStream pairs++sccOriginalDivider::suffix)

private instance : DecidableEq SccOriginalSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccOriginalSymbol := SccOriginalTable.Γk₀Fin
private instance : Fintype SccOriginalTable.Λ := SccOriginalTable.ΛFin
private instance : Fintype SccOriginalTable.σ := SccOriginalTable.σFin
private instance : Fintype SccOriginalProjection.Λ := SccOriginalProjection.ΛFin
private instance : Fintype SccOriginalProjection.σ := SccOriginalProjection.σFin

private inductive SccOriginalTransfer where
  | readPairs | reverseTable | placeTable | placePairs
  deriving DecidableEq

private instance : Fintype SccOriginalTransfer where
  elems := {.readPairs,.reverseTable,.placeTable,.placePairs}
  complete phase := by cases phase <;> decide

private inductive SccOriginalLabel where
  | build (state : SccOriginalTable.Λ)
  | transfer (phase : SccOriginalTransfer)
  | markTable | markPairs
  | project (state : SccOriginalProjection.Λ)
  | finish
  deriving Fintype

private abbrev SccOriginalRegister := Option SccOriginalSymbol × SccOriginalTable.σ × SccOriginalProjection.σ
private abbrev SccOriginalCode := StackMachineTag.Program (Fin 60) SccOriginalSymbol SccOriginalLabel SccOriginalRegister
private def sccOriginalInitial : SccOriginalRegister :=
  (none,SccOriginalTable.initialState,SccOriginalProjection.initialState)
private def sccOriginalRecord (seen : Option SccOriginalSymbol) : SccOriginalRegister := (seen,sccOriginalInitial.2)
private def sccOriginalNext (label : SccOriginalLabel) : SccOriginalCode := load (fun _ => sccOriginalInitial) (goto fun _ => label)

private def sccOriginalTableSlots : Fin 58 ↪ Fin 60 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 60 → ℕ) equal)

private def sccOriginalProjectionSlots : Fin 12 ↪ Fin 60 where
  toFun i := if i=0 then 52 else ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := by
    intro a b equal
    change (if a=0 then (52 : Fin 60) else ⟨a.val,_⟩) = (if b=0 then 52 else ⟨b.val,_⟩) at equal
    split at equal <;> split at equal
    all_goals
      have rank := congrArg (Fin.val : Fin 60 → ℕ) equal
      try norm_num at rank
    all_goals first | exact Fin.ext rank | omega

private def sccOriginalTableTag : StackMachineTag SccOriginalSymbol SccOriginalSymbol SccOriginalTable.Λ SccOriginalLabel
    SccOriginalTable.σ SccOriginalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccOriginalProjection.initialState)
  readRegister := Prod.fst ∘ Prod.snd
  writeLabel := .build
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOriginalProjectionTag : StackMachineTag SccOriginalSymbol SccOriginalSymbol
    SccOriginalProjection.Λ SccOriginalLabel SccOriginalProjection.σ SccOriginalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccOriginalTable.initialState,r)
  readRegister := Prod.snd ∘ Prod.snd
  writeLabel := .project
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOriginalMove (source destination : Fin 60) (apart : source ≠ destination)
    (delimiter : Option SccOriginalSymbol) (phase : SccOriginalTransfer) (after : SccOriginalLabel) :
    StackPrefixMove (Fin 60) SccOriginalSymbol SccOriginalLabel SccOriginalRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .transfer phase
  after := some after
  initial := sccOriginalInitial
  record := sccOriginalRecord
  read := Prod.fst
  read_record _ := rfl

private def sccOriginalPart : SccOriginalTransfer → StackPrefixMove (Fin 60) SccOriginalSymbol SccOriginalLabel SccOriginalRegister
  | .readPairs => sccOriginalMove 52 58 (by decide) (some sccOriginalDivider) .readPairs .markTable
  | .reverseTable => sccOriginalMove 45 59 (by decide) none .reverseTable (.transfer .placeTable)
  | .placeTable => sccOriginalMove 59 52 (by decide) none .placeTable .markPairs
  | .placePairs => sccOriginalMove 58 52 (by decide) none .placePairs (.project SccOriginalProjection.main)

private def sccOriginalMark (next : SccOriginalLabel) : SccOriginalCode :=
  push 52 (fun _ => sccOriginalDivider) (sccOriginalNext next)

private def sccOriginalProgram : SccOriginalLabel → SccOriginalCode
  | .build label => StackIndexEmbedding.statement sccOriginalTableSlots
      (sccOriginalTableTag.returningStatement (.transfer .readPairs) (SccOriginalTable.m label))
  | .transfer phase => (sccOriginalPart phase).code
  | .markTable => sccOriginalMark (.transfer .reverseTable)
  | .markPairs => sccOriginalMark (.transfer .placePairs)
  | .project label => StackIndexEmbedding.statement sccOriginalProjectionSlots
      (sccOriginalProjectionTag.returningStatement .finish (SccOriginalProjection.m label))
  | .finish => load (fun _ => sccOriginalInitial) halt

/-- First construct the actual table and then project the supplied original pairs through it. -/
abbrev steinerUnarySccOriginalProjectionMachine : FinTM2 where
  K := Fin 60
  k₀ := 52
  k₁ := 1
  Γ _ := SccOriginalSymbol
  Λ := SccOriginalLabel
  σ := SccOriginalRegister
  main := .build SccOriginalTable.main
  initialState := sccOriginalInitial
  m := sccOriginalProgram

private abbrev SccOriginalHost := steinerUnarySccOriginalProjectionMachine
private abbrev SccOriginalTapes := Fin 60 → SccOriginalWord

private def sccOriginalTapes (records table live graph pairs scratch : SccOriginalWord) : SccOriginalTapes :=
  fun port => if port=1 then records else if port=45 then table else if port=52 then live else if port=53 then graph
    else if port=58 then pairs else if port=59 then scratch else []

private def sccOriginalCfg (label : Option SccOriginalLabel) (tapes : SccOriginalTapes) : SccOriginalHost.Cfg :=
  ⟨label,sccOriginalInitial,tapes⟩

private abbrev SccOriginalRun (first last : SccOriginalHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccOriginalHost.step first (some last) ticks

/-- The ordered records are on tape one, the shared table and opaque
following word on tape 52, and the reversed source graph on tape 53. -/
def steinerUnarySccOriginalProjectionHalted (records live graph : SccOriginalWord) :
    steinerUnarySccOriginalProjectionMachine.Cfg :=
  sccOriginalCfg none (sccOriginalTapes records [] live graph [] [])

private def sccOriginalOne {first last : SccOriginalHost.Cfg} (step : SccOriginalHost.step first = some last) :
    SccOriginalRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccOriginalThen {first middle last : SccOriginalHost.Cfg} {x y : ℕ}
    (before : SccOriginalRun first middle x) (after : SccOriginalRun middle last y) :
    SccOriginalRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccOriginalSetTable (records table live graph pairs scratch word : SccOriginalWord) :
    Function.update (sccOriginalTapes records table live graph pairs scratch) 45 word =
      sccOriginalTapes records word live graph pairs scratch := by
  funext port
  by_cases same : port = 45 <;> simp [sccOriginalTapes,same]

private theorem sccOriginalSetLive (records table live graph pairs scratch word : SccOriginalWord) :
    Function.update (sccOriginalTapes records table live graph pairs scratch) 52 word =
      sccOriginalTapes records table word graph pairs scratch := by
  funext port
  by_cases same : port = 52 <;> simp [sccOriginalTapes,same]

private theorem sccOriginalSetPairs (records table live graph pairs scratch word : SccOriginalWord) :
    Function.update (sccOriginalTapes records table live graph pairs scratch) 58 word =
      sccOriginalTapes records table live graph word scratch := by
  funext port
  by_cases same : port = 58 <;> simp [sccOriginalTapes,same]

private theorem sccOriginalSetScratch (records table live graph pairs scratch word : SccOriginalWord) :
    Function.update (sccOriginalTapes records table live graph pairs scratch) 59 word =
      sccOriginalTapes records table live graph pairs word := by
  funext port
  by_cases same : port = 59 <;> simp [sccOriginalTapes,same]

private theorem sccOriginalTableMountedTapes (table live graph : SccOriginalWord) (source : Fin 58 → SccOriginalWord)
    (shape : ∀ i, source i = if i=45 then table else if i=52 then live else if i=53 then graph else []) :
    StackIndexEmbedding.tapesAt sccOriginalTableSlots (fun i => (source i).map id) (fun _ => []) =
      sccOriginalTapes [] table live graph [] [] := by
  funext port
  by_cases mounted : ∃ i, sccOriginalTableSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccOriginalTableSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notTable : port ≠ 45 := (outside 45).symm
    have notLive : port ≠ 52 := (outside 52).symm
    have notGraph : port ≠ 53 := (outside 53).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [sccOriginalTapes,notTable,notLive,notGraph]

private noncomputable def sccOriginalBuildTable {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : SccOriginalWord) :
    let input := encodeSteinerUnarySccLabelTable graph suffix
    let table := steinerUnarySccLabelTableAnswer graph
    let saved := (steinerUnaryOriginalLateGraph graph).reverse
    SccOriginalRun (initList SccOriginalHost input)
      (sccOriginalCfg (some (.transfer .readPairs)) (sccOriginalTapes [] table suffix saved [] []))
      (steinerUnarySccLabelTableClock.eval (encodeSteinerUnarySccLabelTable graph []).length) := by
  intro input table saved
  let childStart := initList SccOriginalTable input
  let childStop := steinerUnarySccLabelTableHalted table suffix saved
  let mount := StackIndexEmbedding.mountedReturn sccOriginalTableSlots sccOriginalTableTag (.transfer .readPairs) (fun _ => [])
  have native := steinerUnarySccLabelTableMachine_run graph suffix
  have trace := StackIndexEmbedding.mountedReturn_run sccOriginalTableSlots sccOriginalTableTag (.transfer .readPairs)
    (fun _ => []) (base := SccOriginalTable.m) (host := sccOriginalProgram) (fun _ => rfl) native
  have enter : mount childStart = initList SccOriginalHost input := by
    apply congrArg (fun tapes : SccOriginalTapes => (⟨some (.build SccOriginalTable.main),sccOriginalInitial,tapes⟩ :
      SccOriginalHost.Cfg))
    change StackIndexEmbedding.tapesAt sccOriginalTableSlots (fun i => (childStart.stk i).map id) (fun _ => []) = _
    have expected := sccOriginalTableMountedTapes [] input [] childStart.stk (by
      intro i
      change (if i=52 then input else []) = if i=45 then [] else if i=52 then input else if i=53 then [] else []
      by_cases same : i=52
      · subst i; rfl
      · simp [same])
    rw [expected]
    funext i
    change _ = if i=52 then input else []
    by_cases same : i=52
    · subst i; rfl
    · simp [sccOriginalTapes,same]
  have leave : mount childStop = sccOriginalCfg (some (.transfer .readPairs)) (sccOriginalTapes [] table suffix saved [] []) := by
    apply congrArg (fun tapes : SccOriginalTapes => (⟨some (.transfer .readPairs),sccOriginalInitial,tapes⟩ : SccOriginalHost.Cfg))
    apply sccOriginalTableMountedTapes
    intro i
    fin_cases i <;> rfl
  change EvalsToInTime SccOriginalHost.step (mount childStart) (some (mount childStop)) _ at trace
  rw [enter,leave] at trace
  exact trace

private theorem sccOriginalPartAgain (phase : SccOriginalTransfer) : (sccOriginalPart phase).again = .transfer phase := by
  cases phase <;> rfl
private theorem sccOriginalPartInitial (phase : SccOriginalTransfer) : (sccOriginalPart phase).initial = sccOriginalInitial := by
  cases phase <;> rfl
private theorem sccOriginalPartInsert (phase : SccOriginalTransfer) : (sccOriginalPart phase).insert = [] := by
  cases phase <;> rfl

private def sccOriginalMoveAll (phase : SccOriginalTransfer) (word : SccOriginalWord) (tapes : SccOriginalTapes)
    (whole : (sccOriginalPart phase).delimiter = none) (shape : tapes (sccOriginalPart phase).source = word) :
    let part := sccOriginalPart phase
    SccOriginalRun ⟨some (.transfer phase),sccOriginalInitial,tapes⟩
      ⟨part.after,sccOriginalInitial,Function.update (Function.update tapes part.destination (word.reverse++tapes part.destination))
        part.source []⟩ (word.length+1) := by
  intro part
  have on : sccOriginalProgram part.again = part.code := by rw [sccOriginalPartAgain]; rfl
  have step := part.runAll (host := sccOriginalProgram) on word tapes shape whole
  simp only [part,StackPrefixMove.afterTapes,sccOriginalPartAgain,sccOriginalPartInitial,sccOriginalPartInsert,
    List.nil_append,List.tail_nil] at step
  exact step

private def sccOriginalMarkStep (label next : SccOriginalLabel) (tapes : SccOriginalTapes)
    (instruction : sccOriginalProgram label = sccOriginalMark next) :
    SccOriginalRun (sccOriginalCfg (some label) tapes)
      (sccOriginalCfg (some next) (Function.update tapes 52 (sccOriginalDivider :: tapes 52))) 1 := by
  apply sccOriginalOne
  change some (TM2.stepAux (sccOriginalProgram label) sccOriginalInitial tapes) = _
  rw [instruction]
  rfl

private theorem sccOriginalPairDividerSafe {n : ℕ} (pairs : List (Fin n × Fin n)) :
    sccOriginalDivider ∉ encodeSteinerUnaryCutRowStream pairs := by
  intro found
  rcases List.mem_map.mp found with ⟨code,_,same⟩
  cases same

private def sccOriginalFrameProjection (pairs table graph suffix : SccOriginalWord) (safe : sccOriginalDivider ∉ pairs) :
    let following := table++sccOriginalDivider::suffix
    let request := pairs++sccOriginalDivider::following
    SccOriginalRun (sccOriginalCfg (some (.transfer .readPairs))
      (sccOriginalTapes [] table (pairs++sccOriginalDivider::suffix) graph [] []))
      (sccOriginalCfg (some (.project SccOriginalProjection.main))
        (sccOriginalTapes [] [] request graph [] [])) (2*pairs.length+2*table.length+6) := by
  intro following request
  let first := sccOriginalTapes [] table (pairs++sccOriginalDivider::suffix) graph [] []
  have keep (code : SccOriginalSymbol) (inside : code ∈ pairs) :
      (sccOriginalPart .readPairs).accept (some code) = true := by
    change decide (some code ≠ some sccOriginalDivider) = true
    exact decide_eq_true fun same => safe (Option.some.inj same ▸ inside)
  have read := (sccOriginalPart .readPairs).run (host := sccOriginalProgram) rfl pairs (sccOriginalDivider::suffix)
    first rfl keep rfl
  change SccOriginalRun (sccOriginalCfg (some (.transfer .readPairs)) first)
    (⟨some .markTable,sccOriginalInitial,Function.update (Function.update first 58 ([]++pairs.reverse++[])) 52 suffix⟩ :
      SccOriginalHost.Cfg) (pairs.length+1) at read
  simp only [first,List.nil_append,List.append_nil,sccOriginalSetPairs,sccOriginalSetLive] at read
  let leftMark := sccOriginalTapes [] table suffix graph pairs.reverse []
  have mark := sccOriginalMarkStep .markTable (.transfer .reverseTable) leftMark rfl
  change SccOriginalRun _ (sccOriginalCfg (some (.transfer .reverseTable))
    (Function.update leftMark 52 (sccOriginalDivider::suffix))) 1 at mark
  simp only [leftMark,sccOriginalSetLive] at mark
  let turn := sccOriginalTapes [] table (sccOriginalDivider::suffix) graph pairs.reverse []
  have reverse := sccOriginalMoveAll .reverseTable table turn rfl rfl
  change SccOriginalRun _ (⟨some (.transfer .placeTable),sccOriginalInitial,
    Function.update (Function.update turn 59 (table.reverse++[])) 45 []⟩ : SccOriginalHost.Cfg) (table.length+1) at reverse
  simp only [turn,List.append_nil,sccOriginalSetTable,sccOriginalSetScratch] at reverse
  let place := sccOriginalTapes [] [] (sccOriginalDivider::suffix) graph pairs.reverse table.reverse
  have restored := sccOriginalMoveAll .placeTable table.reverse place rfl rfl
  change SccOriginalRun _ (⟨some .markPairs,sccOriginalInitial,
    Function.update (Function.update place 52 (table.reverse.reverse++sccOriginalDivider::suffix)) 59 []⟩ :
      SccOriginalHost.Cfg) (table.reverse.length+1) at restored
  simp only [place,List.reverse_reverse,List.length_reverse,sccOriginalSetLive,sccOriginalSetScratch] at restored
  let pairMark := sccOriginalTapes [] [] following graph pairs.reverse []
  have mark2 := sccOriginalMarkStep .markPairs (.transfer .placePairs) pairMark rfl
  change SccOriginalRun _ (sccOriginalCfg (some (.transfer .placePairs))
    (Function.update pairMark 52 (sccOriginalDivider::following))) 1 at mark2
  simp only [pairMark,sccOriginalSetLive] at mark2
  let last := sccOriginalTapes [] [] (sccOriginalDivider::following) graph pairs.reverse []
  have placed := sccOriginalMoveAll .placePairs pairs.reverse last rfl rfl
  change SccOriginalRun _ (⟨some (.project SccOriginalProjection.main),sccOriginalInitial,
    Function.update (Function.update last 52 (pairs.reverse.reverse++sccOriginalDivider::following)) 58 []⟩ :
      SccOriginalHost.Cfg) (pairs.reverse.length+1) at placed
  simp only [last,List.reverse_reverse,List.length_reverse,sccOriginalSetPairs,sccOriginalSetLive] at placed
  have run := sccOriginalThen (sccOriginalThen (sccOriginalThen (sccOriginalThen (sccOriginalThen read mark) reverse) restored)
    mark2) placed
  have time : pairs.length+1+1+(table.length+1)+(table.length+1)+1+(pairs.length+1) =
      2*pairs.length+2*table.length+6 := by omega
  rw [time] at run
  exact run

private theorem sccOriginalProjectionMountedTapes (records live graph : SccOriginalWord) (source : Fin 12 → SccOriginalWord)
    (shape : ∀ i, source i = if i=0 then live else if i=1 then records else []) :
    StackIndexEmbedding.tapesAt sccOriginalProjectionSlots (fun i => (source i).map id)
        (sccOriginalTapes [] [] [] graph [] []) =
      sccOriginalTapes records [] live graph [] [] := by
  funext port
  by_cases mounted : ∃ i, sccOriginalProjectionSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccOriginalProjectionSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notRecords : port ≠ 1 := (outside 1).symm
    have notLive : port ≠ 52 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [sccOriginalTapes,notRecords,notLive]

private noncomputable def sccOriginalRunProjection {n : ℕ} (graph pairs : List (Fin n × Fin n)) (suffix : SccOriginalWord) :
    let input := encodeSteinerUnarySccProjectionStream graph pairs suffix
    let size := (encodeSteinerUnarySccProjectionStream graph pairs []).length
    let records := steinerUnarySccProjectionStreamAnswer graph pairs
    let live := steinerUnarySccLabelTableAnswer graph++sccOriginalDivider::suffix
    let saved := (steinerUnaryOriginalLateGraph graph).reverse
    SccOriginalRun (sccOriginalCfg (some (.project SccOriginalProjection.main)) (sccOriginalTapes [] [] input saved [] []))
      (steinerUnarySccOriginalProjectionHalted records live saved) (steinerUnarySccProjectionStreamClock.eval size+1) := by
  intro input size records live saved
  let extra := sccOriginalTapes [] [] [] saved [] []
  let childStart := initList SccOriginalProjection input
  let childStop := steinerUnarySccProjectionStreamHalted live records
  let mount := StackIndexEmbedding.mountedReturn sccOriginalProjectionSlots sccOriginalProjectionTag .finish extra
  have native := steinerUnarySccProjectionStreamMachine_run graph pairs suffix
  have trace := StackIndexEmbedding.mountedReturn_run sccOriginalProjectionSlots sccOriginalProjectionTag .finish
    extra (base := SccOriginalProjection.m) (host := sccOriginalProgram) (fun _ => rfl) native
  have enter : mount childStart =
      sccOriginalCfg (some (.project SccOriginalProjection.main)) (sccOriginalTapes [] [] input saved [] []) := by
    apply congrArg (fun tapes : SccOriginalTapes => (⟨some (.project SccOriginalProjection.main),sccOriginalInitial,tapes⟩ :
      SccOriginalHost.Cfg))
    apply sccOriginalProjectionMountedTapes
    intro i
    fin_cases i <;> rfl
  have leave : mount childStop =
      sccOriginalCfg (some .finish) (sccOriginalTapes records [] live saved [] []) := by
    apply congrArg (fun tapes : SccOriginalTapes => (⟨some .finish,sccOriginalInitial,tapes⟩ : SccOriginalHost.Cfg))
    apply sccOriginalProjectionMountedTapes
    intro i
    fin_cases i <;> rfl
  change EvalsToInTime SccOriginalHost.step (mount childStart) (some (mount childStop)) _ at trace
  rw [enter,leave] at trace
  have finish : SccOriginalRun (sccOriginalCfg (some .finish) (sccOriginalTapes records [] live saved [] []))
      (steinerUnarySccOriginalProjectionHalted records live saved) 1 := sccOriginalOne rfl
  exact sccOriginalThen trace finish

private theorem sccOriginalRowsLength {n : ℕ} (pairs : List (Fin n × Fin n)) :
    (encodeSteinerUnaryCutRowStream pairs).length ≤ 2*n*pairs.length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction pairs with
  | nil => exact Nat.le_refl 0
  | cons edge rest smaller =>
    rw [List.map_cons,show steinerUnaryArcValues edge = (edge.1.val,edge.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
    have left := edge.1.isLt
    have right := edge.2.isLt
    omega

private theorem sccOriginalTableLength {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnarySccLabelTableAnswer graph).length ≤ 2*n^2 := by
  have bound := sccOriginalRowsLength ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))
  simp only [List.length_map,List.length_finRange] at bound
  rw [pow_two,← Nat.mul_assoc]
  exact bound

private theorem sccOriginalClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The bound pays for table construction, two table passes, and the native pair-projection loop. -/
noncomputable def steinerUnarySccOriginalProjectionClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccLabelTableClock + steinerUnarySccProjectionStreamClock.comp (Polynomial.C 2*X^2+X+Polynomial.C 2) +
    Polynomial.C 4*X^2+Polynomial.C 2*X+Polynomial.C 7

set_option maxHeartbeats 1400000 in
/-- On the original graph and pair sequence, build the exact shared
SCC table and return every original and projected row in order. -/
noncomputable def steinerUnarySccOriginalProjectionMachine_run {n : ℕ} (graph pairs : List (Fin n × Fin n))
    (suffix : SccOriginalWord) :
    let input := encodeSteinerUnarySccOriginalProjection graph pairs suffix
    let size := (encodeSteinerUnarySccOriginalProjection graph pairs []).length
    let records := steinerUnarySccProjectionStreamAnswer graph pairs
    let live := steinerUnarySccLabelTableAnswer graph++sccOriginalDivider::suffix
    SccOriginalRun (initList steinerUnarySccOriginalProjectionMachine input)
      (steinerUnarySccOriginalProjectionHalted records live (steinerUnaryOriginalLateGraph graph).reverse)
      (steinerUnarySccOriginalProjectionClock.eval size) := by
  intro input size records live
  let graphWord := steinerUnaryOriginalLateGraph graph
  let pairWord := encodeSteinerUnaryCutRowStream pairs
  let labels := steinerUnarySccLabelTableAnswer graph
  let tableInputSize := (encodeSteinerUnarySccLabelTable graph []).length
  let projectionInput := encodeSteinerUnarySccProjectionStream graph pairs suffix
  let projectionSize := (encodeSteinerUnarySccProjectionStream graph pairs []).length
  have built := sccOriginalBuildTable graph (pairWord++sccOriginalDivider::suffix)
  have framed := sccOriginalFrameProjection pairWord labels graphWord.reverse suffix (sccOriginalPairDividerSafe pairs)
  change SccOriginalRun _ (sccOriginalCfg (some (.project SccOriginalProjection.main))
    (sccOriginalTapes [] [] projectionInput graphWord.reverse [] [])) (2*pairWord.length+2*labels.length+6) at framed
  have projected := sccOriginalRunProjection graph pairs suffix
  have trace := sccOriginalThen (sccOriginalThen built framed) projected
  have inputLength : size = graphWord.length+pairWord.length+2 := by
    simp only [size,encodeSteinerUnarySccOriginalProjection,encodeSteinerUnarySccLabelTable,encodeSteinerUnaryLateGraphDimension,
      List.length_append,List.length_cons,List.length_nil,graphWord,pairWord]
    omega
  have tableInputLength : tableInputSize = graphWord.length+1 := by
    simp only [tableInputSize,encodeSteinerUnarySccLabelTable,encodeSteinerUnaryLateGraphDimension,graphWord,
      List.length_append,List.length_cons,List.length_nil]
  have projectionLength : projectionSize = pairWord.length+labels.length+2 := by
    simp only [projectionSize,encodeSteinerUnarySccProjectionStream,pairWord,labels,List.length_append,List.length_cons,List.length_nil]
    omega
  have dim : n ≤ graphWord.length := by
    rw [show graphWord = _ from steinerUnaryOriginalLateGraph_dimension_and_rows graph,List.length_append]
    simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate]
    exact Nat.le_add_right _ _
  have dimSquare : n^2 ≤ size^2 := Nat.pow_le_pow_left (by omega) _
  have tableSize : labels.length ≤ 2*size^2 := (sccOriginalTableLength graph).trans (Nat.mul_le_mul_left 2 dimSquare)
  have tableTime : steinerUnarySccLabelTableClock.eval tableInputSize ≤ steinerUnarySccLabelTableClock.eval size :=
    sccOriginalClockMono steinerUnarySccLabelTableClock (by omega)
  have projectionTime : steinerUnarySccProjectionStreamClock.eval projectionSize ≤
      steinerUnarySccProjectionStreamClock.eval (2*size^2+size+2) :=
    sccOriginalClockMono steinerUnarySccProjectionStreamClock (by omega)
  change SccOriginalRun (initList SccOriginalHost input)
    (steinerUnarySccOriginalProjectionHalted records live graphWord.reverse)
    (steinerUnarySccLabelTableClock.eval tableInputSize+(2*pairWord.length+2*labels.length+6)+
      (steinerUnarySccProjectionStreamClock.eval projectionSize+1)) at trace
  refine ⟨trace.toEvalsTo,trace.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccOriginalProjectionClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow]
  omega

end OnlineReachabilityPreservers
