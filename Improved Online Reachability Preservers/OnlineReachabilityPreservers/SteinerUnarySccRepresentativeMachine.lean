import OnlineReachabilityPreservers.Components
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryLateGraphDimensionMachine

/-! Compute the canonical SCC representative by native diagonal interval search. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccNativeSymbol := SteinerGraphSeedStartSymbol
private abbrev SccNativeWord := List SccNativeSymbol
private abbrev SccNativeTapes := Fin 52 → SccNativeWord
private abbrev SccNativeDimension := steinerUnaryLateGraphDimensionMachine
private abbrev SccNativeCandidates := steinerUnaryAllVertexCandidatesMachine
private abbrev SccNativeQuery := steinerUnaryIntervalVertexQueryMachine
private def sccNativeDivider : SccNativeSymbol := steinerGraphSeedEarlyDivider
private def sccNativeKey (rank : ℕ) : SccNativeWord :=
  List.replicate rank (steinerGraphSeedWordSymbol (some true)) ++ [steinerGraphSeedWordSymbol none]

/-- The interval of a reflexive request is exactly its strongly connected component. -/
theorem steinerReachInterval_diagonal_eq_componentVertices {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) :
    reachInterval G (v,v) = componentVertices G v := by
  ext u
  rw [mem_reachInterval,mem_componentVertices]
  exact and_comm

/-- Read one original graph and the queried vertex, with an opaque following word. -/
def encodeSteinerUnarySccRepresentative {n : ℕ} (graph : List (Fin n × Fin n))
    (v : Fin n) (suffix : SccNativeWord) : SccNativeWord :=
  encodeSteinerUnaryLateGraphDimension graph (sccNativeKey v.val ++ sccNativeDivider :: suffix)

/-- Return the SCC's size and its least vertex, in the native interval-summary code. -/
def steinerUnarySccRepresentativeAnswer {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) : SccNativeWord :=
  steinerUnaryIntervalVertexSummaryReply (componentVertices graph.toFinset v).card (some (componentLabel graph.toFinset v))

private theorem sccNativeIntervalSummary {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) :
    steinerUnaryIntervalVertexQueryAnswer graph (v,v) (List.finRange n) = steinerUnarySccRepresentativeAnswer graph v := by
  let s := componentVertices graph.toFinset v
  have all : (List.finRange n).toFinset = Finset.univ := by ext u; simp
  have ordered : (List.finRange n).Pairwise (· ≤ ·) := (List.pairwise_lt_finRange n).imp fun less => less.le
  have present : v ∈ s := mem_componentVertices.mpr (.refl graph.toFinset v)
  rcases least?_some ⟨v,present⟩ with ⟨root,minimum⟩
  have source : hitHub graph.toFinset (List.finRange n).toFinset (v,v) = some (componentLabel graph.toFinset v) := by
    rw [hitHub,all,Finset.univ_inter,steinerReachInterval_diagonal_eq_componentVertices]
    change least? s = some ((least? s).getD v)
    rw [minimum]
    rfl
  simp only [steinerUnaryIntervalVertexQueryAnswer,steinerUnarySccRepresentativeAnswer,
    steinerIntervalVertices_finRange_length,steinerIntervalVertices_head?_eq_hitHub graph (v,v) _ ordered,
    steinerReachInterval_diagonal_eq_componentVertices,source]

private theorem sccNativeQueryFrame {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) :
    encodeSteinerUnaryIntervalVertices graph (v,v) (List.finRange n) =
      sccNativeKey v.val ++ (sccNativeKey v.val ++ (encodeSteinerUnaryIntervalVertexSummary (List.finRange n) ++
        .inl () :: steinerUnaryOriginalLateGraph graph)) := rfl

private instance : DecidableEq SccNativeSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccNativeSymbol := SccNativeQuery.Γk₀Fin
private instance : Fintype SccNativeDimension.Λ := SccNativeDimension.ΛFin
private instance : Fintype SccNativeDimension.σ := SccNativeDimension.σFin
private instance : Fintype SccNativeCandidates.Λ := SccNativeCandidates.ΛFin
private instance : Fintype SccNativeCandidates.σ := SccNativeCandidates.σFin
private instance : Fintype SccNativeQuery.Λ := SccNativeQuery.ΛFin
private instance : Fintype SccNativeQuery.σ := SccNativeQuery.σFin

private inductive SccNativeLabel where
  | graph (state : SccNativeDimension.Λ)
  | vertex | clearDimension
  | enumerate (state : SccNativeCandidates.Λ)
  | copyGraph | restoreGraph | markGraph
  | reverseProbes | putProbes
  | copyTarget | restoreTarget | copySource | restoreSource
  | query (state : SccNativeQuery.Λ)
  | finish
  deriving Fintype

private abbrev SccNativeRegister := Option SccNativeSymbol × SccNativeDimension.σ ×
  SccNativeCandidates.σ × SccNativeQuery.σ
private abbrev SccNativeCode := StackMachineTag.Program (Fin 52) SccNativeSymbol SccNativeLabel SccNativeRegister
private def sccNativeInitial : SccNativeRegister :=
  (none,SccNativeDimension.initialState,SccNativeCandidates.initialState,SccNativeQuery.initialState)
private def sccNativeRecord (seen : Option SccNativeSymbol) : SccNativeRegister := (seen,sccNativeInitial.2)
private def sccNativeNext (state : SccNativeLabel) : SccNativeCode := load (fun _ => sccNativeInitial) (goto fun _ => state)

private def sccNativeGraphSlots : Fin 4 ↪ Fin 52 where
  toFun := ![46,47,50,51]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccNativeCandidateSlots : Fin 3 ↪ Fin 52 where
  toFun := ![50,51,0]
  inj' := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccNativeQuerySlots : Fin 46 ↪ Fin 52 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 52 → ℕ) equal)

private def sccNativeGraphTag : StackMachineTag SccNativeSymbol SccNativeSymbol SccNativeDimension.Λ SccNativeLabel
    SccNativeDimension.σ SccNativeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccNativeCandidates.initialState,SccNativeQuery.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccNativeCandidateTag : StackMachineTag SccNativeSymbol SccNativeSymbol SccNativeCandidates.Λ SccNativeLabel
    SccNativeCandidates.σ SccNativeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccNativeDimension.initialState,r,SccNativeQuery.initialState)
  readRegister := fun r => r.2.2.1
  writeLabel := .enumerate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccNativeQueryTag : StackMachineTag SccNativeSymbol SccNativeSymbol SccNativeQuery.Λ SccNativeLabel
    SccNativeQuery.σ SccNativeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccNativeDimension.initialState,SccNativeCandidates.initialState,r)
  readRegister := fun r => r.2.2.2
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccNativeMove (source destination : Fin 52) (apart : source ≠ destination)
    (delimiter : Option SccNativeSymbol) (again after : SccNativeLabel) :
    StackPrefixMove (Fin 52) SccNativeSymbol SccNativeLabel SccNativeRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := some after
  initial := sccNativeInitial
  record := sccNativeRecord
  read := Prod.fst
  read_record _ := rfl

private def sccNativeVertex := sccNativeMove 46 48 (by decide) (some sccNativeDivider) .vertex .clearDimension
private def sccNativeReverseProbes := sccNativeMove 51 50 (by decide) none .reverseProbes .putProbes
private def sccNativePutProbes := sccNativeMove 50 5 (by decide) none .putProbes .copyTarget

private def sccNativeCopy (source : Fin 52) (scratch : source ≠ 50) (distinct : source ≠ 5)
    (scan restore after : SccNativeLabel) : StackWordCopy (Fin 52) SccNativeSymbol SccNativeLabel SccNativeRegister where
  source := source
  scratch := 50
  destination := 5
  source_scratch := scratch
  source_destination := distinct
  scratch_destination := by decide
  scan := scan
  restore := restore
  after := some after
  initial := sccNativeInitial
  record := sccNativeRecord
  read := Prod.fst
  read_record _ := rfl

private def sccNativeCopyGraph := sccNativeCopy 47 (by decide) (by decide) .copyGraph .restoreGraph .markGraph
private def sccNativeCopyTarget := sccNativeCopy 48 (by decide) (by decide) .copyTarget .restoreTarget .copySource
private def sccNativeCopySource := sccNativeCopy 48 (by decide) (by decide) .copySource .restoreSource (.query SccNativeQuery.main)

private def sccNativeProgram : SccNativeLabel → SccNativeCode
  | .graph label => StackIndexEmbedding.statement sccNativeGraphSlots
      (sccNativeGraphTag.returningStatement .vertex (SccNativeDimension.m label))
  | .vertex => sccNativeVertex.code
  | .clearDimension => pop 51 (fun _ => sccNativeRecord) <|
      branch (fun r => r.1.isSome) (sccNativeNext .clearDimension) (sccNativeNext (.enumerate SccNativeCandidates.main))
  | .enumerate label => StackIndexEmbedding.statement sccNativeCandidateSlots
      (sccNativeCandidateTag.returningStatement .copyGraph (SccNativeCandidates.m label))
  | .copyGraph => sccNativeCopyGraph.scanCode
  | .restoreGraph => sccNativeCopyGraph.restorePart.code
  | .markGraph => push 5 (fun _ => .inl ()) (sccNativeNext .reverseProbes)
  | .reverseProbes => sccNativeReverseProbes.code
  | .putProbes => sccNativePutProbes.code
  | .copyTarget => sccNativeCopyTarget.scanCode
  | .restoreTarget => sccNativeCopyTarget.restorePart.code
  | .copySource => sccNativeCopySource.scanCode
  | .restoreSource => sccNativeCopySource.restorePart.code
  | .query label => StackIndexEmbedding.statement sccNativeQuerySlots
      (sccNativeQueryTag.returningStatement .finish (SccNativeQuery.m label))
  | .finish => load (fun _ => sccNativeInitial) halt

/-- Enumerate the vertices from the actual graph dimension and query the
strongly connected component of one original vertex. -/
abbrev steinerUnarySccRepresentativeMachine : FinTM2 where
  K := Fin 52
  k₀ := 46
  k₁ := 45
  Γ _ := SccNativeSymbol
  Λ := SccNativeLabel
  main := .graph SccNativeDimension.main
  σ := SccNativeRegister
  initialState := sccNativeInitial
  m := sccNativeProgram

private abbrev SccNativeHost := steinerUnarySccRepresentativeMachine
private def sccNativeTapes (live answer suffix graph vertex first second : SccNativeWord) : SccNativeTapes :=
  fun i => if i = 5 then live else if i = 45 then answer else if i = 46 then suffix
    else if i = 47 then graph else if i = 48 then vertex else if i = 50 then first else if i = 51 then second else []

private def sccNativeCfg (label : Option SccNativeLabel) (tapes : SccNativeTapes) : SccNativeHost.Cfg :=
  ⟨label,sccNativeInitial,tapes⟩

private abbrev SccNativeRun (first last : SccNativeHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccNativeHost.step first (some last) ticks

/-- The summary is on port 45, with the opaque suffix on 46 and both original archives on 47 and 48. -/
def steinerUnarySccRepresentativeHalted (answer suffix graph vertex : SccNativeWord) :
    steinerUnarySccRepresentativeMachine.Cfg :=
  sccNativeCfg none (sccNativeTapes [] answer suffix graph vertex [] [])

private def sccNativeOne {first last : SccNativeHost.Cfg} (step : SccNativeHost.step first = some last) :
    SccNativeRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccNativeThen {first middle last : SccNativeHost.Cfg} {x y : ℕ}
    (before : SccNativeRun first middle x) (after : SccNativeRun middle last y) : SccNativeRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccNativeSet5 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 5 word =
      sccNativeTapes word answer suffix graph vertex first second := by
  funext slot
  by_cases same : slot = 5 <;> simp [sccNativeTapes,same]

private theorem sccNativeSet45 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 45 word =
      sccNativeTapes live word suffix graph vertex first second := by
  funext slot
  by_cases same : slot = 45 <;> simp [sccNativeTapes,same]

private theorem sccNativeSet46 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 46 word =
      sccNativeTapes live answer word graph vertex first second := by
  funext slot
  by_cases same : slot = 46 <;> simp [sccNativeTapes,same]

private theorem sccNativeSet48 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 48 word =
      sccNativeTapes live answer suffix graph word first second := by
  funext slot
  by_cases same : slot = 48 <;> simp [sccNativeTapes,same]

private theorem sccNativeSet50 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 50 word =
      sccNativeTapes live answer suffix graph vertex word second := by
  funext slot
  by_cases same : slot = 50 <;> simp [sccNativeTapes,same]

private theorem sccNativeSet51 (live answer suffix graph vertex first second word : SccNativeWord) :
    Function.update (sccNativeTapes live answer suffix graph vertex first second) 51 word =
      sccNativeTapes live answer suffix graph vertex first word := by
  funext slot
  by_cases same : slot = 51 <;> simp [sccNativeTapes,same]

private theorem sccNativeDimensionTapes (live graph first second : SccNativeWord) :
    StackIndexEmbedding.tapesAt sccNativeGraphSlots (![live,graph,first,second] : Fin 4 → SccNativeWord) (fun _ => []) =
      sccNativeTapes [] [] live graph [] first second := by
  funext slot
  by_cases mounted : ∃ i, sccNativeGraphSlots i = slot
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccNativeGraphSlots i ≠ slot := fun i eq => mounted ⟨i,eq⟩
    have notLive : slot ≠ 46 := (outside 0).symm
    have notGraph : slot ≠ 47 := (outside 1).symm
    have notFirst : slot ≠ 50 := (outside 2).symm
    have notSecond : slot ≠ 51 := (outside 3).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp [sccNativeTapes,notLive,notGraph,notFirst,notSecond]

private noncomputable def sccNativeReadGraph {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : SccNativeWord) :
    let input := encodeSteinerUnaryLateGraphDimension graph suffix
    let graphWord := steinerUnaryOriginalLateGraph graph
    let dimension := encodeSteinerUnaryAllVertexCandidates n
    SccNativeRun (sccNativeCfg (some (.graph SccNativeDimension.main)) (sccNativeTapes [] [] input [] [] [] []))
      (sccNativeCfg (some .vertex) (sccNativeTapes [] [] suffix graphWord.reverse [] dimension dimension))
      (graphWord.length+1) := by
  intro input graphWord dimension
  let childStart := initList SccNativeDimension input
  let childStop : SccNativeDimension.Cfg := ⟨none,none,![suffix,graphWord.reverse,dimension,dimension]⟩
  let mount := StackIndexEmbedding.mountedReturn sccNativeGraphSlots sccNativeGraphTag .vertex (fun _ => [])
  have native := steinerUnaryLateGraphDimensionMachine_run graph suffix
  have lifted := StackIndexEmbedding.mountedReturn_run sccNativeGraphSlots sccNativeGraphTag .vertex (fun _ => [])
    (base := SccNativeDimension.m) (host := sccNativeProgram) (fun _ => rfl) native
  have enter : mount childStart =
      sccNativeCfg (some (.graph SccNativeDimension.main)) (sccNativeTapes [] [] input [] [] [] []) := by
    apply congrArg (fun tapes : SccNativeTapes => (⟨some (.graph SccNativeDimension.main),sccNativeInitial,tapes⟩ : SccNativeHost.Cfg))
    change StackIndexEmbedding.tapesAt sccNativeGraphSlots (fun i => ((initList SccNativeDimension input).stk i).map id)
      (fun _ => []) = _
    have childTape : (fun i => ((initList SccNativeDimension input).stk i).map id) =
        (![input,[],[],[]] : Fin 4 → SccNativeWord) := by
      funext i
      rw [List.map_id]
      fin_cases i <;> rfl
    rw [childTape]
    exact sccNativeDimensionTapes input [] [] []
  have leave : mount childStop = sccNativeCfg (some .vertex)
      (sccNativeTapes [] [] suffix graphWord.reverse [] dimension dimension) := by
    apply congrArg (fun tapes : SccNativeTapes => (⟨some .vertex,sccNativeInitial,tapes⟩ : SccNativeHost.Cfg))
    change StackIndexEmbedding.tapesAt sccNativeGraphSlots
      (fun i => ((![suffix,graphWord.reverse,dimension,dimension] : Fin 4 → SccNativeWord) i).map id) (fun _ => []) = _
    simp only [List.map_id]
    exact sccNativeDimensionTapes suffix graphWord.reverse dimension dimension
  change EvalsToInTime SccNativeHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  exact lifted

private theorem sccNativeKeySafe (rank : ℕ) : sccNativeDivider ∉ sccNativeKey rank := by
  intro member
  rcases List.mem_append.mp member with tallies | ending
  · have equal := List.eq_of_mem_replicate tallies
    cases equal
  · have equal := List.mem_singleton.mp ending
    cases equal

private def sccNativeReadVertex (rank : ℕ) (suffix graph dimension : SccNativeWord) :
    let key := sccNativeKey rank
    SccNativeRun (sccNativeCfg (some .vertex)
      (sccNativeTapes [] [] (key ++ sccNativeDivider :: suffix) graph [] dimension dimension))
      (sccNativeCfg (some .clearDimension) (sccNativeTapes [] [] suffix graph key.reverse dimension dimension))
      (key.length+1) := by
  intro key
  let tapes := sccNativeTapes [] [] (key ++ sccNativeDivider :: suffix) graph [] dimension dimension
  have allowed (symbol : SccNativeSymbol) (inside : symbol ∈ key) : sccNativeVertex.accept (some symbol) = true := by
    change decide (some symbol ≠ some sccNativeDivider) = true
    exact decide_eq_true fun equal => sccNativeKeySafe rank (Option.some.inj equal ▸ inside)
  have move := sccNativeVertex.run (host := sccNativeProgram) rfl key (sccNativeDivider :: suffix) tapes rfl allowed rfl
  change SccNativeRun (sccNativeCfg (some .vertex) tapes)
    (sccNativeCfg (some .clearDimension) (Function.update (Function.update tapes 48 (key.reverse++[])) 46 suffix)) _ at move
  simpa only [tapes,List.append_nil,sccNativeSet48,sccNativeSet46] using move

private def sccNativeClearDimension (word suffix graph vertex dimension : SccNativeWord) :
    SccNativeRun (sccNativeCfg (some .clearDimension) (sccNativeTapes [] [] suffix graph vertex dimension word))
      (sccNativeCfg (some (.enumerate SccNativeCandidates.main)) (sccNativeTapes [] [] suffix graph vertex dimension []))
      (word.length+1) := by
  induction word with
  | nil =>
    apply sccNativeOne
    change some (sccNativeCfg (some (.enumerate SccNativeCandidates.main))
      (Function.update (sccNativeTapes [] [] suffix graph vertex dimension []) 51 [])) = _
    rw [sccNativeSet51]
  | cons symbol word previous =>
    have step : SccNativeRun (sccNativeCfg (some .clearDimension)
      (sccNativeTapes [] [] suffix graph vertex dimension (symbol::word)))
      (sccNativeCfg (some .clearDimension) (sccNativeTapes [] [] suffix graph vertex dimension word)) 1 := by
      apply sccNativeOne
      change some (sccNativeCfg (some .clearDimension)
        (Function.update (sccNativeTapes [] [] suffix graph vertex dimension (symbol::word)) 51 word)) = _
      rw [sccNativeSet51]
    simpa only [List.length_cons,Nat.add_comm 1] using sccNativeThen step previous

private noncomputable def sccNativeEnumerate (n : ℕ) (suffix graph vertex : SccNativeWord) :
    let dimension := encodeSteinerUnaryAllVertexCandidates n
    let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
    SccNativeRun (sccNativeCfg (some (.enumerate SccNativeCandidates.main)) (sccNativeTapes [] [] suffix graph vertex dimension []))
      (sccNativeCfg (some .copyGraph) (sccNativeTapes [] [] suffix graph vertex [] probes))
      (5*n^2+2*n+3) := by
  intro dimension probes
  let extra := sccNativeTapes [] [] suffix graph vertex [] []
  let childStart := initList SccNativeCandidates dimension
  let childStop := haltList SccNativeCandidates probes
  let mount := StackIndexEmbedding.mountedReturn sccNativeCandidateSlots sccNativeCandidateTag .copyGraph extra
  have vacant (port : Fin 3) : extra (sccNativeCandidateSlots port) = [] := by fin_cases port <;> rfl
  have native : EvalsToInTime SccNativeCandidates.step childStart (some childStop) (5*n^2+2*n+3) :=
    steinerUnaryAllVertexCandidatesMachine_run n
  have lifted := StackIndexEmbedding.mountedReturn_run sccNativeCandidateSlots sccNativeCandidateTag .copyGraph extra
    (base := SccNativeCandidates.m) (host := sccNativeProgram) (fun _ => rfl) native
  have enter := StackIndexEmbedding.mountedReturn_singleton sccNativeCandidateSlots sccNativeCandidateTag
    .copyGraph extra vacant rfl childStart 0 dimension (.enumerate SccNativeCandidates.main) sccNativeInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton sccNativeCandidateSlots sccNativeCandidateTag
    .copyGraph extra vacant rfl childStop 1 probes .copyGraph sccNativeInitial rfl rfl (fun _ => rfl)
  change mount childStart =
    sccNativeCfg (some (.enumerate SccNativeCandidates.main)) (Function.update extra 50 dimension) at enter
  change mount childStop = sccNativeCfg (some .copyGraph) (Function.update extra 51 probes) at leave
  simp only [extra,sccNativeSet50] at enter
  simp only [extra,sccNativeSet51] at leave
  change EvalsToInTime SccNativeHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  exact lifted

private def sccNativePrepareQuery (graph key probes suffix : SccNativeWord) :
    let candidates := probes ++ .inl () :: graph
    let packed := key ++ (key ++ candidates)
    SccNativeRun (sccNativeCfg (some .copyGraph) (sccNativeTapes [] [] suffix graph.reverse key.reverse [] probes))
      (sccNativeCfg (some (.query SccNativeQuery.main)) (sccNativeTapes packed [] suffix graph.reverse key.reverse [] []))
      (2*graph.length+2*probes.length+4*key.length+9) := by
  intro candidates packed
  have graphCopy := sccNativeCopyGraph.run (host := sccNativeProgram) rfl rfl graph.reverse
    (sccNativeTapes [] [] suffix graph.reverse key.reverse [] probes) rfl rfl
  change SccNativeRun (sccNativeCfg (some .copyGraph) _)
    (sccNativeCfg (some .markGraph) (Function.update _ 5 (graph.reverse.reverse++[]))) (2*graph.reverse.length+2) at graphCopy
  rw [List.reverse_reverse,List.append_nil,sccNativeSet5,List.length_reverse] at graphCopy
  have mark : SccNativeRun (sccNativeCfg (some .markGraph) (sccNativeTapes graph [] suffix graph.reverse key.reverse [] probes))
      (sccNativeCfg (some .reverseProbes) (sccNativeTapes (.inl () :: graph) [] suffix graph.reverse key.reverse [] probes)) 1 := by
    apply sccNativeOne
    change some (sccNativeCfg (some .reverseProbes) (Function.update
      (sccNativeTapes graph [] suffix graph.reverse key.reverse [] probes) 5 (.inl () :: graph))) = _
    rw [sccNativeSet5]
  have reverse := sccNativeReverseProbes.runAll (host := sccNativeProgram) rfl probes
    (sccNativeTapes (.inl () :: graph) [] suffix graph.reverse key.reverse [] probes) rfl rfl
  change SccNativeRun (sccNativeCfg (some .reverseProbes) _)
    (sccNativeCfg (some .putProbes) (Function.update (Function.update _ 50 (probes.reverse++[])) 51 [])) _ at reverse
  rw [List.append_nil,sccNativeSet50,sccNativeSet51] at reverse
  have put := sccNativePutProbes.runAll (host := sccNativeProgram) rfl probes.reverse
    (sccNativeTapes (.inl () :: graph) [] suffix graph.reverse key.reverse probes.reverse []) rfl rfl
  change SccNativeRun (sccNativeCfg (some .putProbes) _) (sccNativeCfg (some .copyTarget)
    (Function.update (Function.update _ 5 (probes.reverse.reverse++ .inl ()::graph)) 50 [])) (probes.reverse.length+1) at put
  rw [List.reverse_reverse,sccNativeSet5,sccNativeSet50,List.length_reverse] at put
  have target := sccNativeCopyTarget.run (host := sccNativeProgram) rfl rfl key.reverse
    (sccNativeTapes candidates [] suffix graph.reverse key.reverse [] []) rfl rfl
  change SccNativeRun (sccNativeCfg (some .copyTarget) _) (sccNativeCfg (some .copySource)
    (Function.update _ 5 (key.reverse.reverse++candidates))) (2*key.reverse.length+2) at target
  rw [List.reverse_reverse,sccNativeSet5,List.length_reverse] at target
  have source := sccNativeCopySource.run (host := sccNativeProgram) rfl rfl key.reverse
    (sccNativeTapes (key++candidates) [] suffix graph.reverse key.reverse [] []) rfl rfl
  change SccNativeRun (sccNativeCfg (some .copySource) _) (sccNativeCfg (some (.query SccNativeQuery.main))
    (Function.update _ 5 (key.reverse.reverse++(key++candidates)))) (2*key.reverse.length+2) at source
  rw [List.reverse_reverse,sccNativeSet5,List.length_reverse] at source
  have run := sccNativeThen (sccNativeThen (sccNativeThen (sccNativeThen (sccNativeThen graphCopy mark) reverse) put) target) source
  convert run using 1
  omega

private noncomputable def sccNativeRunQuery {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) (suffix : SccNativeWord) :
    let input := encodeSteinerUnaryIntervalVertices graph (v,v) (List.finRange n)
    let output := steinerUnarySccRepresentativeAnswer graph v
    let savedGraph := (steinerUnaryOriginalLateGraph graph).reverse
    let savedVertex := (sccNativeKey v.val).reverse
    SccNativeRun (sccNativeCfg (some (.query SccNativeQuery.main)) (sccNativeTapes input [] suffix savedGraph savedVertex [] []))
      (steinerUnarySccRepresentativeHalted output suffix savedGraph savedVertex)
      (steinerUnaryIntervalVertexQueryClock.eval input.length+1) := by
  intro input output savedGraph savedVertex
  let extra := sccNativeTapes [] [] suffix savedGraph savedVertex [] []
  let childStart := initList SccNativeQuery input
  let childStop := haltList SccNativeQuery output
  let mount := StackIndexEmbedding.mountedReturn sccNativeQuerySlots sccNativeQueryTag .finish extra
  have vacant (port : Fin 46) : extra (sccNativeQuerySlots port) = [] := by fin_cases port <;> rfl
  have source := steinerUnaryIntervalVertexQueryMachine_run graph (v,v) (List.finRange n)
  have native : EvalsToInTime SccNativeQuery.step childStart (some childStop)
      (steinerUnaryIntervalVertexQueryClock.eval input.length) := by
    change EvalsToInTime SccNativeQuery.step childStart
      (some (haltList SccNativeQuery (steinerUnaryIntervalVertexQueryAnswer graph (v,v) (List.finRange n)))) _ at source
    rw [sccNativeIntervalSummary] at source
    exact source
  have lifted := StackIndexEmbedding.mountedReturn_run sccNativeQuerySlots sccNativeQueryTag .finish extra
    (base := SccNativeQuery.m) (host := sccNativeProgram) (fun _ => rfl) native
  have enter := StackIndexEmbedding.mountedReturn_singleton sccNativeQuerySlots sccNativeQueryTag
    .finish extra vacant rfl childStart 5 input (.query SccNativeQuery.main) sccNativeInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton sccNativeQuerySlots sccNativeQueryTag
    .finish extra vacant rfl childStop 45 output .finish sccNativeInitial rfl rfl (fun _ => rfl)
  change mount childStart = sccNativeCfg (some (.query SccNativeQuery.main)) (Function.update extra 5 input) at enter
  change mount childStop = sccNativeCfg (some .finish) (Function.update extra 45 output) at leave
  simp only [extra,sccNativeSet5] at enter
  simp only [extra,sccNativeSet45] at leave
  change EvalsToInTime SccNativeHost.step (mount childStart) (some (mount childStop)) _ at lifted
  rw [enter,leave] at lifted
  have stop : SccNativeRun (sccNativeCfg (some .finish) (sccNativeTapes [] output suffix savedGraph savedVertex [] []))
      (steinerUnarySccRepresentativeHalted output suffix savedGraph savedVertex) 1 := sccNativeOne rfl
  exact sccNativeThen lifted stop

private theorem sccNativeClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y smaller
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller _)

/-- Polynomial time in the original graph and vertex word, without the opaque suffix. -/
noncomputable def steinerUnarySccRepresentativeClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryIntervalVertexQueryClock.comp (Polynomial.C 2*X^2+Polynomial.C 2*X+Polynomial.C 1) +
    Polynomial.C 9*X^2+Polynomial.C 8*X+Polynomial.C 16

private theorem sccNativeProbesLength (n : ℕ) :
    (encodeSteinerUnaryIntervalVertexSummary (List.finRange n)).length ≤ 2*n^2 := by
  rw [← steinerUnaryVertexRankCandidates_range,steinerUnaryVertexRankCandidates_length]
  exact Nat.mul_le_mul_left 2 (encodeSteinerUnaryVertexRanks_range_length_le n)

set_option maxHeartbeats 1600000 in
/-- The original graph and queried vertex produce the actual SCC size and
canonical representative, with exact preservation of the following input. -/
noncomputable def steinerUnarySccRepresentativeMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n)
    (suffix : SccNativeWord) :
    let input := encodeSteinerUnarySccRepresentative graph v suffix
    let size := (encodeSteinerUnarySccRepresentative graph v []).length
    SccNativeRun (initList steinerUnarySccRepresentativeMachine input)
      (steinerUnarySccRepresentativeHalted (steinerUnarySccRepresentativeAnswer graph v) suffix
        (steinerUnaryOriginalLateGraph graph).reverse (sccNativeKey v.val).reverse)
      (steinerUnarySccRepresentativeClock.eval size) := by
  intro input size
  let graphWord := steinerUnaryOriginalLateGraph graph
  let key := sccNativeKey v.val
  let dimension := encodeSteinerUnaryAllVertexCandidates n
  let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let query := encodeSteinerUnaryIntervalVertices graph (v,v) (List.finRange n)
  have read := sccNativeReadGraph graph (key ++ sccNativeDivider :: suffix)
  have archive := sccNativeReadVertex v.val suffix graphWord.reverse dimension
  have clear := sccNativeClearDimension dimension suffix graphWord.reverse key.reverse dimension
  have enumerated := sccNativeEnumerate n suffix graphWord.reverse key.reverse
  have packed := sccNativePrepareQuery graphWord key probes suffix
  change SccNativeRun (sccNativeCfg (some .copyGraph)
    (sccNativeTapes [] [] suffix graphWord.reverse key.reverse [] probes))
    (sccNativeCfg (some (.query SccNativeQuery.main)) (sccNativeTapes query [] suffix graphWord.reverse key.reverse [] [])) _ at packed
  have summarised := sccNativeRunQuery graph v suffix
  have joined := sccNativeThen (sccNativeThen (sccNativeThen (sccNativeThen (sccNativeThen
    read archive) clear) enumerated) packed) summarised
  have begin : sccNativeCfg (some (.graph SccNativeDimension.main))
      (sccNativeTapes [] [] input [] [] [] []) = initList SccNativeHost input := by
    apply congrArg (fun tapes : SccNativeTapes => (⟨some (.graph SccNativeDimension.main),sccNativeInitial,tapes⟩ : SccNativeHost.Cfg))
    funext i
    change _ = if i = 46 then input else []
    by_cases port : i = 46
    · subst i; rfl
    · simp [sccNativeTapes,port]
  change SccNativeRun (sccNativeCfg (some (.graph SccNativeDimension.main))
    (sccNativeTapes [] [] input [] [] [] [])) _ _ at joined
  rw [begin] at joined
  have dimensionLength : dimension.length = n := by simp [dimension,encodeSteinerUnaryAllVertexCandidates]
  have nFits : n ≤ graphWord.length := by
    rw [show graphWord = _ from steinerUnaryOriginalLateGraph_dimension_and_rows graph,List.length_append]
    exact (le_of_eq dimensionLength.symm).trans (Nat.le_add_right _ _)
  have sizeShape : size = graphWord.length+key.length+2 := by
    simp only [size,encodeSteinerUnarySccRepresentative,encodeSteinerUnaryLateGraphDimension,graphWord,key,
      List.length_append,List.length_cons,List.length_nil]
    omega
  have queryLength : query.length = graphWord.length+2*key.length+probes.length+1 := by
    rw [show query = _ from sccNativeQueryFrame graph v]
    simp only [sccNativeKey,graphWord,key,probes,List.length_append,List.length_cons]
    omega
  have power : n^2 ≤ size^2 := Nat.pow_le_pow_left (by omega) _
  have probesLength : probes.length ≤ 2*n^2 := sccNativeProbesLength n
  have queryFits : query.length ≤ 2*size^2+2*size+1 := by omega
  have mainTime : steinerUnaryIntervalVertexQueryClock.eval query.length ≤
      steinerUnaryIntervalVertexQueryClock.eval (2*size^2+2*size+1) :=
    sccNativeClockMono steinerUnaryIntervalVertexQueryClock queryFits
  change SccNativeRun _ _
    (graphWord.length+1+(key.length+1)+(dimension.length+1)+(5*n^2+2*n+3)+
      (2*graphWord.length+2*probes.length+4*key.length+9)+(steinerUnaryIntervalVertexQueryClock.eval query.length+1)) at joined
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccRepresentativeClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
