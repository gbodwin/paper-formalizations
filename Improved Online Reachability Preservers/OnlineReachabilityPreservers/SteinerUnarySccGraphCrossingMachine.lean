import OnlineReachabilityPreservers.SteinerUnarySccCrossingStreamMachine
import OnlineReachabilityPreservers.SteinerUnarySccGraphProjectionMachine

/-! Build the exact crossing arc records directly from one original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccGraphCrossingSymbol := SteinerGraphSeedStartSymbol
private abbrev SccGraphCrossingWord := List SccGraphCrossingSymbol
private abbrev SccGraphCrossingBuild := steinerUnarySccGraphProjectionMachine
private abbrev SccGraphCrossingFilter := steinerUnarySccCrossingStreamMachine
private def sccGraphCrossingDivider : SccGraphCrossingSymbol := steinerGraphSeedEarlyDivider

/-- One original graph and its boundary precede the untouched following word. -/
def encodeSteinerUnarySccGraphCrossing {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphCrossingWord) : SccGraphCrossingWord :=
  encodeSteinerUnarySccGraphProjection graph suffix

/-- The canonical crossing records of the original graph, in original occurrence order. -/
def steinerUnarySccGraphCrossingAnswer {n : ℕ} (graph : List (Fin n × Fin n)) : SccGraphCrossingWord :=
  steinerUnarySccCrossingStreamAnswer (steinerUnarySccProjectionRecords graph graph)

private instance : DecidableEq SccGraphCrossingSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccGraphCrossingSymbol := SccGraphCrossingBuild.Γk₀Fin
private instance : Fintype SccGraphCrossingBuild.Λ := SccGraphCrossingBuild.ΛFin
private instance : Fintype SccGraphCrossingBuild.σ := SccGraphCrossingBuild.σFin
private instance : Fintype SccGraphCrossingFilter.Λ := SccGraphCrossingFilter.ΛFin
private instance : Fintype SccGraphCrossingFilter.σ := SccGraphCrossingFilter.σFin

private inductive SccGraphCrossingLabel where
  | project (state : SccGraphCrossingBuild.Λ)
  | reverse | mark | place
  | filter (state : SccGraphCrossingFilter.Λ)
  | finish
  deriving Fintype

private abbrev SccGraphCrossingRegister :=
  Option SccGraphCrossingSymbol × SccGraphCrossingBuild.σ × SccGraphCrossingFilter.σ
private abbrev SccGraphCrossingCode :=
  StackMachineTag.Program (Fin 63) SccGraphCrossingSymbol SccGraphCrossingLabel SccGraphCrossingRegister
private def sccGraphCrossingInitial : SccGraphCrossingRegister :=
  (none,SccGraphCrossingBuild.initialState,SccGraphCrossingFilter.initialState)
private def sccGraphCrossingRecord (seen : Option SccGraphCrossingSymbol) : SccGraphCrossingRegister :=
  (seen,sccGraphCrossingInitial.2)
private def sccGraphCrossingNext (label : SccGraphCrossingLabel) : SccGraphCrossingCode :=
  load (fun _ => sccGraphCrossingInitial) (goto fun _ => label)

private def sccGraphCrossingBuildTag : StackMachineTag SccGraphCrossingSymbol SccGraphCrossingSymbol
    SccGraphCrossingBuild.Λ SccGraphCrossingLabel SccGraphCrossingBuild.σ SccGraphCrossingRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccGraphCrossingFilter.initialState)
  readRegister := Prod.fst ∘ Prod.snd
  writeLabel := .project
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccGraphCrossingFilterSlots : Fin 5 ↪ Fin 63 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 63 → ℕ) eq)

private def sccGraphCrossingFilterTag : StackMachineTag SccGraphCrossingSymbol SccGraphCrossingSymbol
    SccGraphCrossingFilter.Λ SccGraphCrossingLabel SccGraphCrossingFilter.σ SccGraphCrossingRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccGraphCrossingBuild.initialState,r)
  readRegister := Prod.snd ∘ Prod.snd
  writeLabel := .filter
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccGraphCrossingMove (source destination : Fin 63) (apart : source ≠ destination)
    (again after : SccGraphCrossingLabel) :
    StackPrefixMove (Fin 63) SccGraphCrossingSymbol SccGraphCrossingLabel SccGraphCrossingRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := again
  after := some after
  initial := sccGraphCrossingInitial
  record := sccGraphCrossingRecord
  read := Prod.fst
  read_record _ := rfl

private def sccGraphCrossingReverse := sccGraphCrossingMove 1 60 (by decide) .reverse .mark
private def sccGraphCrossingPlace :=
  sccGraphCrossingMove 60 0 (by decide) .place (.filter SccGraphCrossingFilter.main)

private def sccGraphCrossingProgram : SccGraphCrossingLabel → SccGraphCrossingCode
  | .project state => sccGraphCrossingBuildTag.returningStatement .reverse (SccGraphCrossingBuild.m state)
  | .reverse => sccGraphCrossingReverse.code
  | .mark => push 0 (fun _ => sccGraphCrossingDivider) (sccGraphCrossingNext .place)
  | .place => sccGraphCrossingPlace.code
  | .filter state => StackIndexEmbedding.statement sccGraphCrossingFilterSlots
      (sccGraphCrossingFilterTag.returningStatement .finish (SccGraphCrossingFilter.m state))
  | .finish => pop 0 (fun _ _ => sccGraphCrossingInitial) halt

/-- Project the original graph's own arcs and run the native crossing filter. -/
abbrev steinerUnarySccGraphCrossingMachine : FinTM2 where
  K := Fin 63
  k₀ := 52
  k₁ := 1
  Γ _ := SccGraphCrossingSymbol
  Λ := SccGraphCrossingLabel
  σ := SccGraphCrossingRegister
  main := .project SccGraphCrossingBuild.main
  initialState := sccGraphCrossingInitial
  m := sccGraphCrossingProgram

private abbrev SccGraphCrossingHost := steinerUnarySccGraphCrossingMachine
private abbrev SccGraphCrossingTapes := Fin 63 → SccGraphCrossingWord

private def sccGraphCrossingTapes (queue answer live graph scratch : SccGraphCrossingWord) :
    SccGraphCrossingTapes :=
  fun port => if port=0 then queue else if port=1 then answer else if port=52 then live
    else if port=53 then graph else if port=60 then scratch else []

private def sccGraphCrossingCfg (label : Option SccGraphCrossingLabel) (tapes : SccGraphCrossingTapes) :
    SccGraphCrossingHost.Cfg :=
  ⟨label,sccGraphCrossingInitial,tapes⟩

private abbrev SccGraphCrossingRun (first last : SccGraphCrossingHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccGraphCrossingHost.step first (some last) ticks

/-- Return the crossing records on tape 1, table and suffix on 52, and reversed graph on 53. -/
def steinerUnarySccGraphCrossingHalted (answer live graph : SccGraphCrossingWord) :
    steinerUnarySccGraphCrossingMachine.Cfg :=
  sccGraphCrossingCfg none (sccGraphCrossingTapes [] answer live graph [])

private def sccGraphCrossingOne {first last : SccGraphCrossingHost.Cfg}
    (step : SccGraphCrossingHost.step first = some last) : SccGraphCrossingRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccGraphCrossingThen {first middle last : SccGraphCrossingHost.Cfg} {x y : ℕ}
    (before : SccGraphCrossingRun first middle x) (after : SccGraphCrossingRun middle last y) :
    SccGraphCrossingRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccGraphCrossingSetQueue (queue answer live graph scratch word : SccGraphCrossingWord) :
    Function.update (sccGraphCrossingTapes queue answer live graph scratch) 0 word =
      sccGraphCrossingTapes word answer live graph scratch := by
  funext port
  by_cases same : port=0 <;> simp [sccGraphCrossingTapes,same]

private theorem sccGraphCrossingSetAnswer (queue answer live graph scratch word : SccGraphCrossingWord) :
    Function.update (sccGraphCrossingTapes queue answer live graph scratch) 1 word =
      sccGraphCrossingTapes queue word live graph scratch := by
  funext port
  by_cases same : port=1
  · subst port; rfl
  · simp [sccGraphCrossingTapes,same]

private theorem sccGraphCrossingSetScratch (queue answer live graph scratch word : SccGraphCrossingWord) :
    Function.update (sccGraphCrossingTapes queue answer live graph scratch) 60 word =
      sccGraphCrossingTapes queue answer live graph word := by
  funext port
  by_cases same : port=60
  · subst port; rfl
  · simp [sccGraphCrossingTapes,same]

private noncomputable def sccGraphCrossingRunProject {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphCrossingWord) :
    let input := encodeSteinerUnarySccGraphCrossing graph suffix
    let size := (encodeSteinerUnarySccGraphCrossing graph []).length
    let records := steinerUnarySccProjectionStreamAnswer graph graph
    let live := steinerUnarySccLabelTableAnswer graph++sccGraphCrossingDivider::suffix
    let saved := (steinerUnaryOriginalLateGraph graph).reverse
    SccGraphCrossingRun (initList SccGraphCrossingHost input)
      (sccGraphCrossingCfg (some .reverse) (sccGraphCrossingTapes [] records live saved []))
      (steinerUnarySccGraphProjectionClock.eval size) := by
  intro input size records live saved
  let childStart := initList SccGraphCrossingBuild input
  let childStop := steinerUnarySccGraphProjectionHalted records live saved
  let entered := sccGraphCrossingBuildTag.returningConfiguration (K := Fin 63) .reverse
  have native := sccGraphCrossingBuildTag.evaluationReturning .reverse
    (base := SccGraphCrossingBuild.m) (host := sccGraphCrossingProgram) (fun _ => rfl)
    (steinerUnarySccGraphProjectionMachine_run graph suffix)
  have beginEq : entered childStart = initList SccGraphCrossingHost input := by
    apply congrArg (sccGraphCrossingCfg (some (.project SccGraphCrossingBuild.main)))
    funext port
    change (childStart.stk port).map id = (if port=52 then input else [])
    rw [List.map_id]
    rfl
  have endEq : entered childStop =
      sccGraphCrossingCfg (some .reverse) (sccGraphCrossingTapes [] records live saved []) := by
    apply congrArg (sccGraphCrossingCfg (some .reverse))
    funext port
    change (childStop.stk port).map id = _
    rw [List.map_id]
    fin_cases port <;> rfl
  change SccGraphCrossingRun (entered childStart) (entered childStop) (steinerUnarySccGraphProjectionClock.eval size) at native
  rw [beginEq,endEq] at native
  exact native

private def sccGraphCrossingFrame (records live graph : SccGraphCrossingWord) :
    SccGraphCrossingRun (sccGraphCrossingCfg (some .reverse) (sccGraphCrossingTapes [] records live graph []))
      (sccGraphCrossingCfg (some (.filter SccGraphCrossingFilter.main))
        (sccGraphCrossingTapes (records++[sccGraphCrossingDivider]) [] live graph []))
      (2*records.length+3) := by
  let start := sccGraphCrossingTapes [] records live graph []
  have reverse := sccGraphCrossingReverse.runAll (host := sccGraphCrossingProgram) rfl records start rfl rfl
  change SccGraphCrossingRun (sccGraphCrossingCfg (some .reverse) start)
    (sccGraphCrossingCfg (some .mark) (Function.update (Function.update start 60 ([]++records.reverse++[])) 1 []))
    (records.length+1) at reverse
  simp only [start,List.nil_append,List.append_nil,sccGraphCrossingSetScratch,sccGraphCrossingSetAnswer] at reverse
  let marking := sccGraphCrossingTapes [] [] live graph records.reverse
  have mark : SccGraphCrossingRun (sccGraphCrossingCfg (some .mark) marking)
      (sccGraphCrossingCfg (some .place) (sccGraphCrossingTapes [sccGraphCrossingDivider] [] live graph records.reverse)) 1 := by
    apply sccGraphCrossingOne
    change some (sccGraphCrossingCfg (some .place) (Function.update marking 0 [sccGraphCrossingDivider])) = _
    simp only [marking,sccGraphCrossingSetQueue]
  let placing := sccGraphCrossingTapes [sccGraphCrossingDivider] [] live graph records.reverse
  have place := sccGraphCrossingPlace.runAll (host := sccGraphCrossingProgram) rfl records.reverse placing rfl rfl
  change SccGraphCrossingRun (sccGraphCrossingCfg (some .place) placing)
    (sccGraphCrossingCfg (some (.filter SccGraphCrossingFilter.main))
      (Function.update (Function.update placing 0 ([]++records.reverse.reverse++[sccGraphCrossingDivider])) 60 []))
    (records.reverse.length+1) at place
  simp only [placing,List.nil_append,List.reverse_reverse,List.length_reverse,
    sccGraphCrossingSetQueue,sccGraphCrossingSetScratch] at place
  have framed := sccGraphCrossingThen (sccGraphCrossingThen reverse mark) place
  have time : records.length+1+1+(records.length+1) = 2*records.length+3 := by omega
  rw [time] at framed
  exact framed

private theorem sccGraphCrossingMountedTapes (queue answer live graph : SccGraphCrossingWord)
    (source : Fin 5 → SccGraphCrossingWord)
    (shape : ∀ i, source i = if i=0 then queue else if i=1 then answer else []) :
    StackIndexEmbedding.tapesAt sccGraphCrossingFilterSlots (fun i => (source i).map id)
        (sccGraphCrossingTapes [] [] live graph []) =
      sccGraphCrossingTapes queue answer live graph [] := by
  funext port
  by_cases mounted : ∃ i, sccGraphCrossingFilterSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccGraphCrossingFilterSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notQueue : port ≠ 0 := (outside 0).symm
    have notAnswer : port ≠ 1 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccGraphCrossingTapes,notQueue,notAnswer,ite_false]

private noncomputable def sccGraphCrossingRunFilter {n : ℕ}
    (rows : List ((Fin n × Fin n) × (Fin n × Fin n))) (live graph : SccGraphCrossingWord) :
    let input := encodeSteinerUnarySccCrossingStream rows []
    let size := (encodeSteinerUnarySccProjectionRecords rows).length
    let answer := steinerUnarySccCrossingStreamAnswer rows
    SccGraphCrossingRun (sccGraphCrossingCfg (some (.filter SccGraphCrossingFilter.main))
      (sccGraphCrossingTapes input [] live graph []))
      (steinerUnarySccGraphCrossingHalted answer live graph) (steinerUnarySccCrossingStreamClock.eval size+1) := by
  intro input size answer
  let extra := sccGraphCrossingTapes [] [] live graph []
  let childStart := initList SccGraphCrossingFilter input
  let childStop := steinerUnarySccCrossingStreamHalted [sccGraphCrossingDivider] answer
  let mount := StackIndexEmbedding.mountedReturn sccGraphCrossingFilterSlots sccGraphCrossingFilterTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccGraphCrossingFilterSlots sccGraphCrossingFilterTag .finish extra
    (base := SccGraphCrossingFilter.m) (host := sccGraphCrossingProgram) (fun _ => rfl)
    (steinerUnarySccCrossingStreamMachine_run rows [])
  have beginEq : mount childStart =
      sccGraphCrossingCfg (some (.filter SccGraphCrossingFilter.main)) (sccGraphCrossingTapes input [] live graph []) := by
    apply congrArg (sccGraphCrossingCfg (some (.filter SccGraphCrossingFilter.main)))
    apply sccGraphCrossingMountedTapes
    intro i
    fin_cases i <;> rfl
  have endEq : mount childStop =
      sccGraphCrossingCfg (some .finish) (sccGraphCrossingTapes [sccGraphCrossingDivider] answer live graph []) := by
    apply congrArg (sccGraphCrossingCfg (some .finish))
    apply sccGraphCrossingMountedTapes
    intro i
    fin_cases i <;> rfl
  change SccGraphCrossingRun (mount childStart) (mount childStop) (steinerUnarySccCrossingStreamClock.eval size) at native
  rw [beginEq,endEq] at native
  have finish : SccGraphCrossingRun
      (sccGraphCrossingCfg (some .finish) (sccGraphCrossingTapes [sccGraphCrossingDivider] answer live graph []))
      (steinerUnarySccGraphCrossingHalted answer live graph) 1 := by
    apply sccGraphCrossingOne
    change some (sccGraphCrossingCfg none
      (Function.update (sccGraphCrossingTapes [sccGraphCrossingDivider] answer live graph []) 0 [])) = _
    rw [sccGraphCrossingSetQueue]
    rfl
  exact sccGraphCrossingThen native finish

private theorem sccGraphCrossingArcCons {n : ℕ} (edge : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (edge::rest) =
      encodeSteinerUnaryCutRowStream [edge]++encodeSteinerUnaryCutRowStream rest := by
  unfold encodeSteinerUnaryCutRowStream
  rw [show (edge::rest).map steinerUnaryArcValues = [steinerUnaryArcValues edge]++rest.map steinerUnaryArcValues from rfl,
    encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem sccGraphCrossingArcLength {n : ℕ} (edge : Fin n × Fin n) :
    (encodeSteinerUnaryCutRowStream [edge]).length = edge.1.val+edge.2.val+2 := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,List.length_map,List.length_append,List.length_replicate,List.length_cons]
  rfl

private theorem sccGraphCrossingArcCount {n : ℕ} (arcs : List (Fin n × Fin n)) :
    arcs.length ≤ (encodeSteinerUnaryCutRowStream arcs).length := by
  induction arcs with
  | nil => exact Nat.zero_le _
  | cons edge rest induction =>
    rw [sccGraphCrossingArcCons,List.length_append,sccGraphCrossingArcLength,List.length_cons]
    omega

private theorem sccGraphCrossingRecordLength {n : ℕ} (graph arcs : List (Fin n × Fin n)) :
    (encodeSteinerUnarySccProjectionRecords (steinerUnarySccProjectionRecords graph arcs)).length ≤
      (encodeSteinerUnaryCutRowStream arcs).length+(2*n)*arcs.length := by
  induction arcs with
  | nil => exact Nat.zero_le _
  | cons edge rest induction =>
    let projected := projectDemand graph.toFinset edge
    have left := projected.1.isLt
    have right := projected.2.isLt
    change ((encodeSteinerUnaryCutRowStream [edge]++encodeSteinerUnaryCutRowStream [projected])++
      encodeSteinerUnarySccProjectionRecords (steinerUnarySccProjectionRecords graph rest)).length ≤ _
    simp only [sccGraphCrossingArcCons edge rest,List.length_append,List.length_cons,Nat.mul_succ]
    rw [sccGraphCrossingArcLength projected]
    omega

private theorem sccGraphCrossingGraphLength {n : ℕ} (graph : List (Fin n × Fin n)) :
    (encodeSteinerUnarySccGraphCrossing graph []).length = n+(encodeSteinerUnaryCutRowStream graph).length+2 := by
  change (steinerUnaryOriginalLateGraph graph++sccGraphCrossingDivider::[]).length = _
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
  simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate,List.length_append,List.length_cons,
    List.length_nil,encodeSteinerUnaryCutRowStream]
  omega

/-- The graph projection bound plus polynomial work on the crossing record word. -/
noncomputable def steinerUnarySccGraphCrossingClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccGraphProjectionClock+Polynomial.C 16*X^2+Polynomial.C 8*X+Polynomial.C 6

set_option maxHeartbeats 1100000 in
/-- From a single original graph, compute every crossing record and retain the full component table and source graph. -/
noncomputable def steinerUnarySccGraphCrossingMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (suffix : SccGraphCrossingWord) :
    let input := encodeSteinerUnarySccGraphCrossing graph suffix
    let size := (encodeSteinerUnarySccGraphCrossing graph []).length
    let answer := steinerUnarySccGraphCrossingAnswer graph
    let live := steinerUnarySccLabelTableAnswer graph++sccGraphCrossingDivider::suffix
    SccGraphCrossingRun (initList steinerUnarySccGraphCrossingMachine input)
      (steinerUnarySccGraphCrossingHalted answer live (steinerUnaryOriginalLateGraph graph).reverse)
      (steinerUnarySccGraphCrossingClock.eval size) := by
  intro input size answer live
  let initialRows := steinerUnarySccProjectionRecords graph graph
  let recordWord := encodeSteinerUnarySccProjectionRecords initialRows
  let saved := (steinerUnaryOriginalLateGraph graph).reverse
  have projected := sccGraphCrossingRunProject graph suffix
  have prepared := sccGraphCrossingFrame recordWord live saved
  have filtered := sccGraphCrossingRunFilter initialRows live saved
  have run := sccGraphCrossingThen (sccGraphCrossingThen projected prepared) filtered
  have gSize : size = n+(encodeSteinerUnaryCutRowStream graph).length+2 := sccGraphCrossingGraphLength graph
  have dimensionLe : n ≤ size := by omega
  have wordLe : (encodeSteinerUnaryCutRowStream graph).length ≤ size := by omega
  have arcsLe := (sccGraphCrossingArcCount graph).trans wordLe
  have product : (2*n)*graph.length ≤ 2*size^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 dimensionLe) arcsLe
  have recordsLe : recordWord.length ≤ size+2*size^2 :=
    (sccGraphCrossingRecordLength graph graph).trans (Nat.add_le_add wordLe product)
  change SccGraphCrossingRun (initList SccGraphCrossingHost input)
    (steinerUnarySccGraphCrossingHalted answer live saved)
    (steinerUnarySccGraphProjectionClock.eval size+(2*recordWord.length+3)+
      (steinerUnarySccCrossingStreamClock.eval recordWord.length+1)) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccGraphCrossingClock,steinerUnarySccCrossingStreamClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The crossing record word is bounded in the original graph frame length. -/
theorem steinerUnarySccGraphCrossingAnswer_length_le {n : ℕ} (graph : List (Fin n × Fin n)) :
    let size := (encodeSteinerUnarySccGraphCrossing graph []).length
    (steinerUnarySccGraphCrossingAnswer graph).length ≤ size+2*size^2 := by
  intro size
  let rows := steinerUnarySccProjectionRecords graph graph
  have frameLength : size = n+(encodeSteinerUnaryCutRowStream graph).length+2 := sccGraphCrossingGraphLength graph
  have dimension : n ≤ size := by omega
  have arcWord : (encodeSteinerUnaryCutRowStream graph).length ≤ size := by omega
  have arcs := (sccGraphCrossingArcCount graph).trans arcWord
  have product : (2*n)*graph.length ≤ 2*size^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 dimension) arcs
  have raw : (encodeSteinerUnarySccProjectionRecords rows).length ≤ size+2*size^2 :=
    (sccGraphCrossingRecordLength graph graph).trans (Nat.add_le_add arcWord product)
  have kept : List.Sublist (steinerUnarySccCrossingRecords rows) rows := List.filter_sublist
  have word : List.Sublist (encodeSteinerUnarySccProjectionRecords (steinerUnarySccCrossingRecords rows))
      (encodeSteinerUnarySccProjectionRecords rows) :=
    kept.flatMap (fun (arc,projected) => encodeSteinerUnaryCutRowStream [arc]++encodeSteinerUnaryCutRowStream [projected])
  exact word.length_le.trans raw

end OnlineReachabilityPreservers
