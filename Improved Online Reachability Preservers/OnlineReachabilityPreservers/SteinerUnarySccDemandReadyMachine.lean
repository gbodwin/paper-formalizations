import OnlineReachabilityPreservers.SteinerUnarySccDemandProjectionMachine
import OnlineReachabilityPreservers.SteinerUnarySccQuotientFrameMachine

/-! Prepare the quotient graph and its chronological demand stream from the original input. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DemandReadyArc (n : ℕ) := Fin n × Fin n
private abbrev DemandReadySymbol := SteinerGraphSeedStartSymbol
private abbrev DemandReadyWord := List DemandReadySymbol
private abbrev DemandReadyCondense := steinerUnarySccCondensationMachine
private abbrev DemandReadyFrame := steinerUnarySccQuotientFrameMachine
private abbrev DemandReadyProject := steinerUnarySccDemandProjectionMachine
private def demandReadyDivider : DemandReadySymbol := steinerGraphSeedEarlyDivider

private instance : Fintype DemandReadySymbol := DemandReadyCondense.Γk₀Fin
private instance : Fintype DemandReadyCondense.Λ := DemandReadyCondense.ΛFin
private instance : Fintype DemandReadyCondense.σ := DemandReadyCondense.σFin
private instance : Fintype DemandReadyFrame.Λ := DemandReadyFrame.ΛFin
private instance : Fintype DemandReadyFrame.σ := DemandReadyFrame.σFin
private instance : Fintype DemandReadyProject.Λ := DemandReadyProject.ΛFin
private instance : Fintype DemandReadyProject.σ := DemandReadyProject.σFin

private inductive DemandReadyLabel where
  | condense (state : DemandReadyCondense.Λ)
  | frame (state : DemandReadyFrame.Λ)
  | project (state : DemandReadyProject.Λ)
  | finish
  deriving Fintype

private abbrev DemandReadyRegister := DemandReadyCondense.σ × DemandReadyFrame.σ × DemandReadyProject.σ
private abbrev DemandReadyCode := StackMachineTag.Program (Fin 69) DemandReadySymbol DemandReadyLabel DemandReadyRegister
private def demandReadyInitial : DemandReadyRegister :=
  (DemandReadyCondense.initialState,DemandReadyFrame.initialState,DemandReadyProject.initialState)

private def demandReadyCondenseSlots : Fin 63 ↪ Fin 69 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 69 → ℕ) eq)

private def demandReadyFramePorts (p : Fin 6) : Fin 69 := ![53,7,64,65,66,67] p
private def demandReadyFrameSlots : Fin 6 ↪ Fin 69 where
  toFun := demandReadyFramePorts
  inj' := by
    change ∀ a b : Fin 6, demandReadyFramePorts a=demandReadyFramePorts b → a=b
    decide

private def demandReadyProjectPorts (p : Fin 17) : Fin 69 := ![52,0,1,3,4,5,6,8,9,10,11,12,13,63,14,68,15] p
private def demandReadyProjectSlots : Fin 17 ↪ Fin 69 where
  toFun := demandReadyProjectPorts
  inj' := by
    change ∀ a b : Fin 17, demandReadyProjectPorts a=demandReadyProjectPorts b → a=b
    decide

private def demandReadyCondenseTag : StackMachineTag DemandReadySymbol DemandReadySymbol
    DemandReadyCondense.Λ DemandReadyLabel DemandReadyCondense.σ DemandReadyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (s,DemandReadyFrame.initialState,DemandReadyProject.initialState)
  readRegister := Prod.fst
  writeLabel := .condense
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def demandReadyFrameTag : StackMachineTag DemandReadySymbol DemandReadySymbol
    DemandReadyFrame.Λ DemandReadyLabel DemandReadyFrame.σ DemandReadyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (DemandReadyCondense.initialState,s,DemandReadyProject.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def demandReadyProjectTag : StackMachineTag DemandReadySymbol DemandReadySymbol
    DemandReadyProject.Λ DemandReadyLabel DemandReadyProject.σ DemandReadyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (DemandReadyCondense.initialState,DemandReadyFrame.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .project
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def demandReadyProgram : DemandReadyLabel → DemandReadyCode
  | .condense state => StackIndexEmbedding.statement demandReadyCondenseSlots <|
      demandReadyCondenseTag.returningStatement (.frame DemandReadyFrame.main) (DemandReadyCondense.m state)
  | .frame state => StackIndexEmbedding.statement demandReadyFrameSlots <|
      demandReadyFrameTag.returningStatement (.project DemandReadyProject.main) (DemandReadyFrame.m state)
  | .project state => StackIndexEmbedding.statement demandReadyProjectSlots <|
      demandReadyProjectTag.returningStatement .finish (DemandReadyProject.m state)
  | .finish => halt

/-- Use one condensation to prepare both the graph and its directed demands. -/
abbrev steinerUnarySccDemandReadyMachine : FinTM2 where
  K := Fin 69
  k₀ := 52
  k₁ := 64
  Γ _ := DemandReadySymbol
  Λ := DemandReadyLabel
  σ := DemandReadyRegister
  m := demandReadyProgram
  main := .condense DemandReadyCondense.main
  initialState := demandReadyInitial

private abbrev DemandReadyHost := steinerUnarySccDemandReadyMachine
private abbrev DemandReadyTapes := Fin 69 → DemandReadyWord
private structure DemandReadyFields where
  crossings : DemandReadyWord := []
  quotient : DemandReadyWord := []
  table : DemandReadyWord := []
  original : DemandReadyWord := []
  demands : DemandReadyWord := []
  raw : DemandReadyWord := []
  bare : DemandReadyWord := []
  records : DemandReadyWord := []

private def demandReadyTapes (f : DemandReadyFields) : DemandReadyTapes := fun p =>
  if p=2 then f.crossings else if p=7 then f.quotient else if p=52 then f.table else if p=53 then f.original
  else if p=63 then f.demands else if p=64 then f.raw else if p=65 then f.bare else if p=68 then f.records else []
private def demandReadyCfg (label : Option DemandReadyLabel) (f : DemandReadyFields) : DemandReadyHost.Cfg :=
  ⟨label,demandReadyInitial,demandReadyTapes f⟩
private abbrev DemandReadyRun (first last : DemandReadyHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime DemandReadyHost.step first (some last) ticks

/-- Start with the original graph and following data on tape 52 and the bare demands on tape 63. -/
def steinerUnarySccDemandReadyStart (input demands : DemandReadyWord) : DemandReadyHost.Cfg :=
  demandReadyCfg (some (.condense DemandReadyCondense.main)) {table := input,demands}

/-- Return the quotient graph and projected demands with the same component table and original archives. -/
def steinerUnarySccDemandReadyHalted (crossings quotient table original demands raw bare records : DemandReadyWord) : DemandReadyHost.Cfg :=
  demandReadyCfg none {crossings,quotient,table,original,demands,raw,bare,records}

private def demandReadyThen {first middle last : DemandReadyHost.Cfg} {x y : ℕ}
    (before : DemandReadyRun first middle x) (after : DemandReadyRun middle last y) :
    DemandReadyRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Check a tape embedding with the same alphabet by checking its mounted and saved positions. -/
theorem StackIndexEmbedding.tapesAt_map_id {K P A : Type} (slots : K ↪ P) (t : K → List A)
    (extra expected : P → List A) (mounted : ∀ i, t i=expected (slots i))
    (saved : ∀ p, (∀ i, slots i≠p) → extra p=expected p) :
    StackIndexEmbedding.tapesAt slots (fun i => (t i).map id) extra=expected := by
  classical
  funext p
  by_cases used : ∃ i, slots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,mounted]
  · have outside (i : K) : slots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,saved p outside]

private theorem demandReadyCondenseTapes (f : DemandReadyFields) (t : Fin 63 → DemandReadyWord)
    (mounted : ∀ i, t i=demandReadyTapes f (demandReadyCondenseSlots i)) :
    StackIndexEmbedding.tapesAt demandReadyCondenseSlots (fun i => (t i).map id)
      (demandReadyTapes {f with crossings := [],quotient := [],table := [],original := []})=demandReadyTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [demandReadyTapes,show p≠2 from (outside 2).symm,show p≠7 from (outside 7).symm,
    show p≠52 from (outside 52).symm,show p≠53 from (outside 53).symm,ite_false]

private theorem demandReadyFrameTapes (f : DemandReadyFields) (t : Fin 6 → DemandReadyWord)
    (mounted : ∀ i, t i=demandReadyTapes f (demandReadyFrameSlots i)) :
    StackIndexEmbedding.tapesAt demandReadyFrameSlots (fun i => (t i).map id)
      (demandReadyTapes {f with quotient := [],original := [],raw := [],bare := []})=demandReadyTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [demandReadyTapes,show p≠53 from (outside 0).symm,show p≠7 from (outside 1).symm,
    show p≠64 from (outside 2).symm,show p≠65 from (outside 3).symm,ite_false]

private theorem demandReadyProjectTapes (f : DemandReadyFields) (t : Fin 17 → DemandReadyWord)
    (mounted : ∀ i, t i=demandReadyTapes f (demandReadyProjectSlots i)) :
    StackIndexEmbedding.tapesAt demandReadyProjectSlots (fun i => (t i).map id)
      (demandReadyTapes {f with table := [],demands := [],records := []})=demandReadyTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [demandReadyTapes,show p≠52 from (outside 0).symm,show p≠63 from (outside 13).symm,
    show p≠68 from (outside 15).symm,ite_false]

private noncomputable def demandReadyCondenseRun {n : ℕ} (graph : List (DemandReadyArc n)) (pending suffix : DemandReadyWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let crossings := (steinerUnarySccGraphCrossingAnswer graph).reverse
    let quotient := encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)
    let table := steinerUnarySccLabelTableAnswer graph++demandReadyDivider::suffix
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    DemandReadyRun (steinerUnarySccDemandReadyStart input pending)
      (demandReadyCfg (some (.frame DemandReadyFrame.main)) {crossings,quotient,table,original,demands := pending})
      (steinerUnarySccCondensationClock.eval (encodeSteinerUnarySccCondensation graph []).length) := by
  intro input crossings quotient table original
  let first := initList DemandReadyCondense input
  let last := steinerUnarySccCondensationHalted quotient crossings table original
  let extra := demandReadyTapes {demands := pending}
  let next := DemandReadyLabel.frame DemandReadyFrame.main
  let mount := StackIndexEmbedding.mountedReturn demandReadyCondenseSlots demandReadyCondenseTag next extra
  have child := StackIndexEmbedding.mountedReturn_run demandReadyCondenseSlots demandReadyCondenseTag next extra
    (base := DemandReadyCondense.m) (host := demandReadyProgram) (fun _ => rfl)
    (steinerUnarySccCondensationMachine_run graph suffix)
  have entered : mount first = steinerUnarySccDemandReadyStart input pending := by
    apply congrArg (fun t : DemandReadyTapes =>
      (⟨some (.condense DemandReadyCondense.main),demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyCondenseTapes {table := input,demands := pending} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = demandReadyCfg (some next) {crossings,quotient,table,original,demands := pending} := by
    apply congrArg (fun t : DemandReadyTapes => (⟨some next,demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyCondenseTapes {crossings,quotient,table,original,demands := pending} last.stk
    intro i
    fin_cases i <;> rfl
  change DemandReadyRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def demandReadyFrameRun {n : ℕ} (graph quotient : List (DemandReadyArc n))
    (crossings table pending : DemandReadyWord) :
    let original := (steinerUnarySccConnectorGraphWord graph).reverse
    let rows := encodeSteinerUnaryCutRowStream quotient
    let raw := steinerUnarySccConnectorGraphWord quotient
    let bare := encodeSteinerUnaryCutRowStream graph
    DemandReadyRun (demandReadyCfg (some (.frame DemandReadyFrame.main)) {crossings,quotient := rows,table,original,demands := pending})
      (demandReadyCfg (some (.project DemandReadyProject.main)) {crossings,quotient := rows,table,original,demands := pending,raw,bare})
      (steinerUnarySccQuotientFrameClock.eval (original.length+rows.length)) := by
  intro original rows raw bare
  let first := steinerUnarySccQuotientFrameStart original rows
  let last := steinerUnarySccQuotientFrameHalted original rows raw bare
  let extra := demandReadyTapes {crossings,table,demands := pending}
  let next := DemandReadyLabel.project DemandReadyProject.main
  let mount := StackIndexEmbedding.mountedReturn demandReadyFrameSlots demandReadyFrameTag next extra
  have child := StackIndexEmbedding.mountedReturn_run demandReadyFrameSlots demandReadyFrameTag next extra
    (base := DemandReadyFrame.m) (host := demandReadyProgram) (fun _ => rfl)
    (steinerUnarySccQuotientFrameMachine_run graph quotient)
  have entered : mount first = demandReadyCfg (some (.frame DemandReadyFrame.main))
      {crossings,quotient := rows,table,original,demands := pending} := by
    apply congrArg (fun t : DemandReadyTapes =>
      (⟨some (.frame DemandReadyFrame.main),demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyFrameTapes {crossings,quotient := rows,table,original,demands := pending} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = demandReadyCfg (some next)
      {crossings,quotient := rows,table,original,demands := pending,raw,bare} := by
    apply congrArg (fun t : DemandReadyTapes => (⟨some next,demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyFrameTapes {crossings,quotient := rows,table,original,demands := pending,raw,bare} last.stk
    intro i
    fin_cases i <;> rfl
  change DemandReadyRun (mount first) (mount last) _ at child
  rw [entered,returned,show (steinerUnarySccConnectorGraphWord graph).length=original.length from List.length_reverse.symm] at child
  exact child

private noncomputable def demandReadyProjectRun {n : ℕ} (graph demands : List (DemandReadyArc n)) (f : DemandReadyFields)
    (suffix : DemandReadyWord) :
    let labels := steinerUnarySccLabelTableAnswer graph
    let table := labels++demandReadyDivider::suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    let projected := encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)
    let records := (steinerUnarySccProjectionStreamAnswer graph demands).reverse
    DemandReadyRun (demandReadyCfg (some (.project DemandReadyProject.main)) {f with table,demands := pairs,records := []})
      (demandReadyCfg (some .finish) {f with table,demands := projected,records})
      (steinerUnarySccDemandProjectionClock.eval (pairs.length+labels.length)) := by
  intro labels table pairs projected records
  let first := steinerUnarySccDemandProjectionStart table pairs
  let last := steinerUnarySccDemandProjectionHalted table projected records
  let extra := demandReadyTapes {f with table := [],demands := [],records := []}
  let mount := StackIndexEmbedding.mountedReturn demandReadyProjectSlots demandReadyProjectTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run demandReadyProjectSlots demandReadyProjectTag .finish extra
    (base := DemandReadyProject.m) (host := demandReadyProgram) (fun _ => rfl)
    (steinerUnarySccDemandProjectionMachine_run graph demands suffix)
  have entered : mount first = demandReadyCfg (some (.project DemandReadyProject.main)) {f with table,demands := pairs,records := []} := by
    apply congrArg (fun t : DemandReadyTapes =>
      (⟨some (.project DemandReadyProject.main),demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyProjectTapes {f with table,demands := pairs,records := []} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = demandReadyCfg (some .finish) {f with table,demands := projected,records} := by
    apply congrArg (fun t : DemandReadyTapes => (⟨some .finish,demandReadyInitial,t⟩ : DemandReadyHost.Cfg))
    apply demandReadyProjectTapes {f with table,demands := projected,records} last.stk
    intro i
    fin_cases i <;> rfl
  change DemandReadyRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

/-- Both endpoints of a unary arc take at most the original vertex count each. -/
theorem steinerUnaryCutRowStream_length_le {n : ℕ} (rows : List (DemandReadyArc n)) :
    (encodeSteinerUnaryCutRowStream rows).length≤2*n*rows.length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons edge rest ih =>
    rw [List.map_cons,show steinerUnaryArcValues edge=(edge.1.val,edge.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
    have left := edge.1.isLt
    have right := edge.2.isLt
    omega

/-- The duplicate-free quotient has at most the square of the original count in directed arcs. -/
theorem steinerUnarySccCondensationRows_encoded_length_le {n : ℕ} (graph : List (DemandReadyArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)).length≤2*n^3 := by
  let quotient := steinerUnarySccCondensationRows graph
  have unique : quotient.Nodup := (steinerUnarySccCondensationRows_exact graph).1
  have card := Finset.card_le_univ (s := quotient.toFinset)
  rw [List.toFinset_card_of_nodup unique,Fintype.card_prod,Fintype.card_fin] at card
  have count : quotient.length≤n^2 := by simpa only [pow_two] using card
  calc
    _ ≤ 2*n*quotient.length := steinerUnaryCutRowStream_length_le quotient
    _ ≤ 2*n*n^2 := Nat.mul_le_mul_left _ count
    _ = _ := by ring

private theorem demandReadyLabelLength {n : ℕ} (graph : List (DemandReadyArc n)) :
    (steinerUnarySccLabelTableAnswer graph).length≤2*n^2 := by
  have bound := steinerUnaryCutRowStream_length_le ((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v)))
  simpa only [steinerUnarySccLabelTableAnswer,List.length_map,List.length_finRange,pow_two,Nat.mul_assoc] using bound

private theorem demandReadyClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

/-- Bound condensation, quotient framing and every projection from the shared table. -/
noncomputable def steinerUnarySccDemandReadyClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccCondensationClock + steinerUnarySccQuotientFrameClock.comp (Polynomial.C 2*X^3+X)+
    steinerUnarySccDemandProjectionClock.comp (Polynomial.C 2*X^2+X)+Polynomial.C 1

/-- From the original inputs, prepare the exact quotient and projected demand stream using one label table. -/
noncomputable def steinerUnarySccDemandReadyMachine_run {n : ℕ} (graph demands : List (DemandReadyArc n))
    (suffix : DemandReadyWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let labels := steinerUnarySccLabelTableAnswer graph
    let table := labels++demandReadyDivider::suffix
    let crossings := (steinerUnarySccGraphCrossingAnswer graph).reverse
    let Q := steinerUnarySccCondensationRows graph
    let quotient := encodeSteinerUnaryCutRowStream Q
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    let pairs := encodeSteinerUnaryCutRowStream demands
    let projected := encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)
    let raw := steinerUnarySccConnectorGraphWord Q
    let bare := encodeSteinerUnaryCutRowStream graph
    let records := (steinerUnarySccProjectionStreamAnswer graph demands).reverse
    let size := (encodeSteinerUnarySccCondensation graph []).length+pairs.length
    DemandReadyRun (steinerUnarySccDemandReadyStart input pairs)
      (steinerUnarySccDemandReadyHalted crossings quotient table original projected raw bare records)
      (steinerUnarySccDemandReadyClock.eval size) := by
  intro input labels table crossings Q quotient original pairs projected raw bare records size
  let graphSize := (encodeSteinerUnarySccCondensation graph []).length
  have condense := demandReadyCondenseRun graph pairs suffix
  have frame := demandReadyFrameRun graph Q crossings table pairs
  have project := demandReadyProjectRun graph demands {crossings,quotient,original,raw,bare} suffix
  have finish : DemandReadyRun (demandReadyCfg (some .finish) {crossings,quotient,table,original,demands := projected,raw,bare,records})
      (steinerUnarySccDemandReadyHalted crossings quotient table original projected raw bare records) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := demandReadyThen (demandReadyThen (demandReadyThen condense frame) project) finish
  have shape : graphSize=original.length+1 := by
    change (steinerUnaryOriginalLateGraph graph++[steinerGraphSeedEarlyDivider]).length=(steinerUnaryOriginalLateGraph graph).reverse.length+1
    simp only [List.length_append,List.length_singleton,List.length_reverse]
  have dimension : n≤original.length := by
    change n≤(steinerUnaryOriginalLateGraph graph).reverse.length
    rw [List.length_reverse,steinerUnaryOriginalLateGraph_dimension_and_rows,List.length_append]
    simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate]
    omega
  have graphFits : graphSize≤size := by dsimp only [size,graphSize]; omega
  have nFits : n≤size := by omega
  have edges : quotient.length≤2*n^3 := steinerUnarySccCondensationRows_encoded_length_le graph
  have labelFits : labels.length≤2*n^2 := demandReadyLabelLength graph
  have square := Nat.pow_le_pow_left nFits 2
  have cube := Nat.pow_le_pow_left nFits 3
  have pairsFits : pairs.length≤size := by dsimp only [size]; omega
  have frameFit : original.length+quotient.length≤2*size^3+size := by omega
  have projectFit : pairs.length+labels.length≤2*size^2+size := by omega
  have condensationCost : steinerUnarySccCondensationClock.eval graphSize≤steinerUnarySccCondensationClock.eval size :=
    demandReadyClockMono _ graphFits
  have frameCost : steinerUnarySccQuotientFrameClock.eval (original.length+quotient.length)≤
      steinerUnarySccQuotientFrameClock.eval (2*size^3+size) := demandReadyClockMono _ frameFit
  have projectCost : steinerUnarySccDemandProjectionClock.eval (pairs.length+labels.length)≤
      steinerUnarySccDemandProjectionClock.eval (2*size^2+size) := demandReadyClockMono _ projectFit
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnarySccCondensationClock.eval graphSize+steinerUnarySccQuotientFrameClock.eval (original.length+quotient.length)+
    steinerUnarySccDemandProjectionClock.eval (pairs.length+labels.length)+1≤_
  simp only [steinerUnarySccDemandReadyClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
