import OnlineReachabilityPreservers.SteinerUnarySccLiftGraphMachine
import OnlineReachabilityPreservers.SteinerUnarySccOriginalConnectorMachine

/-! Lift selected quotient edges and add the within-component connector trees. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftConnectorsArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftConnectorsSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftConnectorsWord := List SccLiftConnectorsSymbol
private abbrev SccLiftConnectorsLift := steinerUnarySccLiftGraphMachine
private abbrev SccLiftConnectorsTrees := steinerUnarySccOriginalConnectorMachine
private def sccLiftConnectorsDivider : SccLiftConnectorsSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq SccLiftConnectorsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftConnectorsSymbol := SccLiftConnectorsLift.Γk₀Fin
private instance : Fintype SccLiftConnectorsLift.Λ := SccLiftConnectorsLift.ΛFin
private instance : Fintype SccLiftConnectorsLift.σ := SccLiftConnectorsLift.σFin
private instance : Fintype SccLiftConnectorsTrees.Λ := SccLiftConnectorsTrees.ΛFin
private instance : Fintype SccLiftConnectorsTrees.σ := SccLiftConnectorsTrees.σFin

private inductive SccLiftConnectorsLabel where
  | liftRows (state : SccLiftConnectorsLift.Λ)
  | moveTable (restore : Bool)
  | trees (state : SccLiftConnectorsTrees.Λ)
  | finish
  deriving Fintype

private abbrev SccLiftConnectorsRegister := Option SccLiftConnectorsSymbol ×
  SccLiftConnectorsLift.σ × SccLiftConnectorsTrees.σ
private abbrev SccLiftConnectorsCode := StackMachineTag.Program (Fin 68) SccLiftConnectorsSymbol
  SccLiftConnectorsLabel SccLiftConnectorsRegister
private def sccLiftConnectorsInitial : SccLiftConnectorsRegister :=
  (none,SccLiftConnectorsLift.initialState,SccLiftConnectorsTrees.initialState)
private def sccLiftConnectorsRecord (seen : Option SccLiftConnectorsSymbol) : SccLiftConnectorsRegister :=
  (seen,sccLiftConnectorsInitial.2)

private def sccLiftConnectorsEntry : SccLiftConnectorsTrees.Λ :=
  (steinerUnarySccOriginalConnectorTableStart [] [] []).l.getD SccLiftConnectorsTrees.main

private def sccLiftConnectorsMove (restore : Bool) : StackPrefixMove (Fin 68) SccLiftConnectorsSymbol
    SccLiftConnectorsLabel SccLiftConnectorsRegister where
  source := if restore then 65 else 52
  destination := if restore then 45 else 65
  apart := by cases restore <;> decide
  delimiter := if restore then none else some sccLiftConnectorsDivider
  insert := []
  again := .moveTable restore
  after := some (if restore then .trees sccLiftConnectorsEntry else .moveTable true)
  initial := sccLiftConnectorsInitial
  record := sccLiftConnectorsRecord
  read := Prod.fst
  read_record _ := rfl

private def sccLiftConnectorsLiftSlots : Fin 65 ↪ Fin 68 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 68 → ℕ) same)

private def sccLiftConnectorsTreesPorts (i : Fin 58) : Fin 68 :=
  if i=2 then 66 else if i=7 then 67 else ⟨i.val,i.isLt.trans (by decide)⟩
private def sccLiftConnectorsTreesSlots : Fin 58 ↪ Fin 68 where
  toFun := sccLiftConnectorsTreesPorts
  inj' := by
    change ∀ i j : Fin 58, sccLiftConnectorsTreesPorts i = sccLiftConnectorsTreesPorts j → i = j
    decide

private def sccLiftConnectorsLiftTag : StackMachineTag SccLiftConnectorsSymbol SccLiftConnectorsSymbol
    SccLiftConnectorsLift.Λ SccLiftConnectorsLabel SccLiftConnectorsLift.σ SccLiftConnectorsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,SccLiftConnectorsTrees.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .liftRows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftConnectorsTreesTag : StackMachineTag SccLiftConnectorsSymbol SccLiftConnectorsSymbol
    SccLiftConnectorsTrees.Λ SccLiftConnectorsLabel SccLiftConnectorsTrees.σ SccLiftConnectorsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccLiftConnectorsLift.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .trees
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftConnectorsProgram : SccLiftConnectorsLabel → SccLiftConnectorsCode
  | .liftRows state => StackIndexEmbedding.statement sccLiftConnectorsLiftSlots <|
      sccLiftConnectorsLiftTag.returningStatement (.moveTable false) (SccLiftConnectorsLift.m state)
  | .moveTable restore => (sccLiftConnectorsMove restore).code
  | .trees state => StackIndexEmbedding.statement sccLiftConnectorsTreesSlots <|
      sccLiftConnectorsTreesTag.returningStatement .finish (SccLiftConnectorsTrees.m state)
  | .finish => halt

/-- Reuse the condensation's exact label table to connect each original component. -/
abbrev steinerUnarySccLiftConnectorsMachine : FinTM2 where
  K := Fin 68
  k₀ := 52
  k₁ := 64
  Γ _ := SccLiftConnectorsSymbol
  Λ := SccLiftConnectorsLabel
  σ := SccLiftConnectorsRegister
  main := .liftRows SccLiftConnectorsLift.main
  initialState := sccLiftConnectorsInitial
  m := sccLiftConnectorsProgram

private abbrev SccLiftConnectorsHost := steinerUnarySccLiftConnectorsMachine
private abbrev SccLiftConnectorsTapes := Fin 68 → SccLiftConnectorsWord
private structure SccLiftConnectorsFields where
  archive : SccLiftConnectorsWord := []
  forward : SccLiftConnectorsWord := []
  quotient : SccLiftConnectorsWord := []
  backward : SccLiftConnectorsWord := []
  connectors : SccLiftConnectorsWord := []
  labels : SccLiftConnectorsWord := []
  input : SccLiftConnectorsWord := []
  original : SccLiftConnectorsWord := []
  queue : SccLiftConnectorsWord := []
  lifts : SccLiftConnectorsWord := []
  stash : SccLiftConnectorsWord := []
private def sccLiftConnectorsTapes (f : SccLiftConnectorsFields) : SccLiftConnectorsTapes :=
  fun i => if i=2 then f.archive else if i=3 then f.forward else if i=7 then f.quotient else if i=40 then f.backward
    else if i=42 then f.connectors else if i=45 then f.labels else if i=52 then f.input else if i=53 then f.original
    else if i=63 then f.queue else if i=64 then f.lifts else if i=65 then f.stash else []
private def sccLiftConnectorsCfg (label : Option SccLiftConnectorsLabel) (f : SccLiftConnectorsFields) :
    SccLiftConnectorsHost.Cfg := ⟨label,sccLiftConnectorsInitial,sccLiftConnectorsTapes f⟩
private abbrev SccLiftConnectorsRun (first last : SccLiftConnectorsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftConnectorsHost.step first (some last) ticks

/-- Supply the original graph and the selected quotient rows on their respective tapes. -/
def steinerUnarySccLiftConnectorsStart (input queue : SccLiftConnectorsWord) : SccLiftConnectorsHost.Cfg :=
  sccLiftConnectorsCfg (some (.liftRows SccLiftConnectorsLift.main)) {input,queue}

/-- Return both selected edge streams and the complete original and quotient data on separate tapes. -/
def steinerUnarySccLiftConnectorsHalted (archive forward quotient backward connectors labels
    graphSuffix original querySuffix lifts : SccLiftConnectorsWord) : SccLiftConnectorsHost.Cfg :=
  sccLiftConnectorsCfg none
    { archive := archive
      forward := forward
      quotient := quotient
      backward := backward
      connectors := connectors
      labels := labels
      input := graphSuffix
      original := original
      queue := querySuffix
      lifts := lifts }

private def sccLiftConnectorsThen {first middle last : SccLiftConnectorsHost.Cfg} {x y : ℕ}
    (before : SccLiftConnectorsRun first middle x) (after : SccLiftConnectorsRun middle last y) :
    SccLiftConnectorsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftConnectorsLiftTapes (f : SccLiftConnectorsFields) (t : Fin 65 → SccLiftConnectorsWord)
    (atSlots : ∀ i, t i = sccLiftConnectorsTapes f (sccLiftConnectorsLiftSlots i)) (empty : f.stash = []) :
    StackIndexEmbedding.tapesAt sccLiftConnectorsLiftSlots (fun i => (t i).map id) (fun _ => []) =
      sccLiftConnectorsTapes f := by
  funext port
  by_cases low : port.val < 65
  · let i : Fin 65 := ⟨port.val,low⟩
    have same : sccLiftConnectorsLiftSlots i = port := Fin.ext rfl
    rw [← same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 65) : sccLiftConnectorsLiftSlots i ≠ port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftConnectorsTapes,show port ≠ 2 from (outside 2).symm,
      show port ≠ 3 from (outside 3).symm,show port ≠ 7 from (outside 7).symm,
      show port ≠ 40 from (outside 40).symm,show port ≠ 42 from (outside 42).symm,
      show port ≠ 45 from (outside 45).symm,show port ≠ 52 from (outside 52).symm,
      show port ≠ 53 from (outside 53).symm,show port ≠ 63 from (outside 63).symm,
      show port ≠ 64 from (outside 64).symm,ite_false,empty,ite_self]

private def sccLiftConnectorsLifted {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (graphSuffix querySuffix : SccLiftConnectorsWord) : SccLiftConnectorsFields :=
  let crossings := steinerUnarySccCondensationCrossings graph
  { archive := encodeSteinerUnarySccLiftArchive crossings
    quotient := encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)
    input := steinerUnarySccLabelTableAnswer graph++sccLiftConnectorsDivider::graphSuffix
    original := (steinerUnaryOriginalLateGraph graph).reverse
    queue := querySuffix
    lifts := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices crossings keys) }

private noncomputable def sccLiftConnectorsRunLift {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (graphSuffix querySuffix : SccLiftConnectorsWord) :
    let input := encodeSteinerUnarySccCondensation graph graphSuffix
    let queue := encodeSteinerUnarySccLiftQueries keys querySuffix
    let size := (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream keys).length
    SccLiftConnectorsRun (steinerUnarySccLiftConnectorsStart input queue)
      (sccLiftConnectorsCfg (some (.moveTable false)) (sccLiftConnectorsLifted graph keys graphSuffix querySuffix))
      (steinerUnarySccLiftGraphClock.eval size) := by
  intro input queue size
  let f := sccLiftConnectorsLifted graph keys graphSuffix querySuffix
  let first := steinerUnarySccLiftGraphStart input queue
  let last := steinerUnarySccLiftGraphHalted f.archive f.quotient f.input f.original f.queue f.lifts
  let next := SccLiftConnectorsLabel.moveTable false
  let mount := StackIndexEmbedding.mountedReturn sccLiftConnectorsLiftSlots sccLiftConnectorsLiftTag next (fun _ => [])
  have native := StackIndexEmbedding.mountedReturn_run sccLiftConnectorsLiftSlots sccLiftConnectorsLiftTag next (fun _ => [])
    (base := SccLiftConnectorsLift.m) (host := sccLiftConnectorsProgram) (fun _ => rfl)
    (steinerUnarySccLiftGraphMachine_run graph keys graphSuffix querySuffix)
  have entered : mount first = steinerUnarySccLiftConnectorsStart input queue := by
    apply congrArg (fun tapes : SccLiftConnectorsTapes =>
      (⟨some (.liftRows SccLiftConnectorsLift.main),sccLiftConnectorsInitial,tapes⟩ : SccLiftConnectorsHost.Cfg))
    refine sccLiftConnectorsLiftTapes {input,queue} first.stk ?_ rfl
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftConnectorsCfg (some next) f := by
    apply congrArg (fun tapes : SccLiftConnectorsTapes => (⟨some next,sccLiftConnectorsInitial,tapes⟩ : SccLiftConnectorsHost.Cfg))
    refine sccLiftConnectorsLiftTapes f last.stk ?_ rfl
    intro i
    fin_cases i <;> rfl
  change SccLiftConnectorsRun (mount first) (mount last) (steinerUnarySccLiftGraphClock.eval size) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftConnectorsSetInput (f : SccLiftConnectorsFields) (word : SccLiftConnectorsWord) :
    Function.update (sccLiftConnectorsTapes f) 52 word = sccLiftConnectorsTapes {f with input := word} := by
  funext port
  by_cases same : port=52
  · subst port
    rfl
  · simp [sccLiftConnectorsTapes,same]
private theorem sccLiftConnectorsSetLabels (f : SccLiftConnectorsFields) (word : SccLiftConnectorsWord) :
    Function.update (sccLiftConnectorsTapes f) 45 word = sccLiftConnectorsTapes {f with labels := word} := by
  funext port
  by_cases same : port=45
  · subst port
    rfl
  · simp [sccLiftConnectorsTapes,same]
private theorem sccLiftConnectorsSetStash (f : SccLiftConnectorsFields) (word : SccLiftConnectorsWord) :
    Function.update (sccLiftConnectorsTapes f) 65 word = sccLiftConnectorsTapes {f with stash := word} := by
  funext port
  by_cases same : port=65
  · subst port
    rfl
  · simp [sccLiftConnectorsTapes,same]

private def sccLiftConnectorsSeparateTable {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (graphSuffix querySuffix : SccLiftConnectorsWord) :
    let f := sccLiftConnectorsLifted graph keys graphSuffix querySuffix
    let table := steinerUnarySccLabelTableAnswer graph
    SccLiftConnectorsRun (sccLiftConnectorsCfg (some (.moveTable false)) f)
      (sccLiftConnectorsCfg (some (.trees sccLiftConnectorsEntry)) {f with input := graphSuffix,labels := table})
      (2*table.length+2) := by
  intro f table
  let split : SccLiftConnectorsFields := {f with input := graphSuffix,stash := table.reverse}
  have accepted : ∀ symbol ∈ table, (sccLiftConnectorsMove false).accept (some symbol) = true := by
    intro symbol member
    change symbol ∈ (encodeSteinerUnaryArcRows
      (((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v))).map steinerUnaryArcValues)).map
      steinerGraphSeedWordSymbol at member
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp member
    cases tag <;> rfl
  have capture := (sccLiftConnectorsMove false).run (host := sccLiftConnectorsProgram) rfl table
    (sccLiftConnectorsDivider::graphSuffix) (sccLiftConnectorsTapes f) rfl accepted rfl
  change SccLiftConnectorsRun (sccLiftConnectorsCfg (some (.moveTable false)) f)
    ⟨some (.moveTable true),sccLiftConnectorsInitial,Function.update
      (Function.update (sccLiftConnectorsTapes f) 65 ([]++table.reverse++[])) 52 graphSuffix⟩
    (table.length+1) at capture
  simp only [List.nil_append,List.append_nil,sccLiftConnectorsSetStash,sccLiftConnectorsSetInput] at capture
  have restore := (sccLiftConnectorsMove true).runAll (host := sccLiftConnectorsProgram) rfl
    table.reverse (sccLiftConnectorsTapes split) rfl rfl
  change SccLiftConnectorsRun (sccLiftConnectorsCfg (some (.moveTable true)) split)
    ⟨some (.trees sccLiftConnectorsEntry),sccLiftConnectorsInitial,Function.update
      (Function.update (sccLiftConnectorsTapes split) 45 ([]++table.reverse.reverse++[])) 65 []⟩
    (table.reverse.length+1) at restore
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,
    sccLiftConnectorsSetLabels,sccLiftConnectorsSetStash] at restore
  have all := sccLiftConnectorsThen capture restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem sccLiftConnectorsTreesTapes (f : SccLiftConnectorsFields) (t : Fin 58 → SccLiftConnectorsWord)
    (atSlots : ∀ i, t i = sccLiftConnectorsTapes f (sccLiftConnectorsTreesSlots i)) (empty : f.stash = []) :
    StackIndexEmbedding.tapesAt sccLiftConnectorsTreesSlots (fun i => (t i).map id)
      (sccLiftConnectorsTapes {archive := f.archive,quotient := f.quotient,queue := f.queue,lifts := f.lifts}) =
      sccLiftConnectorsTapes f := by
  funext port
  by_cases used : ∃ i, sccLiftConnectorsTreesSlots i = port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 58) : sccLiftConnectorsTreesSlots i ≠ port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftConnectorsTapes,show port ≠ 3 from (outside 3).symm,
      show port ≠ 40 from (outside 40).symm,show port ≠ 42 from (outside 42).symm,
      show port ≠ 45 from (outside 45).symm,show port ≠ 52 from (outside 52).symm,
      show port ≠ 53 from (outside 53).symm,ite_false,empty,ite_self]

private noncomputable def sccLiftConnectorsRunTrees {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (graphSuffix querySuffix : SccLiftConnectorsWord) :
    let G := graph.toFinset
    let raw := steinerUnarySccConnectorGraphWord graph
    let labels := steinerUnarySccLabelTableAnswer graph
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let connectors := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    let f := {sccLiftConnectorsLifted graph keys graphSuffix querySuffix with input := graphSuffix,labels}
    SccLiftConnectorsRun (sccLiftConnectorsCfg (some (.trees sccLiftConnectorsEntry)) f)
      (sccLiftConnectorsCfg (some .finish) {f with forward,backward,connectors})
      (2*raw.length+3*labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+labels.length)+7) := by
  intro G raw labels forward backward connectors f
  let first := steinerUnarySccOriginalConnectorTableStart labels graphSuffix f.original
  let last := steinerUnarySccOriginalConnectorHalted connectors forward backward labels graphSuffix f.original
  let extra := sccLiftConnectorsTapes {archive := f.archive,quotient := f.quotient,queue := f.queue,lifts := f.lifts}
  let mount := StackIndexEmbedding.mountedReturn sccLiftConnectorsTreesSlots sccLiftConnectorsTreesTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftConnectorsTreesSlots sccLiftConnectorsTreesTag .finish extra
    (base := SccLiftConnectorsTrees.m) (host := sccLiftConnectorsProgram) (fun _ => rfl)
    (steinerUnarySccOriginalConnectorMachine_run_from_table graph graphSuffix)
  have entered : mount first = sccLiftConnectorsCfg (some (.trees sccLiftConnectorsEntry)) f := by
    apply congrArg (fun tapes : SccLiftConnectorsTapes =>
      (⟨some (.trees sccLiftConnectorsEntry),sccLiftConnectorsInitial,tapes⟩ : SccLiftConnectorsHost.Cfg))
    refine sccLiftConnectorsTreesTapes f first.stk ?_ rfl
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftConnectorsCfg (some .finish) {f with forward,backward,connectors} := by
    apply congrArg (fun tapes : SccLiftConnectorsTapes => (⟨some .finish,sccLiftConnectorsInitial,tapes⟩ : SccLiftConnectorsHost.Cfg))
    refine sccLiftConnectorsTreesTapes {f with forward,backward,connectors} last.stk ?_ rfl
    intro i
    fin_cases i <;> rfl
  change SccLiftConnectorsRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftConnectorsClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound condensation, ordered lifting and the reused-table connector execution. -/
noncomputable def steinerUnarySccLiftConnectorsClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccLiftGraphClock+steinerUnarySccConnectorGraphClock.comp (X+Polynomial.C 2*X^2)+
    Polynomial.C 10*X^2+Polynomial.C 2*X+Polynomial.C 10

/-- From one original graph and selected quotient rows, return their lifts and both connector families. -/
noncomputable def steinerUnarySccLiftConnectorsMachine_run {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (graphSuffix querySuffix : SccLiftConnectorsWord) :
    let G := graph.toFinset
    let input := encodeSteinerUnarySccCondensation graph graphSuffix
    let queue := encodeSteinerUnarySccLiftQueries keys querySuffix
    let size := (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream keys).length
    let f := sccLiftConnectorsLifted graph keys graphSuffix querySuffix
    let labels := steinerUnarySccLabelTableAnswer graph
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let connectors := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    SccLiftConnectorsRun (steinerUnarySccLiftConnectorsStart input queue)
      (steinerUnarySccLiftConnectorsHalted f.archive forward f.quotient backward connectors labels
        graphSuffix f.original querySuffix f.lifts)
      (steinerUnarySccLiftConnectorsClock.eval size) := by
  intro G input queue size f labels forward backward connectors
  let raw := steinerUnarySccConnectorGraphWord graph
  let last := steinerUnarySccLiftConnectorsHalted f.archive forward f.quotient backward connectors labels
    graphSuffix f.original querySuffix f.lifts
  have lift := sccLiftConnectorsRunLift graph keys graphSuffix querySuffix
  have frame := sccLiftConnectorsSeparateTable graph keys graphSuffix querySuffix
  have trees := sccLiftConnectorsRunTrees graph keys graphSuffix querySuffix
  have finish : SccLiftConnectorsRun (sccLiftConnectorsCfg (some .finish)
      {f with input := graphSuffix,labels,forward,backward,connectors}) last 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := sccLiftConnectorsThen (sccLiftConnectorsThen (sccLiftConnectorsThen lift frame) trees) finish
  have rawWidth : (encodeSteinerUnarySccCondensation graph []).length = raw.length+1 := by
    change (steinerUnaryOriginalLateGraph graph++[steinerGraphSeedEarlyDivider]).length = raw.length+1
    simp only [List.length_append,List.length_singleton]
    rfl
  have rawFits : raw.length ≤ size := by
    change raw.length ≤ (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream keys).length
    rw [rawWidth]
    omega
  have headers : n ≤ raw.length := by
    simp only [raw,steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,List.length_map,
      encodeSteinerUnaryGraphQueryFrame_length]
    omega
  have tableFit : labels.length ≤ 2*size^2 :=
    (steinerUnarySccOriginalConnectorTable_length_le graph).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (headers.trans rawFits) _))
  have treeFit : steinerUnarySccConnectorGraphClock.eval (raw.length+labels.length) ≤
      steinerUnarySccConnectorGraphClock.eval (size+2*size^2) :=
    sccLiftConnectorsClockMono _ (Nat.add_le_add rawFits tableFit)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnarySccLiftGraphClock.eval size+(2*labels.length+2)+
    (2*raw.length+3*labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+labels.length)+7)+1 ≤ _
  simp only [steinerUnarySccLiftConnectorsClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- On crossing selections, the two returned lists give the SCC reduction's exact edge set. -/
theorem steinerUnarySccLiftConnectors_edges {n : ℕ} (graph keys : List (SccLiftConnectorsArc n))
    (crossing : ∀ key ∈ keys, key.1 ≠ key.2) :
    (steinerSccConnectorRows graph.toFinset++
      steinerUnarySccLiftChoices (steinerUnarySccCondensationCrossings graph) keys).toFinset =
      connectors graph.toFinset ∪ liftedArcs graph.toFinset keys.toFinset := by
  rw [List.toFinset_append,(steinerSccConnectorRows_exact graph.toFinset).1,
    steinerUnarySccLiftChoices_graph graph keys crossing]

end OnlineReachabilityPreservers
