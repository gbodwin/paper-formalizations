import OnlineReachabilityPreservers.SteinerUnarySccLiftBatchMachine

/-! Lift selected quotient rows from one original graph and keep its condensation data. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftGraphArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftGraphSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftGraphWord := List SccLiftGraphSymbol
private abbrev SccLiftGraphCondense := steinerUnarySccCondensationMachine
private abbrev SccLiftGraphBatch := steinerUnarySccLiftBatchMachine

private instance : Fintype SccLiftGraphSymbol := SccLiftGraphCondense.Γk₀Fin
private instance : Fintype SccLiftGraphCondense.Λ := SccLiftGraphCondense.ΛFin
private instance : Fintype SccLiftGraphCondense.σ := SccLiftGraphCondense.σFin
private instance : Fintype SccLiftGraphBatch.Λ := SccLiftGraphBatch.ΛFin
private instance : Fintype SccLiftGraphBatch.σ := SccLiftGraphBatch.σFin

private inductive SccLiftGraphLabel where
  | condense (state : SccLiftGraphCondense.Λ)
  | liftRows (state : SccLiftGraphBatch.Λ)
  | finish
  deriving Fintype

private abbrev SccLiftGraphRegister := SccLiftGraphCondense.σ × SccLiftGraphBatch.σ
private abbrev SccLiftGraphCode := StackMachineTag.Program (Fin 65) SccLiftGraphSymbol SccLiftGraphLabel SccLiftGraphRegister
private def sccLiftGraphInitial : SccLiftGraphRegister := (SccLiftGraphCondense.initialState,SccLiftGraphBatch.initialState)

private def sccLiftGraphCondenseSlots : Fin 63 ↪ Fin 65 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 65 → ℕ) same)

private def sccLiftGraphBatchPorts : Fin 20 → Fin 65 :=
  ![0,1,61,3,4,5,6,62,8,9,10,11,12,13,14,15,64,2,63,19]
private def sccLiftGraphBatchSlots : Fin 20 ↪ Fin 65 where
  toFun := sccLiftGraphBatchPorts
  inj' := by
    change ∀ a b : Fin 20, sccLiftGraphBatchPorts a = sccLiftGraphBatchPorts b → a = b
    decide

private def sccLiftGraphCondenseTag : StackMachineTag SccLiftGraphSymbol SccLiftGraphSymbol
    SccLiftGraphCondense.Λ SccLiftGraphLabel SccLiftGraphCondense.σ SccLiftGraphRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,SccLiftGraphBatch.initialState)
  readRegister := Prod.fst
  writeLabel := .condense
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftGraphBatchTag : StackMachineTag SccLiftGraphSymbol SccLiftGraphSymbol
    SccLiftGraphBatch.Λ SccLiftGraphLabel SccLiftGraphBatch.σ SccLiftGraphRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (SccLiftGraphCondense.initialState,r)
  readRegister := Prod.snd
  writeLabel := .liftRows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftGraphProgram : SccLiftGraphLabel → SccLiftGraphCode
  | .condense state => StackIndexEmbedding.statement sccLiftGraphCondenseSlots <|
      sccLiftGraphCondenseTag.returningStatement (.liftRows SccLiftGraphBatch.main) (SccLiftGraphCondense.m state)
  | .liftRows state => StackIndexEmbedding.statement sccLiftGraphBatchSlots <|
      sccLiftGraphBatchTag.returningStatement .finish (SccLiftGraphBatch.m state)
  | .finish => halt

/-- Construct the condensation archive of the original graph and lift the supplied quotient rows. -/
abbrev steinerUnarySccLiftGraphMachine : FinTM2 where
  K := Fin 65
  k₀ := 52
  k₁ := 64
  Γ _ := SccLiftGraphSymbol
  Λ := SccLiftGraphLabel
  σ := SccLiftGraphRegister
  main := .condense SccLiftGraphCondense.main
  initialState := sccLiftGraphInitial
  m := sccLiftGraphProgram

private abbrev SccLiftGraphHost := steinerUnarySccLiftGraphMachine
private abbrev SccLiftGraphTapes := Fin 65 → SccLiftGraphWord
private structure SccLiftGraphFields where
  archive : SccLiftGraphWord := []
  quotient : SccLiftGraphWord := []
  table : SccLiftGraphWord := []
  graph : SccLiftGraphWord := []
  queue : SccLiftGraphWord := []
  output : SccLiftGraphWord := []

private def sccLiftGraphTapes (f : SccLiftGraphFields) : SccLiftGraphTapes :=
  fun i => if i=2 then f.archive else if i=7 then f.quotient else if i=52 then f.table else if i=53 then f.graph
    else if i=63 then f.queue else if i=64 then f.output else []
private def sccLiftGraphCfg (label : Option SccLiftGraphLabel) (f : SccLiftGraphFields) : SccLiftGraphHost.Cfg :=
  ⟨label,sccLiftGraphInitial,sccLiftGraphTapes f⟩
private abbrev SccLiftGraphRun (first last : SccLiftGraphHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftGraphHost.step first (some last) ticks

/-- The graph and the prepared selection stream enter on tapes fifty-two and sixty-three. -/
def steinerUnarySccLiftGraphStart (input queue : SccLiftGraphWord) : steinerUnarySccLiftGraphMachine.Cfg :=
  sccLiftGraphCfg (some (.condense SccLiftGraphCondense.main)) {table := input,queue}

/-- The lifted rows and source data are returned on separate tapes. -/
def steinerUnarySccLiftGraphHalted (archive quotient table graph queue output : SccLiftGraphWord) :
    steinerUnarySccLiftGraphMachine.Cfg :=
  sccLiftGraphCfg none {archive,quotient,table,graph,queue,output}

private def sccLiftGraphThen {first middle last : SccLiftGraphHost.Cfg} {x y : ℕ}
    (before : SccLiftGraphRun first middle x) (after : SccLiftGraphRun middle last y) :
    SccLiftGraphRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftGraphCondenseTapes (f : SccLiftGraphFields) (t : Fin 63 → SccLiftGraphWord)
    (atSlots : ∀ i, t i = sccLiftGraphTapes f (sccLiftGraphCondenseSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftGraphCondenseSlots (fun i => (t i).map id)
      (sccLiftGraphTapes {queue := f.queue,output := f.output}) = sccLiftGraphTapes f := by
  funext port
  by_cases low : port.val < 63
  · let i : Fin 63 := ⟨port.val,low⟩
    have hostSlot : sccLiftGraphCondenseSlots i = port := Fin.ext rfl
    rw [← hostSlot,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 63) : sccLiftGraphCondenseSlots i ≠ port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have noArchive : port ≠ 2 := (outside 2).symm
    have noQuotient : port ≠ 7 := (outside 7).symm
    have noTable : port ≠ 52 := (outside 52).symm
    have noGraph : port ≠ 53 := (outside 53).symm
    simp only [sccLiftGraphTapes,noArchive,noQuotient,noTable,noGraph,ite_false]

private theorem sccLiftGraphBatchTapes (f : SccLiftGraphFields) (t : Fin 20 → SccLiftGraphWord)
    (atSlots : ∀ i, t i = sccLiftGraphTapes f (sccLiftGraphBatchSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftGraphBatchSlots (fun i => (t i).map id)
      (sccLiftGraphTapes {quotient := f.quotient,table := f.table,graph := f.graph}) = sccLiftGraphTapes f := by
  funext port
  by_cases used : ∃ i, sccLiftGraphBatchSlots i = port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 20) : sccLiftGraphBatchSlots i ≠ port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have noArchive : port ≠ 2 := (outside 17).symm
    have noQueue : port ≠ 63 := (outside 18).symm
    have noOutput : port ≠ 64 := (outside 16).symm
    simp only [sccLiftGraphTapes,noArchive,noQueue,noOutput,ite_false]

private def sccLiftGraphArchive {n : ℕ} (graph : List (SccLiftGraphArc n)) : SccLiftGraphWord :=
  encodeSteinerUnarySccLiftArchive (steinerUnarySccCondensationCrossings graph)

private def sccLiftGraphRecords {n : ℕ} (graph : List (SccLiftGraphArc n))
    (suffix queue : SccLiftGraphWord) : SccLiftGraphFields :=
  { archive := sccLiftGraphArchive graph
    quotient := encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)
    table := steinerUnarySccLabelTableAnswer graph++steinerGraphSeedEarlyDivider::suffix
    graph := (steinerUnaryOriginalLateGraph graph).reverse
    queue }

private noncomputable def sccLiftGraphRunCondense {n : ℕ} (graph : List (SccLiftGraphArc n))
    (suffix queue : SccLiftGraphWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let size := (encodeSteinerUnarySccCondensation graph []).length
    SccLiftGraphRun (steinerUnarySccLiftGraphStart input queue)
      (sccLiftGraphCfg (some (.liftRows SccLiftGraphBatch.main)) (sccLiftGraphRecords graph suffix queue))
      (steinerUnarySccCondensationClock.eval size) := by
  intro input size
  let fields := sccLiftGraphRecords graph suffix queue
  let first := initList SccLiftGraphCondense input
  let last := steinerUnarySccCondensationHalted fields.quotient fields.archive fields.table fields.graph
  let extra := sccLiftGraphTapes {queue}
  let next := SccLiftGraphLabel.liftRows SccLiftGraphBatch.main
  let mount := StackIndexEmbedding.mountedReturn sccLiftGraphCondenseSlots sccLiftGraphCondenseTag next extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftGraphCondenseSlots sccLiftGraphCondenseTag next extra
    (base := SccLiftGraphCondense.m) (host := sccLiftGraphProgram) (fun _ => rfl)
    (steinerUnarySccCondensationMachine_run graph suffix)
  have entered : mount first = steinerUnarySccLiftGraphStart input queue := by
    apply congrArg (fun tapes : SccLiftGraphTapes =>
      (⟨some (.condense SccLiftGraphCondense.main),sccLiftGraphInitial,tapes⟩ : SccLiftGraphHost.Cfg))
    apply sccLiftGraphCondenseTapes ({table := input,queue} : SccLiftGraphFields) first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftGraphCfg (some next) fields := by
    apply congrArg (fun tapes : SccLiftGraphTapes =>
      (⟨some next,sccLiftGraphInitial,tapes⟩ : SccLiftGraphHost.Cfg))
    apply sccLiftGraphCondenseTapes fields last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftGraphRun (mount first) (mount last) (steinerUnarySccCondensationClock.eval size) at native
  rw [entered,returned] at native
  exact native

private noncomputable def sccLiftGraphRunBatch {n : ℕ} (graph keys : List (SccLiftGraphArc n))
    (graphSuffix querySuffix : SccLiftGraphWord) :
    let queue := encodeSteinerUnarySccLiftQueries keys querySuffix
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices (steinerUnarySccCondensationCrossings graph) keys)
    let f := sccLiftGraphRecords graph graphSuffix queue
    let width := f.archive.length+(encodeSteinerUnaryCutRowStream keys).length
    SccLiftGraphRun (sccLiftGraphCfg (some (.liftRows SccLiftGraphBatch.main)) f)
      (sccLiftGraphCfg (some .finish) {f with queue := querySuffix,output}) (steinerUnarySccLiftBatchClock.eval width) := by
  intro queue output f width
  let first := steinerUnarySccLiftBatchStart f.archive queue
  let last := steinerUnarySccLiftBatchHalted f.archive querySuffix output
  let extra := sccLiftGraphTapes {quotient := f.quotient,table := f.table,graph := f.graph}
  let mount := StackIndexEmbedding.mountedReturn sccLiftGraphBatchSlots sccLiftGraphBatchTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftGraphBatchSlots sccLiftGraphBatchTag .finish extra
    (base := SccLiftGraphBatch.m) (host := sccLiftGraphProgram) (fun _ => rfl)
    (steinerUnarySccLiftBatchMachine_run (steinerUnarySccCondensationCrossings graph) keys querySuffix)
  have entered : mount first = sccLiftGraphCfg (some (.liftRows SccLiftGraphBatch.main)) f := by
    apply congrArg (fun tapes : SccLiftGraphTapes =>
      (⟨some (.liftRows SccLiftGraphBatch.main),sccLiftGraphInitial,tapes⟩ : SccLiftGraphHost.Cfg))
    apply sccLiftGraphBatchTapes f first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftGraphCfg (some .finish) {f with queue := querySuffix,output} := by
    apply congrArg (fun tapes : SccLiftGraphTapes =>
      (⟨some .finish,sccLiftGraphInitial,tapes⟩ : SccLiftGraphHost.Cfg))
    apply sccLiftGraphBatchTapes {f with queue := querySuffix,output} last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftGraphRun (mount first) (mount last) (steinerUnarySccLiftBatchClock.eval width) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftGraphClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound condensation and ordered lifting in the original graph and selected stream lengths. -/
noncomputable def steinerUnarySccLiftGraphClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccCondensationClock+steinerUnarySccLiftBatchClock.comp (X+Polynomial.C 2*X^2)+Polynomial.C 1

/-- Run condensation from the original graph, then lift the supplied quotient rows in order.
Return the exact lifted rows, the condensation data and both opaque suffixes. -/
noncomputable def steinerUnarySccLiftGraphMachine_run {n : ℕ} (graph keys : List (SccLiftGraphArc n))
    (graphSuffix querySuffix : SccLiftGraphWord) :
    let input := encodeSteinerUnarySccCondensation graph graphSuffix
    let queue := encodeSteinerUnarySccLiftQueries keys querySuffix
    let archive := encodeSteinerUnarySccLiftArchive (steinerUnarySccCondensationCrossings graph)
    let quotient := encodeSteinerUnaryCutRowStream (steinerUnarySccCondensationRows graph)
    let table := steinerUnarySccLabelTableAnswer graph++steinerGraphSeedEarlyDivider::graphSuffix
    let original := (steinerUnaryOriginalLateGraph graph).reverse
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices (steinerUnarySccCondensationCrossings graph) keys)
    let size := (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream keys).length
    SccLiftGraphRun (steinerUnarySccLiftGraphStart input queue)
      (steinerUnarySccLiftGraphHalted archive quotient table original querySuffix output)
      (steinerUnarySccLiftGraphClock.eval size) := by
  intro input queue archive quotient table original output size
  let f := sccLiftGraphRecords graph graphSuffix queue
  let g := (encodeSteinerUnarySccCondensation graph []).length
  let q := (encodeSteinerUnaryCutRowStream keys).length
  have condense := sccLiftGraphRunCondense graph graphSuffix queue
  have lift := sccLiftGraphRunBatch graph keys graphSuffix querySuffix
  have finish : SccLiftGraphRun (sccLiftGraphCfg (some .finish) {f with queue := querySuffix,output})
      (steinerUnarySccLiftGraphHalted f.archive f.quotient f.table f.graph querySuffix output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have both := sccLiftGraphThen (sccLiftGraphThen condense lift) finish
  have graphFits : g ≤ size := Nat.le_add_right _ _
  have squares : g^2 ≤ size^2 := by simpa only [pow_two] using Nat.mul_le_mul graphFits graphFits
  have archiveFits : f.archive.length ≤ g+2*g^2 := by
    change (steinerUnarySccGraphCrossingAnswer graph).reverse.length ≤ _
    rw [List.length_reverse]
    exact steinerUnarySccGraphCrossingAnswer_length_le graph
  have liftFits : f.archive.length+q ≤ size+2*size^2 := by
    change f.archive.length+q ≤ (g+q)+2*size^2
    omega
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  change steinerUnarySccCondensationClock.eval g+steinerUnarySccLiftBatchClock.eval (f.archive.length+q)+1 ≤ _
  simp only [steinerUnarySccLiftGraphClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.add_le_add
    (sccLiftGraphClockMono steinerUnarySccCondensationClock graphFits)
    (sccLiftGraphClockMono steinerUnarySccLiftBatchClock liftFits)) _

end OnlineReachabilityPreservers
