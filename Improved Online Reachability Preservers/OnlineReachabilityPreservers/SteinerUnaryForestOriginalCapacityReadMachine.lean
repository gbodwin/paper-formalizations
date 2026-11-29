import OnlineReachabilityPreservers.SteinerUnaryCountedCapacityReadMachine

/-! Read one ranked binary capacity directly from the native original trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalCapacityReadSymbol := SteinerWeightedRoundingContextSymbol

/-- The count-and-cells symbols already placed on the original-trace result tape. -/
def steinerForestOriginalCapacityReadSymbol (symbol : Option Bool) : SteinerWeightedRoundingContextSymbol :=
  Sum.inr (Sum.inr (steinerGraphSeedWordSymbol symbol))

private def originalCapacityReadBoundary : OriginalCapacityReadSymbol := Sum.inr (Sum.inl ())
private def originalCapacityReadQuery (row column : ℕ) : List (Option Bool) :=
  List.replicate row (some true)++none::(List.replicate column (some true)++[none])

/-- The two rank fields precede the unaltered original graph and arrival word. -/
def encodeSteinerUnaryForestOriginalCapacityRead {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) : List OriginalCapacityReadSymbol :=
  (originalCapacityReadQuery row column).map steinerForestOriginalCapacityReadSymbol++
    originalCapacityReadBoundary::encodeSteinerUnaryForestOriginalCapacities h graph arrivals

/-- The exact optional word at the selected position in the original trace's cells. -/
def steinerUnaryForestOriginalCapacityReadAnswer {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) : List (Option Bool) :=
  steinerUnaryCountedCapacityReadAnswer (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) row column

/-- The original graph's copied edge determines a present word with the original clipped value. -/
theorem steinerUnaryForestOriginalCapacityReadAnswer_copied {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n))
    (edge : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) :
    let labels := steinerForestNetworkIndex n h
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
    let scale := forestScale graph.toFinset h
    ∃ word : List Bool,
      steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals key.1.val key.2.val = none::word.map some ∧
      binaryWordValue word =
        min (forestMetricUnits graph.toFinset (forestFractionalRun graph.toFinset h arrivals).1 scale edge) scale :=
  steinerUnaryCountedCapacityReadAnswer_copied graph.toFinset h arrivals edge

private abbrev OriginalCapacityReadTable := steinerUnaryForestOriginalCapacityCellsMachine
private abbrev OriginalCapacityReadChild := steinerUnaryCountedCapacityReadMachine
private instance : Fintype OriginalCapacityReadTable.Λ := OriginalCapacityReadTable.ΛFin
private instance : Fintype OriginalCapacityReadTable.σ := OriginalCapacityReadTable.σFin
private instance : Fintype OriginalCapacityReadChild.Λ := OriginalCapacityReadChild.ΛFin
private instance : Fintype OriginalCapacityReadChild.σ := OriginalCapacityReadChild.σFin

private inductive OriginalCapacityReadLabel where
  | split | table (state : OriginalCapacityReadTable.Λ) | prepend
  | read (state : OriginalCapacityReadChild.Λ) | finish
  deriving Fintype

private abbrev OriginalCapacityReadRegister :=
  Option OriginalCapacityReadSymbol × OriginalCapacityReadTable.σ × OriginalCapacityReadChild.σ
private abbrev OriginalCapacityReadCode :=
  StackMachineTag.Program (Fin 79) OriginalCapacityReadSymbol OriginalCapacityReadLabel OriginalCapacityReadRegister
private abbrev OriginalCapacityReadTapes := Fin 79 → List OriginalCapacityReadSymbol
private def originalCapacityReadRegister (seen : Option OriginalCapacityReadSymbol) : OriginalCapacityReadRegister :=
  (seen,OriginalCapacityReadTable.initialState,OriginalCapacityReadChild.initialState)
private def originalCapacityReadInitial := originalCapacityReadRegister none

private def originalCapacityReadTableSlots : Fin 78 ↪ Fin 79 := Fin.castLEEmb (by decide)
private def originalCapacityReadChildSlots : Fin 12 ↪ Fin 79 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 79) 22).toEmbedding

private def originalCapacityReadTableTag : StackMachineTag OriginalCapacityReadSymbol OriginalCapacityReadSymbol
    OriginalCapacityReadTable.Λ OriginalCapacityReadLabel OriginalCapacityReadTable.σ OriginalCapacityReadRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .table
  writeRegister state := (none,state,OriginalCapacityReadChild.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacityReadOption : OriginalCapacityReadSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr word)))) => some word
  | _ => none

private def originalCapacityReadChildTag : StackMachineTag (Option Bool) OriginalCapacityReadSymbol
    OriginalCapacityReadChild.Λ OriginalCapacityReadLabel OriginalCapacityReadChild.σ OriginalCapacityReadRegister where
  writeSymbol := steinerForestOriginalCapacityReadSymbol
  readSymbol := originalCapacityReadOption
  writeLabel := .read
  writeRegister state := (none,OriginalCapacityReadTable.initialState,state)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCapacityReadSplit : StackPrefixMove (Fin 79) OriginalCapacityReadSymbol
    OriginalCapacityReadLabel OriginalCapacityReadRegister where
  source := 45
  destination := 78
  apart := by decide
  delimiter := some originalCapacityReadBoundary
  insert := []
  again := .split
  after := some (.table OriginalCapacityReadTable.main)
  initial := originalCapacityReadInitial
  record := originalCapacityReadRegister
  read := Prod.fst
  read_record _ := rfl

private def originalCapacityReadPrepend : StackPrefixMove (Fin 79) OriginalCapacityReadSymbol
    OriginalCapacityReadLabel OriginalCapacityReadRegister where
  source := 78
  destination := 22
  apart := by decide
  delimiter := none
  insert := []
  again := .prepend
  after := some (.read OriginalCapacityReadChild.main)
  initial := originalCapacityReadInitial
  record := originalCapacityReadRegister
  read := Prod.fst
  read_record _ := rfl

private instance : DecidableEq OriginalCapacityReadSymbol :=
  @instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))

private def originalCapacityReadProgram : OriginalCapacityReadLabel → OriginalCapacityReadCode
  | .split => originalCapacityReadSplit.code
  | .table state => StackIndexEmbedding.statement originalCapacityReadTableSlots
      (originalCapacityReadTableTag.returningStatement .prepend (OriginalCapacityReadTable.m state))
  | .prepend => originalCapacityReadPrepend.code
  | .read state => StackIndexEmbedding.statement originalCapacityReadChildSlots
      (originalCapacityReadChildTag.returningStatement .finish (OriginalCapacityReadChild.m state))
  | .finish => load (fun _ => originalCapacityReadInitial) halt

/-- Keep the query outside the original trace program and prepend it to the live capacity table. -/
abbrev steinerUnaryForestOriginalCapacityReadMachine : FinTM2 where
  K := Fin 79
  k₀ := 45
  k₁ := 22
  Γ _ := OriginalCapacityReadSymbol
  Λ := OriginalCapacityReadLabel
  σ := OriginalCapacityReadRegister
  m := originalCapacityReadProgram
  main := .split
  initialState := originalCapacityReadInitial

private def originalCapacityReadTapes (fields : List (Fin 79 × List OriginalCapacityReadSymbol)) : OriginalCapacityReadTapes :=
  fields.foldr (fun field prior => Function.update prior field.1 field.2) (fun _ => [])

private def originalCapacityReadCfg (label : Option OriginalCapacityReadLabel) (tapes : OriginalCapacityReadTapes) :
    steinerUnaryForestOriginalCapacityReadMachine.Cfg := ⟨label,originalCapacityReadInitial,tapes⟩

private abbrev OriginalCapacityReadRun (a b : steinerUnaryForestOriginalCapacityReadMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalCapacityReadMachine.step a (some b) clock

private def originalCapacityReadOne {a b : steinerUnaryForestOriginalCapacityReadMachine.Cfg}
    (transition : steinerUnaryForestOriginalCapacityReadMachine.step a = some b) : OriginalCapacityReadRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def originalCapacityReadThen {a b c : steinerUnaryForestOriginalCapacityReadMachine.Cfg} {x y : ℕ}
    (first : OriginalCapacityReadRun a b x) (second : OriginalCapacityReadRun b c y) : OriginalCapacityReadRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalCapacityReadQueryWord (row column : ℕ) : List OriginalCapacityReadSymbol :=
  (originalCapacityReadQuery row column).map steinerForestOriginalCapacityReadSymbol

private def originalCapacityReadCellWord {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List OriginalCapacityReadSymbol :=
  (steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals).map (Sum.inr ∘ Sum.inr)

private def originalCapacityReadPacked {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    List (Option Bool) :=
  encodeSteinerUnaryCountedCapacityRead (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) row column

private theorem originalCapacityReadPacked_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    (originalCapacityReadPacked h graph arrivals row column).map steinerForestOriginalCapacityReadSymbol =
      originalCapacityReadQueryWord row column++originalCapacityReadCellWord h graph arrivals := by
  have parts : originalCapacityReadPacked h graph arrivals row column =
      originalCapacityReadQuery row column++
        encodeSteinerUnaryCountedCapacityCells (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
          (steinerForestNetworkSize n h) := by
    unfold originalCapacityReadPacked encodeSteinerUnaryCountedCapacityRead originalCapacityReadQuery
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [parts,List.map_append]
  unfold originalCapacityReadQueryWord originalCapacityReadCellWord
  rw [steinerUnaryForestOriginalCapacityCellsAnswer_counted,List.map_map]
  rfl

private def originalCapacityReadSplitRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    let input := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
    let graphWord := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let query := originalCapacityReadQueryWord row column
    OriginalCapacityReadRun (originalCapacityReadCfg (some .split) (originalCapacityReadTapes [(45,input)]))
      (originalCapacityReadCfg (some (.table OriginalCapacityReadTable.main))
        (originalCapacityReadTapes [(45,graphWord),(78,query.reverse)])) (query.length+1) := by
  let input := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let graphWord := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let query := originalCapacityReadQueryWord row column
  let before := originalCapacityReadTapes [(45,input)]
  let after := originalCapacityReadTapes [(45,graphWord),(78,query.reverse)]
  have moved : originalCapacityReadSplit.afterTapes query (originalCapacityReadBoundary::graphWord) before = after := by
    change Function.update (Function.update before (78 : Fin 79) ([]++query.reverse++before 78)) 45 graphWord = _
    have empty : before 78 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    unfold before after
    funext slot
    by_cases live : slot = 45
    · subst slot; rfl
    · by_cases archive : slot = 78
      · subst slot; rfl
      · simp [originalCapacityReadTapes,Function.update_of_ne,live,archive]
  have clean (symbol : OriginalCapacityReadSymbol) (member : symbol ∈ query) :
      originalCapacityReadSplit.accept (some symbol) = true := by
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp member
    simp [StackPrefixMove.accept,originalCapacityReadSplit,steinerForestOriginalCapacityReadSymbol,originalCapacityReadBoundary]
  have run := originalCapacityReadSplit.run (host := originalCapacityReadProgram) rfl query
    (originalCapacityReadBoundary::graphWord) before rfl clean rfl
  rw [moved] at run
  exact run

private noncomputable def originalCapacityReadTableRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (saved : List OriginalCapacityReadSymbol) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let table := originalCapacityReadCellWord h graph arrivals
    OriginalCapacityReadRun (originalCapacityReadCfg (some (.table OriginalCapacityReadTable.main))
      (originalCapacityReadTapes [(45,raw),(78,saved)]))
      (originalCapacityReadCfg (some .prepend) (originalCapacityReadTapes [(22,table),(78,saved)]))
      ((steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let table := originalCapacityReadCellWord h graph arrivals
  let passive := originalCapacityReadTapes [(78,saved)]
  have spare (slot : Fin 78) : passive (originalCapacityReadTableSlots slot) = [] := by
    have outside : originalCapacityReadTableSlots slot ≠ 78 := by
      intro equal
      have small : (originalCapacityReadTableSlots slot).val < 78 := slot.isLt
      rw [equal] at small
      exact (by decide : ¬(78 : Fin 79).val < 78) small
    simp [passive,originalCapacityReadTapes,Function.update_of_ne,outside]
  have first := StackIndexEmbedding.mountedReturn_singleton originalCapacityReadTableSlots originalCapacityReadTableTag
    .prepend passive spare rfl (initList OriginalCapacityReadTable raw) 45 raw (.table OriginalCapacityReadTable.main)
    originalCapacityReadInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalCapacityReadTableSlots originalCapacityReadTableTag
    .prepend passive spare rfl (haltList OriginalCapacityReadTable table) 22 table .prepend
    originalCapacityReadInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalCapacityReadTable raw (some table)
      ((steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length) :=
    steinerUnaryForestOriginalCapacityCellsMachine_run h graph arrivals
  have run := StackIndexEmbedding.mountedReturn_run originalCapacityReadTableSlots originalCapacityReadTableTag .prepend passive
    (base := OriginalCapacityReadTable.m) (host := originalCapacityReadProgram) (fun _ => rfl)
    child
  rw [first,last] at run
  exact run

private def originalCapacityReadFeed (query table : List OriginalCapacityReadSymbol) :
    OriginalCapacityReadRun
      (originalCapacityReadCfg (some .prepend) (originalCapacityReadTapes [(22,table),(78,query.reverse)]))
      (originalCapacityReadCfg (some (.read OriginalCapacityReadChild.main))
        (originalCapacityReadTapes [(22,query++table)])) (query.length+1) := by
  let before := originalCapacityReadTapes [(22,table),(78,query.reverse)]
  let after := originalCapacityReadTapes [(22,query++table)]
  have shape : originalCapacityReadPrepend.afterTapes query.reverse [] before = after := by
    change Function.update (Function.update before (22 : Fin 79) ([]++query.reverse.reverse++before 22)) 78 [] = _
    have live : before 22 = table := rfl
    rw [live,List.reverse_reverse,List.nil_append]
    unfold before after
    funext slot
    by_cases active : slot = 22
    · subst slot; rfl
    · by_cases archived : slot = 78
      · subst slot; rfl
      · simp [originalCapacityReadTapes,Function.update_of_ne,active,archived]
  have run := originalCapacityReadPrepend.runAll (host := originalCapacityReadProgram) rfl query.reverse before rfl rfl
  rw [shape,List.length_reverse] at run
  exact run

private noncomputable def originalCapacityReadSelectRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) :
    let packed := originalCapacityReadPacked h graph arrivals row column
    let answer := steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column
    OriginalCapacityReadRun
      (originalCapacityReadCfg (some (.read OriginalCapacityReadChild.main))
        (originalCapacityReadTapes [(22,packed.map steinerForestOriginalCapacityReadSymbol)]))
      (originalCapacityReadCfg (some .finish)
        (originalCapacityReadTapes [(22,answer.map steinerForestOriginalCapacityReadSymbol)]))
      (steinerUnaryCountedCapacityReadClock.eval packed.length) := by
  let packed := originalCapacityReadPacked h graph arrivals row column
  let answer := steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column
  let passive := originalCapacityReadTapes []
  have spare (slot : Fin 12) : passive (originalCapacityReadChildSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacityReadChildSlots originalCapacityReadChildTag
    .finish passive spare (initList OriginalCapacityReadChild packed) 0 packed (.read OriginalCapacityReadChild.main)
    originalCapacityReadInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalCapacityReadChildSlots originalCapacityReadChildTag
    .finish passive spare (haltList OriginalCapacityReadChild answer) 0 answer .finish
    originalCapacityReadInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalCapacityReadChild packed (some answer)
      (steinerUnaryCountedCapacityReadClock.eval packed.length) :=
    steinerUnaryCountedCapacityReadMachine_run (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
      (steinerForestNetworkSize n h) row column
  have run := StackIndexEmbedding.mountedReturn_run originalCapacityReadChildSlots originalCapacityReadChildTag
    .finish passive (base := OriginalCapacityReadChild.m) (host := originalCapacityReadProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalCapacityReadFinish (word : List OriginalCapacityReadSymbol) :
    OriginalCapacityReadRun (originalCapacityReadCfg (some .finish) (originalCapacityReadTapes [(22,word)]))
      (haltList steinerUnaryForestOriginalCapacityReadMachine word) 1 := by
  apply originalCapacityReadOne
  change some (originalCapacityReadCfg none (originalCapacityReadTapes [(22,word)])) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalCapacityReadInitial)
  funext slot
  by_cases active : slot = 22
  · subst slot; rfl
  · simp [originalCapacityReadTapes,active]

private theorem originalCapacityReadPoly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro start larger le
  change p.eval start ≤ p.eval larger
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

private theorem originalCapacityReadInputParts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).length =
      (originalCapacityReadQueryWord row column).length+1+(encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  simp only [encodeSteinerUnaryForestOriginalCapacityRead,originalCapacityReadQueryWord,List.length_append,List.length_cons]
  omega

/-- A query prefix and the polynomial-sized table bound the full reader input and answer. -/
noncomputable def steinerUnaryForestOriginalCapacityReadFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacitiesFrame h+Polynomial.X

private theorem originalCapacityReadPackedLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    (originalCapacityReadPacked h graph arrivals row column).length ≤
      (steinerUnaryForestOriginalCapacityReadFrame h).eval
        (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).length := by
  let raw := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let query := originalCapacityReadQueryWord row column
  let graphWord := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  have shape : raw.length = query.length+1+graphWord.length :=
    originalCapacityReadInputParts h graph arrivals row column
  have graphFits : graphWord.length ≤ raw.length := by omega
  have prefixFits : query.length ≤ raw.length := by omega
  have frame : (originalCapacityReadCellWord h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval graphWord.length := by
    simpa only [originalCapacityReadCellWord,List.length_map] using steinerUnaryForestOriginalCapacityCellsAnswer_length_le h graph arrivals
  have output := frame.trans (originalCapacityReadPoly_mono _ graphFits)
  have layout := congrArg List.length (originalCapacityReadPacked_parts h graph arrivals row column)
  simp only [List.length_map,List.length_append] at layout
  change (originalCapacityReadPacked h graph arrivals row column).length ≤ (steinerUnaryForestOriginalCapacityReadFrame h).eval raw.length
  rw [layout]
  simp only [steinerUnaryForestOriginalCapacityReadFrame,Polynomial.eval_add,Polynomial.eval_X]
  exact (Nat.add_comm query.length _).trans_le (Nat.add_le_add output prefixFits)

theorem steinerUnaryForestOriginalCapacityReadAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).length ≤
      (steinerUnaryForestOriginalCapacityReadFrame h).eval
        (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).length :=
  (steinerUnaryCountedCapacityReadAnswer_length_le _ _ _ _).trans (originalCapacityReadPackedLength h graph arrivals row column)

/-- The original capacity execution and the mounted lookup have a fixed-height polynomial clock. -/
noncomputable def steinerUnaryForestOriginalCapacityReadClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacityCellsClock h+
    steinerUnaryCountedCapacityReadClock.comp (steinerUnaryForestOriginalCapacityReadFrame h)+
    Polynomial.C 2*Polynomial.X+Polynomial.C 3

/-- Compute one selected word directly from the original graph, chronological arrivals and two ranks. -/
noncomputable def steinerUnaryForestOriginalCapacityReadMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) :
    let raw := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
    TM2OutputsInTime steinerUnaryForestOriginalCapacityReadMachine raw
      (some ((steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).map steinerForestOriginalCapacityReadSymbol))
      ((steinerUnaryForestOriginalCapacityReadClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let query := originalCapacityReadQueryWord row column
  let graphWord := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let packed := originalCapacityReadPacked h graph arrivals row column
  let output := (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).map steinerForestOriginalCapacityReadSymbol
  have first := originalCapacityReadSplitRun h graph arrivals row column
  have table := originalCapacityReadTableRun h graph arrivals query.reverse
  have feed := originalCapacityReadFeed query (originalCapacityReadCellWord h graph arrivals)
  have layout : packed.map steinerForestOriginalCapacityReadSymbol = query++originalCapacityReadCellWord h graph arrivals :=
    originalCapacityReadPacked_parts h graph arrivals row column
  rw [← layout] at feed
  have read := originalCapacityReadSelectRun h graph arrivals row column
  have run := originalCapacityReadThen (originalCapacityReadThen (originalCapacityReadThen (originalCapacityReadThen first table)
    feed) read) (originalCapacityReadFinish output)
  have initial : initList steinerUnaryForestOriginalCapacityReadMachine raw =
      originalCapacityReadCfg (some .split) (originalCapacityReadTapes [(45,raw)]) := by
    apply congrArg (TM2.Cfg.mk (some OriginalCapacityReadLabel.split) originalCapacityReadInitial)
    funext slot
    by_cases active : slot = 45
    · subst slot; rfl
    · simp [originalCapacityReadTapes,active]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalCapacityReadMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have shape : raw.length = query.length+1+graphWord.length := originalCapacityReadInputParts h graph arrivals row column
  have graphSize : graphWord.length ≤ raw.length := by omega
  have graphTime : (steinerUnaryForestOriginalCapacityCellsClock h).eval graphWord.length ≤
      (steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length := originalCapacityReadPoly_mono _ graphSize
  have queryTime : steinerUnaryCountedCapacityReadClock.eval packed.length ≤
      steinerUnaryCountedCapacityReadClock.eval ((steinerUnaryForestOriginalCapacityReadFrame h).eval raw.length) :=
    originalCapacityReadPoly_mono _ (originalCapacityReadPackedLength h graph arrivals row column)
  change query.length+1+(steinerUnaryForestOriginalCapacityCellsClock h).eval graphWord.length+(query.length+1)+
    steinerUnaryCountedCapacityReadClock.eval packed.length+1 ≤ (steinerUnaryForestOriginalCapacityReadClock h).eval raw.length
  simp only [steinerUnaryForestOriginalCapacityReadClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryForestOriginalCapacityReadMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × ℕ × ℕ =>
        encodeSteinerUnaryForestOriginalCapacityRead h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => (steinerUnaryForestOriginalCapacityReadAnswer h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2).map
        steinerForestOriginalCapacityReadSymbol) where
  tm := steinerUnaryForestOriginalCapacityReadMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalCapacityReadClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestOriginalCapacityReadMachine_run h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
