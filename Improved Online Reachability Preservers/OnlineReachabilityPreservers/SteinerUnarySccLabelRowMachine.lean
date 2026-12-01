import OnlineReachabilityPreservers.SteinerUnarySccRepresentativeMachine

/-! Return the original vertex and its canonical SCC label as one table row. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccRowSymbol := SteinerGraphSeedStartSymbol
private abbrev SccRowWord := List SccRowSymbol
private abbrev SccRowQuery := steinerUnarySccRepresentativeMachine
private def sccRowTally : SccRowSymbol := steinerGraphSeedWordSymbol (some true)
private def sccRowEnd : SccRowSymbol := steinerGraphSeedWordSymbol none
private def sccRowPresent : SccRowSymbol := .inr (.inl true)
private def sccRowKey (rank : ℕ) : SccRowWord := List.replicate rank sccRowTally ++ [sccRowEnd]

/-- The row uses the same two unary key fields as the native arc table. -/
def steinerUnarySccLabelRow {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) : SccRowWord :=
  encodeSteinerUnaryCutRowStream [(v,componentLabel graph.toFinset v)]

private theorem sccRowPacked {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) :
    steinerUnarySccLabelRow graph v = sccRowKey v.val ++ sccRowKey (componentLabel graph.toFinset v).val := by
  change (encodeSteinerUnaryArcRows [(v.val,(componentLabel graph.toFinset v).val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [show encodeSteinerUnaryArcRows [] = [] from rfl,List.map_append,List.map_cons,List.map_replicate,
    List.map_nil,sccRowKey,sccRowTally,sccRowEnd,List.append_assoc,List.singleton_append]

private instance : DecidableEq SccRowSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccRowSymbol := SccRowQuery.Γk₀Fin
private instance : Fintype SccRowQuery.Λ := SccRowQuery.ΛFin
private instance : Fintype SccRowQuery.σ := SccRowQuery.σFin

private inductive SccRowLabel where
  | query (state : SccRowQuery.Λ)
  | skipSize | copyVertex | restoreVertex
  deriving Fintype

private abbrev SccRowRegister := Option SccRowSymbol × SccRowQuery.σ
private abbrev SccRowCode := StackMachineTag.Program (Fin 52) SccRowSymbol SccRowLabel SccRowRegister
private def sccRowInitial : SccRowRegister := (none,SccRowQuery.initialState)
private def sccRowRecord (symbol : Option SccRowSymbol) : SccRowRegister := (symbol,SccRowQuery.initialState)
private def sccRowNext (state : SccRowLabel) : SccRowCode := load (fun _ => sccRowInitial) (goto fun _ => state)

private def sccRowTag : StackMachineTag SccRowSymbol SccRowSymbol SccRowQuery.Λ SccRowLabel
    SccRowQuery.σ SccRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccRowCopyVertex : StackWordCopy (Fin 52) SccRowSymbol SccRowLabel SccRowRegister where
  source := 48
  scratch := 50
  destination := 45
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copyVertex
  restore := .restoreVertex
  after := none
  initial := sccRowInitial
  record := sccRowRecord
  read := Prod.fst
  read_record _ := rfl

private def sccRowProgram : SccRowLabel → SccRowCode
  | .query state => sccRowTag.returningStatement .skipSize (SccRowQuery.m state)
  | .skipSize => pop 45 (fun _ => sccRowRecord) <|
      branch (fun state => decide (state.1 = some sccRowEnd))
        (pop 45 (fun _ _ => sccRowInitial) (sccRowNext .copyVertex)) (sccRowNext .skipSize)
  | .copyVertex => sccRowCopyVertex.scanCode
  | .restoreVertex => sccRowCopyVertex.restorePart.code

/-- Run the native SCC query, then return the exact vertex-to-label row. -/
abbrev steinerUnarySccLabelRowMachine : FinTM2 where
  K := Fin 52
  k₀ := 46
  k₁ := 45
  Γ _ := SccRowSymbol
  Λ := SccRowLabel
  main := .query SccRowQuery.main
  σ := SccRowRegister
  initialState := sccRowInitial
  m := sccRowProgram

private abbrev SccRowHost := steinerUnarySccLabelRowMachine
private def sccRowTapes (word suffix graph vertex : SccRowWord) : Fin 52 → SccRowWord :=
  fun port => if port=45 then word else if port=46 then suffix else if port=47 then graph else if port=48 then vertex else []
private def sccRowCfg (label : Option SccRowLabel) (word suffix graph vertex : SccRowWord) : SccRowHost.Cfg :=
  ⟨label,sccRowInitial,sccRowTapes word suffix graph vertex⟩
private abbrev SccRowRun (first last : SccRowHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccRowHost.step first (some last) ticks

/-- The row is on tape 45 and the graph, vertex and suffix retain their exact tapes. -/
def steinerUnarySccLabelRowHalted (word suffix graph vertex : SccRowWord) : steinerUnarySccLabelRowMachine.Cfg :=
  sccRowCfg none word suffix graph vertex

private def sccRowOne {first last : SccRowHost.Cfg} (step : SccRowHost.step first = some last) :
    SccRowRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccRowThen {first middle last : SccRowHost.Cfg} {x y : ℕ}
    (before : SccRowRun first middle x) (after : SccRowRun middle last y) :
    SccRowRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccRowSet45 (word suffix graph vertex next : SccRowWord) :
    Function.update (sccRowTapes word suffix graph vertex) 45 next = sccRowTapes next suffix graph vertex := by
  funext port
  by_cases same : port = 45 <;> simp [sccRowTapes,same]

private def sccRowReadCount (count : ℕ) (label suffix graph vertex : SccRowWord) :
    SccRowRun (sccRowCfg (some .skipSize) (List.replicate count sccRowTally ++ sccRowEnd :: sccRowPresent :: label)
      suffix graph vertex) (sccRowCfg (some .copyVertex) label suffix graph vertex) (count+1) := by
  induction count with
  | zero =>
    apply sccRowOne
    change some (⟨some .copyVertex,sccRowInitial,Function.update
      (Function.update (sccRowTapes (sccRowEnd :: sccRowPresent :: label) suffix graph vertex) 45 (sccRowPresent :: label))
          45 label⟩ : SccRowHost.Cfg) = _
    rw [sccRowSet45,sccRowSet45]
    rfl
  | succ count previous =>
    let live := List.replicate count sccRowTally ++ sccRowEnd :: sccRowPresent :: label
    have step : SccRowRun (sccRowCfg (some .skipSize) (sccRowTally :: live) suffix graph vertex)
        (sccRowCfg (some .skipSize) live suffix graph vertex) 1 := by
      apply sccRowOne
      change some (⟨some .skipSize,sccRowInitial,Function.update
        (sccRowTapes (sccRowTally :: live) suffix graph vertex) 45 live⟩ : SccRowHost.Cfg) = _
      rw [sccRowSet45]
      rfl
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm 1,live] using sccRowThen step previous

private def sccRowAttach (key label suffix graph : SccRowWord) :
    SccRowRun (sccRowCfg (some .copyVertex) label suffix graph key.reverse)
      (steinerUnarySccLabelRowHalted (key++label) suffix graph key.reverse) (2*key.length+2) := by
  let tapes := sccRowTapes label suffix graph key.reverse
  have copy := sccRowCopyVertex.run (host := sccRowProgram) rfl rfl key.reverse tapes rfl rfl
  change SccRowRun (sccRowCfg (some .copyVertex) label suffix graph key.reverse)
    ⟨none,sccRowInitial,Function.update tapes 45 (key.reverse.reverse++label)⟩ (2*key.reverse.length+2) at copy
  simpa only [tapes,List.reverse_reverse,List.length_reverse,sccRowSet45,steinerUnarySccLabelRowHalted,sccRowCfg] using copy

private noncomputable def sccRowQuery {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) (suffix : SccRowWord) :
    let input := encodeSteinerUnarySccRepresentative graph v suffix
    let size := (encodeSteinerUnarySccRepresentative graph v []).length
    let output := steinerUnarySccRepresentativeAnswer graph v
    let archive := (steinerUnaryOriginalLateGraph graph).reverse
    let key := (sccRowKey v.val).reverse
    SccRowRun (initList SccRowHost input) (sccRowCfg (some .skipSize) output suffix archive key)
      (steinerUnarySccRepresentativeClock.eval size) := by
  intro input size output archive key
  let start := initList SccRowQuery input
  let stop := steinerUnarySccRepresentativeHalted output suffix archive key
  let native := steinerUnarySccRepresentativeMachine_run graph v suffix
  have lifted := sccRowTag.evaluationReturning .skipSize
    (base := SccRowQuery.m) (host := sccRowProgram) (fun _ => rfl) native
  have enter : sccRowTag.returningConfiguration .skipSize start = initList SccRowHost input := by
    apply congrArg (fun tapes : Fin 52 → SccRowWord =>
      (⟨some (.query SccRowQuery.main),sccRowInitial,tapes⟩ : SccRowHost.Cfg))
    funext port
    change (if port = 46 then input else []).map id = _
    rw [List.map_id]
    rfl
  have leave : sccRowTag.returningConfiguration .skipSize stop = sccRowCfg (some .skipSize) output suffix archive key := by
    apply congrArg (fun tapes : Fin 52 → SccRowWord => (⟨some .skipSize,sccRowInitial,tapes⟩ : SccRowHost.Cfg))
    funext port
    change (if port=5 then [] else if port=45 then output else if port=46 then suffix
      else if port=47 then archive else if port=48 then key else if port=50 then [] else if port=51 then [] else []).map id = _
    rw [List.map_id]
    by_cases first : port = 5
    · subst port; rfl
    · simp [sccRowTapes,first]
  change EvalsToInTime SccRowHost.step (sccRowTag.returningConfiguration .skipSize start)
    (some (sccRowTag.returningConfiguration .skipSize stop)) (steinerUnarySccRepresentativeClock.eval size) at lifted
  rw [enter,leave] at lifted
  exact lifted

/-- Polynomial clock for one exact label row in the original input prefix. -/
noncomputable def steinerUnarySccLabelRowClock : Polynomial ℕ :=
  steinerUnarySccRepresentativeClock + Polynomial.C 2*Polynomial.X + Polynomial.C 3

/-- From one original graph and vertex, obtain the exact row used by the canonical SCC label table. -/
noncomputable def steinerUnarySccLabelRowMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n)
    (suffix : SccRowWord) :
    let input := encodeSteinerUnarySccRepresentative graph v suffix
    let size := (encodeSteinerUnarySccRepresentative graph v []).length
    SccRowRun (initList steinerUnarySccLabelRowMachine input)
      (steinerUnarySccLabelRowHalted (steinerUnarySccLabelRow graph v) suffix
        (steinerUnaryOriginalLateGraph graph).reverse (sccRowKey v.val).reverse)
      (steinerUnarySccLabelRowClock.eval size) := by
  intro input size
  let archive := (steinerUnaryOriginalLateGraph graph).reverse
  let key := sccRowKey v.val
  let label := sccRowKey (componentLabel graph.toFinset v).val
  let count := (componentVertices graph.toFinset v).card
  have query := sccRowQuery graph v suffix
  have packet : steinerUnarySccRepresentativeAnswer graph v =
      List.replicate count sccRowTally ++ sccRowEnd :: sccRowPresent :: label := by
    change (List.replicate count sccRowTally ++ [sccRowEnd]) ++ sccRowPresent :: label = _
    simp only [List.append_assoc,List.singleton_append]
  change SccRowRun (initList SccRowHost input)
    (sccRowCfg (some .skipSize) (steinerUnarySccRepresentativeAnswer graph v) suffix archive key.reverse) _ at query
  rw [packet] at query
  have scanned := sccRowReadCount count label suffix archive key.reverse
  have attached := sccRowAttach key label suffix archive
  have joined := sccRowThen (sccRowThen query scanned) attached
  change SccRowRun (initList SccRowHost input) (steinerUnarySccLabelRowHalted (key++label) suffix archive key.reverse)
    (steinerUnarySccRepresentativeClock.eval size+(count+1)+(2*key.length+2)) at joined
  have same : steinerUnarySccLabelRow graph v = key++label := sccRowPacked graph v
  rw [← same] at joined
  have dimension : n ≤ (steinerUnaryOriginalLateGraph graph).length := by
    rw [steinerUnaryOriginalLateGraph_dimension_and_rows,List.length_append]
    simp only [encodeSteinerUnaryAllVertexCandidates,List.length_replicate]
    exact Nat.le_add_right _ _
  have card : count ≤ n := by
    exact Finset.card_le_univ (componentVertices graph.toFinset v) |>.trans_eq (by simp)
  have sizes : size = (steinerUnaryOriginalLateGraph graph).length + key.length+2 := by
    change (steinerUnaryOriginalLateGraph graph ++ steinerGraphSeedEarlyDivider ::
      (key ++ [steinerGraphSeedEarlyDivider])).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccLabelRowClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
