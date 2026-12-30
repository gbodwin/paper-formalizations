import OnlineReachabilityPreservers.SteinerUnaryArcTableMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphReachRowMachine

/-! Compute the directed reachability bits for a whole queue over one saved graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphReachBatchArc (n : ℕ) := Fin n × Fin n
private abbrev GraphReachBatchSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphReachBatchWord := List GraphReachBatchSymbol
private abbrev GraphReachBatchChild := steinerUnaryGraphReachRowMachine
private def graphReachBatchDivider : GraphReachBatchSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq GraphReachBatchSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype GraphReachBatchSymbol := GraphReachBatchChild.Γk₀Fin
private instance : Fintype GraphReachBatchChild.Λ := GraphReachBatchChild.ΛFin
private instance : Fintype GraphReachBatchChild.σ := GraphReachBatchChild.σFin

/-- The query rows end at a boundary before an opaque continuation. -/
def encodeSteinerUnaryGraphReachBatch {n : ℕ} (queries : List (GraphReachBatchArc n)) (suffix : GraphReachBatchWord) :
    GraphReachBatchWord :=
  encodeSteinerUnaryCutRowStream queries++graphReachBatchDivider::suffix

/-- Return one reachability symbol per supplied query, in the same order. -/
def steinerUnaryGraphReachBatchAnswer {n : ℕ} (graph queries : List (GraphReachBatchArc n)) : GraphReachBatchWord :=
  queries.map fun q => steinerGraphSeedWordSymbol (some (decide (q.1 ∈ reaches graph.toFinset q.2)))

private inductive GraphReachBatchLabel where
  | next
  | check (state : GraphReachBatchChild.Λ)
  | record | emit
  deriving Fintype

private abbrev GraphReachBatchRegister := Option GraphReachBatchSymbol × GraphReachBatchChild.σ
private abbrev GraphReachBatchCode := StackMachineTag.Program (Fin 38) GraphReachBatchSymbol
  GraphReachBatchLabel GraphReachBatchRegister
private def graphReachBatchInitial : GraphReachBatchRegister := (none,GraphReachBatchChild.initialState)
private def graphReachBatchRecord (seen : Option GraphReachBatchSymbol) : GraphReachBatchRegister :=
  (seen,GraphReachBatchChild.initialState)

private def graphReachBatchSlots : Fin 36 ↪ Fin 38 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 38 → ℕ) equal)

private def graphReachBatchTag : StackMachineTag GraphReachBatchSymbol GraphReachBatchSymbol
    GraphReachBatchChild.Λ GraphReachBatchLabel GraphReachBatchChild.σ GraphReachBatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .check
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphReachBatchEmit : StackPrefixMove (Fin 38) GraphReachBatchSymbol
    GraphReachBatchLabel GraphReachBatchRegister where
  source := 36
  destination := 37
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := none
  initial := graphReachBatchInitial
  record := graphReachBatchRecord
  read := Prod.fst
  read_record _ := rfl

private def graphReachBatchProgram : GraphReachBatchLabel → GraphReachBatchCode
  | .next =>
      peek 0 (fun _ seen => graphReachBatchRecord seen) <|
        branch (fun r => decide (r.1=some graphReachBatchDivider))
          (pop 0 (fun _ _ => graphReachBatchInitial) (goto fun _ => .emit))
          (load (fun _ => graphReachBatchInitial) (goto fun _ => .check GraphReachBatchChild.main))
  | .check state => StackIndexEmbedding.statement graphReachBatchSlots <|
      graphReachBatchTag.returningStatement .record (GraphReachBatchChild.m state)
  | .record =>
      pop 5 (fun _ seen => graphReachBatchRecord seen) <|
        push 36 (fun r => r.1.getD (steinerGraphSeedWordSymbol (some false))) <|
          load (fun _ => graphReachBatchInitial) (goto fun _ => .next)
  | .emit => graphReachBatchEmit.code

/-- Read the supplied query list on tape zero and the shared graph on tape three. -/
abbrev steinerUnaryGraphReachBatchMachine : FinTM2 where
  K := Fin 38
  k₀ := 0
  k₁ := 37
  Γ _ := GraphReachBatchSymbol
  Λ := GraphReachBatchLabel
  σ := GraphReachBatchRegister
  m := graphReachBatchProgram
  main := .next
  initialState := graphReachBatchInitial

private abbrev GraphReachBatchHost := steinerUnaryGraphReachBatchMachine
private abbrev GraphReachBatchTapes := Fin 38 → GraphReachBatchWord
private def graphReachBatchTapes (queue graph current reverseFlags answer : GraphReachBatchWord) : GraphReachBatchTapes :=
  fun p => if p=0 then queue else if p=3 then graph else if p=5 then current else if p=36 then reverseFlags
    else if p=37 then answer else []
private def graphReachBatchCfg (label : Option GraphReachBatchLabel)
    (queue graph current reverseFlags answer : GraphReachBatchWord) : GraphReachBatchHost.Cfg :=
  ⟨label,graphReachBatchInitial,graphReachBatchTapes queue graph current reverseFlags answer⟩
private abbrev GraphReachBatchRun (first last : GraphReachBatchHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphReachBatchHost.step first (some last) ticks

/-- Start with a delimited query word and the original graph code. -/
def steinerUnaryGraphReachBatchStart (queue graph : GraphReachBatchWord) : GraphReachBatchHost.Cfg :=
  graphReachBatchCfg (some .next) queue graph [] [] []

/-- Keep the graph and query continuation, with the ordered result on tape thirty-seven. -/
def steinerUnaryGraphReachBatchHalted (suffix graph answer : GraphReachBatchWord) : GraphReachBatchHost.Cfg :=
  graphReachBatchCfg none suffix graph [] [] answer

private def graphReachBatchOne {first last : GraphReachBatchHost.Cfg} (step : GraphReachBatchHost.step first=some last) :
    GraphReachBatchRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def graphReachBatchThen {first middle last : GraphReachBatchHost.Cfg} {x y : ℕ}
    (before : GraphReachBatchRun first middle x) (after : GraphReachBatchRun middle last y) :
    GraphReachBatchRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem graphReachBatchSetQueue (q g c r a word : GraphReachBatchWord) :
    Function.update (graphReachBatchTapes q g c r a) 0 word = graphReachBatchTapes word g c r a := by
  funext p
  by_cases same : p=0
  · subst p
    rfl
  · simp [graphReachBatchTapes,same]
private theorem graphReachBatchSetCurrent (q g c r a word : GraphReachBatchWord) :
    Function.update (graphReachBatchTapes q g c r a) 5 word = graphReachBatchTapes q g word r a := by
  funext p
  by_cases same : p=5
  · subst p
    rfl
  · simp [graphReachBatchTapes,same]
private theorem graphReachBatchSetReverse (q g c r a word : GraphReachBatchWord) :
    Function.update (graphReachBatchTapes q g c r a) 36 word = graphReachBatchTapes q g c word a := by
  funext p
  by_cases same : p=36
  · subst p
    rfl
  · simp [graphReachBatchTapes,same]
private theorem graphReachBatchSetAnswer (q g c r a word : GraphReachBatchWord) :
    Function.update (graphReachBatchTapes q g c r a) 37 word = graphReachBatchTapes q g c r word := by
  funext p
  by_cases same : p=37
  · subst p
    rfl
  · simp [graphReachBatchTapes,same]

private theorem graphReachBatchRows_cons {n : ℕ} (first : GraphReachBatchArc n) (rest : List (GraphReachBatchArc n)) :
    encodeSteinerUnaryCutRowStream (first::rest) =
      encodeSteinerUnaryCutRowStream [first]++encodeSteinerUnaryCutRowStream rest := by
  change (encodeSteinerUnaryArcRows ([steinerUnaryArcValues first]++rest.map steinerUnaryArcValues)).map
    steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem graphReachBatchHead {n : ℕ} (query : GraphReachBatchArc n) (suffix : GraphReachBatchWord) :
    decide ((encodeSteinerUnaryCutRowStream [query]++suffix).head? = some graphReachBatchDivider) = false := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.map_append,List.map_replicate,List.append_assoc]
  generalize query.1.val = rank
  cases rank <;> rfl

private def graphReachBatchNext {n : ℕ} (query : GraphReachBatchArc n) (suffix graph stored : GraphReachBatchWord) :
    let queue := encodeSteinerUnaryCutRowStream [query]++suffix
    GraphReachBatchRun (graphReachBatchCfg (some .next) queue graph [] stored [])
      (graphReachBatchCfg (some (.check GraphReachBatchChild.main)) queue graph [] stored []) 1 := by
  intro queue
  apply graphReachBatchOne
  change some (TM2.stepAux (graphReachBatchProgram .next) graphReachBatchInitial (graphReachBatchTapes queue graph [] stored [])) = _
  have here : graphReachBatchTapes queue graph [] stored [] 0=queue := rfl
  have bit : decide (queue.head?=some graphReachBatchDivider)=false := graphReachBatchHead query suffix
  simp only [graphReachBatchProgram,TM2.stepAux,here,graphReachBatchRecord,bit,Bool.cond_false]
  rfl

private def graphReachBatchFinishQueue (suffix graph stored : GraphReachBatchWord) :
    GraphReachBatchRun (graphReachBatchCfg (some .next) (graphReachBatchDivider::suffix) graph [] stored [])
      (graphReachBatchCfg (some .emit) suffix graph [] stored []) 1 := by
  apply graphReachBatchOne
  change some (⟨some .emit,graphReachBatchInitial,Function.update
    (graphReachBatchTapes (graphReachBatchDivider::suffix) graph [] stored []) 0 suffix⟩ : GraphReachBatchHost.Cfg) = _
  rw [graphReachBatchSetQueue]
  rfl

private def graphReachBatchSave (suffix graph stored : GraphReachBatchWord) (bit : Bool) :
    let symbol := steinerGraphSeedWordSymbol (some bit)
    GraphReachBatchRun (graphReachBatchCfg (some .record) suffix graph [symbol] stored [])
      (graphReachBatchCfg (some .next) suffix graph [] (symbol::stored) []) 1 := by
  intro symbol
  apply graphReachBatchOne
  change some (⟨some .next,graphReachBatchInitial,Function.update
      (Function.update (graphReachBatchTapes suffix graph [symbol] stored []) 5 []) 36 (symbol::stored)⟩ :
        GraphReachBatchHost.Cfg) = _
  rw [graphReachBatchSetCurrent,graphReachBatchSetReverse]
  rfl

private def graphReachBatchReturn (suffix graph stored : GraphReachBatchWord) :
    GraphReachBatchRun (graphReachBatchCfg (some .emit) suffix graph [] stored [])
      (steinerUnaryGraphReachBatchHalted suffix graph stored.reverse) (stored.length+1) := by
  have copied := graphReachBatchEmit.runAll (host := graphReachBatchProgram) rfl stored
    (graphReachBatchTapes suffix graph [] stored []) rfl rfl
  change GraphReachBatchRun (graphReachBatchCfg (some .emit) suffix graph [] stored [])
    ⟨none,graphReachBatchInitial,Function.update
      (Function.update (graphReachBatchTapes suffix graph [] stored []) 37 ([]++stored.reverse++[])) 36 []⟩
    (stored.length+1) at copied
  simpa only [List.nil_append,List.append_nil,graphReachBatchSetAnswer,graphReachBatchSetReverse,
    steinerUnaryGraphReachBatchHalted,graphReachBatchCfg] using copied

private theorem graphReachBatchActiveTapes (queue graph current stored : GraphReachBatchWord)
    (t : Fin 36 → GraphReachBatchWord)
    (active : ∀ i, t i=graphReachBatchTapes queue graph current stored [] (graphReachBatchSlots i)) :
    StackIndexEmbedding.tapesAt graphReachBatchSlots (fun i => (t i).map id) (graphReachBatchTapes [] [] [] stored []) =
      graphReachBatchTapes queue graph current stored [] := by
  funext port
  by_cases low : port.val<36
  · let i : Fin 36 := ⟨port.val,low⟩
    have same : graphReachBatchSlots i=port := Fin.ext rfl
    rw [← same,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 36) : graphReachBatchSlots i≠port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [graphReachBatchTapes,show port ≠ 0 from (outside 0).symm,
      show port ≠ 3 from (outside 3).symm,show port ≠ 5 from (outside 5).symm,ite_false]

private noncomputable def graphReachBatchRow {n : ℕ} (graph : List (GraphReachBatchArc n)) (query : GraphReachBatchArc n)
    (suffix stored : GraphReachBatchWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let row := encodeSteinerUnaryCutRowStream [query]
    let answer := encodeSteinerUnaryGraphReachFlag (decide (query.1 ∈ reaches graph.toFinset query.2))
    GraphReachBatchRun (graphReachBatchCfg (some (.check GraphReachBatchChild.main)) (row++suffix) word [] stored [])
      (graphReachBatchCfg (some .record) suffix word answer stored []) (steinerUnaryGraphReachRowClock.eval (word.length+row.length)) := by
  intro word row answer
  let first := steinerUnaryGraphReachRowStart (row++suffix) word
  let last := steinerUnaryGraphReachRowHalted suffix word answer
  let extra := graphReachBatchTapes [] [] [] stored []
  let mount := StackIndexEmbedding.mountedReturn graphReachBatchSlots graphReachBatchTag .record extra
  have native := StackIndexEmbedding.mountedReturn_run graphReachBatchSlots graphReachBatchTag .record extra
    (base := GraphReachBatchChild.m) (host := graphReachBatchProgram) (fun _ => rfl)
    (steinerUnaryGraphReachRowMachine_run graph query.1 query.2 suffix)
  have entered : mount first = graphReachBatchCfg (some (.check GraphReachBatchChild.main)) (row++suffix) word [] stored [] := by
    apply congrArg (fun t : GraphReachBatchTapes =>
      (⟨some (.check GraphReachBatchChild.main),graphReachBatchInitial,t⟩ : GraphReachBatchHost.Cfg))
    apply graphReachBatchActiveTapes (row++suffix) word [] stored first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = graphReachBatchCfg (some .record) suffix word answer stored [] := by
    apply congrArg (fun t : GraphReachBatchTapes => (⟨some .record,graphReachBatchInitial,t⟩ : GraphReachBatchHost.Cfg))
    apply graphReachBatchActiveTapes suffix word answer stored last.stk
    intro i
    fin_cases i <;> rfl
  change GraphReachBatchRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem graphReachBatchClockMono {a b : ℕ} (fits : a≤b) :
    steinerUnaryGraphReachRowClock.eval a ≤ steinerUnaryGraphReachRowClock.eval b := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def graphReachBatchLoop {n : ℕ} (graph queries : List (GraphReachBatchArc n))
    (suffix stored : GraphReachBatchWord) (bound : ℕ)
    (fits : (steinerUnarySccConnectorGraphWord graph).length+(encodeSteinerUnaryCutRowStream queries).length ≤ bound) :
    let word := steinerUnarySccConnectorGraphWord graph
    let queue := encodeSteinerUnaryGraphReachBatch queries suffix
    let answer := (steinerUnaryGraphReachBatchAnswer graph queries).reverse++stored
    GraphReachBatchRun (graphReachBatchCfg (some .next) queue word [] stored [])
      (graphReachBatchCfg (some .emit) suffix word [] answer [])
      (queries.length*(steinerUnaryGraphReachRowClock.eval bound+2)+1) := by
  induction queries generalizing stored with
  | nil =>
    simpa only [encodeSteinerUnaryGraphReachBatch,steinerUnaryGraphReachBatchAnswer,
      show encodeSteinerUnaryCutRowStream ([] : List (GraphReachBatchArc n)) = [] from rfl,
      List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul,Nat.zero_add] using
      graphReachBatchFinishQueue suffix (steinerUnarySccConnectorGraphWord graph) stored
  | cons first rest ih =>
    intro word queue answer
    let remaining := encodeSteinerUnaryGraphReachBatch rest suffix
    let row := encodeSteinerUnaryCutRowStream [first]
    let bit := decide (first.1 ∈ reaches graph.toFinset first.2)
    let symbol := steinerGraphSeedWordSymbol (some bit)
    have start := graphReachBatchNext first remaining word stored
    have test := graphReachBatchRow graph first remaining stored
    have save := graphReachBatchSave remaining word stored bit
    have remainingFits : word.length+(encodeSteinerUnaryCutRowStream rest).length ≤ bound := by
      rw [graphReachBatchRows_cons,List.length_append] at fits
      exact (Nat.add_le_add_left (Nat.le_add_left _ _) _).trans fits
    have currentFits : word.length+row.length ≤ bound := by
      rw [graphReachBatchRows_cons,List.length_append] at fits
      exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans fits
    have later := ih (symbol::stored) remainingFits
    have all := graphReachBatchThen (graphReachBatchThen (graphReachBatchThen start test) save) later
    have queueShape : queue=row++remaining := by
      simp only [queue,encodeSteinerUnaryGraphReachBatch,row,remaining]
      rw [graphReachBatchRows_cons,List.append_assoc]
    have collected : (steinerUnaryGraphReachBatchAnswer graph rest).reverse++(symbol::stored)=answer := by
      simp only [answer,steinerUnaryGraphReachBatchAnswer,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,bit,symbol]
    change GraphReachBatchRun (graphReachBatchCfg (some .next) (row++remaining) word [] stored [])
      (graphReachBatchCfg (some .emit) suffix word [] ((steinerUnaryGraphReachBatchAnswer graph rest).reverse++(symbol::stored)) [])
      ((1+steinerUnaryGraphReachRowClock.eval (word.length+row.length)+1)+
        (rest.length*(steinerUnaryGraphReachRowClock.eval bound+2)+1)) at all
    rw [←queueShape,collected] at all
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    have current := graphReachBatchClockMono currentFits
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- The whole ordered batch needs a polynomial in the graph and query word lengths. -/
noncomputable def steinerUnaryGraphReachBatchClock : Polynomial ℕ :=
  Polynomial.X*(steinerUnaryGraphReachRowClock+Polynomial.C 3)+Polynomial.C 2

/-- The saved graph and delimited query list produce one flag per supplied pair, in order.
    The graph and every query suffix byte are preserved. -/
noncomputable def steinerUnaryGraphReachBatchMachine_run {n : ℕ} (graph queries : List (GraphReachBatchArc n))
    (suffix : GraphReachBatchWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let queue := encodeSteinerUnaryGraphReachBatch queries suffix
    let size := word.length+(encodeSteinerUnaryCutRowStream queries).length
    let answer := steinerUnaryGraphReachBatchAnswer graph queries
    GraphReachBatchRun (steinerUnaryGraphReachBatchStart queue word)
      (steinerUnaryGraphReachBatchHalted suffix word answer)
      (steinerUnaryGraphReachBatchClock.eval size) := by
  intro word queue size answer
  have checked := graphReachBatchLoop graph queries suffix [] size le_rfl
  change GraphReachBatchRun (steinerUnaryGraphReachBatchStart queue word)
    (graphReachBatchCfg (some .emit) suffix word [] (answer.reverse++[]) []) _ at checked
  rw [List.append_nil] at checked
  have output := graphReachBatchReturn suffix word answer.reverse
  rw [List.reverse_reverse,List.length_reverse] at output
  have all := graphReachBatchThen checked output
  have count : answer.length=queries.length := by simp only [answer,steinerUnaryGraphReachBatchAnswer,List.length_map]
  have fits : queries.length ≤ size := by
    have bytes : queries.length ≤ (encodeSteinerUnaryCutRowStream queries).length := by
      simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using
        steinerUnaryArcRows_count_le_frame (queries.map steinerUnaryArcValues)
    exact bytes.trans (Nat.le_add_left _ _)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change queries.length*(steinerUnaryGraphReachRowClock.eval size+2)+1+(answer.length+1) ≤ _
  simp only [steinerUnaryGraphReachBatchClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,count]
  have mul := Nat.mul_le_mul_right (steinerUnaryGraphReachRowClock.eval size+3) fits
  simp only [Nat.mul_add] at mul ⊢
  omega

end OnlineReachabilityPreservers
