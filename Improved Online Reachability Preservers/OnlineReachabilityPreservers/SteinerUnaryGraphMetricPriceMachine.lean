import OnlineReachabilityPreservers.SteinerUnaryGraphHopLookupMachine
import OnlineReachabilityPreservers.SteinerUnaryMetricPriceMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Obtain a classified metric link directly from the original graph and one supplied pair. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphPriceSymbol := SteinerUnaryCappedRowsSymbol
private abbrev GraphPriceLookup := steinerUnaryGraphHopLookupMachine
private abbrev GraphPriceClassify := steinerUnaryMetricPriceMachine

/-- A vertex cap followed by the original graph and the pair to query. -/
def encodeSteinerUnaryGraphMetricPrice {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++encodeSteinerUnaryGraphHopLookup rows source target

/-- Return an absent, free, or paid mark, retaining the exact unary hop price for a paid pair. -/
def steinerUnaryGraphMetricPriceAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    List SteinerUnaryCappedRowsSymbol :=
  steinerUnaryMetricPriceAnswer n (some (hops rows.toFinset source target))

private instance : Fintype GraphPriceLookup.Λ := GraphPriceLookup.ΛFin
private instance : Fintype GraphPriceLookup.σ := GraphPriceLookup.σFin
private instance : Fintype GraphPriceClassify.Λ := GraphPriceClassify.ΛFin
private instance : Fintype GraphPriceClassify.σ := GraphPriceClassify.σFin

private inductive GraphPriceLabel where
  | cap | restore | lookup (label : GraphPriceLookup.Λ) | classify (label : GraphPriceClassify.Λ) | finish
  deriving Fintype

private abbrev GraphPriceRegister := Option GraphPriceSymbol × GraphPriceLookup.σ × GraphPriceClassify.σ
private abbrev GraphPriceCode := StackMachineTag.Program (Fin 20) GraphPriceSymbol GraphPriceLabel GraphPriceRegister

private def graphPriceInitial : GraphPriceRegister := (none,GraphPriceLookup.initialState,GraphPriceClassify.initialState)
private def graphPriceGoto (label : GraphPriceLabel) : GraphPriceCode := load (fun _ => graphPriceInitial) (goto fun _ => label)
private def graphPriceHalt : GraphPriceCode := load (fun _ => graphPriceInitial) halt
private def graphPricePop (port : Fin 20) (rest : GraphPriceCode) : GraphPriceCode :=
  pop port (fun _ seen => (seen,GraphPriceLookup.initialState,GraphPriceClassify.initialState)) rest
private def graphPriceTally : GraphPriceSymbol := Sum.inr (some true)
private def graphPriceEnd : GraphPriceSymbol := Sum.inl false
private def graphPriceIsTally : Option GraphPriceSymbol → Bool
  | some (.inr (some true)) => true
  | _ => false

private def graphPriceLookupSlots : Fin 18 ↪ Fin 20 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) same)

private def graphPriceClassifySlots : Fin 3 ↪ Fin 20 where
  toFun := ![3,18,19]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> simp_all

private def graphPriceLookupTag :
    StackMachineTag GraphPriceSymbol GraphPriceSymbol GraphPriceLookup.Λ GraphPriceLabel
      GraphPriceLookup.σ GraphPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .lookup
  writeRegister r := (none,r,GraphPriceClassify.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphPriceClassifyTag :
    StackMachineTag GraphPriceSymbol GraphPriceSymbol GraphPriceClassify.Λ GraphPriceLabel
      GraphPriceClassify.σ GraphPriceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .classify
  writeRegister r := (none,GraphPriceLookup.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphPriceProgram : GraphPriceLabel → GraphPriceCode
  | .cap => graphPricePop 5 <| branch (fun r => graphPriceIsTally r.1)
      (push 18 (fun _ => graphPriceTally) (graphPriceGoto .cap))
      (push 18 (fun _ => graphPriceEnd) (graphPriceGoto (.lookup GraphPriceLookup.main)))
  | .restore => graphPricePop 18 <| branch (fun r => r.1.isSome)
      (push 3 (fun r => r.1.getD graphPriceEnd) (graphPriceGoto .restore))
      (graphPriceGoto (.classify GraphPriceClassify.main))
  | .lookup label => StackIndexEmbedding.statement graphPriceLookupSlots
      (graphPriceLookupTag.returningStatement .restore (GraphPriceLookup.m label))
  | .classify label => StackIndexEmbedding.statement graphPriceClassifySlots
      (graphPriceClassifyTag.returningStatement .finish (GraphPriceClassify.m label))
  | .finish => graphPriceHalt

/-- Run the original-graph hop lookup and unary classifier consecutively. -/
abbrev steinerUnaryGraphMetricPriceMachine : FinTM2 where
  K := Fin 20
  k₀ := 5
  k₁ := 19
  Γ _ := GraphPriceSymbol
  Λ := GraphPriceLabel
  σ := GraphPriceRegister
  m := graphPriceProgram
  main := .cap
  initialState := graphPriceInitial

private def graphPriceTapes (live distance cap answer : List GraphPriceSymbol) (slot : Fin 20) : List GraphPriceSymbol :=
  if slot = 5 then live else if slot = 3 then distance else if slot = 18 then cap else if slot = 19 then answer else []

private def graphPriceCfg (label : Option GraphPriceLabel) (live distance cap answer : List GraphPriceSymbol) :
    steinerUnaryGraphMetricPriceMachine.Cfg :=
  ⟨label,graphPriceInitial,graphPriceTapes live distance cap answer⟩

private theorem graphPriceWrite5 (live distance cap answer word : List GraphPriceSymbol) :
    Function.update (graphPriceTapes live distance cap answer) 5 word = graphPriceTapes word distance cap answer := by
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [graphPriceTapes,same]

private theorem graphPriceWrite3 (live distance cap answer word : List GraphPriceSymbol) :
    Function.update (graphPriceTapes live distance cap answer) 3 word = graphPriceTapes live word cap answer := by
  funext i
  by_cases same : i = 3
  · subst i; rfl
  · simp [graphPriceTapes,same]

private theorem graphPriceWrite18 (live distance cap answer word : List GraphPriceSymbol) :
    Function.update (graphPriceTapes live distance cap answer) 18 word = graphPriceTapes live distance word answer := by
  funext i
  by_cases same : i = 18
  · subst i; rfl
  · simp [graphPriceTapes,same]

private theorem graphPriceWrite19 (live distance cap answer word : List GraphPriceSymbol) :
    Function.update (graphPriceTapes live distance cap answer) 19 word = graphPriceTapes live distance cap word := by
  funext i
  by_cases same : i = 19
  · subst i; rfl
  · simp [graphPriceTapes,same]

private abbrev GraphPriceRun (a b : steinerUnaryGraphMetricPriceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryGraphMetricPriceMachine.step a (some b) clock

private def graphPriceOne {a b : steinerUnaryGraphMetricPriceMachine.Cfg}
    (step : steinerUnaryGraphMetricPriceMachine.step a = some b) : GraphPriceRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def graphPriceThen {a b c : steinerUnaryGraphMetricPriceMachine.Cfg} {x y : ℕ}
    (first : GraphPriceRun a b x) (next : GraphPriceRun b c y) : GraphPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def graphPriceWithin {a b : steinerUnaryGraphMetricPriceMachine.Cfg} {x y : ℕ}
    (run : GraphPriceRun a b x) (fits : x ≤ y) : GraphPriceRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem graphPriceCapOne (live cap : List GraphPriceSymbol) :
    steinerUnaryGraphMetricPriceMachine.step (graphPriceCfg (some .cap) (graphPriceTally::live) [] cap []) =
      some (graphPriceCfg (some .cap) live [] (graphPriceTally::cap) []) := by
  simp [FinTM2.step,steinerUnaryGraphMetricPriceMachine,graphPriceCfg,TM2.step,TM2.stepAux,graphPriceProgram,
    graphPricePop,graphPriceWrite5,graphPriceWrite18,graphPriceIsTally,graphPriceTally,graphPriceGoto]
  rfl

private theorem graphPriceCapEnd (live cap : List GraphPriceSymbol) :
    steinerUnaryGraphMetricPriceMachine.step (graphPriceCfg (some .cap) (graphPriceEnd::live) [] cap []) =
      some (graphPriceCfg (some (.lookup GraphPriceLookup.main)) live [] (graphPriceEnd::cap) []) := by
  simp [FinTM2.step,steinerUnaryGraphMetricPriceMachine,graphPriceCfg,TM2.step,TM2.stepAux,graphPriceProgram,
    graphPricePop,graphPriceWrite5,graphPriceWrite18,graphPriceIsTally,graphPriceEnd,graphPriceGoto]
  rfl

private theorem graphPriceRestoreOne (symbol : GraphPriceSymbol) (cap distance : List GraphPriceSymbol) :
    steinerUnaryGraphMetricPriceMachine.step (graphPriceCfg (some .restore) [] distance (symbol::cap) []) =
      some (graphPriceCfg (some .restore) [] (symbol::distance) cap []) := by
  simp [FinTM2.step,steinerUnaryGraphMetricPriceMachine,graphPriceCfg,TM2.step,TM2.stepAux,graphPriceProgram,
    graphPricePop,graphPriceWrite3,graphPriceWrite18,graphPriceGoto]
  rfl

private theorem graphPriceRestoreEnd (distance : List GraphPriceSymbol) :
    steinerUnaryGraphMetricPriceMachine.step (graphPriceCfg (some .restore) [] distance [] []) =
      some (graphPriceCfg (some (.classify GraphPriceClassify.main)) [] distance [] []) := by
  simp [FinTM2.step,steinerUnaryGraphMetricPriceMachine,graphPriceCfg,TM2.step,TM2.stepAux,graphPriceProgram,
    graphPricePop,graphPriceWrite18,graphPriceGoto]
  rfl

private def graphPriceReadCap (n : ℕ) (live cap : List GraphPriceSymbol) :
    GraphPriceRun (graphPriceCfg (some .cap)
        (List.replicate n graphPriceTally++graphPriceEnd::live) [] cap [])
      (graphPriceCfg (some (.lookup GraphPriceLookup.main)) live []
        (graphPriceEnd::(List.replicate n graphPriceTally++cap)) []) (n+1) := by
  induction n generalizing cap with
  | zero => exact graphPriceOne (graphPriceCapEnd live cap)
  | succ n ih =>
    have first := graphPriceOne (graphPriceCapOne (List.replicate n graphPriceTally++graphPriceEnd::live) cap)
    have next := ih (graphPriceTally::cap)
    have grew : List.replicate (n+1) graphPriceTally++cap =
        List.replicate n graphPriceTally++graphPriceTally::cap := by
      simp only [List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
    rw [grew]
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using graphPriceThen first next

private def graphPriceRestore (cap distance : List GraphPriceSymbol) :
    GraphPriceRun (graphPriceCfg (some .restore) [] distance cap [])
      (graphPriceCfg (some (.classify GraphPriceClassify.main)) [] (cap.reverse++distance) [] [])
      (cap.length+1) := by
  induction cap generalizing distance with
  | nil => exact graphPriceOne (graphPriceRestoreEnd distance)
  | cons symbol cap ih =>
    have first := graphPriceOne (graphPriceRestoreOne symbol cap distance)
    have next := ih (symbol::distance)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm]
      using graphPriceThen first next

private theorem graphPriceMount {K L S : Type} [DecidableEq K] (slot : K ↪ Fin 20)
    (tag : StackMachineTag GraphPriceSymbol GraphPriceSymbol L GraphPriceLabel S GraphPriceRegister)
    (returnTo : GraphPriceLabel) (passive : Fin 20 → List GraphPriceSymbol) (vacant : ∀ i, passive (slot i) = [])
    (identity : tag.writeSymbol = id) (cfg : TM2.Cfg (fun _ : K => GraphPriceSymbol) L S)
    (port : K) (word : List GraphPriceSymbol) (label : GraphPriceLabel)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = graphPriceInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo passive cfg =
      ⟨some label,graphPriceInitial,Function.update passive (slot port) word⟩ :=
  StackIndexEmbedding.mountedReturn_singleton slot tag returnTo passive vacant identity cfg port word label _
    atLabel atRegister atTapes

private noncomputable def graphPriceRunLookup {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n)
    (cap : List GraphPriceSymbol) :
    let input := encodeSteinerUnaryGraphHopLookup rows source target
    let output := encodeSteinerUnaryHopLookupResult (some (hops rows.toFinset source target))
    GraphPriceRun (graphPriceCfg (some (.lookup GraphPriceLookup.main)) input [] cap [])
      (graphPriceCfg (some .restore) [] output cap []) (steinerUnaryGraphHopLookupTime input.length) := by
  let passive := graphPriceTapes [] [] cap []
  let input := encodeSteinerUnaryGraphHopLookup rows source target
  let output := encodeSteinerUnaryHopLookupResult (some (hops rows.toFinset source target))
  have vacant (i : Fin 18) : passive (graphPriceLookupSlots i) = [] := by
    have outside : graphPriceLookupSlots i ≠ 18 := by
      intro same
      have impossible := congrArg Fin.val same
      change i.val = 18 at impossible
      omega
    simp [passive,graphPriceTapes,outside]
  have first := graphPriceMount graphPriceLookupSlots graphPriceLookupTag .restore passive vacant rfl
    (initList GraphPriceLookup input) 5 input (.lookup GraphPriceLookup.main) rfl rfl (fun _ => rfl)
  have last := graphPriceMount graphPriceLookupSlots graphPriceLookupTag .restore passive vacant rfl
    (haltList GraphPriceLookup output) 3 output .restore rfl rfl (fun _ => rfl)
  have start : graphPriceLookupSlots 5 = 5 := rfl
  have result : graphPriceLookupSlots 3 = 3 := rfl
  have run := StackIndexEmbedding.mountedReturn_run graphPriceLookupSlots graphPriceLookupTag .restore passive
    (base := GraphPriceLookup.m) (host := graphPriceProgram) (fun _ => rfl)
      (steinerUnaryGraphHopLookupMachine_run rows source target)
  rw [first,last,start,result] at run
  simp only [passive,graphPriceWrite5,graphPriceWrite3] at run
  exact run

private noncomputable def graphPriceRunClassify (n : ℕ) (value : Option ℕ) :
    let input := encodeSteinerUnaryMetricPrice n value
    let output := steinerUnaryMetricPriceAnswer n value
    GraphPriceRun (graphPriceCfg (some (.classify GraphPriceClassify.main)) [] input [] [])
      (graphPriceCfg (some .finish) [] [] [] output) (2*input.length+1) := by
  let passive := graphPriceTapes [] [] [] []
  let input := encodeSteinerUnaryMetricPrice n value
  let output := steinerUnaryMetricPriceAnswer n value
  have vacant (i : Fin 3) : passive (graphPriceClassifySlots i) = [] := by
    fin_cases i <;> rfl
  have first := graphPriceMount graphPriceClassifySlots graphPriceClassifyTag .finish passive vacant rfl
    (initList GraphPriceClassify input) 0 input (.classify GraphPriceClassify.main) rfl rfl (fun _ => rfl)
  have last := graphPriceMount graphPriceClassifySlots graphPriceClassifyTag .finish passive vacant rfl
    (haltList GraphPriceClassify output) 2 output .finish rfl rfl (fun _ => rfl)
  have start : graphPriceClassifySlots 0 = 3 := rfl
  have result : graphPriceClassifySlots 2 = 19 := rfl
  have run := StackIndexEmbedding.mountedReturn_run graphPriceClassifySlots graphPriceClassifyTag .finish passive
    (base := GraphPriceClassify.m) (host := graphPriceProgram) (fun _ => rfl) (steinerUnaryMetricPriceMachine_run n value)
  rw [first,last,start,result] at run
  simp only [passive,graphPriceWrite3,graphPriceWrite19] at run
  exact run

private theorem graphPriceInit (word : List GraphPriceSymbol) :
    initList steinerUnaryGraphMetricPriceMachine word = graphPriceCfg (some .cap) word [] [] [] := by
  apply congrArg (fun tapes : Fin 20 → List GraphPriceSymbol => (⟨some .cap,graphPriceInitial,tapes⟩ :
    steinerUnaryGraphMetricPriceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem graphPriceDone (word : List GraphPriceSymbol) :
    haltList steinerUnaryGraphMetricPriceMachine word = graphPriceCfg none [] [] [] word := by
  apply congrArg (fun tapes : Fin 20 → List GraphPriceSymbol => (⟨none,graphPriceInitial,tapes⟩ :
    steinerUnaryGraphMetricPriceMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem graphPriceLookup_size_le {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    (encodeSteinerUnaryHopLookupResult (some (hops rows.toFinset source target))).length ≤
      (encodeSteinerUnaryGraphHopLookup rows source target).length := by
  have distance : hops rows.toFinset source target ≤ n+1 := by
    by_cases reaches : Reach rows.toFinset source target
    · have valid := (hops_spec reaches).1
      rw [Fintype.card_fin] at valid
      omega
    · rw [hops_eq_sentinel_of_unreachable reaches,Fintype.card_fin]
  change (List.replicate (hops rows.toFinset source target) graphPriceTally++[Sum.inr none]).length ≤ _
  simp only [encodeSteinerUnaryGraphHopLookup,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_map,List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem graphPriceLookupTime_mono : Monotone steinerUnaryGraphHopLookupTime := by
  intro a b ordered
  change steinerUnaryGraphHopLookupTime a ≤ steinerUnaryGraphHopLookupTime b
  rw [← steinerUnaryGraphHopLookupPolynomial_eval,← steinerUnaryGraphHopLookupPolynomial_eval,
    Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

/-- The classified distance and its marker are no longer than the supplied graph-and-pair frame. -/
theorem steinerUnaryGraphMetricPriceAnswer_length_le {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    (steinerUnaryGraphMetricPriceAnswer rows source target).length ≤ (encodeSteinerUnaryGraphMetricPrice rows source target).length := by
  apply (steinerUnaryMetricPriceAnswer_length_le n (some (hops rows.toFinset source target))).trans
  simp only [encodeSteinerUnaryGraphMetricPrice,encodeSteinerUnaryMetricPrice,List.length_append]
  exact Nat.add_le_add_left (graphPriceLookup_size_le rows source target) _

/-- The lookup clock plus a linear allowance for the cap transfer and classifier. -/
def steinerUnaryGraphMetricPriceTime (size : ℕ) : ℕ :=
  steinerUnaryGraphHopLookupTime size+4*size+5

/-- The native call computes and classifies an original graph's exact hop entry. -/
noncomputable def steinerUnaryGraphMetricPriceMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryGraphMetricPrice rows source target
    TM2OutputsInTime steinerUnaryGraphMetricPriceMachine input (some (steinerUnaryGraphMetricPriceAnswer rows source target))
      (steinerUnaryGraphMetricPriceTime input.length) := by
  let query := encodeSteinerUnaryGraphHopLookup rows source target
  let value := some (hops rows.toFinset source target)
  let reply := encodeSteinerUnaryHopLookupResult value
  let cap := encodeSteinerUnaryRoundCap n
  let parked := graphPriceEnd::List.replicate n graphPriceTally
  let input := encodeSteinerUnaryGraphMetricPrice rows source target
  let middle := encodeSteinerUnaryMetricPrice n value
  let output := steinerUnaryGraphMetricPriceAnswer rows source target
  let X := input.length
  have load := graphPriceReadCap n query []
  simp only [List.append_nil] at load
  have lookup := graphPriceRunLookup rows source target parked
  have restore := graphPriceRestore parked reply
  have capOrder : parked.reverse = cap := by
    simp only [parked,cap,encodeSteinerUnaryRoundCap,List.reverse_cons,List.reverse_replicate,graphPriceTally,graphPriceEnd]
  rw [capOrder] at restore
  have classified := graphPriceRunClassify n value
  have halt : GraphPriceRun (graphPriceCfg (some .finish) [] [] [] output)
      (graphPriceCfg none [] [] [] output) 1 := graphPriceOne rfl
  have all := graphPriceThen (graphPriceThen (graphPriceThen (graphPriceThen load lookup) restore) classified) halt
  have Xlength : X = cap.length+query.length := List.length_append ..
  have capLength : cap.length = n+1 := by simp [cap,encodeSteinerUnaryRoundCap]
  have parkedLength : parked.length = n+1 := by simp [parked]
  have midLength : middle.length = cap.length+reply.length := List.length_append ..
  have replyFits : reply.length ≤ query.length := graphPriceLookup_size_le rows source target
  have queryFits : query.length ≤ X := by omega
  have clock := graphPriceLookupTime_mono queryFits
  have inputShape : input = List.replicate n graphPriceTally++graphPriceEnd::query := by
    change (List.replicate n graphPriceTally++[graphPriceEnd])++query = _
    simp only [List.append_assoc,List.singleton_append]
  change GraphPriceRun (initList _ input) (haltList _ output) (steinerUnaryGraphMetricPriceTime X)
  rw [graphPriceInit,graphPriceDone,inputShape]
  apply graphPriceWithin all
  change n+1+steinerUnaryGraphHopLookupTime query.length+(parked.length+1)+(2*middle.length+1)+1 ≤
    steinerUnaryGraphHopLookupTime X+4*X+5
  omega

/-- One graph-derived metric entry is native polynomial time in the graph and pair frame. -/
noncomputable def steinerUnaryGraphMetricPriceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × Fin n × Fin n =>
        encodeSteinerUnaryGraphMetricPrice input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryGraphMetricPriceAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryGraphMetricPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphHopLookupPolynomial+Polynomial.C 4*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,steinerUnaryGraphMetricPriceTime,steinerUnaryGraphHopLookupPolynomial_eval,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryGraphMetricPriceMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
