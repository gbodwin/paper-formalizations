import OnlineReachabilityPreservers.SteinerUnaryForestCardinalityMachine
import OnlineReachabilityPreservers.SteinerUnaryWeightedForestInput

/-! Compute one canonical weighted forest terminal rank from original dimensions and terminal. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private theorem forestTerminalRootRank {n h : ℕ} :
    (heightNodeLexIndex (Equiv.refl (Fin n)) h heightRoot).val = 0 := by
  cases h <;> rfl

/-- The source is the first history of its inward copy in the source layer. -/
theorem steinerForestNetworkSourceRank {n h : ℕ} (source : Fin n) :
    (steinerForestNetworkIndex n h (forestNetworkSource source)).val = 2*(n+source.val)*heightLexBlockCount n h := by
  rw [steinerForestNetworkIndex_value]
  change (heightNodeLexIndex (Equiv.refl (Fin n)) h heightRoot).val+heightLexBlockCount n h*0+
    (2*heightLexBlockCount n h)*source.val+(n*(2*heightLexBlockCount n h))*1 = _
  rw [forestTerminalRootRank]
  ring

/-- The sink is the first history of its outward copy in the sink layer. -/
theorem steinerForestNetworkSinkRank {n h : ℕ} (sink : Fin n) :
    (steinerForestNetworkIndex n h (forestNetworkSink sink)).val = (2*(2*n+sink.val)+1)*heightLexBlockCount n h := by
  rw [steinerForestNetworkIndex_value]
  change (heightNodeLexIndex (Equiv.refl (Fin n)) h heightRoot).val+heightLexBlockCount n h*1+
    (2*heightLexBlockCount n h)*sink.val+(n*(2*heightLexBlockCount n h))*2 = _
  rw [forestTerminalRootRank]
  ring

private def terminalRankShift (outward : Bool) : ℕ := if outward then 1 else 0
private def terminalRankScale (outward : Bool) : ℕ := if outward then 4 else 2

private def terminalRankFactor (outward : Bool) (n terminal : ℕ) : ℕ :=
  terminalRankScale outward*n+2*terminal+terminalRankShift outward

/-- A leading orientation, unary height, unary dimensions and the original terminal label. -/
def encodeSteinerUnaryForestTerminalRank (height vertices : ℕ) (outward : Bool) (terminal : ℕ) : List Bool :=
  outward::(encodeSteinerUnaryPowerInput height vertices++false::List.replicate terminal true)

/-- The exact unary rank used in the indexed weighted request. -/
def steinerUnaryForestTerminalRankAnswer (height vertices : ℕ) (outward : Bool) (terminal : ℕ) : List Bool :=
  encodeSteinerUnaryProductCount (terminalRankFactor outward vertices terminal*heightLexBlockCount vertices height)

/-- The inward computation gives exactly the weighted request's source field. -/
theorem steinerUnaryForestTerminalRankAnswer_source {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) :
    steinerUnaryForestTerminalRankAnswer height n false request.1.val =
      List.replicate (steinerUnaryForestWeightedRequest G height request).source.val true := by
  change List.replicate (terminalRankFactor false n request.1.val*heightLexBlockCount n height) true =
    List.replicate (steinerForestNetworkIndex n height (forestNetworkSource request.1)).val true
  rw [steinerForestNetworkSourceRank]
  congr 1
  unfold terminalRankFactor terminalRankScale terminalRankShift
  simp only [Bool.false_eq_true,ite_false]
  ring

/-- The outward computation gives exactly the weighted request's sink field. -/
theorem steinerUnaryForestTerminalRankAnswer_sink {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) :
    steinerUnaryForestTerminalRankAnswer height n true request.2.val =
      List.replicate (steinerUnaryForestWeightedRequest G height request).target.val true := by
  change List.replicate (terminalRankFactor true n request.2.val*heightLexBlockCount n height) true =
    List.replicate (steinerForestNetworkIndex n height (forestNetworkSink request.2)).val true
  rw [steinerForestNetworkSinkRank]
  congr 1
  unfold terminalRankFactor terminalRankScale terminalRankShift
  simp only [ite_true]
  ring

private abbrev TerminalRankCount := steinerUnaryHistoryCountMachine
private abbrev TerminalRankProduct := steinerUnaryProductMachine
private instance : Fintype TerminalRankCount.Λ := TerminalRankCount.ΛFin
private instance : Fintype TerminalRankCount.σ := TerminalRankCount.σFin
private instance : Fintype TerminalRankProduct.Λ := TerminalRankProduct.ΛFin
private instance : Fintype TerminalRankProduct.σ := TerminalRankProduct.σFin

private inductive TerminalRankLabel where
  | start | height (outward : Bool) | vertices (outward : Bool) | terminal | restore
  | count (state : TerminalRankCount.Λ) | seedProduct | transferCount | joinOperands | transferFactor
  | multiply (state : TerminalRankProduct.Λ) | finish
  deriving Fintype

private abbrev TerminalRankRegister := Option Bool × TerminalRankCount.σ × TerminalRankProduct.σ
private abbrev TerminalRankTapes := Fin 11 → List Bool
private abbrev TerminalRankCode := StackMachineTag.Program (Fin 11) Bool TerminalRankLabel TerminalRankRegister

private def terminalRankRecord (seen : Option Bool) : TerminalRankRegister :=
  (seen,TerminalRankCount.initialState,TerminalRankProduct.initialState)
private def terminalRankInitial := terminalRankRecord none
private def terminalRankNext (label : TerminalRankLabel) : TerminalRankCode :=
  load (fun _ => terminalRankInitial) (goto fun _ => label)

private def terminalRankCountSlots : Fin 8 ↪ Fin 11 := Fin.castLEEmb (by decide)
private def terminalRankProductSlots : Fin 5 ↪ Fin 11 := Fin.castLEEmb (by decide)

private def terminalRankCountTag : StackMachineTag Bool Bool TerminalRankCount.Λ TerminalRankLabel
    TerminalRankCount.σ TerminalRankRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .count
  writeRegister state := (none,state,TerminalRankProduct.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalRankProductTag : StackMachineTag Bool Bool TerminalRankProduct.Λ TerminalRankLabel
    TerminalRankProduct.σ TerminalRankRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .multiply
  writeRegister state := (none,TerminalRankCount.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def terminalRankMove (source destination : Fin 11) (apart : source ≠ destination)
    (delimiter : Option Bool) (insert : List Bool) (again after : TerminalRankLabel) :
    StackPrefixMove (Fin 11) Bool TerminalRankLabel TerminalRankRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := terminalRankInitial
  record := terminalRankRecord
  read := Prod.fst
  read_record _ := rfl

private def terminalRankReadHeight (outward : Bool) :=
  terminalRankMove 8 9 (by decide) (some false) [false] (.height outward) (.vertices outward)
private def terminalRankRestore := terminalRankMove 9 0 (by decide) none [] .restore (.count TerminalRankCount.main)
private def terminalRankMoveCount := terminalRankMove 4 0 (by decide) none [] .transferCount .joinOperands
private def terminalRankMoveFactor :=
  terminalRankMove 10 0 (by decide) (some false) [] .transferFactor (.multiply TerminalRankProduct.main)

private def terminalRankPushTwo (code : TerminalRankCode) : TerminalRankCode :=
  push 10 (fun _ => true) (push 10 (fun _ => true) code)
private def terminalRankPushVertices (outward : Bool) (code : TerminalRankCode) : TerminalRankCode :=
  if outward then terminalRankPushTwo (terminalRankPushTwo code) else terminalRankPushTwo code

private def terminalRankProgram : TerminalRankLabel → TerminalRankCode
  | .start => pop 8 (fun _ => terminalRankRecord) <|
    push 10 (fun _ => false) <| branch (fun r => r.1.getD false)
      (push 10 (fun _ => true) (terminalRankNext (.height true))) (terminalRankNext (.height false))
  | .height outward => (terminalRankReadHeight outward).code
  | .vertices outward => pop 8 (fun _ => terminalRankRecord) <| branch (fun r => r.1.getD false)
      (push 9 (fun _ => true) (terminalRankPushVertices outward (terminalRankNext (.vertices outward))))
      (terminalRankNext .terminal)
  | .terminal => pop 8 (fun _ => terminalRankRecord) <| branch (fun r => r.1.isSome)
      (terminalRankPushTwo (terminalRankNext .terminal)) (terminalRankNext .restore)
  | .restore => (terminalRankRestore).code
  | .count state => StackIndexEmbedding.statement terminalRankCountSlots
      (terminalRankCountTag.returningStatement .seedProduct (TerminalRankCount.m state))
  | .seedProduct => push 0 (fun _ => false) (terminalRankNext .transferCount)
  | .transferCount => (terminalRankMoveCount).code
  | .joinOperands => push 0 (fun _ => false) (terminalRankNext .transferFactor)
  | .transferFactor => (terminalRankMoveFactor).code
  | .multiply state => StackIndexEmbedding.statement terminalRankProductSlots
      (terminalRankProductTag.returningStatement .finish (TerminalRankProduct.m state))
  | .finish => load (fun _ => terminalRankInitial) halt

/-- Read the original terminal and use the native history counter and unary product. -/
abbrev steinerUnaryForestTerminalRankMachine : FinTM2 where
  K := Fin 11
  k₀ := 8
  k₁ := 4
  Γ _ := Bool
  Λ := TerminalRankLabel
  σ := TerminalRankRegister
  m := terminalRankProgram
  main := .start
  initialState := terminalRankInitial

private abbrev terminalRankUnary (count : ℕ) := List.replicate count true

private def terminalRankTapes (raw reversed factor counter result : List Bool) : TerminalRankTapes :=
  ![counter,[],[],[],result,[],[],[],raw,reversed,factor]

private def terminalRankCfg (label : Option TerminalRankLabel) (raw reversed factor counter result : List Bool) :
    steinerUnaryForestTerminalRankMachine.Cfg :=
  ⟨label,terminalRankInitial,terminalRankTapes raw reversed factor counter result⟩

private abbrev TerminalRankRun (a b : steinerUnaryForestTerminalRankMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestTerminalRankMachine.step a (some b) clock

private def terminalRankOne {a b : steinerUnaryForestTerminalRankMachine.Cfg}
    (step : steinerUnaryForestTerminalRankMachine.step a = some b) : TerminalRankRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def terminalRankThen {a b c : steinerUnaryForestTerminalRankMachine.Cfg} {x y : ℕ}
    (first : TerminalRankRun a b x) (next : TerminalRankRun b c y) : TerminalRankRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def terminalRankWithin {a b : steinerUnaryForestTerminalRankMachine.Cfg} {x y : ℕ}
    (run : TerminalRankRun a b x) (fits : x ≤ y) : TerminalRankRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem terminalRankCfg_ext {a b : steinerUnaryForestTerminalRankMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem terminalRankStartStep (outward : Bool) (word : List Bool) :
    steinerUnaryForestTerminalRankMachine.step (terminalRankCfg (some .start) (outward::word) [] [] [] []) =
      some (terminalRankCfg (some (.height outward)) word [] (terminalRankUnary (terminalRankShift outward)++[false]) [] []) := by
  cases outward <;> apply congrArg some <;> apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalRankVertexStep (outward : Bool) (word rev factor : List Bool) :
    steinerUnaryForestTerminalRankMachine.step
      (terminalRankCfg (some (.vertices outward)) (true::word) rev factor [] []) =
      some (terminalRankCfg (some (.vertices outward)) word (true::rev) (terminalRankUnary (terminalRankScale outward)++factor) [] []) := by
  cases outward <;> apply congrArg some <;> apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalRankVerticesDone (outward : Bool) (rest rev factor : List Bool) :
    steinerUnaryForestTerminalRankMachine.step
      (terminalRankCfg (some (.vertices outward)) (false::rest) rev factor [] []) =
      some (terminalRankCfg (some .terminal) rest rev factor [] []) := by
  apply congrArg some
  apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalRankEndpointStep (word rev factor : List Bool) :
    steinerUnaryForestTerminalRankMachine.step (terminalRankCfg (some .terminal) (true::word) rev factor [] []) =
      some (terminalRankCfg (some .terminal) word rev (terminalRankUnary 2++factor) [] []) := by
  apply congrArg some
  apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalRankEndpointDone (rev factor : List Bool) :
    steinerUnaryForestTerminalRankMachine.step (terminalRankCfg (some .terminal) [] rev factor [] []) =
      some (terminalRankCfg (some .restore) [] rev factor [] []) := by
  apply congrArg some
  apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem terminalRankUnary_succ_append (count : ℕ) (rest : List Bool) :
    terminalRankUnary count++true::rest = terminalRankUnary (count+1)++rest := by
  unfold terminalRankUnary
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem terminalRankUnary_mul_append (scale count : ℕ) (rest : List Bool) :
    terminalRankUnary (scale*count)++(terminalRankUnary scale++rest) = terminalRankUnary (scale*(count+1))++rest := by
  unfold terminalRankUnary
  rw [Nat.mul_succ,← List.append_assoc,List.replicate_add]

private def terminalRankReadVertices (outward : Bool) (count : ℕ) (rev factor rest : List Bool) :
    TerminalRankRun (terminalRankCfg (some (.vertices outward)) (terminalRankUnary count++false::rest) rev factor [] [])
      (terminalRankCfg (some .terminal) rest (terminalRankUnary count++rev)
        (terminalRankUnary (terminalRankScale outward*count)++factor) [] []) (count+1) := by
  induction count generalizing rev factor with
  | zero => exact terminalRankOne (terminalRankVerticesDone outward rest rev factor)
  | succ count ih =>
    have step := terminalRankOne (terminalRankVertexStep outward (terminalRankUnary count++false::rest) rev factor)
    have next := ih (true::rev) (terminalRankUnary (terminalRankScale outward)++factor)
    rw [terminalRankUnary_succ_append,terminalRankUnary_mul_append] at next
    exact terminalRankWithin (terminalRankThen step next) (by omega)

private def terminalRankReadEndpoint (count : ℕ) (rev factor : List Bool) :
    TerminalRankRun (terminalRankCfg (some .terminal) (terminalRankUnary count) rev factor [] [])
      (terminalRankCfg (some .restore) [] rev (terminalRankUnary (2*count)++factor) [] []) (count+1) := by
  induction count generalizing factor with
  | zero => exact terminalRankOne (terminalRankEndpointDone rev factor)
  | succ count ih =>
    have step := terminalRankOne (terminalRankEndpointStep (terminalRankUnary count) rev factor)
    have next := ih (terminalRankUnary 2++factor)
    rw [terminalRankUnary_mul_append] at next
    exact terminalRankWithin (terminalRankThen step next) (by omega)

private theorem terminalRankPowerLength (height vertices : ℕ) :
    (encodeSteinerUnaryPowerInput height vertices).length = height+vertices+1 := by
  change (terminalRankUnary height++false::terminalRankUnary vertices).length = _
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The original terminal word contains the dimensions and the label once. -/
theorem encodeSteinerUnaryForestTerminalRank_length (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    (encodeSteinerUnaryForestTerminalRank height vertices outward terminal).length = height+vertices+terminal+3 := by
  simp only [encodeSteinerUnaryForestTerminalRank,List.length_append,List.length_cons,List.length_replicate,terminalRankPowerLength]
  omega

private def terminalRankPrepare (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    let raw := encodeSteinerUnaryForestTerminalRank height vertices outward terminal
    let count := encodeSteinerUnaryPowerInput height vertices
    TerminalRankRun (terminalRankCfg (some .start) raw [] [] [] [])
      (terminalRankCfg (some (.count TerminalRankCount.main)) [] []
        (terminalRankUnary (terminalRankFactor outward vertices terminal)++[false]) count []) (raw.length+count.length+2) := by
  let raw := encodeSteinerUnaryForestTerminalRank height vertices outward terminal
  let count := encodeSteinerUnaryPowerInput height vertices
  let H := terminalRankUnary height
  let N := terminalRankUnary vertices
  let T := terminalRankUnary terminal
  let suffix := N++false::T
  let F := terminalRankUnary (terminalRankShift outward)++[false]
  let afterVertices := terminalRankUnary (terminalRankScale outward*vertices)++F
  let afterTerminal := terminalRankUnary (2*terminal)++afterVertices
  let start := terminalRankTapes (H++false::suffix) [] F [] []
  let atVertices := terminalRankTapes suffix (false::H) F [] []
  let beforeRestore := terminalRankTapes [] (N++false::H) afterTerminal [] []
  let afterRestore := terminalRankTapes [] [] afterTerminal count []
  have rawWord : raw = outward::(H++false::suffix) := by
    change outward::((H++false::N)++false::T) = _
    simp only [suffix,List.append_assoc,List.cons_append]
  have first := terminalRankOne (terminalRankStartStep outward (H++false::suffix))
  let part := terminalRankReadHeight outward
  have read := part.runUnary (host := terminalRankProgram) rfl true height (false::suffix) start rfl rfl rfl
  have heightState : part.afterTapes H (false::suffix) start = atVertices := by
    funext i
    fin_cases i <;> first
    | rfl
    | change false::H.reverse++[] = false::H
      rw [List.append_nil,show H.reverse = H from List.reverse_replicate]
  rw [heightState] at read
  have vertex := terminalRankReadVertices outward vertices (false::H) F T
  have endpoint := terminalRankReadEndpoint terminal (N++false::H) afterVertices
  have reversed : (N++false::H).reverse = count := by
    change (N++false::H).reverse = H++false::N
    simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,N,H,List.append_assoc,List.singleton_append]
  have restore := terminalRankRestore.runAll (host := terminalRankProgram) rfl (N++false::H) beforeRestore rfl rfl
  have restored : terminalRankRestore.afterTapes (N++false::H) [] beforeRestore = afterRestore := by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans reversed
  have sameSize : (N++false::H).length = count.length := by rw [← reversed,List.length_reverse]
  rw [restored,sameSize] at restore
  have run := terminalRankThen (terminalRankThen (terminalRankThen (terminalRankThen first read) vertex) endpoint) restore
  have factor : afterTerminal = terminalRankUnary (terminalRankFactor outward vertices terminal)++[false] := by
    change terminalRankUnary (2*terminal)++(terminalRankUnary (terminalRankScale outward*vertices)++
      (terminalRankUnary (terminalRankShift outward)++[false])) = _
    unfold terminalRankUnary
    have value : 2*terminal+(terminalRankScale outward*vertices+terminalRankShift outward) =
        terminalRankFactor outward vertices terminal := by
      unfold terminalRankFactor
      omega
    simp only [← List.append_assoc,← List.replicate_add,value]
  change TerminalRankRun (terminalRankCfg (some .start) (outward::(H++false::suffix)) [] [] [] [])
    (terminalRankCfg (some (.count TerminalRankCount.main)) [] [] afterTerminal count []) _ at run
  rw [← rawWord,factor] at run
  apply terminalRankWithin run
  change 1+(height+1)+(vertices+1)+(terminal+1)+(count.length+1) ≤ raw.length+count.length+2
  dsimp only [raw]
  rw [encodeSteinerUnaryForestTerminalRank_length]
  omega

private noncomputable def terminalRankCountRun (height vertices factor : ℕ) :
    let raw := encodeSteinerUnaryPowerInput height vertices
    let F := terminalRankUnary factor++[false]
    TerminalRankRun (terminalRankCfg (some (.count TerminalRankCount.main)) [] [] F raw [])
      (terminalRankCfg (some .seedProduct) [] [] F [] (terminalRankUnary (heightLexBlockCount vertices height)))
      (steinerUnaryHistoryCountTime height raw.length) := by
  let raw := encodeSteinerUnaryPowerInput height vertices
  let output := steinerUnaryHistoryCountAnswer height vertices
  let F := terminalRankUnary factor++[false]
  let extra := terminalRankTapes [] [] F [] []
  have vacant (port : Fin 8) : extra (terminalRankCountSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalRankCountSlots terminalRankCountTag .seedProduct
    extra vacant rfl (initList TerminalRankCount raw) 0 raw (.count TerminalRankCount.main) terminalRankInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalRankCountSlots terminalRankCountTag .seedProduct
    extra vacant rfl (haltList TerminalRankCount output) 4 output .seedProduct terminalRankInitial rfl rfl (fun _ => rfl)
  have stage := steinerUnaryHistoryCountMachine_run height vertices
  have run := StackIndexEmbedding.mountedReturn_run terminalRankCountSlots terminalRankCountTag .seedProduct extra
    (base := TerminalRankCount.m) (host := terminalRankProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have source : Function.update extra (terminalRankCountSlots 0) raw = terminalRankTapes [] [] F raw [] := by
    funext i
    fin_cases i <;> rfl
  have target : Function.update extra (terminalRankCountSlots 4) output = terminalRankTapes [] [] F [] output := by
    funext i
    fin_cases i <;> rfl
  rw [source,target] at run
  exact run

private theorem terminalRankProductInput (factor block : ℕ) :
    encodeSteinerUnaryProductRequests [(factor,block)] = terminalRankUnary factor++false::(terminalRankUnary block++[false]) := by
  change (terminalRankUnary factor++false::(terminalRankUnary block++[false]))++[] = _
  exact List.append_nil _

private def terminalRankPackProduct (factor block : ℕ) :
    let F := terminalRankUnary factor++[false]
    let B := terminalRankUnary block
    TerminalRankRun (terminalRankCfg (some .seedProduct) [] [] F [] B)
      (terminalRankCfg (some (.multiply TerminalRankProduct.main)) [] [] [] (encodeSteinerUnaryProductRequests [(factor,block)]) [])
      (factor+block+4) := by
  let F := terminalRankUnary factor++[false]
  let B := terminalRankUnary block
  let blockField := B++[false]
  let initial := terminalRankTapes [] [] F [false] B
  let afterCount := terminalRankTapes [] [] F blockField []
  let beforeFactor := terminalRankTapes [] [] F (false::blockField) []
  let packed := terminalRankTapes [] [] [] (encodeSteinerUnaryProductRequests [(factor,block)]) []
  have seed : TerminalRankRun (terminalRankCfg (some .seedProduct) [] [] F [] B)
      (terminalRankCfg (some .transferCount) [] [] F [false] B) 1 := by
    apply terminalRankOne
    apply congrArg some
    apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  have move := terminalRankMoveCount.runAll (host := terminalRankProgram) rfl B initial rfl rfl
  have moved : terminalRankMoveCount.afterTapes B [] initial = afterCount := by
    funext i
    fin_cases i <;> first | rfl | exact congrArg (· ++ [false]) List.reverse_replicate
  have size : B.length = block := List.length_replicate
  rw [moved,size] at move
  have join : TerminalRankRun (terminalRankCfg (some .joinOperands) [] [] F blockField [])
      (terminalRankCfg (some .transferFactor) [] [] F (false::blockField) []) 1 := by
    apply terminalRankOne
    apply congrArg some
    apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  have factorMove := terminalRankMoveFactor.runUnary (host := terminalRankProgram) rfl true factor [false] beforeFactor rfl rfl rfl
  have ordered : terminalRankMoveFactor.afterTapes (terminalRankUnary factor) [false] beforeFactor = packed := by
    funext i
    fin_cases i <;> first
    | rfl
    | change (terminalRankUnary factor).reverse++false::blockField = encodeSteinerUnaryProductRequests [(factor,block)]
      rw [List.reverse_replicate]
      exact (terminalRankProductInput factor block).symm
  rw [ordered] at factorMove
  exact terminalRankWithin (terminalRankThen (terminalRankThen (terminalRankThen seed move) join) factorMove) (by omega)

private noncomputable def terminalRankProductRun (factor block : ℕ) :
    let raw := encodeSteinerUnaryProductRequests [(factor,block)]
    TerminalRankRun (terminalRankCfg (some (.multiply TerminalRankProduct.main)) [] [] [] raw [])
      (terminalRankCfg (some .finish) [] [] [] [] (terminalRankUnary (factor*block))) (steinerUnaryProductSteps [(factor,block)]) := by
  let raw := encodeSteinerUnaryProductRequests [(factor,block)]
  let output := encodeSteinerUnaryProductCount (steinerUnaryProductSum [(factor,block)])
  let extra := terminalRankTapes [] [] [] [] []
  have vacant (port : Fin 5) : extra (terminalRankProductSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton terminalRankProductSlots terminalRankProductTag .finish
    extra vacant rfl (initList TerminalRankProduct raw) 0 raw (.multiply TerminalRankProduct.main) terminalRankInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton terminalRankProductSlots terminalRankProductTag .finish
    extra vacant rfl (haltList TerminalRankProduct output) 4 output .finish terminalRankInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run terminalRankProductSlots terminalRankProductTag .finish extra
    (base := TerminalRankProduct.m) (host := terminalRankProgram) (fun _ => rfl) (steinerUnaryProductMachine_run [(factor,block)])
  rw [first,last] at run
  have source : Function.update extra (terminalRankProductSlots 0) raw = terminalRankTapes [] [] [] raw [] := by
    funext i
    fin_cases i <;> rfl
  have target : Function.update extra (terminalRankProductSlots 4) output = terminalRankTapes [] [] [] [] output := by
    funext i
    fin_cases i <;> rfl
  rw [source,target] at run
  have answer : output = terminalRankUnary (factor*block) := by
    change terminalRankUnary (factor*block+0) = _
    rw [Nat.add_zero]
  rw [answer] at run
  exact run

private def terminalRankFinish (output : List Bool) :
    TerminalRankRun (terminalRankCfg (some .finish) [] [] [] [] output) (terminalRankCfg none [] [] [] [] output) 1 :=
  terminalRankOne rfl

private theorem terminalRankFactor_le (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    let X := (encodeSteinerUnaryForestTerminalRank height vertices outward terminal).length
    terminalRankFactor outward vertices terminal ≤ 4*X+1 := by
  dsimp only
  rw [encodeSteinerUnaryForestTerminalRank_length]
  cases outward <;> simp only [terminalRankFactor,terminalRankScale,terminalRankShift,ite_true,Bool.false_eq_true,ite_false] <;> omega

private theorem terminalRankBlock_le (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    let X := (encodeSteinerUnaryForestTerminalRank height vertices outward terminal).length
    heightLexBlockCount vertices height ≤ (X+1)^height := by
  dsimp only
  rw [encodeSteinerUnaryForestTerminalRank_length]
  exact (heightLexBlockCount_le_pow vertices height).trans (Nat.pow_le_pow_left (by omega) height)

/-- The unary terminal rank has a polynomial output length at every fixed height. -/
theorem steinerUnaryForestTerminalRankAnswer_length_le (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    let X := (encodeSteinerUnaryForestTerminalRank height vertices outward terminal).length
    (steinerUnaryForestTerminalRankAnswer height vertices outward terminal).length ≤ (4*X+1)*(X+1)^height := by
  change (terminalRankUnary _).length ≤ _
  rw [show (terminalRankUnary (_*_)).length = _*_ from List.length_replicate]
  exact Nat.mul_le_mul (terminalRankFactor_le height vertices outward terminal) (terminalRankBlock_le height vertices outward terminal)

private theorem terminalRankCountTime_mono (height : ℕ) : Monotone (steinerUnaryHistoryCountTime height) := by
  intro a b order
  unfold steinerUnaryHistoryCountTime
  dsimp only
  gcongr

/-- The fixed-height clock includes opening the input, counting histories, and one product. -/
def steinerUnaryForestTerminalRankTime (height X : ℕ) : ℕ :=
  steinerUnaryHistoryCountTime height X+2*((4*X+1)*(X+1)^height)+3*(X+1)^height+22*X+18

/-- The native machine computes the exact rank, including the source and sink layer offsets. -/
noncomputable def steinerUnaryForestTerminalRankMachine_run (height vertices : ℕ) (outward : Bool) (terminal : ℕ) :
    let raw := encodeSteinerUnaryForestTerminalRank height vertices outward terminal
    TM2OutputsInTime steinerUnaryForestTerminalRankMachine raw (some (steinerUnaryForestTerminalRankAnswer height vertices outward terminal))
      (steinerUnaryForestTerminalRankTime height raw.length) := by
  let raw := encodeSteinerUnaryForestTerminalRank height vertices outward terminal
  let rawCount := encodeSteinerUnaryPowerInput height vertices
  let X := raw.length
  let K := terminalRankFactor outward vertices terminal
  let B := heightLexBlockCount vertices height
  let output := steinerUnaryForestTerminalRankAnswer height vertices outward terminal
  have prepare := terminalRankPrepare height vertices outward terminal
  have count := terminalRankCountRun height vertices K
  have pack := terminalRankPackProduct K B
  have multiply := terminalRankProductRun K B
  have finish := terminalRankFinish output
  have run := terminalRankThen (terminalRankThen (terminalRankThen (terminalRankThen prepare count) pack) multiply) finish
  have start : initList steinerUnaryForestTerminalRankMachine raw = terminalRankCfg (some .start) raw [] [] [] [] := by
    apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  have endState : haltList steinerUnaryForestTerminalRankMachine output = terminalRankCfg none [] [] [] [] output := by
    apply terminalRankCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  rw [← start,← endState] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have countFits : rawCount.length ≤ X := by
    dsimp only [X,raw,rawCount]
    rw [terminalRankPowerLength,encodeSteinerUnaryForestTerminalRank_length]
    omega
  have timeFits := terminalRankCountTime_mono height countFits
  have factorFits : K ≤ 4*X+1 := terminalRankFactor_le height vertices outward terminal
  have blockFits : B ≤ (X+1)^height := terminalRankBlock_le height vertices outward terminal
  have productFits := Nat.mul_le_mul factorFits blockFits
  have productTime : steinerUnaryProductSteps [(K,B)] = 2*(K*B)+4*K+2*B+5 := by
    simp only [steinerUnaryProductSteps,steinerUnaryProductPairSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  change X+rawCount.length+2+steinerUnaryHistoryCountTime height rawCount.length+
    (K+B+4)+steinerUnaryProductSteps [(K,B)]+1 ≤ steinerUnaryForestTerminalRankTime height X
  rw [productTime]
  unfold steinerUnaryForestTerminalRankTime
  omega

/-- Uniform native polynomial time for terminal ranks at fixed forest height. -/
noncomputable def steinerUnaryForestTerminalRankMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : ℕ × Bool × ℕ => encodeSteinerUnaryForestTerminalRank height input.1 input.2.1 input.2.2)
      id (fun input => steinerUnaryForestTerminalRankAnswer height input.1 input.2.1 input.2.2) where
  tm := steinerUnaryForestTerminalRankMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let B := (X+Polynomial.C 1)^height
    (steinerUnaryHistoryCountMachine_polytime height).time+Polynomial.C 2*((Polynomial.C 4*X+Polynomial.C 1)*B)+
      Polynomial.C 3*B+Polynomial.C 22*X+Polynomial.C 18
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime_eval,steinerUnaryForestTerminalRankTime] using
        steinerUnaryForestTerminalRankMachine_run height input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
