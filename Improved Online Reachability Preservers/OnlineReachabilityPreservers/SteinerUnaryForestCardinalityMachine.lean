import OnlineReachabilityPreservers.SteinerBinaryForestLabelsWork
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryArcEnumerationMachine
import OnlineReachabilityPreservers.SteinerUnaryPowerMachine

/-! Count the original vertices of the typed height forest with its two terminal layers. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CardinalitySymbol := Option Bool
private def cardinalityTally : CardinalitySymbol := some true
private def cardinalityEnd : CardinalitySymbol := some false
private def cardinalityUnary (value : ℕ) : List CardinalitySymbol := List.replicate value cardinalityTally

/-- Supply the unary height and original graph vertex count. -/
def encodeSteinerUnaryForestCardinality (height vertices : ℕ) : List (Option Bool) :=
  (encodeSteinerUnaryPowerInput height vertices).map some

/-- The size of the typed forest and terminal layers, in the exact ordered-pair enumerator format. -/
def steinerUnaryForestCardinalityAnswer (height vertices : ℕ) : List (Option Bool) :=
  encodeSteinerUnaryArcEnumerationInput (steinerForestNetworkSize vertices height)

private abbrev CardinalityCount := steinerUnaryHistoryCountMachine
private abbrev CardinalityMultiply := steinerUnaryProductMachine
private instance : Fintype CardinalityCount.Λ := CardinalityCount.ΛFin
private instance : Fintype CardinalityCount.σ := CardinalityCount.σFin
private instance : Fintype CardinalityMultiply.Λ := CardinalityMultiply.ΛFin
private instance : Fintype CardinalityMultiply.σ := CardinalityMultiply.σFin

private inductive CardinalityLabel where
  | start | height | vertices | restore | count (state : CardinalityCount.Λ)
  | prepend | blocks | multiply (state : CardinalityMultiply.Λ) | finish
  deriving Fintype

private abbrev CardinalityRegister := Option CardinalitySymbol × CardinalityCount.σ × CardinalityMultiply.σ
private abbrev CardinalityTapes := Fin 11 → List CardinalitySymbol
private abbrev CardinalityCode := StackMachineTag.Program (Fin 11) CardinalitySymbol CardinalityLabel CardinalityRegister

private def cardinalityRecord (value : Option CardinalitySymbol) : CardinalityRegister :=
  (value,CardinalityCount.initialState,CardinalityMultiply.initialState)
private def cardinalityInitial : CardinalityRegister := cardinalityRecord none
private def cardinalityGoto (state : CardinalityLabel) : CardinalityCode :=
  load (fun _ => cardinalityInitial) (goto fun _ => state)

private def cardinalityCountSlots : Fin 8 ↪ Fin 11 where
  toFun port := port.castLE (by decide)
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) h)

private def cardinalityProductSlots : Fin 5 ↪ Fin 11 where
  toFun := ![10,1,2,3,4]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def cardinalityCountTag :
    StackMachineTag Bool CardinalitySymbol CardinalityCount.Λ CardinalityLabel
      CardinalityCount.σ CardinalityRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .count
  writeRegister register := (none,register,CardinalityMultiply.initialState)
  readRegister := fun r => r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def cardinalityProductTag :
    StackMachineTag Bool CardinalitySymbol CardinalityMultiply.Λ CardinalityLabel
      CardinalityMultiply.σ CardinalityRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .multiply
  writeRegister register := (none,CardinalityCount.initialState,register)
  readRegister := fun r => r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private inductive CardinalityMove where
  | height | restore | blocks

private def cardinalitySource : CardinalityMove → Fin 11
  | .height => 8
  | .restore => 9
  | .blocks => 4

private def cardinalityDest : CardinalityMove → Fin 11
  | .height => 9
  | .restore => 0
  | .blocks => 10

private def cardinalityFrom : CardinalityMove → CardinalityLabel
  | .height => .height
  | .restore => .restore
  | .blocks => .blocks

private def cardinalityAfter : CardinalityMove → CardinalityLabel
  | .height => .vertices
  | .restore => .count CardinalityCount.main
  | .blocks => .multiply CardinalityMultiply.main

private def cardinalityMove (phase : CardinalityMove) :
    StackPrefixMove (Fin 11) CardinalitySymbol CardinalityLabel CardinalityRegister where
  source := cardinalitySource phase
  destination := cardinalityDest phase
  apart := by cases phase <;> decide
  delimiter := match phase with | .height => some cardinalityEnd | _ => none
  insert := match phase with | .height => [cardinalityEnd] | _ => []
  again := cardinalityFrom phase
  after := some (cardinalityAfter phase)
  initial := cardinalityInitial
  record := cardinalityRecord
  read := Prod.fst
  read_record _ := rfl

private def cardinalityPushSix (code : CardinalityCode) : CardinalityCode :=
  push 10 (fun _ => cardinalityTally) <| push 10 (fun _ => cardinalityTally) <|
    push 10 (fun _ => cardinalityTally) <| push 10 (fun _ => cardinalityTally) <|
      push 10 (fun _ => cardinalityTally) <| push 10 (fun _ => cardinalityTally) code

private def cardinalityProgram : CardinalityLabel → CardinalityCode
  | .start => push 10 (fun _ => cardinalityEnd) (cardinalityGoto .height)
  | .height => (cardinalityMove .height).code
  | .vertices => pop 8 (fun _ => cardinalityRecord) <| branch (fun r => r.1.isSome)
      (push 9 (fun _ => cardinalityTally) (cardinalityPushSix (cardinalityGoto .vertices))) (cardinalityGoto .restore)
  | .restore => (cardinalityMove .restore).code
  | .count state => StackIndexEmbedding.statement cardinalityCountSlots
      (cardinalityCountTag.returningStatement .prepend (CardinalityCount.m state))
  | .prepend => push 10 (fun _ => cardinalityEnd) (cardinalityGoto .blocks)
  | .blocks => (cardinalityMove .blocks).code
  | .multiply state => StackIndexEmbedding.statement cardinalityProductSlots
      (cardinalityProductTag.returningStatement .finish (CardinalityMultiply.m state))
  | .finish => load (fun _ => cardinalityInitial) halt

/-- Count all possible histories and multiply by the exact root, side and layer factors. -/
abbrev steinerUnaryForestCardinalityMachine : FinTM2 where
  K := Fin 11
  k₀ := 8
  k₁ := 4
  Γ _ := CardinalitySymbol
  Λ := CardinalityLabel
  σ := CardinalityRegister
  m := cardinalityProgram
  main := .start
  initialState := cardinalityInitial

private def cardinalityTapes (counter blocks raw reversed factors : List CardinalitySymbol) : CardinalityTapes :=
  ![counter,[],[],[],blocks,[],[],[],raw,reversed,factors]

private def cardinalityCfg (state : Option CardinalityLabel) (counter blocks raw reversed factors : List CardinalitySymbol) :
    steinerUnaryForestCardinalityMachine.Cfg :=
  ⟨state,cardinalityInitial,cardinalityTapes counter blocks raw reversed factors⟩

private abbrev CardinalityRun (a b : steinerUnaryForestCardinalityMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestCardinalityMachine.step a (some b) clock

private def cardinalityOne {a b : steinerUnaryForestCardinalityMachine.Cfg}
    (step : steinerUnaryForestCardinalityMachine.step a = some b) : CardinalityRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def cardinalityThen {a b c : steinerUnaryForestCardinalityMachine.Cfg} {x y : ℕ}
    (first : CardinalityRun a b x) (next : CardinalityRun b c y) : CardinalityRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def cardinalityWithin {a b : steinerUnaryForestCardinalityMachine.Cfg} {x y : ℕ}
    (run : CardinalityRun a b x) (fits : x ≤ y) : CardinalityRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem cardinalityCfg_ext {a b : steinerUnaryForestCardinalityMachine.Cfg}
    (state : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private theorem cardinalityMoveCode (phase : CardinalityMove) :
    cardinalityProgram (cardinalityMove phase).again = (cardinalityMove phase).code := by
  cases phase <;> rfl

private theorem cardinalityStartStep (word : List CardinalitySymbol) :
    steinerUnaryForestCardinalityMachine.step (cardinalityCfg (some .start) [] [] word [] []) =
      some (cardinalityCfg (some .height) [] [] word [] [cardinalityEnd]) := by
  apply congrArg some
  apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem cardinalityVertexStep (word reversed factors : List CardinalitySymbol) :
    steinerUnaryForestCardinalityMachine.step
      (cardinalityCfg (some .vertices) [] [] (cardinalityTally::word) reversed factors) =
      some (cardinalityCfg (some .vertices) [] [] word (cardinalityTally::reversed) (cardinalityUnary 6++factors)) := by
  apply congrArg some
  apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem cardinalityVerticesDone (reversed factors : List CardinalitySymbol) :
    steinerUnaryForestCardinalityMachine.step (cardinalityCfg (some .vertices) [] [] [] reversed factors) =
      some (cardinalityCfg (some .restore) [] [] [] reversed factors) := by
  apply congrArg some
  apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private def cardinalityReadVertices (vertices : ℕ) (reversed factors : List CardinalitySymbol) :
    CardinalityRun (cardinalityCfg (some .vertices) [] [] (cardinalityUnary vertices) reversed factors)
      (cardinalityCfg (some .restore) [] [] [] (cardinalityUnary vertices++reversed)
        (cardinalityUnary (6*vertices)++factors)) (vertices+1) := by
  induction vertices generalizing reversed factors with
  | zero => exact cardinalityOne (cardinalityVerticesDone reversed factors)
  | succ vertices ih =>
    have step := cardinalityOne (cardinalityVertexStep (cardinalityUnary vertices) reversed factors)
    have next := ih (cardinalityTally::reversed) (cardinalityUnary 6++factors)
    have newWord : cardinalityUnary vertices++cardinalityTally::reversed = cardinalityUnary (vertices+1)++reversed := by
      unfold cardinalityUnary
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    have newFactor : cardinalityUnary (6*vertices)++(cardinalityUnary 6++factors) =
        cardinalityUnary (6*(vertices+1))++factors := by
      rw [Nat.mul_succ,← List.append_assoc,cardinalityUnary,cardinalityUnary,← List.replicate_add]
      rfl
    change CardinalityRun _ (cardinalityCfg (some .restore) [] [] []
      (cardinalityUnary vertices++cardinalityTally::reversed) (cardinalityUnary (6*vertices)++(cardinalityUnary 6++factors))) _ at next
    rw [newWord,newFactor] at next
    exact cardinalityWithin (cardinalityThen step next) (by omega)

private theorem cardinalityInputWord (height vertices : ℕ) :
    encodeSteinerUnaryForestCardinality height vertices =
      cardinalityUnary height++cardinalityEnd::cardinalityUnary vertices := by
  change (List.replicate height true++false::List.replicate vertices true).map some = _
  simp only [cardinalityUnary,cardinalityEnd,cardinalityTally,List.map_append,List.map_cons,List.map_replicate]

private theorem cardinalityInputLength (height vertices : ℕ) :
    (encodeSteinerUnaryForestCardinality height vertices).length = height+vertices+1 := by
  rw [cardinalityInputWord]
  simp only [cardinalityUnary,List.length_append,List.length_cons,List.length_replicate]
  omega

private def cardinalityPrepare (height vertices : ℕ) :
    let word := encodeSteinerUnaryForestCardinality height vertices
    CardinalityRun (cardinalityCfg (some .start) [] [] word [] [])
      (cardinalityCfg (some (.count CardinalityCount.main)) word [] [] [] (cardinalityUnary (6*vertices)++[cardinalityEnd]))
      (2*word.length+3) := by
  let word := encodeSteinerUnaryForestCardinality height vertices
  let H := cardinalityUnary height
  let N := cardinalityUnary vertices
  let F := cardinalityUnary (6*vertices)++[cardinalityEnd]
  let E := cardinalityEnd
  let start := cardinalityTapes [] [] word [] [E]
  let heightRead := cardinalityTapes [] [] N (E::H) [E]
  let countRead := cardinalityTapes [] [] [] (N++E::H) F
  let restored := cardinalityTapes word [] [] [] F
  let phase := cardinalityMove .height
  have first := cardinalityOne (cardinalityStartStep word)
  have shape : word = H++E::N := cardinalityInputWord height vertices
  have read := phase.runUnary (host := cardinalityProgram) rfl cardinalityTally height (E::N) start
    (by change word = _; exact shape) rfl rfl
  have correct : phase.afterTapes (List.replicate height cardinalityTally) (E::N) start = heightRead := by
    funext i
    fin_cases i <;> first
    | rfl
    | exact congrArg (List.cons E) ((List.append_nil _).trans List.reverse_replicate)
  rw [correct] at read
  have verticesRead := cardinalityReadVertices vertices (E::H) [E]
  let move := cardinalityMove .restore
  have restore := move.runAll (host := cardinalityProgram) rfl (N++E::H) countRead rfl rfl
  have reversed : (N++E::H).reverse = word := by
    rw [shape]
    simp only [N,H,cardinalityUnary,List.reverse_append,List.reverse_cons,List.reverse_replicate,
      List.append_assoc,List.singleton_append]
  have reset : move.afterTapes (N++E::H) [] countRead = restored := by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans reversed
  have size : (N++E::H).length = word.length := by rw [← reversed,List.length_reverse]
  rw [reset,size] at restore
  have all := cardinalityThen (cardinalityThen (cardinalityThen first read) verticesRead) restore
  have length := cardinalityInputLength height vertices
  change word.length = height+vertices+1 at length
  apply cardinalityWithin all
  change 1+(height+1)+(vertices+1)+(word.length+1) ≤ 2*word.length+3
  omega

private noncomputable def cardinalityCountRun (height vertices : ℕ) :
    let word := encodeSteinerUnaryForestCardinality height vertices
    let block := heightLexBlockCount vertices height
    let factors := cardinalityUnary (6*vertices)++[cardinalityEnd]
    CardinalityRun (cardinalityCfg (some (.count CardinalityCount.main)) word [] [] [] factors)
      (cardinalityCfg (some .prepend) [] (cardinalityUnary block) [] [] factors)
      (steinerUnaryHistoryCountTime height word.length) := by
  let raw := encodeSteinerUnaryPowerInput height vertices
  let output := steinerUnaryHistoryCountAnswer height vertices
  let factors := cardinalityUnary (6*vertices)++[cardinalityEnd]
  let extra := cardinalityTapes [] [] [] [] factors
  have vacant (port : Fin 8) : extra (cardinalityCountSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton cardinalityCountSlots cardinalityCountTag .prepend
    extra vacant (initList CardinalityCount raw) 0 raw (.count CardinalityCount.main) cardinalityInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton cardinalityCountSlots cardinalityCountTag .prepend
    extra vacant (haltList CardinalityCount output) 4 output .prepend cardinalityInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime CardinalityCount raw (some output) (steinerUnaryHistoryCountTime height raw.length) :=
    steinerUnaryHistoryCountMachine_run height vertices
  have run := StackIndexEmbedding.mountedReturn_run cardinalityCountSlots cardinalityCountTag .prepend extra
    (base := CardinalityCount.m) (host := cardinalityProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have product : output.map some = cardinalityUnary (heightLexBlockCount vertices height) := by
    change (List.replicate (heightLexBlockCount vertices height) true).map some = _
    simp only [List.map_replicate,cardinalityUnary,cardinalityTally]
  have start : Function.update extra (cardinalityCountSlots 0) (raw.map cardinalityCountTag.writeSymbol) =
      cardinalityTapes (encodeSteinerUnaryForestCardinality height vertices) [] [] [] factors := by
    funext i
    fin_cases i <;> rfl
  have done : Function.update extra (cardinalityCountSlots 4) (output.map cardinalityCountTag.writeSymbol) =
      cardinalityTapes [] (cardinalityUnary (heightLexBlockCount vertices height)) [] [] factors := by
    change Function.update extra (cardinalityCountSlots 4) (output.map some) = _
    rw [product]
    funext i
    fin_cases i <;> rfl
  rw [start,done] at run
  have size : raw.length = (encodeSteinerUnaryForestCardinality height vertices).length := (List.length_map _).symm
  rw [size] at run
  exact run

private def cardinalityProductInput (block vertices : ℕ) : List Bool :=
  encodeSteinerUnaryProductRequests [(block,6*vertices)]

private theorem cardinalityProductInputWord (block vertices : ℕ) :
    (cardinalityProductInput block vertices).map some =
      cardinalityUnary block++cardinalityEnd::(cardinalityUnary (6*vertices)++[cardinalityEnd]) := by
  change ((List.replicate block true++false::(List.replicate (6*vertices) true++[false]))++[]).map some = _
  simp only [List.append_nil,List.map_append,List.map_cons,List.map_replicate,List.map_nil,cardinalityUnary,cardinalityTally,
    cardinalityEnd]

private def cardinalityProductPrepare (block vertices : ℕ) :
    let factors := cardinalityUnary (6*vertices)++[cardinalityEnd]
    CardinalityRun (cardinalityCfg (some .prepend) [] (cardinalityUnary block) [] [] factors)
      (cardinalityCfg (some (.multiply CardinalityMultiply.main)) [] [] [] [] ((cardinalityProductInput block vertices).map some))
      (block+2) := by
  let U := cardinalityUnary block
  let factors := cardinalityUnary (6*vertices)++[cardinalityEnd]
  let ready := cardinalityEnd::factors
  have initialStep : steinerUnaryForestCardinalityMachine.step (cardinalityCfg (some .prepend) [] U [] [] factors) =
      some (cardinalityCfg (some .blocks) [] U [] [] ready) := by
    apply congrArg some
    apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)
  let first := cardinalityTapes [] U [] [] ready
  let last := cardinalityTapes [] [] [] [] ((cardinalityProductInput block vertices).map some)
  let part := cardinalityMove .blocks
  have move := part.runAll (host := cardinalityProgram) rfl U first rfl rfl
  have arranged : part.afterTapes U [] first = last := by
    funext slot
    fin_cases slot <;> first
    | rfl
    | change U.reverse++ready = _
      rw [show U.reverse = U from List.reverse_replicate]
      exact (cardinalityProductInputWord block vertices).symm
  have size : U.length = block := List.length_replicate
  rw [arranged,size] at move
  exact cardinalityWithin (cardinalityThen (cardinalityOne initialStep) move) (by omega)

private noncomputable def cardinalityMultiplyRun (height vertices : ℕ) :
    let block := heightLexBlockCount vertices height
    CardinalityRun
      (cardinalityCfg (some (.multiply CardinalityMultiply.main)) [] [] [] [] ((cardinalityProductInput block vertices).map some))
      (cardinalityCfg (some .finish) [] (steinerUnaryForestCardinalityAnswer height vertices) [] [] [])
      (steinerUnaryProductSteps [(block,6*vertices)]) := by
  let block := heightLexBlockCount vertices height
  let raw := cardinalityProductInput block vertices
  let output := encodeSteinerUnaryProductCount (steinerUnaryProductSum [(block,6*vertices)])
  let empty : CardinalityTapes := fun _ => []
  have vacant (port : Fin 5) : empty (cardinalityProductSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton cardinalityProductSlots cardinalityProductTag .finish
    empty vacant (initList CardinalityMultiply raw) 0 raw (.multiply CardinalityMultiply.main) cardinalityInitial
    rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton cardinalityProductSlots cardinalityProductTag .finish
    empty vacant (haltList CardinalityMultiply output) 4 output .finish cardinalityInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime CardinalityMultiply raw (some output) (steinerUnaryProductSteps [(block,6*vertices)]) :=
    steinerUnaryProductMachine_run [(block,6*vertices)]
  have run := StackIndexEmbedding.mountedReturn_run cardinalityProductSlots cardinalityProductTag .finish empty
    (base := CardinalityMultiply.m) (host := cardinalityProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have factor : steinerUnaryProductSum [(block,6*vertices)] = steinerForestNetworkSize vertices height := by
    change block*(6*vertices)+0 = 3*(vertices*(2*block))
    ring
  have answer : output.map some = steinerUnaryForestCardinalityAnswer height vertices := by
    change (List.replicate (steinerUnaryProductSum [(block,6*vertices)]) true).map some = _
    rw [List.map_replicate,factor]
    rfl
  have start : Function.update empty (cardinalityProductSlots 0) (raw.map cardinalityProductTag.writeSymbol) =
      cardinalityTapes [] [] [] [] (raw.map some) := by
    funext i
    fin_cases i <;> rfl
  have done : Function.update empty (cardinalityProductSlots 4) (output.map cardinalityProductTag.writeSymbol) =
      cardinalityTapes [] (steinerUnaryForestCardinalityAnswer height vertices) [] [] [] := by
    change Function.update empty (cardinalityProductSlots 4) (output.map some) = _
    rw [answer]
    funext i
    fin_cases i <;> rfl
  rw [start,done] at run
  exact run

private def cardinalityFinish (answer : List CardinalitySymbol) :
    CardinalityRun (cardinalityCfg (some .finish) [] answer [] [] []) (cardinalityCfg none [] answer [] [] []) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem cardinalityInit (word : List CardinalitySymbol) :
    initList steinerUnaryForestCardinalityMachine word = cardinalityCfg (some .start) [] [] word [] [] := by
  apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem cardinalityDone (answer : List CardinalitySymbol) :
    haltList steinerUnaryForestCardinalityMachine answer = cardinalityCfg none [] answer [] [] [] := by
  apply cardinalityCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

/-- The exact forest cap is polynomial in the original graph size at a fixed height. -/
theorem steinerUnaryForestCardinalityAnswer_length_le (height vertices : ℕ) :
    let X := (encodeSteinerUnaryForestCardinality height vertices).length
    (steinerUnaryForestCardinalityAnswer height vertices).length ≤ 6*X*(X+1)^height := by
  let X := (encodeSteinerUnaryForestCardinality height vertices).length
  have size : X = height+vertices+1 := cardinalityInputLength height vertices
  have vertexBound : vertices ≤ X := by omega
  have historyBound := Nat.pow_le_pow_left (Nat.add_le_add_right vertexBound 1) height
  change (List.replicate (steinerForestNetworkSize vertices height) (some true)).length ≤ 6*X*(X+1)^height
  rw [List.length_replicate]
  exact (steinerForestNetworkSize_le vertices height).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 vertexBound) historyBound)

/-- The native clock combines the history count and the exact unary size product. -/
def steinerUnaryForestCardinalityTime (height X : ℕ) : ℕ :=
  steinerUnaryHistoryCountTime height X+(12*X+5)*(X+1)^height+14*X+11

private theorem cardinalityProductTime (block vertices : ℕ) :
    steinerUnaryProductSteps [(block,6*vertices)] = 12*(block*vertices)+4*block+12*vertices+5 := by
  simp only [steinerUnaryProductSteps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    steinerUnaryProductPairSteps]
  ring

/-- From the original count and height, compute the exact unary cap for the ordered-pair enumeration. -/
noncomputable def steinerUnaryForestCardinalityMachine_run (height vertices : ℕ) :
    let word := encodeSteinerUnaryForestCardinality height vertices
    TM2OutputsInTime steinerUnaryForestCardinalityMachine word (some (steinerUnaryForestCardinalityAnswer height vertices))
      (steinerUnaryForestCardinalityTime height word.length) := by
  let word := encodeSteinerUnaryForestCardinality height vertices
  let X := word.length
  let block := heightLexBlockCount vertices height
  let bound := (X+1)^height
  have size : X = height+vertices+1 := cardinalityInputLength height vertices
  have fits : vertices ≤ X := by omega
  have histories : block ≤ bound :=
    (heightLexBlockCount_le_pow vertices height).trans (Nat.pow_le_pow_left (Nat.add_le_add_right fits 1) height)
  have mulBound : block*vertices ≤ X*bound := (Nat.mul_le_mul histories fits).trans_eq (Nat.mul_comm _ _)
  have expanded : (12*X+5)*bound = 12*(X*bound)+5*bound := by ring
  have initial := cardinalityPrepare height vertices
  have count := cardinalityCountRun height vertices
  have frame := cardinalityProductPrepare block vertices
  have multiply := cardinalityMultiplyRun height vertices
  have finish := cardinalityFinish (steinerUnaryForestCardinalityAnswer height vertices)
  have run := cardinalityThen (cardinalityThen (cardinalityThen (cardinalityThen initial count) frame) multiply) finish
  change CardinalityRun (initList _ word) (haltList _ _) (steinerUnaryForestCardinalityTime height X)
  rw [cardinalityInit,cardinalityDone]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*X+3+steinerUnaryHistoryCountTime height X+(block+2)+
    steinerUnaryProductSteps [(block,6*vertices)]+1 ≤ steinerUnaryForestCardinalityTime height X
  rw [cardinalityProductTime]
  unfold steinerUnaryForestCardinalityTime
  change _ ≤ steinerUnaryHistoryCountTime height X+(12*X+5)*bound+14*X+11
  rw [expanded]
  omega

/-- The original forest size has a uniform native polynomial at every fixed height. -/
noncomputable def steinerUnaryForestCardinalityMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestCardinality height) id (steinerUnaryForestCardinalityAnswer height) where
  tm := steinerUnaryForestCardinalityMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    (steinerUnaryHistoryCountMachine_polytime height).time+
      (Polynomial.C 12*X+Polynomial.C 5)*(X+Polynomial.C 1)^height+Polynomial.C 14*X+Polynomial.C 11
  outputsFun vertices := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime_eval,steinerUnaryForestCardinalityTime]
      using steinerUnaryForestCardinalityMachine_run height vertices

end OnlineReachabilityPreservers
