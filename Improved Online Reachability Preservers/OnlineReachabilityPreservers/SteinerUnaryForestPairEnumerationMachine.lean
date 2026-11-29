import OnlineReachabilityPreservers.SteinerUnaryForestCardinalityMachine

/-! Enumerate every ordered canonical forest pair from the original vertex count and height. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The exact indexed pair order used by the weighted forest input tables. -/
def steinerUnaryForestPairEnumerationAnswer (height vertices : ℕ) : List (Option Bool) :=
  steinerUnaryArcEnumerationAnswer (steinerForestNetworkSize vertices height)

private abbrev PairEnumCount := steinerUnaryForestCardinalityMachine
private abbrev PairEnumList := steinerUnaryArcEnumerationMachine
private abbrev PairEnumSymbol := Option Bool
private instance : Fintype PairEnumCount.Λ := PairEnumCount.ΛFin
private instance : Fintype PairEnumCount.σ := PairEnumCount.σFin
private instance : Fintype PairEnumList.Λ := PairEnumList.ΛFin
private instance : Fintype PairEnumList.σ := PairEnumList.σFin

private inductive PairEnumLabel where
  | count (state : PairEnumCount.Λ) | list (state : PairEnumList.Λ) | finish
  deriving Fintype

private abbrev PairEnumRegister := PairEnumCount.σ × PairEnumList.σ
private abbrev PairEnumTapes := Fin 11 → List PairEnumSymbol
private abbrev PairEnumCode := StackMachineTag.Program (Fin 11) PairEnumSymbol PairEnumLabel PairEnumRegister

private def pairEnumInitial : PairEnumRegister := (PairEnumCount.initialState,PairEnumList.initialState)
private def pairEnumCountSlots : Fin 11 ↪ Fin 11 := (Equiv.refl (Fin 11)).toEmbedding
private def pairEnumListSlots : Fin 5 ↪ Fin 11 where
  toFun := ![4,1,2,3,0]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def pairEnumCountTag :
    StackMachineTag PairEnumSymbol PairEnumSymbol PairEnumCount.Λ PairEnumLabel PairEnumCount.σ PairEnumRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .count
  writeRegister r := (r,PairEnumList.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pairEnumListTag :
    StackMachineTag PairEnumSymbol PairEnumSymbol PairEnumList.Λ PairEnumLabel PairEnumList.σ PairEnumRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .list
  writeRegister r := (PairEnumCount.initialState,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def pairEnumProgram : PairEnumLabel → PairEnumCode
  | .count state => StackIndexEmbedding.statement pairEnumCountSlots
      (pairEnumCountTag.returningStatement (.list PairEnumList.main) (PairEnumCount.m state))
  | .list state => StackIndexEmbedding.statement pairEnumListSlots
      (pairEnumListTag.returningStatement .finish (PairEnumList.m state))
  | .finish => load (fun _ => pairEnumInitial) halt

/-- The unary forest cap passes directly to the native ordered-pair enumerator. -/
abbrev steinerUnaryForestPairEnumerationMachine : FinTM2 where
  K := Fin 11
  k₀ := 8
  k₁ := 4
  Γ _ := PairEnumSymbol
  Λ := PairEnumLabel
  σ := PairEnumRegister
  m := pairEnumProgram
  main := .count PairEnumCount.main
  initialState := pairEnumInitial

private def pairEnumEmpty : PairEnumTapes := fun _ => []
private def pairEnumCfg (state : Option PairEnumLabel) (port : Fin 11) (word : List PairEnumSymbol) :
    steinerUnaryForestPairEnumerationMachine.Cfg :=
  ⟨state,pairEnumInitial,Function.update pairEnumEmpty port word⟩

private abbrev PairEnumRun (a b : steinerUnaryForestPairEnumerationMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestPairEnumerationMachine.step a (some b) clock

private def pairEnumThen {a b c : steinerUnaryForestPairEnumerationMachine.Cfg} {x y : ℕ}
    (first : PairEnumRun a b x) (next : PairEnumRun b c y) : PairEnumRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem pairEnumInit (word : List PairEnumSymbol) :
    initList steinerUnaryForestPairEnumerationMachine word = pairEnumCfg (some (.count PairEnumCount.main)) 8 word := by
  apply congrArg (fun tapes : PairEnumTapes =>
    (⟨some (.count PairEnumCount.main),pairEnumInitial,tapes⟩ : steinerUnaryForestPairEnumerationMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private theorem pairEnumDone (word : List PairEnumSymbol) :
    haltList steinerUnaryForestPairEnumerationMachine word = pairEnumCfg none 4 word := by
  apply congrArg (fun tapes : PairEnumTapes => (⟨none,pairEnumInitial,tapes⟩ : steinerUnaryForestPairEnumerationMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private noncomputable def pairEnumCountRun (height vertices : ℕ) :
    let word := encodeSteinerUnaryForestCardinality height vertices
    let output := steinerUnaryForestCardinalityAnswer height vertices
    PairEnumRun (pairEnumCfg (some (.count PairEnumCount.main)) 8 word)
      (pairEnumCfg (some (.list PairEnumList.main)) 4 output)
      (steinerUnaryForestCardinalityTime height word.length) := by
  let word := encodeSteinerUnaryForestCardinality height vertices
  let output := steinerUnaryForestCardinalityAnswer height vertices
  let returnTo := PairEnumLabel.list PairEnumList.main
  have vacant (port : Fin 11) : pairEnumEmpty (pairEnumCountSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton pairEnumCountSlots pairEnumCountTag returnTo pairEnumEmpty
    vacant rfl (initList PairEnumCount word) 8 word (.count PairEnumCount.main) pairEnumInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton pairEnumCountSlots pairEnumCountTag returnTo pairEnumEmpty
    vacant rfl (haltList PairEnumCount output) 4 output returnTo pairEnumInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run pairEnumCountSlots pairEnumCountTag returnTo pairEnumEmpty
    (base := PairEnumCount.m) (host := pairEnumProgram) (fun _ => rfl)
    (steinerUnaryForestCardinalityMachine_run height vertices)
  rw [first,last] at run
  exact run

private noncomputable def pairEnumListRun (height vertices : ℕ) :
    let size := steinerForestNetworkSize vertices height
    let input := steinerUnaryForestCardinalityAnswer height vertices
    let output := steinerUnaryForestPairEnumerationAnswer height vertices
    PairEnumRun (pairEnumCfg (some (.list PairEnumList.main)) 4 input)
      (pairEnumCfg (some .finish) 4 output) (2*size^3+5*size^2+6*size+3) := by
  let size := steinerForestNetworkSize vertices height
  let input := steinerUnaryForestCardinalityAnswer height vertices
  let output := steinerUnaryForestPairEnumerationAnswer height vertices
  have vacant (port : Fin 5) : pairEnumEmpty (pairEnumListSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton pairEnumListSlots pairEnumListTag .finish pairEnumEmpty
    vacant rfl (initList PairEnumList input) 0 input (.list PairEnumList.main) pairEnumInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton pairEnumListSlots pairEnumListTag .finish pairEnumEmpty
    vacant rfl (haltList PairEnumList output) 0 output .finish pairEnumInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime PairEnumList input (some output) (2*size^3+5*size^2+6*size+3) :=
    steinerUnaryArcEnumerationMachine_run size
  have run := StackIndexEmbedding.mountedReturn_run pairEnumListSlots pairEnumListTag .finish pairEnumEmpty
    (base := PairEnumList.m) (host := pairEnumProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private def pairEnumFinish (output : List PairEnumSymbol) :
    PairEnumRun (pairEnumCfg (some .finish) 4 output) (pairEnumCfg none 4 output) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem pairEnumCap_le (height vertices : ℕ) :
    let X := (encodeSteinerUnaryForestCardinality height vertices).length
    steinerForestNetworkSize vertices height ≤ 6*X*(X+1)^height := by
  have size := steinerUnaryForestCardinalityAnswer_length_le height vertices
  unfold steinerUnaryForestCardinalityAnswer encodeSteinerUnaryArcEnumerationInput at size
  simpa only [List.length_replicate] using size

/-- The word contains exactly the two unary endpoint fields of every canonical pair. -/
theorem steinerUnaryForestPairEnumerationAnswer_length (height vertices : ℕ) :
    let N := steinerForestNetworkSize vertices height
    (steinerUnaryForestPairEnumerationAnswer height vertices).length = N^3+N^2 :=
  steinerUnaryArcEnumerationAnswer_length (steinerForestNetworkSize vertices height)

/-- The emitted pair rows have polynomial size in the original input at fixed height. -/
theorem steinerUnaryForestPairEnumerationAnswer_length_le (height vertices : ℕ) :
    let X := (encodeSteinerUnaryForestCardinality height vertices).length
    let N := 6*X*(X+1)^height
    (steinerUnaryForestPairEnumerationAnswer height vertices).length ≤ N^3+N^2 := by
  have size := pairEnumCap_le height vertices
  rw [steinerUnaryForestPairEnumerationAnswer_length]
  gcongr

/-- Count canonical vertices and run the native ordered-pair enumeration at that cap. -/
def steinerUnaryForestPairEnumerationTime (height X : ℕ) : ℕ :=
  let N := 6*X*(X+1)^height
  steinerUnaryForestCardinalityTime height X+2*N^3+5*N^2+6*N+4

/-- The native run emits all ordered canonical pairs in the original forest order. -/
noncomputable def steinerUnaryForestPairEnumerationMachine_run (height vertices : ℕ) :
    let input := encodeSteinerUnaryForestCardinality height vertices
    TM2OutputsInTime steinerUnaryForestPairEnumerationMachine input
      (some (steinerUnaryForestPairEnumerationAnswer height vertices))
      (steinerUnaryForestPairEnumerationTime height input.length) := by
  let X := (encodeSteinerUnaryForestCardinality height vertices).length
  let N := 6*X*(X+1)^height
  let actual := steinerForestNetworkSize vertices height
  have cap : actual ≤ N := pairEnumCap_le height vertices
  have square := Nat.pow_le_pow_left cap 2
  have cube := Nat.pow_le_pow_left cap 3
  have count := pairEnumCountRun height vertices
  have rows := pairEnumListRun height vertices
  have finish := pairEnumFinish (steinerUnaryForestPairEnumerationAnswer height vertices)
  have run := pairEnumThen (pairEnumThen count rows) finish
  change PairEnumRun (initList _ _) (haltList _ _) _
  rw [pairEnumInit,pairEnumDone]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change steinerUnaryForestCardinalityTime height X+(2*actual^3+5*actual^2+6*actual+3)+1 ≤
    steinerUnaryForestCardinalityTime height X+2*N^3+5*N^2+6*N+4
  omega

private theorem pairEnumCountTime_eval (height X : ℕ) :
    (steinerUnaryForestCardinalityMachine_polytime height).time.eval X = steinerUnaryForestCardinalityTime height X := by
  simp only [steinerUnaryForestCardinalityMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryHistoryCountTime_eval,steinerUnaryForestCardinalityTime]

/-- A uniform polynomial at every fixed height includes all emitted unary pairs. -/
noncomputable def steinerUnaryForestPairEnumerationMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (encodeSteinerUnaryForestCardinality height) id (steinerUnaryForestPairEnumerationAnswer height) where
  tm := steinerUnaryForestPairEnumerationMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let N := Polynomial.C 6*X*(X+Polynomial.C 1)^height
    (steinerUnaryForestCardinalityMachine_polytime height).time+
      Polynomial.C 2*N^3+Polynomial.C 5*N^2+Polynomial.C 6*N+Polynomial.C 4
  outputsFun vertices := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,pairEnumCountTime_eval,steinerUnaryForestPairEnumerationTime]
      using steinerUnaryForestPairEnumerationMachine_run height vertices

end OnlineReachabilityPreservers
