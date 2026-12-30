import OnlineReachabilityPreservers.SteinerUnaryGraphHopCodesMachine
import OnlineReachabilityPreservers.SteinerUnaryHopTableMachine

/-! Compute the complete hop table from original unary arc rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev RawHopCodes := steinerUnaryGraphHopCodesMachine
private abbrev RawHopTable := steinerUnaryHopTableMachine
private abbrev RawHopSymbol := SteinerUnaryCappedRowsSymbol
private instance : Fintype RawHopCodes.Λ := RawHopCodes.ΛFin
private instance : Fintype RawHopTable.Λ := RawHopTable.ΛFin

private inductive RawHopLabel where
  | encode (label : RawHopCodes.Λ)
  | table (label : RawHopTable.Λ)
  deriving Fintype

private abbrev RawHopRegister := RawHopCodes.σ × RawHopTable.σ
private abbrev RawHopProgram :=
  StackMachineTag.Program (Fin 17) RawHopSymbol RawHopLabel RawHopRegister

private def rawHopInitial : RawHopRegister := (RawHopCodes.initialState,RawHopTable.initialState)

private def rawHopCodesTag :
    StackMachineTag RawHopSymbol RawHopSymbol RawHopCodes.Λ RawHopLabel
      RawHopCodes.σ RawHopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,RawHopTable.initialState)
  readRegister := Prod.fst
  writeLabel := .encode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawHopTableTag :
    StackMachineTag RawHopSymbol RawHopSymbol RawHopTable.Λ RawHopLabel
      RawHopTable.σ RawHopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (RawHopCodes.initialState,r)
  readRegister := Prod.snd
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawHopStart : RawHopLabel := .table RawHopTable.main

private def rawHopSlots : Fin 9 ↪ Fin 17 where
  toFun := ![0,1,2,3,6,5,4,7,8]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def rawHopCodesCode :
    RawHopLabel → StackMachineTag.Program (Fin 9) RawHopSymbol RawHopLabel RawHopRegister
  | .encode label => rawHopCodesTag.returningStatement rawHopStart (RawHopCodes.m label)
  | .table _ => Turing.TM2.Stmt.halt

private def rawHopProgram : RawHopLabel → RawHopProgram
  | .encode label => StackIndexEmbedding.statement rawHopSlots (rawHopCodesCode (.encode label))
  | .table label => rawHopTableTag.statement (RawHopTable.m label)

/-- The graph-code output is already on the table machine’s input tape
when execution switches to the all-target phase. -/
abbrev steinerUnaryGraphHopTableMachine : FinTM2 where
  K := Fin 17
  k₀ := 5
  k₁ := 6
  Γ _ := RawHopSymbol
  Λ := RawHopLabel
  main := .encode RawHopCodes.main
  σ := RawHopRegister
  initialState := rawHopInitial
  m := rawHopProgram

private def rawHopReady (word : List RawHopSymbol) : steinerUnaryGraphHopTableMachine.Cfg :=
  ⟨some rawHopStart,rawHopInitial,fun i => if i = 6 then word else []⟩

private noncomputable def rawHopMounted (c : RawHopCodes.Cfg) : steinerUnaryGraphHopTableMachine.Cfg :=
  StackIndexEmbedding.configuration rawHopSlots (fun _ => [])
    (rawHopCodesTag.returningConfiguration rawHopStart c)

private theorem rawHop_step {a b : RawHopCodes.Cfg} (move : RawHopCodes.step a = some b) :
    steinerUnaryGraphHopTableMachine.step (rawHopMounted a) = some (rawHopMounted b) := by
  have tagged := rawHopCodesTag.step_embedded_return rawHopStart
    (base := RawHopCodes.m) (host := rawHopCodesCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on rawHopSlots (base := rawHopCodesCode) (fun _ => [])
    (rawHopCodesTag.returningConfiguration rawHopStart a)
  rw [tagged] at mounted
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem rawHop_tapes (word : List RawHopSymbol) (c : RawHopCodes.Cfg) (port : Fin 9)
    (shape : c.stk = fun i => if i = port then word else []) :
    (rawHopMounted c).stk = fun i => if i = rawHopSlots port then word else [] := by
  funext i
  by_cases inside : ∃ j, rawHopSlots j = i
  · obtain ⟨j,rfl⟩ := inside
    change StackIndexEmbedding.tapesAt rawHopSlots (fun k => (c.stk k).map id) (fun _ => [])
      (rawHopSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    have same : rawHopSlots j = rawHopSlots port ↔ j = port := rawHopSlots.injective.eq_iff
    simp only [same]
  · change StackIndexEmbedding.tapesAt rawHopSlots (fun k => (c.stk k).map id) (fun _ => []) i = _
    rw [StackIndexEmbedding.tapesAt_extra rawHopSlots _ _ (fun j eq => inside ⟨j,eq⟩)]
    have unequal : i ≠ rawHopSlots port := fun eq => inside ⟨port,eq.symm⟩
    simp only [unequal,ite_false]

private theorem rawHop_init (word : List RawHopSymbol) :
    rawHopMounted (initList RawHopCodes word) = initList steinerUnaryGraphHopTableMachine word := by
  apply congrArg (fun tapes : Fin 17 → List RawHopSymbol =>
    (⟨some (.encode RawHopCodes.main),rawHopInitial,tapes⟩ : steinerUnaryGraphHopTableMachine.Cfg))
  have port : rawHopSlots 5 = 5 := rfl
  have tape := rawHop_tapes word (initList RawHopCodes word) 5 (by funext i; fin_cases i <;> rfl)
  rw [port] at tape
  refine tape.trans ?_
  funext i
  fin_cases i <;> rfl

private theorem rawHop_return (word : List RawHopSymbol) :
    rawHopMounted (haltList RawHopCodes word) = rawHopReady word := by
  apply congrArg (fun tapes : Fin 17 → List RawHopSymbol =>
    (⟨some rawHopStart,rawHopInitial,tapes⟩ : steinerUnaryGraphHopTableMachine.Cfg))
  have port : rawHopSlots 4 = 6 := rfl
  have tape := rawHop_tapes word (haltList RawHopCodes word) 4 (by funext i; fin_cases i <;> rfl)
  rwa [port] at tape

private theorem rawHopTable_init (word : List RawHopSymbol) :
    rawHopTableTag.configuration (initList RawHopTable word) = rawHopReady word := by
  apply congrArg (fun tapes : Fin 17 → List RawHopSymbol =>
    (⟨some rawHopStart,rawHopInitial,tapes⟩ : steinerUnaryGraphHopTableMachine.Cfg))
  funext i
  change ((initList RawHopTable word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem rawHopTable_halt (word : List RawHopSymbol) :
    rawHopTableTag.configuration (haltList RawHopTable word) = haltList steinerUnaryGraphHopTableMachine word := by
  apply congrArg (fun tapes : Fin 17 → List RawHopSymbol =>
    (⟨none,rawHopInitial,tapes⟩ : steinerUnaryGraphHopTableMachine.Cfg))
  funext i
  change ((haltList RawHopTable word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem rawHopFlagLength {n : ℕ} (flags : Fin n × Fin n → Bool) :
    (encodeSteinerUnaryHopFlagMatrix flags).length = n+n^2+1 := by
  change (encodeSteinerUnaryRoundCap n++(List.ofFn fun source => List.ofFn fun next => flags (source,next)).flatMap
    (List.map fun bit => Sum.inr (some bit))).length = _
  simp [encodeSteinerUnaryRoundCap,List.length_flatMap,List.map_ofFn,List.sum_ofFn,pow_two,Nat.add_assoc]

/-- The native code matrix fits in a quadratic function of the original unary graph frame. -/
theorem steinerUnaryGraphHopTableCodeSize {n : ℕ} (rows : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryGraphHopCodes rows).length
    (encodeSteinerUnaryHopTableInput rows.toFinset).length ≤ 3*(X^2+X+1) := by
  let X := (encodeSteinerUnaryGraphHopCodes rows).length
  have width : n ≤ X := by
    simp only [X,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame,List.length_append,
      encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
    omega
  let flags := fun pair : Fin n × Fin n => decide (pair ∈ rows.toFinset)
  have size := steinerUnaryHopCodeMatrixAnswer_length_le flags
  rw [steinerUnaryHopCodeMatrixAnswer_graph rows.toFinset,rawHopFlagLength] at size
  change (encodeSteinerUnaryHopTableInput rows.toFinset).length ≤ _ at size
  have squared := Nat.pow_le_pow_left width 2
  change _ ≤ 3*(X^2+X+1)
  exact size.trans (Nat.mul_le_mul_left _ (by omega))

/-- The native graph-to-table transition bound in the unary graph length. -/
def steinerUnaryGraphHopTableTime (X : ℕ) : ℕ :=
  let C := X^3+X^2+X
  5*C^2+14*C+2*X^3+12*X^2+19*X+22+steinerUnaryHopTableTime (3*(X^2+X+1))

/-- Compute all exact hop distances directly from the original unary
arc rows. Table rows are targets and their fields are sources. -/
noncomputable def steinerUnaryGraphHopTableMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime steinerUnaryGraphHopTableMachine input (some (steinerUnaryHopTableAnswer rows.toFinset))
      (steinerUnaryGraphHopTableTime input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let frame := encodeSteinerUnaryHopTableInput rows.toFinset
  let output := steinerUnaryHopTableAnswer rows.toFinset
  let X := input.length
  let C := X^3+X^2+X
  let code := steinerUnaryGraphHopCodesMachine_run rows
  have first := iterate_map_some rawHopMounted (fun move => rawHop_step move) code.steps code.evals_in_steps
  rw [rawHop_init,rawHop_return] at first
  have coded : EvalsToInTime steinerUnaryGraphHopTableMachine.step (initList steinerUnaryGraphHopTableMachine input)
      (some (rawHopReady frame)) (5*C^2+14*C+2*X^3+12*X^2+19*X+22) :=
    ⟨⟨code.steps,first⟩,code.steps_le_m⟩
  have table := rawHopTableTag.evaluation (base := RawHopTable.m) (host := rawHopProgram)
    (fun _ => rfl) (steinerUnaryHopTableMachine_run rows.toFinset)
  change EvalsToInTime steinerUnaryGraphHopTableMachine.step
    (rawHopTableTag.configuration (initList RawHopTable frame))
    (some (rawHopTableTag.configuration (haltList RawHopTable output)))
    (steinerUnaryHopTableTime frame.length) at table
  rw [rawHopTable_init,rawHopTable_halt] at table
  have run := EvalsToInTime.trans _ _ _ _ _ _ coded table
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have size : frame.length ≤ 3*(X^2+X+1) := steinerUnaryGraphHopTableCodeSize rows
  have time := steinerUnaryHopTableTime_monotone size
  change steinerUnaryHopTableTime frame.length+(5*C^2+14*C+2*X^3+12*X^2+19*X+22) ≤
    5*C^2+14*C+2*X^3+12*X^2+19*X+22+steinerUnaryHopTableTime (3*(X^2+X+1))
  omega

/-- The raw unary graph-to-exact-hop-table execution has a native
polynomial transition bound. -/
noncomputable def steinerUnaryGraphHopTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      id (fun request => steinerUnaryHopTableAnswer request.2.toFinset) where
  tm := steinerUnaryGraphHopTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let C := X^3+X^2+X
    Polynomial.C 5*C^2+Polynomial.C 14*C+Polynomial.C 2*X^3+Polynomial.C 12*X^2+Polynomial.C 19*X+
      Polynomial.C 22+steinerUnaryHopTableMachine_polytime.time.comp (Polynomial.C 3*(X^2+X+Polynomial.C 1))
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,Polynomial.eval_comp,steinerUnaryHopTableTime_eval,steinerUnaryGraphHopTableTime] using
      steinerUnaryGraphHopTableMachine_run request.2

end OnlineReachabilityPreservers
