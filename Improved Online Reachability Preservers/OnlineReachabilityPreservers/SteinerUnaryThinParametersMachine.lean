import OnlineReachabilityPreservers.SteinerUnaryThinNumericFieldsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinDenseInputsMachine

/-! Use the same live graph counts to prepare the numeric fields and the matching dense keys and table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinParametersSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinParametersWord := List ThinParametersSymbol
private abbrev ThinParametersPorts := Fin (16+13)
private abbrev ThinParametersNumeric := steinerUnaryThinNumericFieldsMachine
private abbrev ThinParametersDense := steinerUnaryThinDenseInputsMachine
private instance : Fintype ThinParametersSymbol := ThinParametersNumeric.Γk₀Fin
private instance : Fintype ThinParametersNumeric.Λ := ThinParametersNumeric.ΛFin
private instance : Fintype ThinParametersNumeric.σ := ThinParametersNumeric.σFin
private instance : Fintype ThinParametersDense.Λ := ThinParametersDense.ΛFin
private instance : Fintype ThinParametersDense.σ := ThinParametersDense.σFin

private inductive ThinParametersLabel where
  | numeric (state : ThinParametersNumeric.Λ) | dense (state : ThinParametersDense.Λ) | finish
  deriving Fintype

private abbrev ThinParametersRegister := ThinParametersNumeric.σ × ThinParametersDense.σ
private abbrev ThinParametersCode := StackMachineTag.Program ThinParametersPorts ThinParametersSymbol
  ThinParametersLabel ThinParametersRegister
private def thinParametersInitial : ThinParametersRegister := (ThinParametersNumeric.initialState,ThinParametersDense.initialState)
private def thinParametersDenseEntry : ThinParametersLabel := .dense ThinParametersDense.main
private def thinParametersNumericSlots : Fin 16 ↪ ThinParametersPorts := Fin.castAddEmb 13
private def thinParametersDenseSlots : Fin 16 ↪ ThinParametersPorts where
  toFun i := ⟨if i.val<13 then 16+i.val else i.val,by split <;> omega⟩
  inj' := by
    intro a b same
    have values := congrArg Fin.val same
    change (if a.val<13 then 16+a.val else a.val)=(if b.val<13 then 16+b.val else b.val) at values
    apply Fin.ext
    split_ifs at values <;> omega

private def thinParametersNumericTag : StackMachineTag ThinParametersSymbol ThinParametersSymbol ThinParametersNumeric.Λ
    ThinParametersLabel ThinParametersNumeric.σ ThinParametersRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister numeric := (numeric,ThinParametersDense.initialState)
  readRegister := Prod.fst
  writeLabel := .numeric
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinParametersDenseTag : StackMachineTag ThinParametersSymbol ThinParametersSymbol ThinParametersDense.Λ
    ThinParametersLabel ThinParametersDense.σ ThinParametersRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister dense := (ThinParametersNumeric.initialState,dense)
  readRegister := Prod.snd
  writeLabel := .dense
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinParametersProgram : ThinParametersLabel → ThinParametersCode
  | .numeric state => StackIndexEmbedding.statement thinParametersNumericSlots
    (thinParametersNumericTag.returningStatement thinParametersDenseEntry (ThinParametersNumeric.m state))
  | .dense state => StackIndexEmbedding.statement thinParametersDenseSlots
    (thinParametersDenseTag.returningStatement .finish (ThinParametersDense.m state))
  | .finish => load (fun _ => thinParametersInitial) halt

/-- Mount the parameter routines in separate work banks with the original counts in common. -/
abbrev steinerUnaryThinParametersMachine : FinTM2 where
  K := ThinParametersPorts
  k₀ := 13
  k₁ := 19
  Γ _ := ThinParametersSymbol
  Λ := ThinParametersLabel
  σ := ThinParametersRegister
  main := .numeric ThinParametersNumeric.main
  initialState := thinParametersInitial
  m := thinParametersProgram

private abbrev ThinParametersHost := steinerUnaryThinParametersMachine
private def thinParametersExtend (low : Fin 16 → ThinParametersWord) : ThinParametersPorts → ThinParametersWord :=
  Fin.addCases low (fun _ : Fin 13 => [])
private def thinParametersNumericOut (n m : ℕ) (carry : ThinParametersWord) : ThinParametersPorts → ThinParametersWord :=
  thinParametersExtend (steinerUnaryThinNumericFieldsHalted n m carry).stk
private abbrev ThinParametersRun (first last : ThinParametersHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinParametersHost.step first (some last) time

/-- The two actual counts and the unrelated cache field start on separate tapes. -/
def steinerUnaryThinParametersStart (n m : ℕ) (carry : ThinParametersWord) : ThinParametersHost.Cfg :=
  ⟨some ThinParametersHost.main,thinParametersInitial,thinParametersExtend (steinerUnaryThinNumericFieldsStart n m carry).stk⟩

/-- All work banks start empty, with just the two counts and the passive field present. -/
theorem steinerUnaryThinParametersStart_tapes (n m : ℕ) (carry : ThinParametersWord) (port : ThinParametersPorts) :
    (steinerUnaryThinParametersStart n m carry).stk port =
      if port=12 then carry
      else if port=13 then List.replicate n (steinerGraphSeedWordSymbol (some true))
      else if port=14 then List.replicate m (steinerGraphSeedWordSymbol (some true))
      else [] := by
  fin_cases port <;> rfl

/-- The dense keys and table are returned next to the exact numeric fields. -/
noncomputable def steinerUnaryThinParametersHalted (n m : ℕ) (carry : ThinParametersWord) : ThinParametersHost.Cfg :=
  ⟨none,thinParametersInitial,StackIndexEmbedding.tapesAt thinParametersDenseSlots
    (steinerUnaryThinDenseInputsHalted n m).stk (thinParametersNumericOut n m carry)⟩

private def thinParametersThen {first middle last : ThinParametersHost.Cfg} {x y : ℕ}
    (before : ThinParametersRun first middle x) (after : ThinParametersRun middle last y) : ThinParametersRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinParametersNumericMounted (state : ThinParametersNumeric.Cfg) : ThinParametersHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinParametersNumericSlots thinParametersNumericTag thinParametersDenseEntry (fun _ => []) state

private theorem thinParametersNumericMounted_tapes (state : ThinParametersNumeric.Cfg) :
    (thinParametersNumericMounted state).stk=thinParametersExtend state.stk := by
  change StackIndexEmbedding.tapesAt thinParametersNumericSlots (fun i => (state.stk i).map id) (fun _ => [])=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases ?_ ?_ port
  · intro i
    simp only [thinParametersExtend,Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinParametersNumericSlots state.stk (fun _ => []) (thinParametersNumericSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinParametersExtend,Fin.addCases_right]
    · intro child equal
      have values := congrArg Fin.val equal
      change child.val=16+i.val at values
      omega

private noncomputable def thinParametersDenseMounted (n m : ℕ) (carry : ThinParametersWord) (state : ThinParametersDense.Cfg) : ThinParametersHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinParametersDenseSlots thinParametersDenseTag .finish (thinParametersNumericOut n m carry) state

private theorem thinParametersDenseMounted_tapes (n m : ℕ) (carry : ThinParametersWord) (state : ThinParametersDense.Cfg) :
    (thinParametersDenseMounted n m carry state).stk=StackIndexEmbedding.tapesAt thinParametersDenseSlots state.stk
      (thinParametersNumericOut n m carry) := by
  change StackIndexEmbedding.tapesAt thinParametersDenseSlots (fun i => (state.stk i).map id) (thinParametersNumericOut n m carry)=_
  simp only [List.map_id]

private theorem thinParametersDenseInput (n m : ℕ) (carry : ThinParametersWord) :
    (thinParametersDenseMounted n m carry (steinerUnaryThinDenseInputsStart n m)).stk=thinParametersNumericOut n m carry := by
  rw [thinParametersDenseMounted_tapes]
  funext port
  by_cases used : ∃ i, thinParametersDenseSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun i equal => used ⟨i,equal⟩)

private noncomputable def thinParametersNumericRun (n m : ℕ) (carry : ThinParametersWord) :
    ThinParametersRun (steinerUnaryThinParametersStart n m carry)
      (thinParametersDenseMounted n m carry (steinerUnaryThinDenseInputsStart n m)) (steinerUnaryThinNumericFieldsTime n m) := by
  let first := steinerUnaryThinNumericFieldsStart n m carry
  let last := steinerUnaryThinNumericFieldsHalted n m carry
  have child := steinerUnaryThinNumericFieldsMachine_run n m carry
  have run := StackIndexEmbedding.mountedReturn_run thinParametersNumericSlots thinParametersNumericTag thinParametersDenseEntry
    (fun _ => []) (base := ThinParametersNumeric.m) (host := thinParametersProgram) (fun _ => rfl) child
  change ThinParametersRun (thinParametersNumericMounted first) (thinParametersNumericMounted last) _ at run
  have start : thinParametersNumericMounted first=steinerUnaryThinParametersStart n m carry :=
    congrArg (TM2.Cfg.mk (some ThinParametersHost.main) thinParametersInitial) (thinParametersNumericMounted_tapes first)
  have finish : thinParametersNumericMounted last=thinParametersDenseMounted n m carry (steinerUnaryThinDenseInputsStart n m) :=
    congrArg (TM2.Cfg.mk (some thinParametersDenseEntry) thinParametersInitial)
      ((thinParametersNumericMounted_tapes last).trans (thinParametersDenseInput n m carry).symm)
  rw [start,finish] at run
  exact run

/-- Both worker clocks depend on the same two supplied unary counts. -/
def steinerUnaryThinParametersTime (n m : ℕ) : ℕ := steinerUnaryThinNumericFieldsTime n m+steinerUnaryThinDenseInputsTime n m+1

/-- The parameter clock is polynomial in a common size bound for the two dimensions. -/
noncomputable def steinerUnaryThinParametersClock : Polynomial ℕ :=
  steinerUnaryThinThresholdMachine_polytime.time+
    Polynomial.C 4*Polynomial.X^3+Polynomial.C 14*Polynomial.X^2+Polynomial.C 58*Polynomial.X+Polynomial.C 57

theorem steinerUnaryThinParametersTime_le {n m size : ℕ} (vertices : n≤size) (arcs : m≤size) :
    steinerUnaryThinParametersTime n m≤steinerUnaryThinParametersClock.eval size := by
  have square := Nat.pow_le_pow_left vertices 2
  have cube := Nat.pow_le_pow_left vertices 3
  have dense := steinerUnaryThinDenseZeroTime_le vertices arcs
  have threshold : steinerUnaryThinThresholdMachine_polytime.time.eval n≤steinerUnaryThinThresholdMachine_polytime.time.eval size := by
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vertices _))
  rw [steinerUnaryThinThresholdTime_eval] at threshold
  simp only [steinerUnaryThinParametersTime,steinerUnaryThinNumericFieldsTime,steinerUnaryThinDenseInputsTime,
    steinerUnaryThinParametersClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Compute all four native parameter words in one run. -/
noncomputable def steinerUnaryThinParametersMachine_run (n m : ℕ) (carry : ThinParametersWord) :
    ThinParametersRun (steinerUnaryThinParametersStart n m carry) (steinerUnaryThinParametersHalted n m carry)
      (steinerUnaryThinParametersTime n m) := by
  have first := thinParametersNumericRun n m carry
  have child := steinerUnaryThinDenseInputsMachine_run n m
  have dense := StackIndexEmbedding.mountedReturn_run thinParametersDenseSlots thinParametersDenseTag .finish
    (thinParametersNumericOut n m carry) (base := ThinParametersDense.m) (host := thinParametersProgram) (fun _ => rfl) child
  let last := thinParametersDenseMounted n m carry (steinerUnaryThinDenseInputsHalted n m)
  change ThinParametersRun (thinParametersDenseMounted n m carry (steinerUnaryThinDenseInputsStart n m)) last _ at dense
  have halt : ThinParametersRun last (steinerUnaryThinParametersHalted n m carry) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have label : last.l=some ThinParametersLabel.finish :=
      thinParametersDenseTag.returningConfiguration_label_of_halt .finish (steinerUnaryThinDenseInputsHalted n m) rfl
    change (last.l.map fun l => TM2.stepAux (thinParametersProgram l) last.var last.stk)=_
    rw [label,thinParametersDenseMounted_tapes]
    rfl
  exact thinParametersThen (thinParametersThen first dense) halt

private theorem thinParametersDenseOutside (i : Fin 16) {port : ThinParametersPorts} (low : port.val<13) :
    thinParametersDenseSlots i≠port := by
  intro equal
  have values := congrArg Fin.val equal
  change (if i.val<13 then 16+i.val else i.val)=port.val at values
  split_ifs at values <;> omega

/-- The live output holds the low-first factor and ceiling, the zero cells, and the ordered keys. -/
theorem steinerUnaryThinParametersHalted_words (n m : ℕ) (carry : ThinParametersWord) :
    let result := steinerUnaryThinParametersHalted n m carry
    let bit := steinerGraphSeedWordSymbol ∘ some
    result.stk 3=(thinRoundingFactor n (steinerThinThreshold n)).bits.map bit ∧
      result.stk 5=m.bits.map bit ∧
      result.stk 19=steinerUnaryThinZeroTableAnswer (n*n) (m+1) ∧
      result.stk 24=encodeSteinerUnaryCutRowStream (steinerAllArcQueries n) := by
  intro result bit
  let numeric := thinParametersNumericOut n m carry
  let dense := steinerUnaryThinDenseInputsHalted n m
  have words := steinerUnaryThinDenseInputsHalted_output n m
  change StackIndexEmbedding.tapesAt thinParametersDenseSlots dense.stk numeric 3=_ ∧
    StackIndexEmbedding.tapesAt thinParametersDenseSlots dense.stk numeric 5=_ ∧
    StackIndexEmbedding.tapesAt thinParametersDenseSlots dense.stk numeric (thinParametersDenseSlots 3)=_ ∧
    StackIndexEmbedding.tapesAt thinParametersDenseSlots dense.stk numeric (thinParametersDenseSlots 8)=_
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i => thinParametersDenseOutside i (port := 3) (by decide)),
    StackIndexEmbedding.tapesAt_extra _ _ _ (fun i => thinParametersDenseOutside i (port := 5) (by decide)),
    StackIndexEmbedding.tapesAt_image,StackIndexEmbedding.tapesAt_image]
  exact ⟨rfl,rfl,words⟩

/-- Both parameter routines leave the two shared count words in place. -/
theorem steinerUnaryThinParametersHalted_counts (n m : ℕ) (carry : ThinParametersWord) :
    let result := steinerUnaryThinParametersHalted n m carry
    let marker := steinerGraphSeedWordSymbol (some true)
    result.stk 13=List.replicate n marker ∧ result.stk 14=List.replicate m marker := by
  change StackIndexEmbedding.tapesAt thinParametersDenseSlots (steinerUnaryThinDenseInputsHalted n m).stk
      (thinParametersNumericOut n m carry) (thinParametersDenseSlots 13)=_ ∧
    StackIndexEmbedding.tapesAt thinParametersDenseSlots (steinerUnaryThinDenseInputsHalted n m).stk
      (thinParametersNumericOut n m carry) (thinParametersDenseSlots 14)=_
  simp only [StackIndexEmbedding.tapesAt_image]
  exact ⟨rfl,rfl⟩

end OnlineReachabilityPreservers
