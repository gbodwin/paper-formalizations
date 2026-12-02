import OnlineReachabilityPreservers.SteinerUnaryThinRawFactor
import OnlineReachabilityPreservers.SteinerBinaryToUnaryMachine

/-! Return the native rounding factor as tallies for the rank division and multiplication. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinFactorTalliesRaw := steinerUnaryThinRawFactorMachine
private abbrev ThinFactorTalliesDecode := steinerBinaryToUnaryMachine
private abbrev ThinFactorTalliesSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinFactorTalliesWord := List ThinFactorTalliesSymbol
private abbrev ThinFactorTalliesPort := Fin 9

private instance : Fintype ThinFactorTalliesRaw.Λ := ThinFactorTalliesRaw.ΛFin
private instance : Fintype ThinFactorTalliesRaw.σ := ThinFactorTalliesRaw.σFin
private instance : Fintype ThinFactorTalliesDecode.Λ := ThinFactorTalliesDecode.ΛFin
private instance : Fintype ThinFactorTalliesDecode.σ := ThinFactorTalliesDecode.σFin

private inductive ThinFactorTalliesLabel where
  | factor (state : ThinFactorTalliesRaw.Λ)
  | decode (state : ThinFactorTalliesDecode.Λ)
  | finish
  deriving Fintype

private abbrev ThinFactorTalliesRegister := ThinFactorTalliesRaw.σ × ThinFactorTalliesDecode.σ
private abbrev ThinFactorTalliesProgram := StackMachineTag.Program ThinFactorTalliesPort ThinFactorTalliesSymbol
  ThinFactorTalliesLabel ThinFactorTalliesRegister

private def thinFactorTalliesInitial : ThinFactorTalliesRegister :=
  (ThinFactorTalliesRaw.initialState,ThinFactorTalliesDecode.initialState)

private def thinFactorTalliesFactorSlots : Fin 8 ↪ ThinFactorTalliesPort := Fin.castAddEmb 1
private def thinFactorTalliesDecodeSlots : Fin 4 ↪ ThinFactorTalliesPort := ⟨![7,2,8,3],by decide⟩
private def thinFactorTalliesEntry : ThinFactorTalliesLabel := .decode ThinFactorTalliesDecode.main
private def thinFactorTalliesBit (bit : Bool) : ThinFactorTalliesSymbol := steinerGraphSeedWordSymbol (some bit)

private def thinFactorTalliesRead : ThinFactorTalliesSymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr word)) => word
  | _ => none

private def thinFactorTalliesFactorTag :
    StackMachineTag ThinFactorTalliesSymbol ThinFactorTalliesSymbol ThinFactorTalliesRaw.Λ
      ThinFactorTalliesLabel ThinFactorTalliesRaw.σ ThinFactorTalliesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinFactorTalliesDecode.initialState)
  readRegister := Prod.fst
  writeLabel := .factor
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFactorTalliesDecodeTag :
    StackMachineTag Bool ThinFactorTalliesSymbol ThinFactorTalliesDecode.Λ
      ThinFactorTalliesLabel ThinFactorTalliesDecode.σ ThinFactorTalliesRegister where
  writeSymbol := thinFactorTalliesBit
  readSymbol := thinFactorTalliesRead
  writeRegister := fun state => (ThinFactorTalliesRaw.initialState,state)
  readRegister := Prod.snd
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFactorTalliesProgram : ThinFactorTalliesLabel → ThinFactorTalliesProgram
  | .factor state => StackIndexEmbedding.statement thinFactorTalliesFactorSlots
      (thinFactorTalliesFactorTag.returningStatement thinFactorTalliesEntry (ThinFactorTalliesRaw.m state))
  | .decode state => StackIndexEmbedding.statement thinFactorTalliesDecodeSlots
      (thinFactorTalliesDecodeTag.returningStatement .finish (ThinFactorTalliesDecode.m state))
  | .finish => halt

/-- Compute the clipped-cutoff factor and place its unary value on a separate output tape. -/
abbrev steinerUnaryThinFactorTalliesMachine : FinTM2 where
  K := ThinFactorTalliesPort
  k₀ := 0
  k₁ := 8
  Γ _ := ThinFactorTalliesSymbol
  Λ := ThinFactorTalliesLabel
  σ := ThinFactorTalliesRegister
  main := .factor ThinFactorTalliesRaw.main
  initialState := thinFactorTalliesInitial
  m := thinFactorTalliesProgram

private abbrev ThinFactorTalliesHost := steinerUnaryThinFactorTalliesMachine
private abbrev ThinFactorTalliesRun (first last : ThinFactorTalliesHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinFactorTalliesHost.step first (some last) time

private def thinFactorTalliesFrame (low : Fin 8 → ThinFactorTalliesWord) (answer : ThinFactorTalliesWord)
    (port : ThinFactorTalliesPort) : ThinFactorTalliesWord :=
  Fin.addCases (m := 8) (n := 1) (motive := fun _ => ThinFactorTalliesWord) low (fun _ => answer) port

private def thinFactorTalliesCfg (phase : Option ThinFactorTalliesLabel) (tapes : ThinFactorTalliesPort → ThinFactorTalliesWord) :
    ThinFactorTalliesHost.Cfg := ⟨phase,thinFactorTalliesInitial,tapes⟩

private def thinFactorTalliesBase (bits : List Bool) (n : ℕ) : ThinFactorTalliesPort → ThinFactorTalliesWord :=
  thinFactorTalliesFrame (steinerUnaryThinRawFactorStart bits n).stk []

def steinerUnaryThinFactorTalliesStart (bits : List Bool) (n : ℕ) : ThinFactorTalliesHost.Cfg :=
  thinFactorTalliesCfg (some ThinFactorTalliesHost.main) (thinFactorTalliesBase bits n)

def steinerUnaryThinFactorTalliesHalted (bits : List Bool) (n value : ℕ) : ThinFactorTalliesHost.Cfg :=
  thinFactorTalliesCfg none (Function.update (thinFactorTalliesBase bits n) 8
    (List.replicate value (thinFactorTalliesBit true)))

/-- The original cutoff and vertex tally remain available after factor computation. -/
theorem steinerUnaryThinFactorTalliesHalted_tapes (bits : List Bool) (n value : ℕ) :
    (steinerUnaryThinFactorTalliesHalted bits n value).stk = fun port =>
      if port=0 then bits.map thinFactorTalliesBit else if port=1 then List.replicate n (thinFactorTalliesBit true)
      else if port=8 then List.replicate value (thinFactorTalliesBit true) else [] := by
  funext port
  fin_cases port <;> rfl

private theorem thinFactorTalliesPlaceFactor (low : Fin 8 → ThinFactorTalliesWord) :
    StackIndexEmbedding.tapesAt thinFactorTalliesFactorSlots low (fun _ => []) = thinFactorTalliesFrame low [] := by
  funext port
  refine Fin.addCases (m := 8) (n := 1) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinFactorTalliesFactorSlots _ _ (thinFactorTalliesFactorSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinFactorTalliesFrame,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinFactorTalliesFrame,Fin.addCases_right]
    · intro i same
      have values := congrArg (fun k : Fin 9 => k.val) same
      change i.val=8+j.val at values
      omega

private def thinFactorTalliesThen {first middle last : ThinFactorTalliesHost.Cfg} {x y : ℕ}
    (before : ThinFactorTalliesRun first middle x) (after : ThinFactorTalliesRun middle last y) :
    ThinFactorTalliesRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinFactorTalliesCompute (bits : List Bool) (n : ℕ) :
    let value := thinRoundingFactor n (min n (binaryWordValue bits))
    ThinFactorTalliesRun (steinerUnaryThinFactorTalliesStart bits n)
      (thinFactorTalliesCfg (some thinFactorTalliesEntry)
        (Function.update (thinFactorTalliesBase bits n) 7 (value.bits.map thinFactorTalliesBit)))
      ((2*n+7)*bits.length+28*n+31) := by
  intro value
  let start := steinerUnaryThinRawFactorStart bits n
  let final := steinerUnaryThinRawFactorHalted bits n value
  have run := StackIndexEmbedding.mountedReturn_run thinFactorTalliesFactorSlots thinFactorTalliesFactorTag
    thinFactorTalliesEntry (fun _ => []) (base := ThinFactorTalliesRaw.m) (host := thinFactorTalliesProgram)
    (fun _ => rfl) (steinerUnaryThinRawFactorMachine_run bits n)
  change ThinFactorTalliesRun
    ⟨some ThinFactorTalliesHost.main,thinFactorTalliesInitial,StackIndexEmbedding.tapesAt thinFactorTalliesFactorSlots
      (fun i => (start.stk i).map id) (fun _ => [])⟩
    ⟨some thinFactorTalliesEntry,thinFactorTalliesInitial,StackIndexEmbedding.tapesAt thinFactorTalliesFactorSlots
      (fun i => (final.stk i).map id) (fun _ => [])⟩ _ at run
  simp only [List.map_id,thinFactorTalliesPlaceFactor] at run
  have shared : thinFactorTalliesFrame final.stk [] =
      Function.update (thinFactorTalliesBase bits n) 7 (value.bits.map thinFactorTalliesBit) := by
    funext port
    fin_cases port <;> rfl
  rw [shared] at run
  exact run

private noncomputable def thinFactorTalliesUnpack (bits : List Bool) (n value : ℕ) :
    ThinFactorTalliesRun
      (thinFactorTalliesCfg (some thinFactorTalliesEntry)
        (Function.update (thinFactorTalliesBase bits n) 7 (value.bits.map thinFactorTalliesBit)))
      (steinerUnaryThinFactorTalliesHalted bits n value) (4*value.bits.length+3*value+3) := by
  let base := thinFactorTalliesBase bits n
  let childStart := initList ThinFactorTalliesDecode value.bits
  let unary := encodeSteinerUnaryProductCount value
  let childEnd := haltList ThinFactorTalliesDecode unary
  have noneActive (i : Fin 4) : base (thinFactorTalliesDecodeSlots i)=[] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton thinFactorTalliesDecodeSlots thinFactorTalliesDecodeTag .finish
    base noneActive childStart 0 value.bits thinFactorTalliesEntry thinFactorTalliesInitial rfl rfl
    (by intro i; fin_cases i <;> rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton thinFactorTalliesDecodeSlots thinFactorTalliesDecodeTag .finish
    base noneActive childEnd 2 unary .finish thinFactorTalliesInitial rfl rfl
    (by intro i; fin_cases i <;> rfl)
  have decode := steinerBinaryToUnaryMachine_run value.bits
  rw [steinerUnaryBinaryWord_value] at decode
  change EvalsToInTime ThinFactorTalliesDecode.step childStart (some childEnd) _ at decode
  have run := StackIndexEmbedding.mountedReturn_run thinFactorTalliesDecodeSlots thinFactorTalliesDecodeTag .finish base
    (base := ThinFactorTalliesDecode.m) (host := thinFactorTalliesProgram) (fun _ => rfl) decode
  rw [first,last] at run
  have decoded : unary.map thinFactorTalliesBit=List.replicate value (thinFactorTalliesBit true) := by
    change (List.replicate value true).map thinFactorTalliesBit=_
    rw [List.map_replicate]
  change ThinFactorTalliesRun _ (thinFactorTalliesCfg (some .finish) (Function.update base 8 (unary.map thinFactorTalliesBit))) _ at run
  rw [decoded] at run
  have halt : ThinFactorTalliesRun
      (thinFactorTalliesCfg (some .finish) (Function.update base 8 (List.replicate value (thinFactorTalliesBit true))))
      (steinerUnaryThinFactorTalliesHalted bits n value) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := thinFactorTalliesThen run halt
  have counted := steinerBinaryToUnarySteps_eq value.bits
  rw [steinerUnaryBinaryWord_value] at counted
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

/-- The unary factor is exact, with a polynomial clock in the original cutoff word and vertex count. -/
noncomputable def steinerUnaryThinFactorTalliesMachine_run (bits : List Bool) (n : ℕ) :
    let value := thinRoundingFactor n (min n (binaryWordValue bits))
    ThinFactorTalliesRun (steinerUnaryThinFactorTalliesStart bits n) (steinerUnaryThinFactorTalliesHalted bits n value)
      ((2*n+7)*bits.length+63*n+62) := by
  intro value
  have first := thinFactorTalliesCompute bits n
  have last := thinFactorTalliesUnpack bits n value
  have run := thinFactorTalliesThen first last
  have valueLe : value≤5*n+4 := by
    have logarithm := Nat.log2_le_self n
    change min n (binaryWordValue bits)+4*(n.log2+1)≤5*n+4
    omega
  have lengthLe : value.bits.length≤value := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- The same native worker returns the dimension-cutoff factor when it receives the dimension's binary word. -/
noncomputable def steinerUnaryThinFactorTalliesMachine_dimension (n : ℕ) :
    ThinFactorTalliesRun (steinerUnaryThinFactorTalliesStart n.bits n)
      (steinerUnaryThinFactorTalliesHalted n.bits n (thinRoundingFactor n n)) (2*n^2+70*n+62) := by
  have run := steinerUnaryThinFactorTalliesMachine_run n.bits n
  simp only [steinerUnaryBinaryWord_value,min_self] at run
  have lengthLe : n.bits.length≤n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  calc
    _ ≤ (2*n+7)*n+63*n+62 :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ lengthLe) _) _
    _ = _ := by ring

end OnlineReachabilityPreservers
