import OnlineReachabilityPreservers.SteinerUnaryThinFactorTallies
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Prepare the admission cutoff and both positive rounding factors from the original cutoff and dimension. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPairFactorsEncoder := steinerUnaryBinaryWordMachine
private abbrev ThinPairFactorsWorker := steinerUnaryThinFactorTalliesMachine
private abbrev ThinPairFactorsSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinPairFactorsWord := List ThinPairFactorsSymbol
private abbrev ThinPairFactorsPort := Fin 14

private instance : Fintype ThinPairFactorsEncoder.Λ := ThinPairFactorsEncoder.ΛFin
private instance : Fintype ThinPairFactorsEncoder.σ := ThinPairFactorsEncoder.σFin
private instance : Fintype ThinPairFactorsWorker.Λ := ThinPairFactorsWorker.ΛFin
private instance : Fintype ThinPairFactorsWorker.σ := ThinPairFactorsWorker.σFin

private inductive ThinPairFactorsLabel where
  | copy
  | restore
  | dimension (state : ThinPairFactorsEncoder.Λ)
  | factor (dimension : Bool) (state : ThinPairFactorsWorker.Λ)
  | finish
  deriving Fintype

private abbrev ThinPairFactorsRegister :=
  Option ThinPairFactorsSymbol × ThinPairFactorsEncoder.σ × ThinPairFactorsWorker.σ

private abbrev ThinPairFactorsCode := StackMachineTag.Program ThinPairFactorsPort ThinPairFactorsSymbol
  ThinPairFactorsLabel ThinPairFactorsRegister

private def thinPairFactorsInitial : ThinPairFactorsRegister :=
  (none,ThinPairFactorsEncoder.initialState,ThinPairFactorsWorker.initialState)
private def thinPairFactorsDimensionSlots : Fin 4 ↪ ThinPairFactorsPort := ⟨![9,2,3,11],by decide⟩
private def thinPairFactorsA : Fin 9 ↪ ThinPairFactorsPort := ⟨![0,1,2,3,4,5,6,7,12],by decide⟩
private def thinPairFactorsB : Fin 9 ↪ ThinPairFactorsPort := ⟨![11,1,2,3,4,5,6,7,13],by decide⟩

private def thinPairFactorsSlots (dimension : Bool) : Fin 9 ↪ ThinPairFactorsPort :=
  if dimension then thinPairFactorsB else thinPairFactorsA

private def thinPairFactorsDimensionEntry : ThinPairFactorsLabel := .dimension ThinPairFactorsEncoder.main
private def thinPairFactorsFactorEntry (dimension : Bool) : ThinPairFactorsLabel :=
  .factor dimension ThinPairFactorsWorker.main
private def thinPairFactorsAfter (dimension : Bool) : ThinPairFactorsLabel :=
  if dimension then .finish else thinPairFactorsFactorEntry true

private def thinPairFactorsBit (bit : Bool) : ThinPairFactorsSymbol := steinerGraphSeedWordSymbol (some bit)
private def thinPairFactorsTallies (n : ℕ) : ThinPairFactorsWord := List.replicate n (thinPairFactorsBit true)

private def thinPairFactorsRead : ThinPairFactorsSymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr value)) => value
  | _ => none

private def thinPairFactorsDimensionTag :
    StackMachineTag Bool ThinPairFactorsSymbol ThinPairFactorsEncoder.Λ ThinPairFactorsLabel
      ThinPairFactorsEncoder.σ ThinPairFactorsRegister where
  writeSymbol := thinPairFactorsBit
  readSymbol := thinPairFactorsRead
  writeRegister := fun state => (none,state,ThinPairFactorsWorker.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .dimension
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPairFactorsWorkerTag (dimension : Bool) :
    StackMachineTag ThinPairFactorsSymbol ThinPairFactorsSymbol ThinPairFactorsWorker.Λ
      ThinPairFactorsLabel ThinPairFactorsWorker.σ ThinPairFactorsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (none,ThinPairFactorsEncoder.initialState,state)
  readRegister := fun register => register.2.2
  writeLabel := .factor dimension
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPairFactorsCopy :
    StackWordCopy ThinPairFactorsPort ThinPairFactorsSymbol ThinPairFactorsLabel ThinPairFactorsRegister where
  source := 1
  scratch := 10
  destination := 9
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some thinPairFactorsDimensionEntry
  initial := thinPairFactorsInitial
  record := fun word => (word,ThinPairFactorsEncoder.initialState,ThinPairFactorsWorker.initialState)
  read := Prod.fst
  read_record _ := rfl

private def thinPairFactorsProgram : ThinPairFactorsLabel → ThinPairFactorsCode
  | .copy => thinPairFactorsCopy.scanCode
  | .restore => thinPairFactorsCopy.restorePart.code
  | .dimension state => StackIndexEmbedding.statement thinPairFactorsDimensionSlots
      (thinPairFactorsDimensionTag.returningStatement (thinPairFactorsFactorEntry false) (ThinPairFactorsEncoder.m state))
  | .factor dimension state => StackIndexEmbedding.statement (thinPairFactorsSlots dimension)
      ((thinPairFactorsWorkerTag dimension).returningStatement (thinPairFactorsAfter dimension) (ThinPairFactorsWorker.m state))
  | .finish => halt

/-- Produce the dimension cutoff and both unary rounding factors on distinct tapes. -/
abbrev steinerUnaryThinRoundingFactorPairMachine : FinTM2 where
  K := ThinPairFactorsPort
  k₀ := 0
  k₁ := 12
  Γ _ := ThinPairFactorsSymbol
  Λ := ThinPairFactorsLabel
  σ := ThinPairFactorsRegister
  main := .copy
  initialState := thinPairFactorsInitial
  m := thinPairFactorsProgram

private abbrev ThinPairFactorsHost := steinerUnaryThinRoundingFactorPairMachine
private abbrev ThinPairFactorsRun (first last : ThinPairFactorsHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinPairFactorsHost.step first (some last) time

private def thinPairFactorsTapes (bits : List Bool) (n : ℕ) (dimension : List Bool)
    (A B : ThinPairFactorsWord) (port : ThinPairFactorsPort) : ThinPairFactorsWord :=
  if port=0 then bits.map thinPairFactorsBit else if port=1 then thinPairFactorsTallies n
  else if port=11 then dimension.map thinPairFactorsBit else if port=12 then A else if port=13 then B else []

private def thinPairFactorsCfg (phase : Option ThinPairFactorsLabel) (tapes : ThinPairFactorsPort → ThinPairFactorsWord) :
    ThinPairFactorsHost.Cfg := ⟨phase,thinPairFactorsInitial,tapes⟩

def steinerUnaryThinRoundingFactorPairStart (bits : List Bool) (n : ℕ) : ThinPairFactorsHost.Cfg :=
  thinPairFactorsCfg (some .copy) (thinPairFactorsTapes bits n [] [] [])

def steinerUnaryThinRoundingFactorPairHalted (bits : List Bool) (n A B : ℕ) : ThinPairFactorsHost.Cfg :=
  thinPairFactorsCfg none (thinPairFactorsTapes bits n n.bits (thinPairFactorsTallies A) (thinPairFactorsTallies B))

private def thinPairFactorsThen {first middle last : ThinPairFactorsHost.Cfg} {x y : ℕ}
    (before : ThinPairFactorsRun first middle x) (after : ThinPairFactorsRun middle last y) : ThinPairFactorsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinPairFactorsClone (bits : List Bool) (n : ℕ) :
    ThinPairFactorsRun (steinerUnaryThinRoundingFactorPairStart bits n)
      (thinPairFactorsCfg (some thinPairFactorsDimensionEntry)
        (Function.update (thinPairFactorsTapes bits n [] [] []) 9 (thinPairFactorsTallies n))) (2*n+2) := by
  let base := thinPairFactorsTapes bits n [] [] []
  have run := thinPairFactorsCopy.run (host := thinPairFactorsProgram) rfl rfl (thinPairFactorsTallies n) base rfl rfl
  change ThinPairFactorsRun _
    (thinPairFactorsCfg (some thinPairFactorsDimensionEntry)
      (Function.update base 9 ((thinPairFactorsTallies n).reverse++base 9))) _ at run
  change ThinPairFactorsRun (steinerUnaryThinRoundingFactorPairStart bits n)
    (thinPairFactorsCfg (some thinPairFactorsDimensionEntry)
      (Function.update base 9 ((thinPairFactorsTallies n).reverse++[]))) _ at run
  simpa only [thinPairFactorsTallies,List.reverse_replicate,List.append_nil,List.length_replicate] using run

private noncomputable def thinPairFactorsEncode (bits : List Bool) (n : ℕ) :
    ThinPairFactorsRun (thinPairFactorsCfg (some thinPairFactorsDimensionEntry)
      (Function.update (thinPairFactorsTapes bits n [] [] []) 9 (thinPairFactorsTallies n)))
      (thinPairFactorsCfg (some (thinPairFactorsFactorEntry false)) (thinPairFactorsTapes bits n n.bits [] []))
      (4*n+2) := by
  let base := thinPairFactorsTapes bits n [] [] []
  let unary := encodeSteinerUnaryProductCount n
  let first := initList ThinPairFactorsEncoder unary
  let last := haltList ThinPairFactorsEncoder n.bits
  have empty (i : Fin 4) : base (thinPairFactorsDimensionSlots i)=[] := by fin_cases i <;> rfl
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton thinPairFactorsDimensionSlots thinPairFactorsDimensionTag
    (thinPairFactorsFactorEntry false) base empty first 0 unary thinPairFactorsDimensionEntry thinPairFactorsInitial rfl rfl
    (by intro i; fin_cases i <;> rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton thinPairFactorsDimensionSlots thinPairFactorsDimensionTag
    (thinPairFactorsFactorEntry false) base empty last 3 n.bits (thinPairFactorsFactorEntry false) thinPairFactorsInitial rfl rfl
    (by intro i; fin_cases i <;> rfl)
  have encoded := steinerUnaryBinaryWordMachine_run n
  change EvalsToInTime ThinPairFactorsEncoder.step first (some last) _ at encoded
  have run := StackIndexEmbedding.mountedReturn_run thinPairFactorsDimensionSlots thinPairFactorsDimensionTag
    (thinPairFactorsFactorEntry false) base (base := ThinPairFactorsEncoder.m) (host := thinPairFactorsProgram)
    (fun _ => rfl) encoded
  rw [start,finish] at run
  change ThinPairFactorsRun (thinPairFactorsCfg (some thinPairFactorsDimensionEntry)
    (Function.update base 9 (unary.map thinPairFactorsBit)))
    (thinPairFactorsCfg (some (thinPairFactorsFactorEntry false)) (Function.update base 11 (n.bits.map thinPairFactorsBit))) _ at run
  have tally : unary.map thinPairFactorsBit=thinPairFactorsTallies n := by
    change (List.replicate n true).map thinPairFactorsBit=_
    rw [List.map_replicate]
    rfl
  have returned : Function.update base 11 (n.bits.map thinPairFactorsBit) = thinPairFactorsTapes bits n n.bits [] [] := by
    funext port
    fin_cases port <;> rfl
  rw [tally,returned] at run
  exact run

private def thinPairFactorsArgument (useDimension : Bool) (bits : List Bool) (n : ℕ) : List Bool :=
  if useDimension then n.bits else bits

private def thinPairFactorsOuter (useDimension : Bool) (bits : List Bool) (n : ℕ)
    (own other : ThinPairFactorsWord) : ThinPairFactorsPort → ThinPairFactorsWord :=
  thinPairFactorsTapes bits n n.bits (if useDimension then other else own) (if useDimension then own else other)

private def thinPairFactorsInner (bits : List Bool) (n : ℕ) (answer : ThinPairFactorsWord)
    (port : Fin 9) : ThinPairFactorsWord :=
  if port=0 then bits.map thinPairFactorsBit else if port=1 then thinPairFactorsTallies n else if port=8 then answer else []

private theorem thinPairFactorsPlaced (useDimension : Bool) (bits : List Bool) (n : ℕ) (answer other : ThinPairFactorsWord) :
    StackIndexEmbedding.tapesAt (thinPairFactorsSlots useDimension)
      (thinPairFactorsInner (thinPairFactorsArgument useDimension bits n) n answer)
      (thinPairFactorsOuter useDimension bits n [] other) =
      thinPairFactorsOuter useDimension bits n answer other := by
  funext port
  by_cases mounted : ∃ i, thinPairFactorsSlots useDimension i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    cases useDimension <;> fin_cases i <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i same => mounted ⟨i,same⟩)]
    cases useDimension
    · have off : port≠12 := fun same => mounted ⟨8,same.symm⟩
      simp [thinPairFactorsOuter,thinPairFactorsTapes,off]
    · have off : port≠13 := fun same => mounted ⟨8,same.symm⟩
      simp only [thinPairFactorsOuter,thinPairFactorsTapes,off,ite_false,ite_true]

private noncomputable def thinPairFactorsRunOne (useDimension : Bool) (bits : List Bool) (n : ℕ)
    (other : ThinPairFactorsWord) :
    let word := thinPairFactorsArgument useDimension bits n
    let value := thinRoundingFactor n (min n (binaryWordValue word))
    ThinPairFactorsRun
      (thinPairFactorsCfg (some (thinPairFactorsFactorEntry useDimension)) (thinPairFactorsOuter useDimension bits n [] other))
      (thinPairFactorsCfg (some (thinPairFactorsAfter useDimension))
        (thinPairFactorsOuter useDimension bits n (thinPairFactorsTallies value) other))
      ((2*n+7)*word.length+63*n+62) := by
  intro word value
  let extra := thinPairFactorsOuter useDimension bits n [] other
  let first := steinerUnaryThinFactorTalliesStart word n
  let last := steinerUnaryThinFactorTalliesHalted word n value
  have run := StackIndexEmbedding.mountedReturn_run (thinPairFactorsSlots useDimension)
    (thinPairFactorsWorkerTag useDimension) (thinPairFactorsAfter useDimension) extra
    (base := ThinPairFactorsWorker.m) (host := thinPairFactorsProgram) (fun _ => rfl)
    (steinerUnaryThinFactorTalliesMachine_run word n)
  change ThinPairFactorsRun
    ⟨some (thinPairFactorsFactorEntry useDimension),thinPairFactorsInitial,
      StackIndexEmbedding.tapesAt (thinPairFactorsSlots useDimension) (fun i => (first.stk i).map id) extra⟩
    ⟨some (thinPairFactorsAfter useDimension),thinPairFactorsInitial,
      StackIndexEmbedding.tapesAt (thinPairFactorsSlots useDimension) (fun i => (last.stk i).map id) extra⟩ _ at run
  simp only [List.map_id] at run
  have inputChart : first.stk=thinPairFactorsInner word n [] := by funext i; fin_cases i <;> rfl
  have outputChart : last.stk=thinPairFactorsInner word n (thinPairFactorsTallies value) := by
    funext i
    fin_cases i <;> rfl
  rw [inputChart,outputChart] at run
  simp only [word,extra,thinPairFactorsPlaced] at run
  exact run

/-- Compute the admission word and exact original and admission factors without supplied factor rows. -/
noncomputable def steinerUnaryThinRoundingFactorPairMachine_run (bits : List Bool) (n : ℕ) :
    let A := thinRoundingFactor n (min n (binaryWordValue bits))
    let B := thinRoundingFactor n n
    ThinPairFactorsRun (steinerUnaryThinRoundingFactorPairStart bits n)
      (steinerUnaryThinRoundingFactorPairHalted bits n A B)
      ((2*n+7)*bits.length+2*n^2+139*n+129) := by
  intro A B
  have cloned := thinPairFactorsClone bits n
  have dimension := thinPairFactorsEncode bits n
  have first := thinPairFactorsRunOne false bits n []
  have second := thinPairFactorsRunOne true bits n (thinPairFactorsTallies A)
  simp only [thinPairFactorsAfter,thinPairFactorsArgument,thinPairFactorsOuter,steinerUnaryBinaryWord_value,min_self,
    Bool.false_eq_true,ite_false,ite_true]
    at first second
  have finish : ThinPairFactorsRun
      (thinPairFactorsCfg (some .finish) (thinPairFactorsTapes bits n n.bits (thinPairFactorsTallies A) (thinPairFactorsTallies B)))
      (steinerUnaryThinRoundingFactorPairHalted bits n A B) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinPairFactorsThen (thinPairFactorsThen (thinPairFactorsThen (thinPairFactorsThen cloned dimension) first) second) finish
  have lengthLe : n.bits.length≤n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  calc
    _ ≤ (2*n+2)+(4*n+2)+((2*n+7)*bits.length+63*n+62)+((2*n+7)*n+63*n+62)+1 := by
      have bound := Nat.mul_le_mul_left (2*n+7) lengthLe
      omega
    _ = _ := by ring

end OnlineReachabilityPreservers
