import OnlineReachabilityPreservers.SteinerRate
import OnlineReachabilityPreservers.SteinerUnaryFifthRootMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Compute the exact early-phase cutoff from the original unary vertex count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev EarlyCutoffPower := steinerUnaryPowerMachine
private abbrev EarlyCutoffRoot := steinerUnaryFifthRootMachine
private instance : Fintype EarlyCutoffPower.Λ := EarlyCutoffPower.ΛFin
private instance : Fintype EarlyCutoffPower.σ := EarlyCutoffPower.σFin
private instance : Fintype EarlyCutoffRoot.Λ := EarlyCutoffRoot.ΛFin
private instance : Fintype EarlyCutoffRoot.σ := EarlyCutoffRoot.σFin

private inductive EarlyCutoffMove where
  | archiveCap | feedValue | prefixCap | prefixValue
  deriving DecidableEq
private instance : Fintype EarlyCutoffMove where
  elems := {.archiveCap,.feedValue,.prefixCap,.prefixValue}
  complete part := by cases part <;> decide

private inductive EarlyCutoffLabel where
  | copy | restore | prepareSquare | move (part : EarlyCutoffMove)
  | power (square : Bool) (label : EarlyCutoffPower.Λ) | root (label : EarlyCutoffRoot.Λ) | increment
  deriving Fintype

private abbrev EarlyCutoffRegister := Option Bool × EarlyCutoffPower.σ × EarlyCutoffRoot.σ
private abbrev EarlyCutoffCode := StackMachineTag.Program (Fin 13) Bool EarlyCutoffLabel EarlyCutoffRegister
private def earlyCutoffRegister (seen : Option Bool) : EarlyCutoffRegister :=
  (seen,EarlyCutoffPower.initialState,EarlyCutoffRoot.initialState)
private def earlyCutoffInitial := earlyCutoffRegister none
private def earlyCutoffExponent (square : Bool) : ℕ := if square then 2 else 6
private def earlyCutoffPowerEntry (square : Bool) : EarlyCutoffLabel := .power square EarlyCutoffPower.main
private def earlyCutoffPowerExit (square : Bool) : EarlyCutoffLabel := if square then .move .archiveCap else .move .prefixCap
private def earlyCutoffRootEntry : EarlyCutoffLabel := .root EarlyCutoffRoot.main
private def earlyCutoffPowerSlots : Fin 8 ↪ Fin 13 := Fin.castLEEmb (by decide)
private def earlyCutoffRootSlots : Fin 11 ↪ Fin 13 := Fin.castLEEmb (by decide)

private def earlyCutoffPowerTag (square : Bool) :
    StackMachineTag Bool Bool EarlyCutoffPower.Λ EarlyCutoffLabel EarlyCutoffPower.σ EarlyCutoffRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .power square
  writeRegister r := (none,r,EarlyCutoffRoot.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCutoffRootTag :
    StackMachineTag Bool Bool EarlyCutoffRoot.Λ EarlyCutoffLabel EarlyCutoffRoot.σ EarlyCutoffRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .root
  writeRegister r := (none,EarlyCutoffPower.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCutoffCopy : StackWordCopy (Fin 13) Bool EarlyCutoffLabel EarlyCutoffRegister where
  source := 0
  scratch := 12
  destination := 11
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .prepareSquare
  initial := earlyCutoffInitial
  record := earlyCutoffRegister
  read := Prod.fst
  read_record _ := rfl

private def earlyCutoffMove (source destination : Fin 13) (apart : source ≠ destination)
    (insert : List Bool) (part : EarlyCutoffMove) (after : EarlyCutoffLabel) :
    StackPrefixMove (Fin 13) Bool EarlyCutoffLabel EarlyCutoffRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := insert
  again := .move part
  after := some after
  initial := earlyCutoffInitial
  record := earlyCutoffRegister
  read := Prod.fst
  read_record _ := rfl

private def earlyCutoffMovePart : EarlyCutoffMove → StackPrefixMove (Fin 13) Bool EarlyCutoffLabel EarlyCutoffRegister
  | .archiveCap => earlyCutoffMove 4 12 (by decide) [] .archiveCap (.move .feedValue)
  | .feedValue => earlyCutoffMove 11 0 (by decide) (encodeSteinerUnaryPowerInput 6 0) .feedValue (earlyCutoffPowerEntry false)
  | .prefixCap => earlyCutoffMove 12 0 (by decide) [false] .prefixCap (.move .prefixValue)
  | .prefixValue => earlyCutoffMove 4 0 (by decide) [] .prefixValue earlyCutoffRootEntry

private def earlyCutoffProgram : EarlyCutoffLabel → EarlyCutoffCode
  | .copy => earlyCutoffCopy.scanCode
  | .restore => earlyCutoffCopy.restorePart.code
  | .prepareSquare => push 0 (fun _ => false) <| push 0 (fun _ => true) <| push 0 (fun _ => true) <|
      goto fun _ => earlyCutoffPowerEntry true
  | .move part => (earlyCutoffMovePart part).code
  | .power square label => StackIndexEmbedding.statement earlyCutoffPowerSlots
      ((earlyCutoffPowerTag square).returningStatement (earlyCutoffPowerExit square) (EarlyCutoffPower.m label))
  | .root label => StackIndexEmbedding.statement earlyCutoffRootSlots
      (earlyCutoffRootTag.returningStatement .increment (EarlyCutoffRoot.m label))
  | .increment => push 0 (fun _ => true) halt

/-- Compute (\lfloor n^{6/5}\rfloor+1) by two powers, a bounded fifth root, and one tally. -/
abbrev steinerUnaryEarlyCutoffMachine : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := EarlyCutoffLabel
  main := .copy
  σ := EarlyCutoffRegister
  initialState := earlyCutoffInitial
  m := earlyCutoffProgram

/-- The input keeps the vertex count, including isolated vertices. -/
def encodeSteinerUnaryEarlyCutoff (n : ℕ) : List Bool := List.replicate n true

/-- The result is the exact early count used in the Section 5 composition. -/
def steinerUnaryEarlyCutoffAnswer (n : ℕ) : List Bool := List.replicate (steinerEarlyCutoff n) true

private abbrev EarlyCutoffHost := steinerUnaryEarlyCutoffMachine
private def earlyCutoffTapes (live powered base cap : List Bool) : Fin 13 → List Bool :=
  fun slot => if slot = 0 then live else if slot = 4 then powered else if slot = 11 then base else if slot = 12 then cap else []

private def earlyCutoffCfg (label : Option EarlyCutoffLabel) (live powered base cap : List Bool) : EarlyCutoffHost.Cfg :=
  ⟨label,earlyCutoffInitial,earlyCutoffTapes live powered base cap⟩

private abbrev EarlyCutoffRun (first last : EarlyCutoffHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime EarlyCutoffHost.step first (some last) ticks

private def earlyCutoffTick {first last : EarlyCutoffHost.Cfg} (step : EarlyCutoffHost.step first = some last) :
    EarlyCutoffRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def earlyCutoffThen {first middle last : EarlyCutoffHost.Cfg} {x y : ℕ}
    (before : EarlyCutoffRun first middle x) (after : EarlyCutoffRun middle last y) : EarlyCutoffRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem earlyCutoffSetLive (live powered base cap word : List Bool) :
    Function.update (earlyCutoffTapes live powered base cap) 0 word = earlyCutoffTapes word powered base cap := by
  funext slot
  fin_cases slot <;> rfl

private theorem earlyCutoffSetPowered (live powered base cap word : List Bool) :
    Function.update (earlyCutoffTapes live powered base cap) 4 word = earlyCutoffTapes live word base cap := by
  funext slot
  fin_cases slot <;> rfl

private theorem earlyCutoffSetBase (live powered base cap word : List Bool) :
    Function.update (earlyCutoffTapes live powered base cap) 11 word = earlyCutoffTapes live powered word cap := by
  funext slot
  fin_cases slot <;> rfl

private theorem earlyCutoffSetCap (live powered base cap word : List Bool) :
    Function.update (earlyCutoffTapes live powered base cap) 12 word = earlyCutoffTapes live powered base word := by
  funext slot
  fin_cases slot <;> rfl

private theorem earlyCutoffPowerInput (exponent n : ℕ) :
    encodeSteinerUnaryPowerInput exponent n =
      List.replicate exponent true++false::encodeSteinerUnaryEarlyCutoff n := rfl

private def earlyCutoffPrepare (n : ℕ) :
    let raw := encodeSteinerUnaryEarlyCutoff n
    EarlyCutoffRun (earlyCutoffCfg (some .copy) raw [] [] [])
      (earlyCutoffCfg (some (earlyCutoffPowerEntry true)) (encodeSteinerUnaryPowerInput 2 n) [] raw []) (2*n+3) := by
  intro raw
  let tapes := earlyCutoffTapes raw [] [] []
  have copy := earlyCutoffCopy.run (host := earlyCutoffProgram) rfl rfl raw tapes rfl rfl
  change EarlyCutoffRun (earlyCutoffCfg (some .copy) raw [] [] [])
    ⟨some .prepareSquare,earlyCutoffInitial,Function.update tapes 11 (raw.reverse++[])⟩ (2*raw.length+2) at copy
  simp only [tapes,List.append_nil,raw,encodeSteinerUnaryEarlyCutoff,List.reverse_replicate,List.length_replicate,earlyCutoffSetBase] at copy
  have prepared : EarlyCutoffRun (earlyCutoffCfg (some .prepareSquare) raw [] raw [])
      (earlyCutoffCfg (some (earlyCutoffPowerEntry true)) (encodeSteinerUnaryPowerInput 2 n) [] raw []) 1 := by
    apply earlyCutoffTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (earlyCutoffPowerEntry true)) earlyCutoffInitial)
    funext slot
    fin_cases slot <;> rfl
  simpa only [earlyCutoffCfg,raw,encodeSteinerUnaryEarlyCutoff,show 2*n+2+1 = 2*n+3 by omega] using earlyCutoffThen copy prepared

private noncomputable def earlyCutoffPowerRun (square : Bool) (n : ℕ) (base cap : List Bool) :
    let exponent := earlyCutoffExponent square
    let input := encodeSteinerUnaryPowerInput exponent n
    let output := steinerUnaryPowerAnswer exponent n
    EarlyCutoffRun (earlyCutoffCfg (some (earlyCutoffPowerEntry square)) input [] base cap)
      (earlyCutoffCfg (some (earlyCutoffPowerExit square)) [] output base cap)
      (steinerUnaryPowerTime exponent input.length) := by
  intro exponent input output
  let extra := earlyCutoffTapes [] [] base cap
  have vacant : ∀ k, extra (earlyCutoffPowerSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton earlyCutoffPowerSlots (earlyCutoffPowerTag square) (earlyCutoffPowerExit square) extra vacant rfl
    (initList EarlyCutoffPower input) 0 input (earlyCutoffPowerEntry square) earlyCutoffInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton earlyCutoffPowerSlots (earlyCutoffPowerTag square) (earlyCutoffPowerExit square) extra vacant rfl
    (haltList EarlyCutoffPower output) 4 output (earlyCutoffPowerExit square) earlyCutoffInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run earlyCutoffPowerSlots (earlyCutoffPowerTag square) (earlyCutoffPowerExit square) extra
    (base := EarlyCutoffPower.m) (host := earlyCutoffProgram) (fun _ => rfl)
    (steinerUnaryPowerMachine_run exponent n)
  change EarlyCutoffRun
    (StackIndexEmbedding.mountedReturn earlyCutoffPowerSlots (earlyCutoffPowerTag square) (earlyCutoffPowerExit square) extra (initList EarlyCutoffPower input))
    (StackIndexEmbedding.mountedReturn earlyCutoffPowerSlots (earlyCutoffPowerTag square) (earlyCutoffPowerExit square) extra (haltList EarlyCutoffPower output))
    (steinerUnaryPowerTime exponent input.length) at run
  rw [start,stop] at run
  simpa only [show earlyCutoffPowerSlots 0 = 0 by rfl,show earlyCutoffPowerSlots 4 = 4 by rfl,extra,earlyCutoffSetLive,
    earlyCutoffSetPowered,earlyCutoffCfg] using run

private noncomputable def earlyCutoffRootRun (n : ℕ) :
    let input := encodeSteinerUnaryFifthRoot (n^6,n^2)
    let output := steinerUnaryFifthRootAnswer (n^6,n^2)
    EarlyCutoffRun (earlyCutoffCfg (some earlyCutoffRootEntry) input [] [] [])
      (earlyCutoffCfg (some .increment) output [] [] []) (steinerUnaryFifthRootTime input.length) := by
  intro input output
  let extra := earlyCutoffTapes [] [] [] []
  have vacant : ∀ k, extra (earlyCutoffRootSlots k) = [] := by
    intro k
    fin_cases k <;> rfl
  have start := StackIndexEmbedding.mountedReturn_singleton earlyCutoffRootSlots earlyCutoffRootTag .increment extra vacant rfl
    (initList EarlyCutoffRoot input) 0 input earlyCutoffRootEntry earlyCutoffInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton earlyCutoffRootSlots earlyCutoffRootTag .increment extra vacant rfl
    (haltList EarlyCutoffRoot output) 0 output .increment earlyCutoffInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run earlyCutoffRootSlots earlyCutoffRootTag .increment extra
    (base := EarlyCutoffRoot.m) (host := earlyCutoffProgram) (fun _ => rfl)
    (steinerUnaryFifthRootMachine_run (n^6,n^2))
  change EarlyCutoffRun
    (StackIndexEmbedding.mountedReturn earlyCutoffRootSlots earlyCutoffRootTag .increment extra (initList EarlyCutoffRoot input))
    (StackIndexEmbedding.mountedReturn earlyCutoffRootSlots earlyCutoffRootTag .increment extra (haltList EarlyCutoffRoot output))
    (steinerUnaryFifthRootTime input.length) at run
  rw [start,stop] at run
  simpa only [show earlyCutoffRootSlots 0 = 0 by rfl,extra,earlyCutoffSetLive,earlyCutoffCfg] using run

private def earlyCutoffFeedSixthPower (n : ℕ) :
    let base := encodeSteinerUnaryEarlyCutoff n
    let square := steinerUnaryPowerAnswer 2 n
    EarlyCutoffRun (earlyCutoffCfg (some (.move .archiveCap)) [] square base [])
      (earlyCutoffCfg (some (earlyCutoffPowerEntry false)) (encodeSteinerUnaryPowerInput 6 n) [] [] square)
      (n^2+n+2) := by
  intro base square
  let first := earlyCutoffTapes [] square base []
  have save := (earlyCutoffMovePart .archiveCap).runAll (host := earlyCutoffProgram) rfl square first rfl rfl
  change EarlyCutoffRun (earlyCutoffCfg (some (.move .archiveCap)) [] square base [])
    ⟨some (.move .feedValue),earlyCutoffInitial,Function.update (Function.update first 12 ([]++square.reverse++[])) 4 []⟩
    (square.length+1) at save
  have squareReverse : square.reverse = square := List.reverse_replicate
  have squareLength : square.length = n^2 := List.length_replicate
  simp only [first,List.nil_append,List.append_nil,squareReverse,squareLength,earlyCutoffSetCap,earlyCutoffSetPowered] at save
  let second := earlyCutoffTapes [] [] base square
  have feed := (earlyCutoffMovePart .feedValue).runAll (host := earlyCutoffProgram) rfl base second rfl rfl
  change EarlyCutoffRun (earlyCutoffCfg (some (.move .feedValue)) [] [] base square)
    ⟨some (earlyCutoffPowerEntry false),earlyCutoffInitial,Function.update (Function.update second 0
      (encodeSteinerUnaryPowerInput 6 0++base.reverse++[])) 11 []⟩ (base.length+1) at feed
  have baseReverse : base.reverse = base := List.reverse_replicate
  have baseLength : base.length = n := List.length_replicate
  have input : encodeSteinerUnaryPowerInput 6 0++base = encodeSteinerUnaryPowerInput 6 n := by
    simp only [earlyCutoffPowerInput,encodeSteinerUnaryEarlyCutoff,base,List.replicate_zero,List.append_assoc,List.cons_append,List.nil_append]
  simp only [second,List.append_nil,baseReverse,baseLength,input,earlyCutoffSetLive,earlyCutoffSetBase] at feed
  simpa only [earlyCutoffCfg,show n^2+1+(n+1) = n^2+n+2 by omega] using earlyCutoffThen save feed

private def earlyCutoffFeedRoot (n : ℕ) :
    let square := steinerUnaryPowerAnswer 2 n
    let value := steinerUnaryPowerAnswer 6 n
    EarlyCutoffRun (earlyCutoffCfg (some (.move .prefixCap)) [] value [] square)
      (earlyCutoffCfg (some earlyCutoffRootEntry) (encodeSteinerUnaryFifthRoot (n^6,n^2)) [] [] []) (n^2+n^6+2) := by
  intro square value
  let first := earlyCutoffTapes [] value [] square
  have stageCap := (earlyCutoffMovePart .prefixCap).runAll (host := earlyCutoffProgram) rfl square first rfl rfl
  change EarlyCutoffRun (earlyCutoffCfg (some (.move .prefixCap)) [] value [] square)
    ⟨some (.move .prefixValue),earlyCutoffInitial,Function.update (Function.update first 0 ([false]++square.reverse++[])) 12 []⟩
    (square.length+1) at stageCap
  have squareReverse : square.reverse = square := List.reverse_replicate
  have squareLength : square.length = n^2 := List.length_replicate
  simp only [first,List.append_nil,List.singleton_append,squareReverse,squareLength,earlyCutoffSetLive,earlyCutoffSetCap] at stageCap
  let second := earlyCutoffTapes (false::square) value [] []
  have stageValue := (earlyCutoffMovePart .prefixValue).runAll (host := earlyCutoffProgram) rfl value second rfl rfl
  change EarlyCutoffRun (earlyCutoffCfg (some (.move .prefixValue)) (false::square) value [] [])
    ⟨some earlyCutoffRootEntry,earlyCutoffInitial,Function.update (Function.update second 0 ([]++value.reverse++false::square)) 4 []⟩
    (value.length+1) at stageValue
  have valueReverse : value.reverse = value := List.reverse_replicate
  have valueLength : value.length = n^6 := List.length_replicate
  simp only [second,List.nil_append,valueReverse,valueLength,earlyCutoffSetLive,earlyCutoffSetPowered] at stageValue
  have input : value++false::square = encodeSteinerUnaryFifthRoot (n^6,n^2) := rfl
  simpa only [earlyCutoffCfg,input,show n^2+1+(n^6+1) = n^2+n^6+2 by omega] using earlyCutoffThen stageCap stageValue

private def earlyCutoffIncrement (n : ℕ) :
    EarlyCutoffRun (earlyCutoffCfg (some .increment) (steinerUnaryFifthRootAnswer (n^6,n^2)) [] [] [])
      (earlyCutoffCfg none (steinerUnaryEarlyCutoffAnswer n) [] [] []) 1 := by
  apply earlyCutoffTick
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none earlyCutoffInitial)
  funext slot
  fin_cases slot <;> rfl

/-- The three verified unary workers compose with polynomial-sized intermediate words. -/
noncomputable def steinerUnaryEarlyCutoffClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  (steinerUnaryPowerMachine_polytime 2).time.comp (X+Polynomial.C 3)+
    (steinerUnaryPowerMachine_polytime 6).time.comp (X+Polynomial.C 7)+
    steinerUnaryFifthRootMachine_polytime.time.comp (X^6+X^2+Polynomial.C 1)+
    Polynomial.C 3*X+Polynomial.C 2*X^2+X^6+Polynomial.C 8

/-- Compute the formalization’s integer cutoff for any original vertex count in polynomial time. -/
noncomputable def steinerUnaryEarlyCutoffMachine_run (n : ℕ) :
    let input := encodeSteinerUnaryEarlyCutoff n
    TM2OutputsInTime steinerUnaryEarlyCutoffMachine input (some (steinerUnaryEarlyCutoffAnswer n))
      (steinerUnaryEarlyCutoffClock.eval input.length) := by
  intro input
  let squareInput := encodeSteinerUnaryPowerInput 2 n
  let valueInput := encodeSteinerUnaryPowerInput 6 n
  let rootInput := encodeSteinerUnaryFifthRoot (n^6,n^2)
  let output := steinerUnaryEarlyCutoffAnswer n
  have start := earlyCutoffPrepare n
  have square := earlyCutoffPowerRun true n input []
  have feedValue := earlyCutoffFeedSixthPower n
  have sixth := earlyCutoffPowerRun false n [] (steinerUnaryPowerAnswer 2 n)
  have feedRoot := earlyCutoffFeedRoot n
  have root := earlyCutoffRootRun n
  have increment := earlyCutoffIncrement n
  have run := earlyCutoffThen (earlyCutoffThen (earlyCutoffThen (earlyCutoffThen (earlyCutoffThen (earlyCutoffThen
    start square) feedValue) sixth) feedRoot) root) increment
  change EarlyCutoffRun (earlyCutoffCfg (some .copy) input [] [] []) (earlyCutoffCfg none output [] [] [])
    (2*n+3+steinerUnaryPowerTime 2 squareInput.length+(n^2+n+2)+steinerUnaryPowerTime 6 valueInput.length+
      (n^2+n^6+2)+steinerUnaryFifthRootTime rootInput.length+1) at run
  have begin : earlyCutoffCfg (some .copy) input [] [] [] = initList EarlyCutoffHost input := by
    apply congrArg (TM2.Cfg.mk (some EarlyCutoffLabel.copy) earlyCutoffInitial)
    funext slot
    fin_cases slot <;> rfl
  have finish : earlyCutoffCfg none output [] [] [] = haltList EarlyCutoffHost output := by
    apply congrArg (TM2.Cfg.mk none earlyCutoffInitial)
    funext slot
    fin_cases slot <;> rfl
  rw [begin,finish] at run
  have inputLength : input.length = n := List.length_replicate
  have squareLength : squareInput.length = n+3 := by
    simp only [squareInput,earlyCutoffPowerInput,encodeSteinerUnaryEarlyCutoff,List.length_append,List.length_replicate,List.length_cons]
    omega
  have valueLength : valueInput.length = n+7 := by
    simp only [valueInput,earlyCutoffPowerInput,encodeSteinerUnaryEarlyCutoff,List.length_append,List.length_replicate,List.length_cons]
    omega
  have rootLength : rootInput.length = n^6+n^2+1 := by
    change (List.replicate (n^6) true++false::List.replicate (n^2) true).length = _
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  rw [squareLength,valueLength,rootLength] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryEarlyCutoffClock,inputLength,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_comp,steinerUnaryPowerTime_eval,steinerUnaryFifthRootTime_eval]
  omega

end OnlineReachabilityPreservers
