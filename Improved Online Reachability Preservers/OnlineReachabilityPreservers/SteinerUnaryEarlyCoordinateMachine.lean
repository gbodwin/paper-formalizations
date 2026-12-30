import OnlineReachabilityPreservers.SteinerUnaryBitWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryFactorProductMachine
import OnlineReachabilityPreservers.SteinerUnaryPowerMachine

/-! Prepare the exact five early seed coordinate operands from the two input dimensions. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev EarlyBitWidth := steinerUnaryBitWidthMachine
private abbrev EarlyHistoryCount := steinerUnaryHistoryCountMachine
private abbrev EarlyFactorProduct := steinerUnaryFactorProductMachine
private instance : Fintype EarlyBitWidth.Λ := EarlyBitWidth.ΛFin
private instance : Fintype EarlyBitWidth.σ := EarlyBitWidth.σFin
private instance : Fintype EarlyHistoryCount.Λ := EarlyHistoryCount.ΛFin
private instance : Fintype EarlyHistoryCount.σ := EarlyHistoryCount.σFin
private instance : Fintype EarlyFactorProduct.Λ := EarlyFactorProduct.ΛFin
private instance : Fintype EarlyFactorProduct.σ := EarlyFactorProduct.σFin

private inductive EarlyCoordinateLabel where
  | count | width | feedLog | bitWidth (label : EarlyBitWidth.Λ) | archiveLog | feedHistory
  | history (label : EarlyHistoryCount.Λ) | beginFactors | stageHistory | stageWidth | stageCount | stageLog
  | product (label : EarlyFactorProduct.Λ)
  deriving Fintype

private abbrev EarlyCoordinateRegister := Option Bool × EarlyBitWidth.σ × EarlyHistoryCount.σ × EarlyFactorProduct.σ
private abbrev EarlyCoordinateProgram := StackMachineTag.Program (Fin 13) Bool EarlyCoordinateLabel EarlyCoordinateRegister

private def earlyCoordinateInitial : EarlyCoordinateRegister :=
  (none,EarlyBitWidth.initialState,EarlyHistoryCount.initialState,EarlyFactorProduct.initialState)
private def earlyCoordinateNext (label : EarlyCoordinateLabel) : EarlyCoordinateProgram :=
  load (fun _ => earlyCoordinateInitial) (goto fun _ => label)
private def earlyCoordinatePop (slot : Fin 13) (code : EarlyCoordinateProgram) : EarlyCoordinateProgram :=
  pop slot (fun _ seen => (seen,EarlyBitWidth.initialState,EarlyHistoryCount.initialState,EarlyFactorProduct.initialState)) code
private def earlyCoordinatePush (slot : Fin 13) (code : EarlyCoordinateProgram) : EarlyCoordinateProgram := push slot (fun _ => true) code
private def earlyCoordinateField (code : EarlyCoordinateProgram) : EarlyCoordinateProgram := push 0 (fun _ => false) code

private def earlyCoordinateConstant : ℕ → EarlyCoordinateProgram → EarlyCoordinateProgram
  | 0, code => code
  | n+1, code => earlyCoordinatePush 0 (earlyCoordinateConstant n code)

private def earlyCoordinateTransfer (source dest : Fin 13) (again : EarlyCoordinateLabel)
    (finish : EarlyCoordinateProgram) : EarlyCoordinateProgram :=
  earlyCoordinatePop source <| branch (fun r => r.1.isSome) (earlyCoordinatePush dest (earlyCoordinateNext again)) finish

private def earlyCoordinateSlots (k : ℕ) (fits : k ≤ 13) : Fin k ↪ Fin 13 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) h)

private abbrev earlyCoordinateWidthSlots := earlyCoordinateSlots 3 (by decide)
private abbrev earlyCoordinateHistorySlots := earlyCoordinateSlots 8 (by decide)
private abbrev earlyCoordinateProductSlots := earlyCoordinateSlots 7 (by decide)

private def earlyCoordinateWidthTag :
    StackMachineTag Bool Bool EarlyBitWidth.Λ EarlyCoordinateLabel EarlyBitWidth.σ EarlyCoordinateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,EarlyHistoryCount.initialState,EarlyFactorProduct.initialState)
  readRegister r := r.2.1
  writeLabel := .bitWidth
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCoordinateHistoryTag :
    StackMachineTag Bool Bool EarlyHistoryCount.Λ EarlyCoordinateLabel EarlyHistoryCount.σ EarlyCoordinateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,EarlyBitWidth.initialState,r,EarlyFactorProduct.initialState)
  readRegister r := r.2.2.1
  writeLabel := .history
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCoordinateProductTag :
    StackMachineTag Bool Bool EarlyFactorProduct.Λ EarlyCoordinateLabel EarlyFactorProduct.σ EarlyCoordinateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,EarlyBitWidth.initialState,EarlyHistoryCount.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .product
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyCoordinateWidthCode : EarlyCoordinateLabel → StackMachineTag.Program (Fin 3) Bool EarlyCoordinateLabel EarlyCoordinateRegister
  | .bitWidth label => earlyCoordinateWidthTag.returningStatement .archiveLog (EarlyBitWidth.m label)
  | _ => halt

private def earlyCoordinateHistoryCode : EarlyCoordinateLabel → StackMachineTag.Program (Fin 8) Bool EarlyCoordinateLabel EarlyCoordinateRegister
  | .history label => earlyCoordinateHistoryTag.returningStatement .beginFactors (EarlyHistoryCount.m label)
  | _ => halt

private def earlyCoordinateProductCode : EarlyCoordinateLabel → StackMachineTag.Program (Fin 7) Bool EarlyCoordinateLabel EarlyCoordinateRegister
  | .product label => earlyCoordinateProductTag.statement (EarlyFactorProduct.m label)
  | _ => halt

private def earlyCoordinateWidthStart : EarlyCoordinateLabel := .bitWidth EarlyBitWidth.main
private def earlyCoordinateHistoryStart : EarlyCoordinateLabel := .history EarlyHistoryCount.main
private def earlyCoordinateProductStart : EarlyCoordinateLabel := .product EarlyFactorProduct.main

private def earlyCoordinateProgram (h : ℕ) : EarlyCoordinateLabel → EarlyCoordinateProgram
  | .count => earlyCoordinatePop 0 <| branch (fun r => r.1 == some true)
      (earlyCoordinatePush 8 <| earlyCoordinatePush 9 <| earlyCoordinatePush 10 (earlyCoordinateNext .count))
      (earlyCoordinateNext .width)
  | .width => earlyCoordinateTransfer 0 11 .width (earlyCoordinateNext .feedLog)
  | .feedLog => earlyCoordinateTransfer 10 0 .feedLog (earlyCoordinateNext earlyCoordinateWidthStart)
  | .bitWidth label => StackIndexEmbedding.statement earlyCoordinateWidthSlots (earlyCoordinateWidthCode (.bitWidth label))
  | .archiveLog => earlyCoordinateTransfer 2 12 .archiveLog (earlyCoordinateNext .feedHistory)
  | .feedHistory => earlyCoordinateTransfer 9 0 .feedHistory
      (earlyCoordinateField (earlyCoordinateConstant h (earlyCoordinateNext earlyCoordinateHistoryStart)))
  | .history label => StackIndexEmbedding.statement earlyCoordinateHistorySlots (earlyCoordinateHistoryCode (.history label))
  | .beginFactors => earlyCoordinateField (earlyCoordinatePush 0 (earlyCoordinateNext .stageHistory))
  | .stageHistory => earlyCoordinatePop 4 <| branch (fun r => r.1.isSome)
      (earlyCoordinatePush 0 <| earlyCoordinatePush 0 (earlyCoordinateNext .stageHistory))
      (earlyCoordinateField (earlyCoordinateNext .stageWidth))
  | .stageWidth => earlyCoordinateTransfer 11 0 .stageWidth (earlyCoordinateField (earlyCoordinateNext .stageCount))
  | .stageCount => earlyCoordinateTransfer 8 0 .stageCount (earlyCoordinateField (earlyCoordinateNext .stageLog))
  | .stageLog => earlyCoordinateTransfer 12 0 .stageLog
      (earlyCoordinateField (earlyCoordinateConstant (16*(h+1)^2) (earlyCoordinateNext earlyCoordinateProductStart)))
  | .product label => StackIndexEmbedding.statement earlyCoordinateProductSlots (earlyCoordinateProductCode (.product label))

/-- Derive the two variable factors from the vertex count and join them
with the original operands for the five-factor seed-coordinate product. -/
abbrev steinerUnaryEarlyCoordinateMachine (h : ℕ) : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := EarlyCoordinateLabel
  main := .count
  σ := EarlyCoordinateRegister
  initialState := earlyCoordinateInitial
  m := earlyCoordinateProgram h

private def earlyCoordinateTallies (n : ℕ) : List Bool := List.replicate n true

private def earlyCoordinateTapes (word width histories count historyIn logIn suppliedWidth storedLog : List Bool) : Fin 13 → List Bool :=
  ![word,[],width,[],histories,[],[],[],count,historyIn,logIn,suppliedWidth,storedLog]

private def earlyCoordinateCfg (h : ℕ) (label : Option EarlyCoordinateLabel)
    (word width histories count historyIn logIn suppliedWidth storedLog : List Bool) : (steinerUnaryEarlyCoordinateMachine h).Cfg :=
  ⟨label,earlyCoordinateInitial,earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog⟩

private abbrev EarlyCoordinateRun {h : ℕ} (a b : (steinerUnaryEarlyCoordinateMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryEarlyCoordinateMachine h).step a (some b) time

private def earlyCoordinateOne {h : ℕ} {a b : (steinerUnaryEarlyCoordinateMachine h).Cfg}
    (move : (steinerUnaryEarlyCoordinateMachine h).step a = some b) : EarlyCoordinateRun (h := h) a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def earlyCoordinateThen {h : ℕ} {a b c : (steinerUnaryEarlyCoordinateMachine h).Cfg} {x y : ℕ}
    (first : EarlyCoordinateRun (h := h) a b x) (second : EarlyCoordinateRun (h := h) b c y) : EarlyCoordinateRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def earlyCoordinateRelax {h : ℕ} {a b : (steinerUnaryEarlyCoordinateMachine h).Cfg} {x y : ℕ}
    (run : EarlyCoordinateRun (h := h) a b x) (bound : x ≤ y) : EarlyCoordinateRun (h := h) a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem earlyCoordinateUpdate0 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 0 new = earlyCoordinateTapes new width histories count historyIn logIn suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate2 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 2 new = earlyCoordinateTapes word new histories count historyIn logIn suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate4 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 4 new = earlyCoordinateTapes word width new count historyIn logIn suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate8 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 8 new = earlyCoordinateTapes word width histories new historyIn logIn suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate9 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 9 new = earlyCoordinateTapes word width histories count new logIn suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate10 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 10 new = earlyCoordinateTapes word width histories count historyIn new suppliedWidth storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate11 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 11 new = earlyCoordinateTapes word width histories count historyIn logIn new storedLog := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateUpdate12 (word width histories count historyIn logIn suppliedWidth storedLog new : List Bool) :
    Function.update (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) 12 new = earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth new := by
  funext i
  fin_cases i <;> simp [earlyCoordinateTapes,Function.update]

private theorem earlyCoordinateAppend_push (n : ℕ) (tail : List Bool) :
    earlyCoordinateTallies n++true::tail = earlyCoordinateTallies (n+1)++tail := by
  simp only [earlyCoordinateTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem earlyCoordinateConstant_steps (n : ℕ) (code : EarlyCoordinateProgram) (register : EarlyCoordinateRegister)
    (word width histories count historyIn logIn suppliedWidth storedLog : List Bool) :
    TM2.stepAux (earlyCoordinateConstant n code) register
        (earlyCoordinateTapes word width histories count historyIn logIn suppliedWidth storedLog) =
      TM2.stepAux code register (earlyCoordinateTapes (earlyCoordinateTallies n++word) width histories count historyIn logIn
        suppliedWidth storedLog) := by
  induction n generalizing word with
  | zero => rfl
  | succ n ih =>
    simp only [earlyCoordinateConstant,earlyCoordinatePush,TM2.stepAux,earlyCoordinateUpdate0]
    rw [ih,earlyCoordinateAppend_push]
    rfl

private theorem earlyCoordinateCount_push (h : ℕ) (word count historyIn logIn : List Bool) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateCfg h (some .count) (true::word) [] [] count historyIn logIn [] []) =
      some (earlyCoordinateCfg h (some .count) word [] [] (true::count) (true::historyIn) (true::logIn) [] []) := by
  simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
    earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate0,earlyCoordinateUpdate8,
    earlyCoordinateUpdate9,earlyCoordinateUpdate10]
  rfl

private theorem earlyCoordinateCount_end (h : ℕ) (word count historyIn logIn : List Bool) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateCfg h (some .count) (false::word) [] [] count historyIn logIn [] []) =
      some (earlyCoordinateCfg h (some .width) word [] [] count historyIn logIn [] []) := by
  simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
    earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate0,earlyCoordinateUpdate8,
    earlyCoordinateUpdate9,earlyCoordinateUpdate10]
  rfl

private def earlyCoordinateCount (h n : ℕ) (word count historyIn logIn : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .count) (earlyCoordinateTallies n++false::word) [] [] count historyIn logIn [] [])
      (earlyCoordinateCfg h (some .width) word [] [] (earlyCoordinateTallies n++count) (earlyCoordinateTallies n++historyIn)
        (earlyCoordinateTallies n++logIn) [] []) (n+1) := by
  induction n generalizing count historyIn logIn with
  | zero => exact earlyCoordinateOne (earlyCoordinateCount_end h word count historyIn logIn)
  | succ n ih =>
    have run := earlyCoordinateThen (earlyCoordinateOne (earlyCoordinateCount_push h _ count historyIn logIn))
      (ih (true::count) (true::historyIn) (true::logIn))
    rw [earlyCoordinateAppend_push,earlyCoordinateAppend_push,earlyCoordinateAppend_push] at run
    exact earlyCoordinateRelax run (by omega)

private def earlyCoordinateMoveAll (h : ℕ)
    (phase : List Bool → List Bool → (steinerUnaryEarlyCoordinateMachine h).Cfg)
    (done : List Bool → (steinerUnaryEarlyCoordinateMachine h).Cfg)
    (move : ∀ src dst, (steinerUnaryEarlyCoordinateMachine h).step (phase (true::src) dst) = some (phase src (true::dst)))
    (finish : ∀ dst, (steinerUnaryEarlyCoordinateMachine h).step (phase [] dst) = some (done dst))
    (n : ℕ) (dst : List Bool) :
    EarlyCoordinateRun (h := h) (phase (earlyCoordinateTallies n) dst) (done (earlyCoordinateTallies n++dst)) (n+1) := by
  induction n generalizing dst with
  | zero => exact earlyCoordinateOne (finish dst)
  | succ n ih =>
    have run := earlyCoordinateThen (earlyCoordinateOne (move _ dst)) (ih (true::dst))
    rw [earlyCoordinateAppend_push] at run
    exact earlyCoordinateRelax run (by omega)

private def earlyCoordinateReadWidth (h n : ℕ) (word count historyIn logIn : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .width) (earlyCoordinateTallies n) [] [] count historyIn logIn word [])
      (earlyCoordinateCfg h (some .feedLog) [] [] [] count historyIn logIn (earlyCoordinateTallies n++word) []) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .width) src [] [] count historyIn logIn dst [])
    (fun dst => earlyCoordinateCfg h (some .feedLog) [] [] [] count historyIn logIn dst []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate0, earlyCoordinateUpdate11]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate0, earlyCoordinateUpdate11]
    rfl

private def earlyCoordinateFeedLog (h n : ℕ) (word count historyIn suppliedWidth : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .feedLog) word [] [] count historyIn (earlyCoordinateTallies n) suppliedWidth [])
      (earlyCoordinateCfg h (some earlyCoordinateWidthStart) (earlyCoordinateTallies n++word) [] [] count historyIn [] suppliedWidth []) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .feedLog) dst [] [] count historyIn src suppliedWidth [])
    (fun dst => earlyCoordinateCfg h (some earlyCoordinateWidthStart) dst [] [] count historyIn [] suppliedWidth []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate10, earlyCoordinateUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate10, earlyCoordinateUpdate0]
    rfl

private def earlyCoordinateArchiveLog (h n : ℕ) (word count historyIn suppliedWidth : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .archiveLog) [] (earlyCoordinateTallies n) [] count historyIn [] suppliedWidth word)
      (earlyCoordinateCfg h (some .feedHistory) [] [] [] count historyIn [] suppliedWidth (earlyCoordinateTallies n++word)) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .archiveLog) [] src [] count historyIn [] suppliedWidth dst)
    (fun dst => earlyCoordinateCfg h (some .feedHistory) [] [] [] count historyIn [] suppliedWidth dst) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate2, earlyCoordinateUpdate12]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate2, earlyCoordinateUpdate12]
    rfl

private def earlyCoordinateFeedHistory (h n : ℕ) (word count suppliedWidth storedLog : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .feedHistory) word [] [] count (earlyCoordinateTallies n) [] suppliedWidth storedLog)
      (earlyCoordinateCfg h (some earlyCoordinateHistoryStart) (earlyCoordinateTallies h++false::(earlyCoordinateTallies n++word)) [] [] count [] [] suppliedWidth storedLog) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .feedHistory) dst [] [] count src [] suppliedWidth storedLog)
    (fun dst => earlyCoordinateCfg h (some earlyCoordinateHistoryStart) (earlyCoordinateTallies h++false::dst) [] [] count [] [] suppliedWidth storedLog) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate9, earlyCoordinateUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate9, earlyCoordinateUpdate0]
    rw [earlyCoordinateConstant_steps]
    rfl

private def earlyCoordinateStageWidth (h n : ℕ) (word count storedLog : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .stageWidth) word [] [] count [] [] (earlyCoordinateTallies n) storedLog)
      (earlyCoordinateCfg h (some .stageCount) (false::(earlyCoordinateTallies n++word)) [] [] count [] [] [] storedLog) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .stageWidth) dst [] [] count [] [] src storedLog)
    (fun dst => earlyCoordinateCfg h (some .stageCount) (false::dst) [] [] count [] [] [] storedLog) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate11, earlyCoordinateUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate11, earlyCoordinateUpdate0]
    rfl

private def earlyCoordinateStageCount (h n : ℕ) (word storedLog : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .stageCount) word [] [] (earlyCoordinateTallies n) [] [] [] storedLog)
      (earlyCoordinateCfg h (some .stageLog) (false::(earlyCoordinateTallies n++word)) [] [] [] [] [] [] storedLog) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .stageCount) dst [] [] src [] [] [] storedLog)
    (fun dst => earlyCoordinateCfg h (some .stageLog) (false::dst) [] [] [] [] [] [] storedLog) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate8, earlyCoordinateUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate8, earlyCoordinateUpdate0]
    rfl

private def earlyCoordinateStageLog (h n : ℕ) (word : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .stageLog) word [] [] [] [] [] [] (earlyCoordinateTallies n))
      (earlyCoordinateCfg h (some earlyCoordinateProductStart) (earlyCoordinateTallies (16*(h+1)^2)++false::(earlyCoordinateTallies n++word)) [] [] [] [] [] [] []) (n+1) := by
  refine earlyCoordinateMoveAll h (fun src dst => earlyCoordinateCfg h (some .stageLog) dst [] [] [] [] [] [] src)
    (fun dst => earlyCoordinateCfg h (some earlyCoordinateProductStart) (earlyCoordinateTallies (16*(h+1)^2)++false::dst) [] [] [] [] [] [] []) ?_ ?_ n word
  · intro src dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate12, earlyCoordinateUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
      earlyCoordinateTransfer,earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateField,earlyCoordinateUpdate12, earlyCoordinateUpdate0]
    rw [earlyCoordinateConstant_steps]
    rfl

private theorem earlyCoordinateBegin (h : ℕ) (histories count width log : List Bool) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateCfg h (some .beginFactors) [] [] histories count [] [] width log) =
      some (earlyCoordinateCfg h (some .stageHistory) [true,false] [] histories count [] [] width log) := by
  simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
    earlyCoordinateField,earlyCoordinatePush,earlyCoordinateNext,earlyCoordinateUpdate0]
  rfl

private theorem earlyCoordinateStageHistory_push (h : ℕ) (word histories count width log : List Bool) :
    (steinerUnaryEarlyCoordinateMachine h).step
      (earlyCoordinateCfg h (some .stageHistory) word [] (true::histories) count [] [] width log) =
      some (earlyCoordinateCfg h (some .stageHistory) (true::true::word) [] histories count [] [] width log) := by
  simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
    earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateField,earlyCoordinateNext,earlyCoordinateUpdate4,earlyCoordinateUpdate0]
  rfl

private theorem earlyCoordinateStageHistory_end (h : ℕ) (word count width log : List Bool) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateCfg h (some .stageHistory) word [] [] count [] [] width log) =
      some (earlyCoordinateCfg h (some .stageWidth) (false::word) [] [] count [] [] width log) := by
  simp only [FinTM2.step,steinerUnaryEarlyCoordinateMachine,earlyCoordinateCfg,TM2.step,TM2.stepAux,earlyCoordinateProgram,
    earlyCoordinatePop,earlyCoordinatePush,earlyCoordinateField,earlyCoordinateNext,earlyCoordinateUpdate4,earlyCoordinateUpdate0]
  rfl

private def earlyCoordinateStageHistory (h n : ℕ) (word count width log : List Bool) :
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some .stageHistory) word [] (earlyCoordinateTallies n) count [] [] width log)
      (earlyCoordinateCfg h (some .stageWidth) (false::(earlyCoordinateTallies (2*n)++word)) [] [] count [] [] width log) (n+1) := by
  induction n generalizing word with
  | zero => exact earlyCoordinateOne (earlyCoordinateStageHistory_end h word count width log)
  | succ n ih =>
    have run := earlyCoordinateThen (earlyCoordinateOne (earlyCoordinateStageHistory_push h word _ count width log))
      (ih (true::true::word))
    rw [earlyCoordinateAppend_push,earlyCoordinateAppend_push,show 2*n+1+1 = 2*(n+1) by omega] at run
    exact earlyCoordinateRelax run (by omega)

private theorem earlyCoordinateMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 13)
    (active : Fin k → List Bool) (extra expected : Fin 13 → List Bool)
    (inside : ∀ i, active i = expected (slots i)) (outside : ∀ j, (∀ i, slots i ≠ j) → extra j = expected j) :
    StackIndexEmbedding.tapesAt slots active extra = expected := by
  funext j
  by_cases found : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    exact inside i
  · have absent : ∀ i, slots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra slots _ _ absent]
    exact outside j absent

private def earlyCoordinateLift {h : ℕ} {C : Type} {base : C → Option C}
    (mounted : C → (steinerUnaryEarlyCoordinateMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryEarlyCoordinateMachine h).step (mounted a) = some (mounted b))
    {a b : C} {entry exit : (steinerUnaryEarlyCoordinateMachine h).Cfg} {time : ℕ}
    (initial : mounted a = entry) (terminal : mounted b = exit)
    (run : EvalsToInTime base a (some b) time) : EarlyCoordinateRun (h := h) entry exit time := by
  have moved := iterate_map_some (base := base) mounted (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def earlyCoordinateWidthMounted (h : ℕ) (count historyIn suppliedWidth : List Bool) (c : EarlyBitWidth.Cfg) :
    (steinerUnaryEarlyCoordinateMachine h).Cfg :=
  StackIndexEmbedding.configuration earlyCoordinateWidthSlots (earlyCoordinateTapes [] [] [] count historyIn [] suppliedWidth []) (earlyCoordinateWidthTag.returningConfiguration .archiveLog c)

private theorem earlyCoordinateWidthStep (h : ℕ) (count historyIn suppliedWidth : List Bool) {a b : EarlyBitWidth.Cfg}
    (move : EarlyBitWidth.step a = some b) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateWidthMounted h count historyIn suppliedWidth a) = some (earlyCoordinateWidthMounted h count historyIn suppliedWidth b) := by
  have tagged := earlyCoordinateWidthTag.step_embedded_return .archiveLog (base := EarlyBitWidth.m)
    (host := earlyCoordinateWidthCode) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on earlyCoordinateWidthSlots (base := earlyCoordinateWidthCode) (earlyCoordinateTapes [] [] [] count historyIn [] suppliedWidth []) (earlyCoordinateWidthTag.returningConfiguration .archiveLog a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem earlyCoordinateWidthTapes (h : ℕ) (word result count historyIn suppliedWidth : List Bool) (c : EarlyBitWidth.Cfg)
    (shape : c.stk = ![word,[],result]) :
    (earlyCoordinateWidthMounted h count historyIn suppliedWidth c).stk = earlyCoordinateTapes word result [] count historyIn [] suppliedWidth [] := by
  change StackIndexEmbedding.tapesAt earlyCoordinateWidthSlots (fun k => (c.stk k).map id) (earlyCoordinateTapes [] [] [] count historyIn [] suppliedWidth []) = _
  apply earlyCoordinateMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outsideResult : j ≠ 2 := fun same => outside 2 same.symm
    have same0 := congrFun (earlyCoordinateUpdate0 [] [] [] count historyIn [] suppliedWidth [] word) j
    have sameResult := congrFun (earlyCoordinateUpdate2 word [] [] count historyIn [] suppliedWidth [] result) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outsideResult] at sameResult
    exact same0.trans sameResult

private theorem earlyCoordinateWidthInit (h : ℕ) (word count historyIn suppliedWidth : List Bool) :
    earlyCoordinateWidthMounted h count historyIn suppliedWidth (initList EarlyBitWidth word) =
      earlyCoordinateCfg h (some earlyCoordinateWidthStart) word [] [] count historyIn [] suppliedWidth [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some earlyCoordinateWidthStart,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateWidthTapes h word [] count historyIn suppliedWidth _ (by funext i; fin_cases i <;> rfl)

private theorem earlyCoordinateWidthHalt (h : ℕ) (result count historyIn suppliedWidth : List Bool) :
    earlyCoordinateWidthMounted h count historyIn suppliedWidth (haltList EarlyBitWidth result) =
      earlyCoordinateCfg h (some .archiveLog) [] result [] count historyIn [] suppliedWidth [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some .archiveLog,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateWidthTapes h [] result count historyIn suppliedWidth _ (by funext i; fin_cases i <;> rfl)

private noncomputable def earlyCoordinateHistoryMounted (h : ℕ) (count suppliedWidth storedLog : List Bool) (c : EarlyHistoryCount.Cfg) :
    (steinerUnaryEarlyCoordinateMachine h).Cfg :=
  StackIndexEmbedding.configuration earlyCoordinateHistorySlots (earlyCoordinateTapes [] [] [] count [] [] suppliedWidth storedLog) (earlyCoordinateHistoryTag.returningConfiguration .beginFactors c)

private theorem earlyCoordinateHistoryStep (h : ℕ) (count suppliedWidth storedLog : List Bool) {a b : EarlyHistoryCount.Cfg}
    (move : EarlyHistoryCount.step a = some b) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateHistoryMounted h count suppliedWidth storedLog a) = some (earlyCoordinateHistoryMounted h count suppliedWidth storedLog b) := by
  have tagged := earlyCoordinateHistoryTag.step_embedded_return .beginFactors (base := EarlyHistoryCount.m)
    (host := earlyCoordinateHistoryCode) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on earlyCoordinateHistorySlots (base := earlyCoordinateHistoryCode) (earlyCoordinateTapes [] [] [] count [] [] suppliedWidth storedLog) (earlyCoordinateHistoryTag.returningConfiguration .beginFactors a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem earlyCoordinateHistoryTapes (h : ℕ) (word result count suppliedWidth storedLog : List Bool) (c : EarlyHistoryCount.Cfg)
    (shape : c.stk = ![word,[],[],[],result,[],[],[]]) :
    (earlyCoordinateHistoryMounted h count suppliedWidth storedLog c).stk = earlyCoordinateTapes word [] result count [] [] suppliedWidth storedLog := by
  change StackIndexEmbedding.tapesAt earlyCoordinateHistorySlots (fun k => (c.stk k).map id) (earlyCoordinateTapes [] [] [] count [] [] suppliedWidth storedLog) = _
  apply earlyCoordinateMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outsideResult : j ≠ 4 := fun same => outside 4 same.symm
    have same0 := congrFun (earlyCoordinateUpdate0 [] [] [] count [] [] suppliedWidth storedLog word) j
    have sameResult := congrFun (earlyCoordinateUpdate4 word [] [] count [] [] suppliedWidth storedLog result) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outsideResult] at sameResult
    exact same0.trans sameResult

private theorem earlyCoordinateHistoryInit (h : ℕ) (word count suppliedWidth storedLog : List Bool) :
    earlyCoordinateHistoryMounted h count suppliedWidth storedLog (initList EarlyHistoryCount word) =
      earlyCoordinateCfg h (some earlyCoordinateHistoryStart) word [] [] count [] [] suppliedWidth storedLog := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some earlyCoordinateHistoryStart,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateHistoryTapes h word [] count suppliedWidth storedLog _ (by funext i; fin_cases i <;> rfl)

private theorem earlyCoordinateHistoryHalt (h : ℕ) (result count suppliedWidth storedLog : List Bool) :
    earlyCoordinateHistoryMounted h count suppliedWidth storedLog (haltList EarlyHistoryCount result) =
      earlyCoordinateCfg h (some .beginFactors) [] [] result count [] [] suppliedWidth storedLog := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some .beginFactors,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateHistoryTapes h [] result count suppliedWidth storedLog _ (by funext i; fin_cases i <;> rfl)

private noncomputable def earlyCoordinateProductMounted (h : ℕ) (c : EarlyFactorProduct.Cfg) :
    (steinerUnaryEarlyCoordinateMachine h).Cfg :=
  StackIndexEmbedding.configuration earlyCoordinateProductSlots (earlyCoordinateTapes [] [] [] [] [] [] [] []) (earlyCoordinateProductTag.configuration c)

private theorem earlyCoordinateProductStep (h : ℕ) {a b : EarlyFactorProduct.Cfg}
    (move : EarlyFactorProduct.step a = some b) :
    (steinerUnaryEarlyCoordinateMachine h).step (earlyCoordinateProductMounted h a) = some (earlyCoordinateProductMounted h b) := by
  have tagged := earlyCoordinateProductTag.step_embedded (base := EarlyFactorProduct.m) (host := earlyCoordinateProductCode) (fun _ => rfl) a
  change TM2.step EarlyFactorProduct.m a = some b at move
  rw [move] at tagged
  have host := StackIndexEmbedding.step_on earlyCoordinateProductSlots (base := earlyCoordinateProductCode) (earlyCoordinateTapes [] [] [] [] [] [] [] []) (earlyCoordinateProductTag.configuration a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem earlyCoordinateProductTapes (h : ℕ) (word result : List Bool) (c : EarlyFactorProduct.Cfg)
    (shape : c.stk = ![word,[],[],[],result,[],[]]) :
    (earlyCoordinateProductMounted h c).stk = earlyCoordinateTapes word [] result [] [] [] [] [] := by
  change StackIndexEmbedding.tapesAt earlyCoordinateProductSlots (fun k => (c.stk k).map id) (earlyCoordinateTapes [] [] [] [] [] [] [] []) = _
  apply earlyCoordinateMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have outsideResult : j ≠ 4 := fun same => outside 4 same.symm
    have same0 := congrFun (earlyCoordinateUpdate0 [] [] [] [] [] [] [] [] word) j
    have sameResult := congrFun (earlyCoordinateUpdate4 word [] [] [] [] [] [] [] result) j
    rw [Function.update_of_ne outside0] at same0
    rw [Function.update_of_ne outsideResult] at sameResult
    exact same0.trans sameResult

private theorem earlyCoordinateProductInit (h : ℕ) (word : List Bool) :
    earlyCoordinateProductMounted h (initList EarlyFactorProduct word) =
      earlyCoordinateCfg h (some earlyCoordinateProductStart) word [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some earlyCoordinateProductStart,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateProductTapes h word [] _ (by funext i; fin_cases i <;> rfl)

private theorem earlyCoordinateProductHalt (h : ℕ) (result : List Bool) :
    earlyCoordinateProductMounted h (haltList EarlyFactorProduct result) =
      earlyCoordinateCfg h (none) [] [] result [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨none,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  exact earlyCoordinateProductTapes h [] result _ (by funext i; fin_cases i <;> rfl)

private noncomputable def earlyCoordinateWidthRun (h n : ℕ) (count historyIn suppliedWidth : List Bool) :
    EarlyCoordinateRun (h := h)
      (earlyCoordinateCfg h (some earlyCoordinateWidthStart) (earlyCoordinateTallies n) [] [] count historyIn [] suppliedWidth [])
      (earlyCoordinateCfg h (some .archiveLog) [] (earlyCoordinateTallies n.size) [] count historyIn [] suppliedWidth [])
      (3*n+1) := by
  have same (k : ℕ) : encodeSteinerUnaryProductCount k = earlyCoordinateTallies k := rfl
  have run := earlyCoordinateLift (h := h) (base := EarlyBitWidth.step)
    (earlyCoordinateWidthMounted h count historyIn suppliedWidth) (fun move => earlyCoordinateWidthStep h count historyIn suppliedWidth move)
    (earlyCoordinateWidthInit h (encodeSteinerUnaryProductCount n) count historyIn suppliedWidth)
    (earlyCoordinateWidthHalt h (encodeSteinerUnaryProductCount n.size) count historyIn suppliedWidth)
    (steinerUnaryBitWidthMachine_run n)
  simpa only [same] using run

private noncomputable def earlyCoordinateHistoryRun (h n : ℕ) (count suppliedWidth storedLog : List Bool) :
    EarlyCoordinateRun (h := h)
      (earlyCoordinateCfg h (some earlyCoordinateHistoryStart) (earlyCoordinateTallies h++false::earlyCoordinateTallies n)
        [] [] count [] [] suppliedWidth storedLog)
      (earlyCoordinateCfg h (some .beginFactors) [] [] (earlyCoordinateTallies (heightLexBlockCount n h)) count [] [] suppliedWidth storedLog)
      (steinerUnaryHistoryCountTime h (h+n+1)) := by
  have input : encodeSteinerUnaryPowerInput h n = earlyCoordinateTallies h++false::earlyCoordinateTallies n := rfl
  have output : steinerUnaryHistoryCountAnswer h n = earlyCoordinateTallies (heightLexBlockCount n h) := rfl
  have size : (encodeSteinerUnaryPowerInput h n).length = h+n+1 := by
    rw [input]
    simp only [earlyCoordinateTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have run := earlyCoordinateLift (h := h) (base := EarlyHistoryCount.step)
    (earlyCoordinateHistoryMounted h count suppliedWidth storedLog) (fun move => earlyCoordinateHistoryStep h count suppliedWidth storedLog move)
    (earlyCoordinateHistoryInit h (encodeSteinerUnaryPowerInput h n) count suppliedWidth storedLog)
    (earlyCoordinateHistoryHalt h (steinerUnaryHistoryCountAnswer h n) count suppliedWidth storedLog)
    (steinerUnaryHistoryCountMachine_run h n)
  have bounded := earlyCoordinateRelax run (congrArg (steinerUnaryHistoryCountTime h) size).le
  simpa only [input,output] using bounded

private noncomputable def earlyCoordinateProductRun (h : ℕ) (factors : List ℕ) :
    let word := encodeSteinerUnaryFactorProduct factors
    EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some earlyCoordinateProductStart) word [] [] [] [] [] [] [])
      (earlyCoordinateCfg h none [] [] (steinerUnaryFactorProductAnswer factors) [] [] [] [] [])
      (steinerUnaryFactorProductTime factors.length word.length) :=
  earlyCoordinateLift (h := h) (base := EarlyFactorProduct.step) (earlyCoordinateProductMounted h)
    (fun move => earlyCoordinateProductStep h move) (earlyCoordinateProductInit h _) (earlyCoordinateProductHalt h _)
    (steinerUnaryFactorProductMachine_run factors)

private theorem earlyCoordinateFactorFrame (h n width : ℕ) :
    encodeSteinerUnaryFactorProduct (steinerEarlySeedCoordinateFactors n h width) =
      earlyCoordinateTallies (16*(h+1)^2)++false::(earlyCoordinateTallies n.size++false::
        (earlyCoordinateTallies n++false::(earlyCoordinateTallies width++false::
          (earlyCoordinateTallies (2*heightLexBlockCount n h+1)++[false])))) := by
  change (earlyCoordinateTallies (16*(h+1)^2)++[false])++((earlyCoordinateTallies n.size++[false])++
    ((earlyCoordinateTallies n++[false])++((earlyCoordinateTallies width++[false])++
      ((earlyCoordinateTallies (2*heightLexBlockCount n h+1)++[false])++[])))) = _
  simp only [List.append_nil,List.append_assoc,List.singleton_append]

private theorem earlyCoordinateFactorFrameLength (h n width : ℕ) :
    (encodeSteinerUnaryFactorProduct (steinerEarlySeedCoordinateFactors n h width)).length =
      16*(h+1)^2+n.size+n+width+2*heightLexBlockCount n h+6 := by
  rw [earlyCoordinateFactorFrame]
  simp only [earlyCoordinateTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem earlyCoordinateHistoryTime_mono (h : ℕ) : Monotone (steinerUnaryHistoryCountTime h) := by
  intro a b bound
  dsimp only [steinerUnaryHistoryCountTime]
  gcongr

/-- Supply the unary vertex count and the already computed proposal width. -/
def encodeSteinerUnaryEarlyCoordinate (request : ℕ × ℕ) : List Bool :=
  earlyCoordinateTallies request.1++false::earlyCoordinateTallies request.2

/-- The exact early coordinate count for the supplied proposal width, in unary. -/
def steinerUnaryEarlyCoordinateAnswer (h : ℕ) (request : ℕ × ℕ) : List Bool :=
  steinerUnaryFactorProductAnswer (steinerEarlySeedCoordinateFactors request.1 h request.2)

/-- The output matches the corresponding source-level early decoder count. -/
theorem steinerUnaryEarlyCoordinateAnswer_source (V : Type*) [LinearOrder V] [Fintype V] (h width : ℕ) :
    steinerUnaryEarlyCoordinateAnswer h (Fintype.card V,width) =
      List.replicate (earlySeedCoordinateCountByWidth V h width) true :=
  congrArg earlyCoordinateTallies (steinerEarlySeedCoordinateFactors_prod V h width)

/-- The five-factor frame has this upper bound at fixed height. -/
def steinerUnaryEarlyCoordinateFrameBound (h X : ℕ) : ℕ := 16*(h+1)^2+2*(X+1)^h+3*X+6

/-- Sum both mounted subroutine budgets, the factor product, and the framing work. -/
def steinerUnaryEarlyCoordinateTime (h X : ℕ) : ℕ :=
  steinerUnaryHistoryCountTime h (h+X+1)+
    steinerUnaryFactorProductTime 5 (steinerUnaryEarlyCoordinateFrameBound h X)+10*X+(X+1)^h+12

private theorem earlyCoordinateInit (h : ℕ) (word : List Bool) :
    initList (steinerUnaryEarlyCoordinateMachine h) word = earlyCoordinateCfg h (some .count) word [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨some .count,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private theorem earlyCoordinateHalt (h : ℕ) (result : List Bool) :
    haltList (steinerUnaryEarlyCoordinateMachine h) result = earlyCoordinateCfg h none [] [] result [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 13 → List Bool =>
    (⟨none,earlyCoordinateInitial,tapes⟩ : (steinerUnaryEarlyCoordinateMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

/-- The supplied vertex count and proposal width suffice to calculate the early count natively. -/
noncomputable def steinerUnaryEarlyCoordinateMachine_run (h : ℕ) (request : ℕ × ℕ) :
    let word := encodeSteinerUnaryEarlyCoordinate request
    TM2OutputsInTime (steinerUnaryEarlyCoordinateMachine h) word (some (steinerUnaryEarlyCoordinateAnswer h request))
      (steinerUnaryEarlyCoordinateTime h word.length) := by
  rcases request with ⟨n,w⟩
  let l := n.size
  let H := heightLexBlockCount n h
  let X := (encodeSteinerUnaryEarlyCoordinate (n,w)).length
  have xlen : X = n+w+1 := by
    simp only [X,encodeSteinerUnaryEarlyCoordinate,earlyCoordinateTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have count := earlyCoordinateCount h n (earlyCoordinateTallies w) [] [] []
  simp only [List.append_nil] at count
  have widthIn := earlyCoordinateReadWidth h w [] (earlyCoordinateTallies n) (earlyCoordinateTallies n) (earlyCoordinateTallies n)
  rw [List.append_nil] at widthIn
  have feedLog := earlyCoordinateFeedLog h n [] (earlyCoordinateTallies n) (earlyCoordinateTallies n) (earlyCoordinateTallies w)
  rw [List.append_nil] at feedLog
  have log := earlyCoordinateWidthRun h n (earlyCoordinateTallies n) (earlyCoordinateTallies n) (earlyCoordinateTallies w)
  have archiveLog := earlyCoordinateArchiveLog h l [] (earlyCoordinateTallies n) (earlyCoordinateTallies n) (earlyCoordinateTallies w)
  rw [List.append_nil] at archiveLog
  have feedHistory := earlyCoordinateFeedHistory h n [] (earlyCoordinateTallies n) (earlyCoordinateTallies w) (earlyCoordinateTallies l)
  rw [List.append_nil] at feedHistory
  have history := earlyCoordinateHistoryRun h n (earlyCoordinateTallies n) (earlyCoordinateTallies w) (earlyCoordinateTallies l)
  have beginFactors := earlyCoordinateOne (earlyCoordinateBegin h (earlyCoordinateTallies H)
    (earlyCoordinateTallies n) (earlyCoordinateTallies w) (earlyCoordinateTallies l))
  have stageHist := earlyCoordinateStageHistory h H [true,false] (earlyCoordinateTallies n) (earlyCoordinateTallies w) (earlyCoordinateTallies l)
  rw [earlyCoordinateAppend_push (2*H) [false]] at stageHist
  let last := earlyCoordinateTallies (2*H+1)++[false]
  let width := earlyCoordinateTallies w++false::last
  let vertex := earlyCoordinateTallies n++false::width
  have stageW := earlyCoordinateStageWidth h w (false::last) (earlyCoordinateTallies n) (earlyCoordinateTallies l)
  have stageN := earlyCoordinateStageCount h n (false::width) (earlyCoordinateTallies l)
  have stageL := earlyCoordinateStageLog h l (false::vertex)
  have startFrame := earlyCoordinateThen (earlyCoordinateThen count widthIn) feedLog
  have measureLog := earlyCoordinateThen (earlyCoordinateThen log archiveLog) feedHistory
  have measureHistory := earlyCoordinateThen (earlyCoordinateThen history beginFactors) stageHist
  have assemble := earlyCoordinateThen (earlyCoordinateThen stageW stageN) stageL
  let factors := steinerEarlySeedCoordinateFactors n h w
  let encoded := encodeSteinerUnaryFactorProduct factors
  have exactFrame : encoded = earlyCoordinateTallies (16*(h+1)^2)++false::(earlyCoordinateTallies l++false::vertex) :=
    earlyCoordinateFactorFrame h n w
  have folded := earlyCoordinateProductRun h factors
  change EarlyCoordinateRun (h := h) (earlyCoordinateCfg h (some earlyCoordinateProductStart) encoded [] [] [] [] [] [] [])
    (earlyCoordinateCfg h none [] [] (steinerUnaryFactorProductAnswer factors) [] [] [] [] [])
    (steinerUnaryFactorProductTime 5 encoded.length) at folded
  -- Keep the length expression while rewriting the actual tape word.
  let frameCost := steinerUnaryFactorProductTime 5 encoded.length
  change EarlyCoordinateRun (h := h) _ _ frameCost at folded
  rw [exactFrame] at folded
  have run := earlyCoordinateThen (earlyCoordinateThen (earlyCoordinateThen (earlyCoordinateThen startFrame measureLog) measureHistory) assemble) folded
  have hLe : H ≤ (X+1)^h := (heightLexBlockCount_le_pow n h).trans (Nat.pow_le_pow_left (by omega) h)
  have lLe : l ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have frameLength : encoded.length = 16*(h+1)^2+l+n+w+2*H+6 := earlyCoordinateFactorFrameLength h n w
  have foldLe : frameCost ≤ steinerUnaryFactorProductTime 5 (steinerUnaryEarlyCoordinateFrameBound h X) := by
    apply steinerUnaryFactorProductTime_mono 5
    unfold steinerUnaryEarlyCoordinateFrameBound
    omega
  have historyLe := earlyCoordinateHistoryTime_mono h (show h+n+1 ≤ h+X+1 by omega)
  change EarlyCoordinateRun (h := h) (initList (steinerUnaryEarlyCoordinateMachine h) (encodeSteinerUnaryEarlyCoordinate (n,w)))
    (haltList (steinerUnaryEarlyCoordinateMachine h) (steinerUnaryEarlyCoordinateAnswer h (n,w))) (steinerUnaryEarlyCoordinateTime h X)
  rw [earlyCoordinateInit,earlyCoordinateHalt]
  refine earlyCoordinateRelax run ?_
  unfold steinerUnaryEarlyCoordinateTime
  omega

/-- Every fixed height has a native polynomial from input dimensions to the early coordinate count. -/
noncomputable def steinerUnaryEarlyCoordinateMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime encodeSteinerUnaryEarlyCoordinate id (steinerUnaryEarlyCoordinateAnswer h) where
  tm := steinerUnaryEarlyCoordinateMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let bound := Polynomial.C (16*(h+1)^2)+Polynomial.C 2*(X+Polynomial.C 1)^h+Polynomial.C 3*X+Polynomial.C 6
    (steinerUnaryHistoryCountMachine_polytime h).time.comp (Polynomial.C h+X+Polynomial.C 1)+
      (steinerUnaryFactorProductMachine_polytime 5).time.comp bound+Polynomial.C 10*X+(X+Polynomial.C 1)^h+Polynomial.C 12
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_comp,steinerUnaryHistoryCountTime_eval,steinerUnaryFactorProductTime_eval,
      steinerUnaryEarlyCoordinateTime,steinerUnaryEarlyCoordinateFrameBound] using steinerUnaryEarlyCoordinateMachine_run h request

/-- The output tally has a fixed-height polynomial bound in the framed dimension length. -/
theorem steinerUnaryEarlyCoordinateAnswer_length_le (h n w : ℕ) :
    let X := n+w+1
    (steinerUnaryEarlyCoordinateAnswer h (n,w)).length ≤ 16*(h+1)^2*X^3*(2*(X+1)^h+1) := by
  let X := n+w+1
  have lLe : n.size ≤ X := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))).trans (by dsimp only [X]; omega)
  have nLe : n ≤ X := by dsimp only [X]; omega
  have wLe : w ≤ X := by dsimp only [X]; omega
  have historyLe : heightLexBlockCount n h ≤ (X+1)^h :=
    (heightLexBlockCount_le_pow n h).trans (Nat.pow_le_pow_left (Nat.add_le_add_right nLe 1) h)
  have histories : 2*heightLexBlockCount n h+1 ≤ 2*(X+1)^h+1 := by omega
  change (earlyCoordinateTallies (steinerEarlySeedCoordinateFactors n h w).prod).length ≤ 16*(h+1)^2*X^3*(2*(X+1)^h+1)
  simp only [earlyCoordinateTallies,List.length_replicate,steinerEarlySeedCoordinateFactors,List.prod_cons,List.prod_nil,Nat.mul_one]
  calc
    _ ≤ 16*(h+1)^2*(X*(X*(X*(2*(X+1)^h+1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul lLe (Nat.mul_le_mul nLe (Nat.mul_le_mul wLe histories)))
    _ = _ := by ring

/-- Evaluation gives the same bound as the exact composed run. -/
theorem steinerUnaryEarlyCoordinateTime_eval (h X : ℕ) :
    (steinerUnaryEarlyCoordinateMachine_polytime h).time.eval X = steinerUnaryEarlyCoordinateTime h X := by
  simp only [steinerUnaryEarlyCoordinateMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryHistoryCountTime_eval,
    steinerUnaryFactorProductTime_eval,steinerUnaryEarlyCoordinateTime,steinerUnaryEarlyCoordinateFrameBound]

end OnlineReachabilityPreservers
