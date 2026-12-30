import OnlineReachabilityPreservers.SteinerUnaryForestOriginalWeightedInputMachine

/-! Run the weighted forest solver on its native input built from the original graph and arrivals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalWeightedTraceSymbol := SteinerForestWeightedStartupSymbol
private abbrev OriginalWeightedTracePrepare := steinerUnaryForestOriginalWeightedInputMachine
private abbrev OriginalWeightedTraceSolver := steinerUnaryWeightedNativeTraceMachine

/-- The native solver's exact result from the original graph and chronological requests. -/
noncomputable def steinerUnaryForestOriginalWeightedTraceAnswer {n : ℕ} (h : ℕ)
    (edges requests : List (Fin n × Fin n)) : List OriginalWeightedTraceSymbol :=
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  (steinerUnaryWeightedNativeTraceAnswer prepared.prices prepared.paid prepared.requests).map steinerForestWeightedStartupSymbol

private def originalWeightedTraceCut {n : ℕ} (cut : List (Fin n × Fin n)) : List SteinerWeightedStoredTraceSymbol :=
  ((steinerUnaryWeightedStoredStepReport cut).map Sum.inr).map Sum.inr++[Sum.inr (Sum.inl ())]
private def originalWeightedTraceTable {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n))) : List SteinerWeightedStoredTraceSymbol :=
  ((steinerUnaryWeightedStoredStepTable table).map Sum.inr).map Sum.inr

/-- The chronological cuts and final table are stored in exactly the native result format. -/
def encodeSteinerUnaryForestOriginalWeightedTraceResult {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n)))
    (cuts : List (List (Fin n × Fin n))) : List OriginalWeightedTraceSymbol :=
  ((cuts.flatMap originalWeightedTraceCut++Sum.inl ()::originalWeightedTraceTable table).map steinerWeightedSharedTraceStoredSymbol).map
    steinerForestWeightedStartupSymbol

/-- The native word encodes the zero-start solver's rows and cuts used in the forest refinement theorem. -/
theorem steinerUnaryForestOriginalWeightedTraceAnswer_fromZero {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
    let out := steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests
    steinerUnaryForestOriginalWeightedTraceAnswer h edges requests = encodeSteinerUnaryForestOriginalWeightedTraceResult out.1 out.2 := rfl

private instance : Fintype OriginalWeightedTracePrepare.Λ := OriginalWeightedTracePrepare.ΛFin
private instance : Fintype OriginalWeightedTracePrepare.σ := OriginalWeightedTracePrepare.σFin
private instance : Fintype OriginalWeightedTraceSolver.Λ := OriginalWeightedTraceSolver.ΛFin
private instance : Fintype OriginalWeightedTraceSolver.σ := OriginalWeightedTraceSolver.σFin

private inductive OriginalWeightedTraceLabel where
  | prepare (state : OriginalWeightedTracePrepare.Λ) | reverse | feed
  | solve (state : OriginalWeightedTraceSolver.Λ) | finish
  deriving Fintype
private abbrev OriginalWeightedTraceRegister := Option OriginalWeightedTraceSymbol × OriginalWeightedTracePrepare.σ × OriginalWeightedTraceSolver.σ
private abbrev OriginalWeightedTraceCode := StackMachineTag.Program (Fin 75) OriginalWeightedTraceSymbol OriginalWeightedTraceLabel OriginalWeightedTraceRegister
private abbrev OriginalWeightedTraceTapes := Fin 75 → List OriginalWeightedTraceSymbol

private def originalWeightedTraceRecord (seen : Option OriginalWeightedTraceSymbol) : OriginalWeightedTraceRegister :=
  (seen,OriginalWeightedTracePrepare.initialState,OriginalWeightedTraceSolver.initialState)
private def originalWeightedTraceInitial := originalWeightedTraceRecord none
private def originalWeightedTracePreparationSlots : Fin 50 ↪ Fin 75 := Fin.castLEEmb (by decide)
private def originalWeightedTraceSolverSlots : Fin 74 ↪ Fin 75 := Fin.castLEEmb (by decide)

private def originalWeightedTracePreparationTag : StackMachineTag OriginalWeightedTraceSymbol OriginalWeightedTraceSymbol
    OriginalWeightedTracePrepare.Λ OriginalWeightedTraceLabel OriginalWeightedTracePrepare.σ OriginalWeightedTraceRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .prepare
  writeRegister state := (none,state,OriginalWeightedTraceSolver.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalWeightedTraceReadSolver : OriginalWeightedTraceSymbol → Option SteinerWeightedSharedTraceSymbol
  | .inl (.inl symbol) => some symbol
  | _ => none

private def originalWeightedTraceSolverTag : StackMachineTag SteinerWeightedSharedTraceSymbol OriginalWeightedTraceSymbol
    OriginalWeightedTraceSolver.Λ OriginalWeightedTraceLabel OriginalWeightedTraceSolver.σ OriginalWeightedTraceRegister where
  writeSymbol := steinerForestWeightedStartupSymbol
  readSymbol := originalWeightedTraceReadSolver
  writeLabel := .solve
  writeRegister state := (none,OriginalWeightedTracePrepare.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalWeightedTraceMove (source target : Fin 75) (apart : source ≠ target) (again after : OriginalWeightedTraceLabel) :
    StackPrefixMove (Fin 75) OriginalWeightedTraceSymbol OriginalWeightedTraceLabel OriginalWeightedTraceRegister where
  source := source
  destination := target
  apart := apart
  delimiter := none
  insert := []
  again := again
  after := some after
  initial := originalWeightedTraceInitial
  record := originalWeightedTraceRecord
  read := Prod.fst
  read_record _ := rfl

private def originalWeightedTraceReverse := originalWeightedTraceMove 44 74 (by decide) .reverse .feed
private def originalWeightedTraceFeed := originalWeightedTraceMove 74 72 (by decide) .feed (.solve OriginalWeightedTraceSolver.main)
private def originalWeightedTraceProgram : OriginalWeightedTraceLabel → OriginalWeightedTraceCode
  | .prepare state => StackIndexEmbedding.statement originalWeightedTracePreparationSlots
    (originalWeightedTracePreparationTag.returningStatement .reverse (OriginalWeightedTracePrepare.m state))
  | .reverse => originalWeightedTraceReverse.code
  | .feed => originalWeightedTraceFeed.code
  | .solve state => StackIndexEmbedding.statement originalWeightedTraceSolverSlots
    (originalWeightedTraceSolverTag.returningStatement .finish (OriginalWeightedTraceSolver.m state))
  | .finish => load (fun _ => originalWeightedTraceInitial) halt

/-- Execute the native weighted solver after constructing its exact input from the original trace. -/
abbrev steinerUnaryForestOriginalWeightedTraceMachine : FinTM2 where
  K := Fin 75
  k₀ := 45
  k₁ := 67
  Γ _ := OriginalWeightedTraceSymbol
  Λ := OriginalWeightedTraceLabel
  σ := OriginalWeightedTraceRegister
  m := originalWeightedTraceProgram
  main := .prepare OriginalWeightedTracePrepare.main
  initialState := originalWeightedTraceInitial

private def originalWeightedTraceTapes (slot : Fin 75) (word : List OriginalWeightedTraceSymbol) : OriginalWeightedTraceTapes :=
  fun i => if i = slot then word else []
private def originalWeightedTraceCfg (label : Option OriginalWeightedTraceLabel) (slot : Fin 75) (word : List OriginalWeightedTraceSymbol) :
    steinerUnaryForestOriginalWeightedTraceMachine.Cfg := ⟨label,originalWeightedTraceInitial,originalWeightedTraceTapes slot word⟩
private abbrev OriginalWeightedTraceRun (a b : steinerUnaryForestOriginalWeightedTraceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalWeightedTraceMachine.step a (some b) clock
private def originalWeightedTraceThen {a b c : steinerUnaryForestOriginalWeightedTraceMachine.Cfg} {x y : ℕ}
    (first : OriginalWeightedTraceRun a b x) (next : OriginalWeightedTraceRun b c y) : OriginalWeightedTraceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private noncomputable def originalWeightedTracePrepareRun {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
    let word := steinerUnaryForestOriginalWeightedInputAnswer h edges requests
    OriginalWeightedTraceRun (originalWeightedTraceCfg (some (.prepare OriginalWeightedTracePrepare.main)) 45 raw)
      (originalWeightedTraceCfg (some .reverse) 44 word) ((steinerUnaryForestOriginalWeightedInputClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
  let word := steinerUnaryForestOriginalWeightedInputAnswer h edges requests
  let extra : OriginalWeightedTraceTapes := fun _ => []
  have vacant (slot : Fin 50) : extra (originalWeightedTracePreparationSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalWeightedTracePreparationSlots originalWeightedTracePreparationTag .reverse
    extra vacant rfl (initList OriginalWeightedTracePrepare raw) 45 raw (.prepare OriginalWeightedTracePrepare.main)
    originalWeightedTraceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalWeightedTracePreparationSlots originalWeightedTracePreparationTag .reverse
    extra vacant rfl (haltList OriginalWeightedTracePrepare word) 44 word .reverse originalWeightedTraceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalWeightedTracePreparationSlots originalWeightedTracePreparationTag .reverse extra
    (base := OriginalWeightedTracePrepare.m) (host := originalWeightedTraceProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalWeightedInputMachine_run h edges requests)
  rw [first,last] at run
  have firstWord : Function.update extra (originalWeightedTracePreparationSlots 45) raw = originalWeightedTraceTapes 45 raw := by
    funext i
    by_cases same : i = 45
    · subst i; rfl
    · simp [extra,originalWeightedTraceTapes,originalWeightedTracePreparationSlots,Function.update_of_ne,same]
  have lastWord : Function.update extra (originalWeightedTracePreparationSlots 44) word = originalWeightedTraceTapes 44 word := by
    funext i
    by_cases same : i = 44
    · subst i; rfl
    · simp [extra,originalWeightedTraceTapes,originalWeightedTracePreparationSlots,Function.update_of_ne,same]
  rw [firstWord,lastWord] at run
  exact run

private theorem originalWeightedTraceMoved (part : StackPrefixMove (Fin 75) OriginalWeightedTraceSymbol OriginalWeightedTraceLabel OriginalWeightedTraceRegister)
    (plain : part.insert = []) (word : List OriginalWeightedTraceSymbol) :
    part.afterTapes word [] (originalWeightedTraceTapes part.source word) = originalWeightedTraceTapes part.destination word.reverse := by
  funext slot
  by_cases source : slot = part.source
  · subst slot
    simp [StackPrefixMove.afterTapes,originalWeightedTraceTapes,part.apart]
  · by_cases destination : slot = part.destination
    · subst slot
      simp [StackPrefixMove.afterTapes,originalWeightedTraceTapes,part.apart.symm,plain]
    · simp [StackPrefixMove.afterTapes,originalWeightedTraceTapes,source,destination]

private def originalWeightedTraceTransfer (word : List OriginalWeightedTraceSymbol) :
    OriginalWeightedTraceRun (originalWeightedTraceCfg (some .reverse) 44 word)
      (originalWeightedTraceCfg (some (.solve OriginalWeightedTraceSolver.main)) 72 word) (2*word.length+2) := by
  let R := originalWeightedTraceReverse
  let F := originalWeightedTraceFeed
  have reverse := R.runAll (host := originalWeightedTraceProgram) rfl word (originalWeightedTraceTapes 44 word) rfl rfl
  have feed := F.runAll (host := originalWeightedTraceProgram) rfl word.reverse (originalWeightedTraceTapes 74 word.reverse) rfl rfl
  have first : R.afterTapes word [] (originalWeightedTraceTapes 44 word) = originalWeightedTraceTapes 74 word.reverse :=
    originalWeightedTraceMoved R rfl word
  have second : F.afterTapes word.reverse [] (originalWeightedTraceTapes 74 word.reverse) = originalWeightedTraceTapes 72 word := by
    have moved := originalWeightedTraceMoved F rfl word.reverse
    rw [List.reverse_reverse] at moved
    exact moved
  rw [first] at reverse
  rw [second,List.length_reverse] at feed
  have run := originalWeightedTraceThen reverse feed
  change OriginalWeightedTraceRun (originalWeightedTraceCfg (some .reverse) 44 word)
    (originalWeightedTraceCfg (some (.solve OriginalWeightedTraceSolver.main)) 72 word) (word.length+1+(word.length+1)) at run
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable def originalWeightedTraceSolverRun {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
    let raw := encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests
    OriginalWeightedTraceRun (originalWeightedTraceCfg (some (.solve OriginalWeightedTraceSolver.main)) 72
        (steinerUnaryForestOriginalWeightedInputAnswer h edges requests))
      (originalWeightedTraceCfg (some .finish) 67 (steinerUnaryForestOriginalWeightedTraceAnswer h edges requests))
      (steinerUnaryWeightedNativeTraceClock.eval raw.length) := by
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  let raw := encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests
  let answer := steinerUnaryWeightedNativeTraceAnswer prepared.prices prepared.paid prepared.requests
  let extra : OriginalWeightedTraceTapes := fun _ => []
  have vacant (slot : Fin 74) : extra (originalWeightedTraceSolverSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalWeightedTraceSolverSlots originalWeightedTraceSolverTag .finish
    extra vacant (initList OriginalWeightedTraceSolver raw) 72 raw (.solve OriginalWeightedTraceSolver.main)
    originalWeightedTraceInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalWeightedTraceSolverSlots originalWeightedTraceSolverTag .finish
    extra vacant (haltList OriginalWeightedTraceSolver answer) 67 answer .finish originalWeightedTraceInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalWeightedTraceSolverSlots originalWeightedTraceSolverTag .finish extra
    (base := OriginalWeightedTraceSolver.m) (host := originalWeightedTraceProgram) (fun _ => rfl)
    (steinerUnaryWeightedNativeTraceMachine_run prepared.prices prepared.paid prepared.requests)
  rw [first,last] at run
  have firstWord : Function.update extra (originalWeightedTraceSolverSlots 72) (raw.map originalWeightedTraceSolverTag.writeSymbol) =
      originalWeightedTraceTapes 72 (steinerUnaryForestOriginalWeightedInputAnswer h edges requests) := by
    funext i
    by_cases same : i = 72
    · subst i; rfl
    · simp [extra,originalWeightedTraceTapes,originalWeightedTraceSolverSlots,Function.update_of_ne,same]
  have lastWord : Function.update extra (originalWeightedTraceSolverSlots 67) (answer.map originalWeightedTraceSolverTag.writeSymbol) =
      originalWeightedTraceTapes 67 (steinerUnaryForestOriginalWeightedTraceAnswer h edges requests) := by
    funext i
    by_cases same : i = 67
    · subst i; rfl
    · simp [extra,originalWeightedTraceTapes,originalWeightedTraceSolverSlots,Function.update_of_ne,same]
  rw [firstWord,lastWord] at run
  exact run

private def originalWeightedTraceFinish (word : List OriginalWeightedTraceSymbol) :
    OriginalWeightedTraceRun (originalWeightedTraceCfg (some .finish) 67 word) (originalWeightedTraceCfg none 67 word) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

/-- The exact prepared solver input has this length bound in the original trace size. -/
def steinerUnaryForestOriginalWeightedTraceInputBound (h X : ℕ) : ℕ :=
  let A := steinerUnaryForestOriginalWeightedFixedBound h X
  let Y := X+A
  A+Y*steinerUnaryForestChronologicalPacketBound h Y

/-- A polynomial length bound for the native result on a weighted input of length at most `X`. -/
def steinerUnaryForestOriginalWeightedTraceOutputBound (X : ℕ) : ℕ :=
  let E := steinerUnaryWeightedNativeTracePacketBound X
  let G := steinerUnaryWeightedStoredTableGrowth
  let Z := E+G E
  E*(G Z+Z*(Z+1)+1)+G E+1

private theorem originalWeightedTraceOutput_mono : Monotone steinerUnaryForestOriginalWeightedTraceOutputBound := by
  intro a b ordered
  have packet : Monotone steinerUnaryWeightedNativeTracePacketBound := by
    intro x y smaller
    unfold steinerUnaryWeightedNativeTracePacketBound steinerUnaryWeightedNativeTraceFrameBound
    dsimp only
    gcongr
  have growth : Monotone steinerUnaryWeightedStoredTableGrowth := by
    intro x y smaller
    change x*(x*(2*x+1)+7*x+6) ≤ y*(y*(2*y+1)+7*y+6)
    gcongr
  have frames := packet ordered
  have stored := growth frames
  have cap := Nat.add_le_add frames stored
  have archived := growth cap
  unfold steinerUnaryForestOriginalWeightedTraceOutputBound
  dsimp only
  gcongr

/-- The complete cut archive and final table have polynomial length in the original trace. -/
theorem steinerUnaryForestOriginalWeightedTraceAnswer_length_le {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
    (steinerUnaryForestOriginalWeightedTraceAnswer h edges requests).length ≤
      steinerUnaryForestOriginalWeightedTraceOutputBound (steinerUnaryForestOriginalWeightedTraceInputBound h X) := by
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  let raw := encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests
  let X := (encodeSteinerUnaryForestOriginalWeightedInput h edges requests).length
  have length : raw.length = (steinerUnaryForestOriginalWeightedInputAnswer h edges requests).length := (List.length_map ..).symm
  have input : raw.length ≤ steinerUnaryForestOriginalWeightedTraceInputBound h X :=
    length.trans_le (steinerUnaryForestOriginalWeightedInputAnswer_length_le h edges requests)
  simp only [steinerUnaryForestOriginalWeightedTraceAnswer,List.length_map]
  exact (steinerUnaryWeightedNativeTraceAnswer_length_le prepared.prices prepared.paid prepared.requests).trans (originalWeightedTraceOutput_mono input)

private theorem originalWeightedTracePoly_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro a b ordered
  change clock.eval a ≤ clock.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

/-- The native solver clock is evaluated at the certified size of its input from the original trace. -/
noncomputable def steinerUnaryForestOriginalWeightedTraceClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let N := Polynomial.C 6*X*(X+Polynomial.C 1)^h
  let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
  let A := N+Polynomial.C 3*(B+(B^2+B)+Polynomial.C 1)+Polynomial.C 2
  let Y := X+A
  let Z := Polynomial.C 7*Y
  let R := Polynomial.C 2*((Polynomial.C 4*Z+Polynomial.C 1)*(Z+Polynomial.C 1)^h)+Z^2+Polynomial.C 4*Z+Polynomial.C 6
  let M := A+Y*R
  steinerUnaryForestOriginalWeightedInputClock h+Polynomial.C 2*M+Polynomial.C 3+steinerUnaryWeightedNativeTraceClock.comp M

private theorem originalWeightedTraceClock_eval (h X : ℕ) :
    let M := steinerUnaryForestOriginalWeightedTraceInputBound h X
    (steinerUnaryForestOriginalWeightedTraceClock h).eval X = (steinerUnaryForestOriginalWeightedInputClock h).eval X+
      2*M+3+steinerUnaryWeightedNativeTraceClock.eval M := by
  simp only [steinerUnaryForestOriginalWeightedTraceClock,steinerUnaryForestOriginalWeightedTraceInputBound,
    steinerUnaryForestOriginalWeightedFixedBound,steinerUnaryForestPriceInputSizeBound,steinerUnaryForestChronologicalPacketBound,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]

/-- One native execution returns the original graph's exact weighted trace and final table. -/
noncomputable def steinerUnaryForestOriginalWeightedTraceMachine_run {n : ℕ} (h : ℕ) (edges requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
    TM2OutputsInTime steinerUnaryForestOriginalWeightedTraceMachine raw
      (some (steinerUnaryForestOriginalWeightedTraceAnswer h edges requests)) ((steinerUnaryForestOriginalWeightedTraceClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalWeightedInput h edges requests
  let word := steinerUnaryForestOriginalWeightedInputAnswer h edges requests
  let answer := steinerUnaryForestOriginalWeightedTraceAnswer h edges requests
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  let solverInput := encodeSteinerUnaryWeightedNativeTrace prepared.prices prepared.paid prepared.requests
  have prepare := originalWeightedTracePrepareRun h edges requests
  have transfer := originalWeightedTraceTransfer word
  have solve := originalWeightedTraceSolverRun h edges requests
  have finish := originalWeightedTraceFinish answer
  have run := originalWeightedTraceThen (originalWeightedTraceThen (originalWeightedTraceThen prepare transfer) solve) finish
  change OriginalWeightedTraceRun (initList steinerUnaryForestOriginalWeightedTraceMachine raw)
    (haltList steinerUnaryForestOriginalWeightedTraceMachine answer) _ at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  let M := steinerUnaryForestOriginalWeightedTraceInputBound h X
  have length : solverInput.length = word.length := (List.length_map ..).symm
  have size : word.length ≤ M := steinerUnaryForestOriginalWeightedInputAnswer_length_le h edges requests
  have solverSize : solverInput.length ≤ M := length.trans_le size
  have solverTime : steinerUnaryWeightedNativeTraceClock.eval solverInput.length ≤ steinerUnaryWeightedNativeTraceClock.eval M :=
    originalWeightedTracePoly_mono steinerUnaryWeightedNativeTraceClock solverSize
  change (steinerUnaryForestOriginalWeightedInputClock h).eval X+(2*word.length+2)+
    steinerUnaryWeightedNativeTraceClock.eval solverInput.length+1 ≤ (steinerUnaryForestOriginalWeightedTraceClock h).eval X
  rw [originalWeightedTraceClock_eval]
  change _ ≤ (steinerUnaryForestOriginalWeightedInputClock h).eval X+2*M+3+steinerUnaryWeightedNativeTraceClock.eval M
  omega

/-- The weighted forest phase has a native polynomial from the original trace at each fixed height. -/
noncomputable def steinerUnaryForestOriginalWeightedTraceMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalWeightedInput h input.2.1 input.2.2)
      id (fun input => steinerUnaryForestOriginalWeightedTraceAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryForestOriginalWeightedTraceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalWeightedTraceClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalWeightedTraceMachine_run h input.2.1 input.2.2

/-- The cut records before the table are in chronological order in the loop alphabet. -/
def steinerForestOriginalWeightedTraceCutArchive {n : ℕ} (cuts : List (List (Fin n × Fin n))) : List SteinerWeightedStoredLoopSymbol :=
  cuts.flatMap fun cut => (steinerUnaryWeightedStoredStepReport cut).map Sum.inr ++ [Sum.inl ()]

/-- The outer trace boundary separates the loop-tagged cut archive from the step-tagged table. -/
theorem encodeSteinerUnaryForestOriginalWeightedTraceResult_split {n : ℕ}
    (table : List (BinaryWeightedPairRow (Fin n))) (cuts : List (List (Fin n × Fin n))) :
    encodeSteinerUnaryForestOriginalWeightedTraceResult table cuts =
        (steinerForestOriginalWeightedTraceCutArchive cuts).map
          (fun piece => steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceStoredSymbol (.inr piece))) ++
        steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceStoredSymbol (.inl ())) ::
        (steinerUnaryWeightedStoredStepTable table).map (fun piece =>
          steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceStoredSymbol (.inr (.inr piece)))) := by
  have archive : (steinerForestOriginalWeightedTraceCutArchive cuts).map Sum.inr = cuts.flatMap originalWeightedTraceCut := by
    simp only [steinerForestOriginalWeightedTraceCutArchive,List.map_flatMap,List.map_append,List.map_singleton]
    rfl
  rw [encodeSteinerUnaryForestOriginalWeightedTraceResult, ← archive]
  simp only [originalWeightedTraceTable,List.map_append,List.map_cons,List.map_map,Function.comp_def]

end OnlineReachabilityPreservers
