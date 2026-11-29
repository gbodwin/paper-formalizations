import OnlineReachabilityPreservers.SteinerUnaryForestWeightedFinalTableMachine
import OnlineReachabilityPreservers.SteinerStackOutputSize

/-! Return the compact native weighted table directly from the original graph and arrivals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalFinalTableSymbol := SteinerForestWeightedFinalTableSymbol
private abbrev OriginalFinalTrace := steinerUnaryForestOriginalWeightedTraceMachine
private abbrev OriginalFinalExtract := steinerUnaryForestWeightedFinalTableMachine

/-- Use the same original graph and chronological arrival word as the weighted solver. -/
def encodeSteinerUnaryForestOriginalFinalTable {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List OriginalFinalTableSymbol := (encodeSteinerUnaryForestOriginalWeightedInput h graph arrivals).map Sum.inl

/-- The result gives exactly the compact capacity input table after the final weighted update. -/
def steinerUnaryForestOriginalFinalTableAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List SteinerWeightedCapacityTableSymbol :=
  let prepared := steinerUnaryWeightedForestInput graph.toFinset h arrivals
  let result := steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests
  steinerUnaryForestWeightedFinalTableAnswer result.1

private instance : Fintype OriginalFinalTrace.Λ := OriginalFinalTrace.ΛFin
private instance : Fintype OriginalFinalTrace.σ := OriginalFinalTrace.σFin
private instance : Fintype OriginalFinalExtract.Λ := OriginalFinalExtract.ΛFin
private instance : Fintype OriginalFinalExtract.σ := OriginalFinalExtract.σFin

private inductive OriginalFinalTableLabel where
  | trace (state : OriginalFinalTrace.Λ) | extract (state : OriginalFinalExtract.Λ) | finish
  deriving Fintype

private abbrev OriginalFinalTableRegister := OriginalFinalTrace.σ × OriginalFinalExtract.σ
private abbrev OriginalFinalTableCode := StackMachineTag.Program (Fin 75) OriginalFinalTableSymbol OriginalFinalTableLabel OriginalFinalTableRegister
private abbrev OriginalFinalTableTapes := Fin 75 → List OriginalFinalTableSymbol

private def originalFinalTableInitial : OriginalFinalTableRegister := (OriginalFinalTrace.initialState,OriginalFinalExtract.initialState)
private def originalFinalTraceSlots : Fin 75 ↪ Fin 75 := Fin.castLEEmb (by decide)
private def originalFinalExtractSlots : Fin 3 ↪ Fin 75 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 75) 67).toEmbedding

private def originalFinalTraceTag : StackMachineTag SteinerForestWeightedStartupSymbol OriginalFinalTableSymbol
    OriginalFinalTrace.Λ OriginalFinalTableLabel OriginalFinalTrace.σ OriginalFinalTableRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeLabel := .trace
  writeRegister s := (s,OriginalFinalExtract.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalFinalExtractTag : StackMachineTag OriginalFinalTableSymbol OriginalFinalTableSymbol
    OriginalFinalExtract.Λ OriginalFinalTableLabel OriginalFinalExtract.σ OriginalFinalTableRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .extract
  writeRegister s := (OriginalFinalTrace.initialState,s)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalFinalTableProgram : OriginalFinalTableLabel → OriginalFinalTableCode
  | .trace state => StackIndexEmbedding.statement originalFinalTraceSlots
    (originalFinalTraceTag.returningStatement (.extract OriginalFinalExtract.main) (OriginalFinalTrace.m state))
  | .extract state => StackIndexEmbedding.statement originalFinalExtractSlots
    (originalFinalExtractTag.returningStatement .finish (OriginalFinalExtract.m state))
  | .finish => load (fun _ => originalFinalTableInitial) halt

/-- The native weighted solver's output tape is the extractor's input tape. -/
abbrev steinerUnaryForestOriginalFinalTableMachine : FinTM2 where
  K := Fin 75
  k₀ := 45
  k₁ := 2
  Γ _ := OriginalFinalTableSymbol
  Λ := OriginalFinalTableLabel
  σ := OriginalFinalTableRegister
  m := originalFinalTableProgram
  main := .trace OriginalFinalTrace.main
  initialState := originalFinalTableInitial

private def originalFinalTableEmpty : OriginalFinalTableTapes := fun _ => []
private def originalFinalTableTape (port : Fin 75) (word : List OriginalFinalTableSymbol) : OriginalFinalTableTapes :=
  Function.update originalFinalTableEmpty port word
private def originalFinalTableCfg (label : Option OriginalFinalTableLabel) (port : Fin 75) (word : List OriginalFinalTableSymbol) :
    steinerUnaryForestOriginalFinalTableMachine.Cfg := ⟨label,originalFinalTableInitial,originalFinalTableTape port word⟩
private abbrev OriginalFinalTableRun (a b : steinerUnaryForestOriginalFinalTableMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalFinalTableMachine.step a (some b) clock
private def originalFinalTableThen {a b c : steinerUnaryForestOriginalFinalTableMachine.Cfg} {x y : ℕ}
    (first : OriginalFinalTableRun a b x) (second : OriginalFinalTableRun b c y) : OriginalFinalTableRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private noncomputable def originalFinalTraceRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestOriginalWeightedInput h graph arrivals
    let out := steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals
    OriginalFinalTableRun (originalFinalTableCfg (some (.trace OriginalFinalTrace.main)) 45 (input.map Sum.inl))
      (originalFinalTableCfg (some (.extract OriginalFinalExtract.main)) 67 (out.map Sum.inl))
      ((steinerUnaryForestOriginalWeightedTraceClock h).eval input.length) := by
  let input := encodeSteinerUnaryForestOriginalWeightedInput h graph arrivals
  let out := steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals
  let spare := originalFinalTableEmpty
  let next := OriginalFinalTableLabel.extract OriginalFinalExtract.main
  have vacant (slot : Fin 75) : spare (originalFinalTraceSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalFinalTraceSlots originalFinalTraceTag next
    spare vacant (initList OriginalFinalTrace input) 45 input (.trace OriginalFinalTrace.main) originalFinalTableInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalFinalTraceSlots originalFinalTraceTag next
    spare vacant (haltList OriginalFinalTrace out) 67 out next originalFinalTableInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalFinalTraceSlots originalFinalTraceTag next spare
    (base := OriginalFinalTrace.m) (host := originalFinalTableProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalWeightedTraceMachine_run h graph arrivals)
  rw [first,last] at run
  exact run

private noncomputable def originalFinalExtractRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let input := (steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals).map Sum.inl
    let out := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
    OriginalFinalTableRun (originalFinalTableCfg (some (.extract OriginalFinalExtract.main)) 67 input)
      (originalFinalTableCfg (some .finish) 2 out) (2*input.length+2) := by
  let input := (steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals).map (Sum.inl (β := SteinerWeightedCapacityTableSymbol))
  let out := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := originalFinalTableEmpty
  have vacant (slot : Fin 3) : spare (originalFinalExtractSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalFinalExtractSlots originalFinalExtractTag .finish
    spare vacant rfl (initList OriginalFinalExtract input) 0 input (.extract OriginalFinalExtract.main) originalFinalTableInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalFinalExtractSlots originalFinalExtractTag .finish
    spare vacant rfl (haltList OriginalFinalExtract out) 2 out .finish originalFinalTableInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalFinalExtract input (some out) (2*input.length+2) :=
    steinerUnaryForestWeightedFinalTableMachine_fromOriginal h graph arrivals
  have run := StackIndexEmbedding.mountedReturn_run originalFinalExtractSlots originalFinalExtractTag .finish spare
    (base := OriginalFinalExtract.m) (host := originalFinalTableProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalFinalTableFinish (word : List OriginalFinalTableSymbol) :
    OriginalFinalTableRun (originalFinalTableCfg (some .finish) 2 word) (haltList steinerUnaryForestOriginalFinalTableMachine word) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (originalFinalTableCfg none 2 word) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalFinalTableInitial)
  funext slot
  by_cases there : slot = 2
  · subst slot; rfl
  · simp [originalFinalTableTape,originalFinalTableEmpty,there]

/-- The original weighted solver can write at most a fixed number of symbols per transition. -/
noncomputable def steinerUnaryForestOriginalFinalTableFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound OriginalFinalTrace)*steinerUnaryForestOriginalWeightedTraceClock h

private theorem originalFinalArchiveSize {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
    (steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals).length ≤ (steinerUnaryForestOriginalFinalTableFrame h).eval raw.length := by
  have length := steinerFinTM2OutputLength_le OriginalFinalTrace (steinerUnaryForestOriginalWeightedTraceMachine_run h graph arrivals)
  simp only [steinerUnaryForestOriginalFinalTableFrame,encodeSteinerUnaryForestOriginalFinalTable,List.length_map,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_mul]
  exact length

/-- The selected compact rows fit inside the bounded native trace result. -/
theorem steinerUnaryForestOriginalFinalTableAnswer_length_le {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
    (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).length ≤ (steinerUnaryForestOriginalFinalTableFrame h).eval raw.length := by
  apply Nat.le_trans _ (originalFinalArchiveSize h graph arrivals)
  rw [steinerUnaryForestOriginalWeightedTraceAnswer_fromZero,encodeSteinerUnaryForestOriginalWeightedTraceResult_split]
  simp only [steinerUnaryForestOriginalFinalTableAnswer,steinerUnaryForestWeightedFinalTableAnswer,steinerUnaryWeightedStoredStepTable,
    List.length_append,List.length_cons,List.length_map]
  omega

/-- The native weighted solve is followed by one linear extraction and a final halt. -/
noncomputable def steinerUnaryForestOriginalFinalTableClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalWeightedTraceClock h+Polynomial.C 2*steinerUnaryForestOriginalFinalTableFrame h+Polynomial.C 3

/-- From the original chronological trace, compute the actual final compact rows in one native execution. -/
noncomputable def steinerUnaryForestOriginalFinalTableMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
    TM2OutputsInTime steinerUnaryForestOriginalFinalTableMachine raw
      (some ((steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map Sum.inr))
      ((steinerUnaryForestOriginalFinalTableClock h).eval raw.length) := by
  let input := encodeSteinerUnaryForestOriginalWeightedInput h graph arrivals
  let raw := encodeSteinerUnaryForestOriginalFinalTable h graph arrivals
  let trace := (steinerUnaryForestOriginalWeightedTraceAnswer h graph arrivals).map (Sum.inl (β := SteinerWeightedCapacityTableSymbol))
  let out := (steinerUnaryForestOriginalFinalTableAnswer h graph arrivals).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  have run := originalFinalTableThen (originalFinalTableThen (originalFinalTraceRun h graph arrivals) (originalFinalExtractRun h graph arrivals))
    (originalFinalTableFinish out)
  have initial : initList steinerUnaryForestOriginalFinalTableMachine raw = originalFinalTableCfg (some (.trace OriginalFinalTrace.main)) 45 raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalFinalTableLabel.trace OriginalFinalTrace.main)) originalFinalTableInitial)
    funext slot
    by_cases there : slot = 45
    · subst slot; rfl
    · simp [originalFinalTableTape,originalFinalTableEmpty,there]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalFinalTableMachine raw) (some (haltList _ out)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have length : trace.length ≤ (steinerUnaryForestOriginalFinalTableFrame h).eval raw.length := by
    simp only [trace,List.length_map]
    exact originalFinalArchiveSize h graph arrivals
  have inputLength : input.length = raw.length := (List.length_map ..).symm
  change (steinerUnaryForestOriginalWeightedTraceClock h).eval input.length+(2*trace.length+2)+1 ≤
    (steinerUnaryForestOriginalFinalTableClock h).eval raw.length
  rw [inputLength]
  simp only [steinerUnaryForestOriginalFinalTableClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  omega

/-- The original trace to compact table has a native polynomial at each fixed height. -/
noncomputable def steinerUnaryForestOriginalFinalTableMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalFinalTable h input.2.1 input.2.2)
      id (fun input => (steinerUnaryForestOriginalFinalTableAnswer h input.2.1 input.2.2).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → OriginalFinalTableSymbol)) where
  tm := steinerUnaryForestOriginalFinalTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalFinalTableClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalFinalTableMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
