import OnlineReachabilityPreservers.SteinerUnaryForestRoundingContextFromStartup

/-! Compute the rounding context from the original graph with both native stages mounted. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalRoundingContextSymbol := SteinerWeightedRoundingContextSymbol
private abbrev OriginalRoundingStartup := steinerUnaryForestOriginalStartupMachine
private abbrev OriginalRoundingContext := steinerUnaryForestRoundingContextFromStartupMachine

/-- Supply exactly the original graph word with its height and vertex count. -/
def encodeSteinerUnaryForestOriginalRoundingContext {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    List OriginalRoundingContextSymbol := (encodeSteinerUnaryForestOriginalStartup h graph).map Sum.inl

private instance : Fintype OriginalRoundingStartup.Λ := OriginalRoundingStartup.ΛFin
private instance : Fintype OriginalRoundingStartup.σ := OriginalRoundingStartup.σFin
private instance : Fintype OriginalRoundingContext.Λ := OriginalRoundingContext.ΛFin
private instance : Fintype OriginalRoundingContext.σ := OriginalRoundingContext.σFin

private inductive OriginalRoundingContextLabel where
  | startup (state : OriginalRoundingStartup.Λ) | context (state : OriginalRoundingContext.Λ) | finish
  deriving Fintype

private abbrev OriginalRoundingContextRegister := OriginalRoundingStartup.σ × OriginalRoundingContext.σ
private abbrev OriginalRoundingContextCode := StackMachineTag.Program (Fin 42) OriginalRoundingContextSymbol
  OriginalRoundingContextLabel OriginalRoundingContextRegister
private abbrev OriginalRoundingContextTapes := Fin 42 → List OriginalRoundingContextSymbol

private def originalRoundingContextInitial : OriginalRoundingContextRegister := (OriginalRoundingStartup.initialState,OriginalRoundingContext.initialState)
private def originalRoundingStartupSlots : Fin 42 ↪ Fin 42 := Fin.castLEEmb (by decide)
private def originalRoundingContextSlots : Fin 26 ↪ Fin 42 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (17 : Fin 42) 4).toEmbedding

private def originalRoundingStartupTag : StackMachineTag SteinerForestWeightedStartupSymbol OriginalRoundingContextSymbol
    OriginalRoundingStartup.Λ OriginalRoundingContextLabel OriginalRoundingStartup.σ OriginalRoundingContextRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeLabel := .startup
  writeRegister state := (state,OriginalRoundingContext.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoundingContextTag : StackMachineTag OriginalRoundingContextSymbol OriginalRoundingContextSymbol
    OriginalRoundingContext.Λ OriginalRoundingContextLabel OriginalRoundingContext.σ OriginalRoundingContextRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .context
  writeRegister state := (OriginalRoundingStartup.initialState,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRoundingContextProgram : OriginalRoundingContextLabel → OriginalRoundingContextCode
  | .startup state => StackIndexEmbedding.statement originalRoundingStartupSlots
    (originalRoundingStartupTag.returningStatement (.context OriginalRoundingContext.main) (OriginalRoundingStartup.m state))
  | .context state => StackIndexEmbedding.statement originalRoundingContextSlots
    (originalRoundingContextTag.returningStatement .finish (OriginalRoundingContext.m state))
  | .finish => load (fun _ => originalRoundingContextInitial) halt

/-- The native startup word feeds the context constructor directly on its input tape. -/
abbrev steinerUnaryForestOriginalRoundingContextMachine : FinTM2 where
  K := Fin 42
  k₀ := 38
  k₁ := 25
  Γ _ := OriginalRoundingContextSymbol
  Λ := OriginalRoundingContextLabel
  σ := OriginalRoundingContextRegister
  m := originalRoundingContextProgram
  main := .startup OriginalRoundingStartup.main
  initialState := originalRoundingContextInitial

private def originalRoundingContextEmpty : OriginalRoundingContextTapes := fun _ => []
private def originalRoundingContextTape (port : Fin 42) (word : List OriginalRoundingContextSymbol) : OriginalRoundingContextTapes :=
  Function.update originalRoundingContextEmpty port word
private def originalRoundingContextCfg (label : Option OriginalRoundingContextLabel) (port : Fin 42)
    (word : List OriginalRoundingContextSymbol) : steinerUnaryForestOriginalRoundingContextMachine.Cfg :=
  ⟨label,originalRoundingContextInitial,originalRoundingContextTape port word⟩
private abbrev OriginalRoundingContextRun (a b : steinerUnaryForestOriginalRoundingContextMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalRoundingContextMachine.step a (some b) clock
private def originalRoundingContextThen {a b c : steinerUnaryForestOriginalRoundingContextMachine.Cfg} {first last : ℕ}
    (left : OriginalRoundingContextRun a b first) (right : OriginalRoundingContextRun b c last) : OriginalRoundingContextRun a c (first+last) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private noncomputable def originalRoundingStartupRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestOriginalStartup h graph
    let output := steinerUnaryForestOriginalStartupAnswer h graph
    OriginalRoundingContextRun (originalRoundingContextCfg (some (.startup OriginalRoundingStartup.main)) 38 (input.map Sum.inl))
      (originalRoundingContextCfg (some (.context OriginalRoundingContext.main)) 4 (output.map Sum.inl))
      ((steinerUnaryForestOriginalStartupClock h).eval input.length) := by
  let input := encodeSteinerUnaryForestOriginalStartup h graph
  let output := steinerUnaryForestOriginalStartupAnswer h graph
  let spare := originalRoundingContextEmpty
  let next := OriginalRoundingContextLabel.context OriginalRoundingContext.main
  have vacant (slot : Fin 42) : spare (originalRoundingStartupSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalRoundingStartupSlots originalRoundingStartupTag next
    spare vacant (initList OriginalRoundingStartup input) 38 input (.startup OriginalRoundingStartup.main)
    originalRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalRoundingStartupSlots originalRoundingStartupTag next
    spare vacant (haltList OriginalRoundingStartup output) 4 output next originalRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRoundingStartupSlots originalRoundingStartupTag next spare
    (base := OriginalRoundingStartup.m) (host := originalRoundingContextProgram) (fun _ => rfl)
    (steinerUnaryForestOriginalStartupMachine_run h graph)
  rw [first,last] at run
  exact run

private noncomputable def originalRoundingContextRun {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryForestRoundingContextFromStartup h graph
    let output := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
    OriginalRoundingContextRun (originalRoundingContextCfg (some (.context OriginalRoundingContext.main)) 4 input)
      (originalRoundingContextCfg (some .finish) 25 output) (steinerUnaryForestRoundingContextFromStartupClock.eval input.length) := by
  let input := encodeSteinerUnaryForestRoundingContextFromStartup h graph
  let output := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  let spare := originalRoundingContextEmpty
  have vacant (slot : Fin 26) : spare (originalRoundingContextSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton originalRoundingContextSlots originalRoundingContextTag .finish
    spare vacant rfl (initList OriginalRoundingContext input) 17 input (.context OriginalRoundingContext.main)
    originalRoundingContextInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton originalRoundingContextSlots originalRoundingContextTag .finish
    spare vacant rfl (haltList OriginalRoundingContext output) 25 output .finish originalRoundingContextInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalRoundingContextSlots originalRoundingContextTag .finish spare
    (base := OriginalRoundingContext.m) (host := originalRoundingContextProgram) (fun _ => rfl)
    (steinerUnaryForestRoundingContextFromStartupMachine_run h graph)
  rw [first,last] at run
  exact run

private def originalRoundingContextFinish (word : List OriginalRoundingContextSymbol) :
    OriginalRoundingContextRun (originalRoundingContextCfg (some .finish) 25 word)
      (haltList steinerUnaryForestOriginalRoundingContextMachine word) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (originalRoundingContextCfg none 25 word) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalRoundingContextInitial)
  funext slot
  by_cases there : slot = 25
  · subst slot; rfl
  · simp [originalRoundingContextTape,originalRoundingContextEmpty,there]

private noncomputable def originalRoundingStartupSize (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let N := Polynomial.C 6*X*(X+Polynomial.C 1)^h
  let B := Polynomial.C 3*X+Polynomial.C 11+N^3+N^2
  N+Polynomial.C 3*(B+(B^2+B)+Polynomial.C 1)+Polynomial.C 2

private theorem originalRoundingStartupSize_eval (h X : ℕ) :
    (originalRoundingStartupSize h).eval X = steinerUnaryForestOriginalWeightedFixedBound h X := by
  simp only [originalRoundingStartupSize,steinerUnaryForestOriginalWeightedFixedBound,steinerUnaryForestPriceInputSizeBound,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

private theorem originalRoundingContext_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b lower
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _))

/-- The produced prefix length is polynomial in the original graph word at fixed height. -/
theorem steinerUnaryForestOriginalRoundingContextAnswer_length_le {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalRoundingContext h graph
    (steinerUnaryForestRoundingContextFromStartupAnswer h graph).length ≤
      steinerUnaryForestRoundingContextFrameBound (steinerUnaryForestOriginalWeightedFixedBound h raw.length)+4 := by
  have boot := steinerUnaryForestOriginalStartupAnswer_length_le h graph
  have ready := steinerUnaryForestRoundingContextFromStartupAnswer_length_le h graph
  let X := (encodeSteinerUnaryForestOriginalStartup h graph).length
  change (steinerUnaryForestOriginalStartupAnswer h graph).length ≤ steinerUnaryForestOriginalWeightedFixedBound h X at boot
  simp only [encodeSteinerUnaryForestRoundingContextFromStartup,List.length_map] at ready
  apply ready.trans
  simp only [encodeSteinerUnaryForestOriginalRoundingContext,List.length_map,steinerUnaryForestRoundingContextFrameBound]
  gcongr

/-- Compose the original-graph startup clock with the capacity context clock. -/
noncomputable def steinerUnaryForestOriginalRoundingContextClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalStartupClock h+steinerUnaryForestRoundingContextFromStartupClock.comp (originalRoundingStartupSize h)+Polynomial.C 1

/-- A single native execution from the original graph gives the exact capacity context. -/
noncomputable def steinerUnaryForestOriginalRoundingContextMachine_run {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryForestOriginalRoundingContext h graph
    TM2OutputsInTime steinerUnaryForestOriginalRoundingContextMachine raw
      (some ((steinerUnaryForestRoundingContextFromStartupAnswer h graph).map Sum.inr)) ((steinerUnaryForestOriginalRoundingContextClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalRoundingContext h graph
  let input := encodeSteinerUnaryForestRoundingContextFromStartup h graph
  let output := (steinerUnaryForestRoundingContextFromStartupAnswer h graph).map (Sum.inr (α := SteinerForestWeightedStartupSymbol))
  have run := originalRoundingContextThen (originalRoundingContextThen (originalRoundingStartupRun h graph) (originalRoundingContextRun h graph))
    (originalRoundingContextFinish output)
  have initial : initList steinerUnaryForestOriginalRoundingContextMachine raw = originalRoundingContextCfg (some (.startup OriginalRoundingStartup.main)) 38 raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalRoundingContextLabel.startup OriginalRoundingStartup.main)) originalRoundingContextInitial)
    funext slot
    by_cases there : slot = 38
    · subst slot; rfl
    · simp [originalRoundingContextTape,originalRoundingContextEmpty,there]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalRoundingContextMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  have bound : input.length ≤ steinerUnaryForestOriginalWeightedFixedBound h X := by
    simp only [input,X,raw,encodeSteinerUnaryForestOriginalRoundingContext,encodeSteinerUnaryForestRoundingContextFromStartup,List.length_map]
    exact steinerUnaryForestOriginalStartupAnswer_length_le h graph
  have time : steinerUnaryForestRoundingContextFromStartupClock.eval input.length ≤
      steinerUnaryForestRoundingContextFromStartupClock.eval (steinerUnaryForestOriginalWeightedFixedBound h X) :=
    originalRoundingContext_mono steinerUnaryForestRoundingContextFromStartupClock bound
  have rawSize : (encodeSteinerUnaryForestOriginalStartup h graph).length = X := (List.length_map ..).symm
  change (steinerUnaryForestOriginalStartupClock h).eval (encodeSteinerUnaryForestOriginalStartup h graph).length+
    steinerUnaryForestRoundingContextFromStartupClock.eval input.length+1 ≤ (steinerUnaryForestOriginalRoundingContextClock h).eval X
  rw [rawSize]
  simp only [steinerUnaryForestOriginalRoundingContextClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,originalRoundingStartupSize_eval]
  omega

/-- The capacity context is native polynomial time in the original graph at fixed height. -/
noncomputable def steinerUnaryForestOriginalRoundingContextMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryForestOriginalRoundingContext h input.2)
      id (fun input => (steinerUnaryForestRoundingContextFromStartupAnswer h input.2).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → OriginalRoundingContextSymbol)) where
  tm := steinerUnaryForestOriginalRoundingContextMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalRoundingContextClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalRoundingContextMachine_run h input.2

end OnlineReachabilityPreservers
