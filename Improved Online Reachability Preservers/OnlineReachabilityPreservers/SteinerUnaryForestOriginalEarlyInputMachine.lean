import OnlineReachabilityPreservers.SteinerUnaryForestOriginalReplayContextSetupMachine

/-! Run the early replay directly from the original graph, finite tape, and early arrivals. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev EarlyInputSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev EarlyInputWord := List EarlyInputSymbol
private abbrev EarlyInputContext (height : ℕ) := steinerUnaryForestOriginalReplayContextSetupMachine height
private abbrev EarlyInputContextLabel := (EarlyInputContext 0).Λ
private abbrev EarlyInputContextRegister := (EarlyInputContext 0).σ
private abbrev EarlyInputGraph := steinerUnaryForestOriginalReplayGraphSetupMachine
private abbrev EarlyInputReplay (height : ℕ) := steinerUnaryForestOriginalEarlyReplayMachine height
private abbrev EarlyInputReplayLabel := (EarlyInputReplay 0).Λ
private abbrev EarlyInputReplayRegister := (EarlyInputReplay 0).σ

private instance : Fintype EarlyInputSymbol := (EarlyInputReplay 0).Γk₀Fin
private instance : Fintype EarlyInputContextLabel := (EarlyInputContext 0).ΛFin
private instance : Fintype EarlyInputContextRegister := (EarlyInputContext 0).σFin
private instance : Fintype EarlyInputGraph.Λ := EarlyInputGraph.ΛFin
private instance : Fintype EarlyInputGraph.σ := EarlyInputGraph.σFin
private instance : Fintype EarlyInputReplayLabel := (EarlyInputReplay 0).ΛFin
private instance : Fintype EarlyInputReplayRegister := (EarlyInputReplay 0).σFin

private inductive EarlyInputLabel where
  | context (label : EarlyInputContextLabel) | graph (label : EarlyInputGraph.Λ)
  | replay (label : EarlyInputReplayLabel) | finish
  deriving Fintype

private abbrev EarlyInputRegister := EarlyInputContextRegister × EarlyInputGraph.σ × EarlyInputReplayRegister
private abbrev EarlyInputCode := StackMachineTag.Program (Fin 114) EarlyInputSymbol EarlyInputLabel EarlyInputRegister
private def earlyInputInitial : EarlyInputRegister :=
  ((EarlyInputContext 0).initialState,EarlyInputGraph.initialState,(EarlyInputReplay 0).initialState)
private def earlyInputContextEntry : EarlyInputLabel := .context (EarlyInputContext 0).main
private def earlyInputGraphEntry : EarlyInputLabel := .graph EarlyInputGraph.main
private def earlyInputReplayEntry : EarlyInputLabel := .replay (EarlyInputReplay 0).main
private def earlyInputContextSlots : Fin 7 ↪ Fin 114 := Fin.castLEEmb (by decide)
private def earlyInputGraphSlots : Fin 15 ↪ Fin 114 := Fin.castLEEmb (by decide)
private def earlyInputReplaySlots : Fin 114 ↪ Fin 114 := Function.Embedding.refl _

private def earlyInputContextTag : StackMachineTag EarlyInputSymbol EarlyInputSymbol
    EarlyInputContextLabel EarlyInputLabel EarlyInputContextRegister EarlyInputRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .context
  writeRegister register := (register,earlyInputInitial.2)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyInputGraphTag : StackMachineTag EarlyInputSymbol EarlyInputSymbol
    EarlyInputGraph.Λ EarlyInputLabel EarlyInputGraph.σ EarlyInputRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .graph
  writeRegister register := (earlyInputInitial.1,register,earlyInputInitial.2.2)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyInputReplayTag : StackMachineTag EarlyInputSymbol EarlyInputSymbol
    EarlyInputReplayLabel EarlyInputLabel EarlyInputReplayRegister EarlyInputRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .replay
  writeRegister register := (earlyInputInitial.1,earlyInputInitial.2.1,register)
  readRegister register := register.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def earlyInputProgram (height : ℕ) : EarlyInputLabel → EarlyInputCode
  | .context label => StackIndexEmbedding.statement earlyInputContextSlots
      (earlyInputContextTag.returningStatement earlyInputGraphEntry ((EarlyInputContext height).m label))
  | .graph label => StackIndexEmbedding.statement earlyInputGraphSlots
      (earlyInputGraphTag.returningStatement earlyInputReplayEntry (EarlyInputGraph.m label))
  | .replay label => StackIndexEmbedding.statement earlyInputReplaySlots
      (earlyInputReplayTag.returningStatement .finish ((EarlyInputReplay height).m label))
  | .finish => halt

/-- Prepare the initial fields and run the native early replay on the original input. -/
abbrev steinerUnaryForestOriginalEarlyInputMachine (height : ℕ) : FinTM2 where
  K := Fin 114
  k₀ := 0
  k₁ := 0
  Γ _ := EarlyInputSymbol
  Λ := EarlyInputLabel
  main := earlyInputContextEntry
  σ := EarlyInputRegister
  initialState := earlyInputInitial
  m := earlyInputProgram height

private abbrev EarlyInputHost := steinerUnaryForestOriginalEarlyInputMachine

private def earlyInputBlank : Fin 114 → EarlyInputWord := fun _ => []
private def earlyInputCfg (height : ℕ) (label : Option EarlyInputLabel) (word : EarlyInputWord) : (EarlyInputHost height).Cfg :=
  ⟨label,earlyInputInitial,Function.update earlyInputBlank 0 word⟩

private abbrev EarlyInputRun {height : ℕ} (first last : (EarlyInputHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (EarlyInputHost height).step first (some last) ticks

private def earlyInputThen {height : ℕ} {first middle last : (EarlyInputHost height).Cfg} {x y : ℕ}
    (before : EarlyInputRun (height := height) first middle x) (after : EarlyInputRun (height := height) middle last y) :
    EarlyInputRun (height := height) first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def earlyInputContextRun (height : ℕ) (input output : EarlyInputWord) (ticks : ℕ)
    (context : TM2OutputsInTime (EarlyInputContext height) input (some output) ticks) :
    EarlyInputRun (height := height)
      (earlyInputCfg height (some earlyInputContextEntry) input) (earlyInputCfg height (some earlyInputGraphEntry) output) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton earlyInputContextSlots earlyInputContextTag earlyInputGraphEntry earlyInputBlank
    (fun _ => rfl) rfl (initList (EarlyInputContext height) input) 0 input earlyInputContextEntry earlyInputInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton earlyInputContextSlots earlyInputContextTag earlyInputGraphEntry earlyInputBlank
    (fun _ => rfl) rfl (haltList (EarlyInputContext height) output) 0 output earlyInputGraphEntry earlyInputInitial rfl rfl (fun _ => rfl)
  have mounted := StackIndexEmbedding.mountedReturn_run earlyInputContextSlots earlyInputContextTag earlyInputGraphEntry earlyInputBlank
    (base := (EarlyInputContext height).m) (host := earlyInputProgram height) (fun _ => rfl) context
  change EarlyInputRun (height := height)
    (StackIndexEmbedding.mountedReturn earlyInputContextSlots earlyInputContextTag earlyInputGraphEntry earlyInputBlank (initList (EarlyInputContext height) input))
    (StackIndexEmbedding.mountedReturn earlyInputContextSlots earlyInputContextTag earlyInputGraphEntry earlyInputBlank (haltList (EarlyInputContext height) output))
    ticks at mounted
  rw [start,stop] at mounted
  exact mounted

private noncomputable def earlyInputGraphRun (height : ℕ) (input output : EarlyInputWord) (ticks : ℕ)
    (graph : TM2OutputsInTime EarlyInputGraph input (some output) ticks) :
    EarlyInputRun (height := height)
      (earlyInputCfg height (some earlyInputGraphEntry) input) (earlyInputCfg height (some earlyInputReplayEntry) output) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton earlyInputGraphSlots earlyInputGraphTag earlyInputReplayEntry earlyInputBlank
    (fun _ => rfl) rfl (initList EarlyInputGraph input) 0 input earlyInputGraphEntry earlyInputInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton earlyInputGraphSlots earlyInputGraphTag earlyInputReplayEntry earlyInputBlank
    (fun _ => rfl) rfl (haltList EarlyInputGraph output) 0 output earlyInputReplayEntry earlyInputInitial rfl rfl (fun _ => rfl)
  have mounted := StackIndexEmbedding.mountedReturn_run earlyInputGraphSlots earlyInputGraphTag earlyInputReplayEntry earlyInputBlank
    (base := EarlyInputGraph.m) (host := earlyInputProgram height) (fun _ => rfl) graph
  change EarlyInputRun (height := height)
    (StackIndexEmbedding.mountedReturn earlyInputGraphSlots earlyInputGraphTag earlyInputReplayEntry earlyInputBlank (initList EarlyInputGraph input))
    (StackIndexEmbedding.mountedReturn earlyInputGraphSlots earlyInputGraphTag earlyInputReplayEntry earlyInputBlank (haltList EarlyInputGraph output))
    ticks at mounted
  rw [start,stop] at mounted
  exact mounted

private noncomputable def earlyInputReplayRun (height : ℕ) (input output : EarlyInputWord) (ticks : ℕ)
    (replay : TM2OutputsInTime (EarlyInputReplay height) input (some output) ticks) :
    EarlyInputRun (height := height)
      (earlyInputCfg height (some earlyInputReplayEntry) input) (earlyInputCfg height (some .finish) output) ticks := by
  have start := StackIndexEmbedding.mountedReturn_singleton earlyInputReplaySlots earlyInputReplayTag .finish earlyInputBlank
    (fun _ => rfl) rfl (initList (EarlyInputReplay height) input) 0 input earlyInputReplayEntry earlyInputInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_singleton earlyInputReplaySlots earlyInputReplayTag .finish earlyInputBlank
    (fun _ => rfl) rfl (haltList (EarlyInputReplay height) output) 0 output .finish earlyInputInitial rfl rfl (fun _ => rfl)
  have mounted := StackIndexEmbedding.mountedReturn_run earlyInputReplaySlots earlyInputReplayTag .finish earlyInputBlank
    (base := (EarlyInputReplay height).m) (host := earlyInputProgram height) (fun _ => rfl) replay
  change EarlyInputRun (height := height)
    (StackIndexEmbedding.mountedReturn earlyInputReplaySlots earlyInputReplayTag .finish earlyInputBlank (initList (EarlyInputReplay height) input))
    (StackIndexEmbedding.mountedReturn earlyInputReplaySlots earlyInputReplayTag .finish earlyInputBlank (haltList (EarlyInputReplay height) output))
    ticks at mounted
  rw [start,stop] at mounted
  exact mounted

private noncomputable def earlyInputContextSize (height : ℕ) : Polynomial ℕ :=
  Polynomial.C 6*Polynomial.X+Polynomial.C (height+3)
private noncomputable def earlyInputPreparedSize (height : ℕ) : Polynomial ℕ :=
  earlyInputContextSize height+Polynomial.C 5*Polynomial.X+Polynomial.C 15+Polynomial.C 10*Polynomial.X^3

/-- The clocks of the two preparation stages and the early replay compose polynomially at fixed height. -/
noncomputable def steinerUnaryForestOriginalEarlyInputClock (height : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalReplayContextSetupClock+
    steinerUnaryForestOriginalReplayGraphSetupClock.comp (earlyInputContextSize height)+
    (steinerUnaryForestOriginalEarlyReplayClock height).comp (earlyInputPreparedSize height)+Polynomial.C 1

private theorem earlyInputPolynomialMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private theorem earlyInputContextSize_bound {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    (steinerForestOriginalReplayContextSetupAnswer height graph tape arrivals).length ≤ (earlyInputContextSize height).eval input.length := by
  intro input
  have bound := steinerForestOriginalReplayContextSetupAnswer_length_le height graph arrivals tape
  simpa only [earlyInputContextSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Nat.add_assoc] using bound

private theorem earlyInputGraphSize_bound {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : EarlyInputWord) :
    (steinerForestOriginalReplayGraphSetupAnswer graph suffix).length ≤
      (encodeSteinerForestOriginalReplayGraphSetup graph suffix).length+5*n+15+10*n^3 := by
  have original := steinerForestCanonicalRoundGraphWord_length_le graph.toFinset
  have empty := steinerForestCanonicalRoundGraphWord_length_le (∅ : Arcs (Fin n))
  simp only [steinerForestOriginalReplayGraphSetupAnswer,encodeSteinerForestOriginalReplayGraphSetup,List.length_append,List.length_cons,
    List.length_map]
  omega

private theorem earlyInputPreparedSize_bound {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    (encodeSteinerForestOriginalEarlyReplay height graph [] tape ∅ arrivals).length ≤ (earlyInputPreparedSize height).eval input.length := by
  intro input
  let suffix : EarlyInputWord := steinerForestOriginalScheduledRoundContext height graph [] tape++(Sum.inl ())::arrivals.flatMap steinerForestOriginalRoundArrivalWord
  have frame : steinerForestOriginalReplayGraphSetupAnswer graph suffix = encodeSteinerForestOriginalEarlyReplay height graph [] tape ∅ arrivals :=
    steinerForestOriginalReplayGraphSetupAnswer_earlyReplay height graph arrivals tape
  rw [← frame]
  have graphBound := earlyInputGraphSize_bound graph suffix
  change (steinerForestOriginalReplayGraphSetupAnswer graph suffix).length ≤
    (steinerForestOriginalReplayContextSetupAnswer height graph tape arrivals).length+5*n+15+10*n^3 at graphBound
  have contextBound := earlyInputContextSize_bound height graph arrivals tape
  change _ ≤ (earlyInputContextSize height).eval input.length at contextBound
  have count : n ≤ input.length := by
    simp only [input,encodeSteinerForestOriginalReplayContextSetup,encodeSteinerForestOriginalReplayGraphSetup,
      encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
      List.length_append,List.length_map,List.length_cons,List.length_replicate]
    omega
  have cubic := Nat.pow_le_pow_left count 3
  simp only [earlyInputPreparedSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  omega

private theorem earlyInputSingleton (height : ℕ) (state : Option EarlyInputLabel) (word : EarlyInputWord) :
    (earlyInputCfg height state word).stk = fun slot => if slot = 0 then word else [] := by
  funext slot
  exact Function.update_apply (fun _ : Fin 114 => []) 0 word slot

/-- The actual original graph, finite tape and early arrival stream produce the exact early purchase trace. -/
noncomputable def steinerUnaryForestOriginalEarlyInputMachine_run {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    let output := steinerForestOriginalEarlyTraceWord (steinerForestOriginalEarlyReplayPurchases height graph [] tape ∅ arrivals)
    TM2OutputsInTime (steinerUnaryForestOriginalEarlyInputMachine height) input (some output)
      ((steinerUnaryForestOriginalEarlyInputClock height).eval input.length) := by
  intro input output
  let context := steinerForestOriginalReplayContextSetupAnswer height graph tape arrivals
  let prepared := encodeSteinerForestOriginalEarlyReplay height graph [] tape ∅ arrivals
  let contextTime := steinerUnaryForestOriginalReplayContextSetupClock.eval input.length
  let graphTime := steinerUnaryForestOriginalReplayGraphSetupClock.eval context.length
  let replayTime := (steinerUnaryForestOriginalEarlyReplayClock height).eval prepared.length
  have buildContext := earlyInputContextRun height input context contextTime
    (steinerUnaryForestOriginalReplayContextSetupMachine_run height graph arrivals tape)
  have buildGraph := earlyInputGraphRun height context prepared graphTime
    (steinerUnaryForestOriginalReplayGraphSetupMachine_run_earlyReplay height graph arrivals tape)
  have replay := earlyInputReplayRun height prepared output replayTime
    (steinerUnaryForestOriginalEarlyReplayMachine_run height graph [] tape ∅ arrivals)
  have finalTick : EarlyInputRun (height := height) (earlyInputCfg height (some .finish) output)
      (earlyInputCfg height none output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have begin : earlyInputCfg height (some earlyInputContextEntry) input = initList (EarlyInputHost height) input := by
    apply congrArg (TM2.Cfg.mk (some earlyInputContextEntry) earlyInputInitial)
    exact earlyInputSingleton height (some earlyInputContextEntry) input
  have finish : earlyInputCfg height none output = haltList (EarlyInputHost height) output := by
    apply congrArg (TM2.Cfg.mk none earlyInputInitial)
    exact earlyInputSingleton height none output
  have run := earlyInputThen (earlyInputThen (earlyInputThen buildContext buildGraph) replay) finalTick
  rw [begin,finish] at run
  have contextSize := earlyInputContextSize_bound height graph arrivals tape
  change context.length ≤ (earlyInputContextSize height).eval input.length at contextSize
  have preparedSize := earlyInputPreparedSize_bound height graph arrivals tape
  change prepared.length ≤ (earlyInputPreparedSize height).eval input.length at preparedSize
  have graphClock : graphTime ≤ steinerUnaryForestOriginalReplayGraphSetupClock.eval ((earlyInputContextSize height).eval input.length) :=
    earlyInputPolynomialMonotone _ contextSize
  have replayClock : replayTime ≤ (steinerUnaryForestOriginalEarlyReplayClock height).eval ((earlyInputPreparedSize height).eval input.length) :=
    earlyInputPolynomialMonotone _ preparedSize
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnaryForestOriginalEarlyInputClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C]
  change contextTime+graphTime+replayTime+1 ≤ contextTime+
    steinerUnaryForestOriginalReplayGraphSetupClock.eval ((earlyInputContextSize height).eval input.length)+
    (steinerUnaryForestOriginalEarlyReplayClock height).eval ((earlyInputPreparedSize height).eval input.length)+1
  omega

end OnlineReachabilityPreservers
