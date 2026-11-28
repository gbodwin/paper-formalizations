import OnlineReachabilityPreservers.SteinerSeedDecoderFrameMachine

/-! Frame the five counts and decode the tape in one finite machine. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CountSeedFrame := steinerSeedDecoderFrameMachine
private abbrev CountSeedDecode := steinerPreparedSeedDecoderMachine
private abbrev CountSeedSymbol := SteinerPreparedSeedSymbol

private instance : Fintype CountSeedFrame.Λ := CountSeedFrame.ΛFin
private instance : Fintype CountSeedFrame.σ := CountSeedFrame.σFin
private instance : Fintype CountSeedDecode.Λ := CountSeedDecode.ΛFin
private instance : Fintype CountSeedDecode.σ := CountSeedDecode.σFin

private inductive CountSeedLabel where
  | frame (label : CountSeedFrame.Λ)
  | decode (label : CountSeedDecode.Λ)
  deriving Fintype

private abbrev CountSeedRegister := CountSeedFrame.σ × CountSeedDecode.σ
private abbrev CountSeedCode := StackMachineTag.Program (Fin 12) CountSeedSymbol CountSeedLabel CountSeedRegister

private def countSeedInitial : CountSeedRegister := (CountSeedFrame.initialState,CountSeedDecode.initialState)
private def countSeedFrameStart : CountSeedLabel := .frame CountSeedFrame.main
private def countSeedDecodeStart : CountSeedLabel := .decode CountSeedDecode.main

private def countSeedFrameTag :
    StackMachineTag CountSeedSymbol CountSeedSymbol CountSeedFrame.Λ CountSeedLabel CountSeedFrame.σ CountSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,CountSeedDecode.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def countSeedDecoderTag :
    StackMachineTag CountSeedSymbol CountSeedSymbol CountSeedDecode.Λ CountSeedLabel CountSeedDecode.σ CountSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (CountSeedFrame.initialState,r)
  readRegister := Prod.snd
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def countSeedFrameSlots : Fin 7 ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) h)

private def countSeedFrameCode : CountSeedLabel → StackMachineTag.Program (Fin 7) CountSeedSymbol CountSeedLabel CountSeedRegister
  | .frame label => countSeedFrameTag.returningStatement countSeedDecodeStart (CountSeedFrame.m label)
  | _ => halt

private def countSeedProgram : CountSeedLabel → CountSeedCode
  | .frame label => StackIndexEmbedding.statement countSeedFrameSlots (countSeedFrameCode (.frame label))
  | .decode label => countSeedDecoderTag.statement (CountSeedDecode.m label)

/-- Move the computed counts into decoder order and run the three field
reads, sharing the live tape across both machines. -/
abbrev steinerSeedCountsDecoderMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := CountSeedSymbol
  Λ := CountSeedLabel
  main := countSeedFrameStart
  σ := CountSeedRegister
  initialState := countSeedInitial
  m := countSeedProgram

/-- The exact decoder output for the five counts and the same finite tape. -/
def steinerSeedCountsDecoderAnswer (request : SteinerUnarySeedBudgetCounts × List Bool) : List CountSeedSymbol :=
  steinerPreparedSeedDecoderAnswer (steinerSeedDecoderInputOfCounts request.1 request.2)

private def countSeedTapes (word : List CountSeedSymbol) (i : Fin 12) : List CountSeedSymbol :=
  if i = 0 then word else []

private def countSeedCfg (label : Option CountSeedLabel) (word : List CountSeedSymbol) : steinerSeedCountsDecoderMachine.Cfg :=
  ⟨label,countSeedInitial,countSeedTapes word⟩

private abbrev CountSeedRun (a b : steinerSeedCountsDecoderMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedCountsDecoderMachine.step a (some b) time

private noncomputable def countSeedMounted (c : CountSeedFrame.Cfg) : steinerSeedCountsDecoderMachine.Cfg :=
  StackIndexEmbedding.configuration countSeedFrameSlots (fun _ => []) (countSeedFrameTag.returningConfiguration countSeedDecodeStart c)

private theorem countSeedMountedTapes (c : CountSeedFrame.Cfg) (word : List CountSeedSymbol)
    (shape : ∀ i, c.stk i = if i = 0 then word else []) :
    (countSeedMounted c).stk = countSeedTapes word := by
  change StackIndexEmbedding.tapesAt countSeedFrameSlots (fun i => (c.stk i).map id) (fun _ => []) = _
  funext j
  by_cases used : ∃ i, countSeedFrameSlots i = j
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    by_cases same : i = 0
    · subst i; rfl
    · have nonzero : countSeedFrameSlots i ≠ 0 := fun eq => same (countSeedFrameSlots.injective eq)
      simp [countSeedTapes,same,nonzero]
  · have absent : ∀ i, countSeedFrameSlots i ≠ j := fun i eq => used ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ absent]
    have nonzero : j ≠ 0 := fun eq => absent 0 eq.symm
    simp [countSeedTapes,nonzero]

private theorem countSeedFrameInit (word : List CountSeedSymbol) :
    countSeedMounted (initList CountSeedFrame word) = countSeedCfg (some countSeedFrameStart) word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨some countSeedFrameStart,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  exact countSeedMountedTapes _ word (by intro i; fin_cases i <;> rfl)

private theorem countSeedFrameHalt (word : List CountSeedSymbol) :
    countSeedMounted (haltList CountSeedFrame word) = countSeedCfg (some countSeedDecodeStart) word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨some countSeedDecodeStart,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  exact countSeedMountedTapes _ word (by intro i; fin_cases i <;> rfl)

private theorem countSeedFrameStep {a b : CountSeedFrame.Cfg} (move : CountSeedFrame.step a = some b) :
    steinerSeedCountsDecoderMachine.step (countSeedMounted a) = some (countSeedMounted b) := by
  have tagged := countSeedFrameTag.step_embedded_return countSeedDecodeStart (base := CountSeedFrame.m)
    (host := countSeedFrameCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on countSeedFrameSlots (base := countSeedFrameCode)
    (fun _ => []) (countSeedFrameTag.returningConfiguration countSeedDecodeStart a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private noncomputable def countSeedFrameRun (request : SteinerUnarySeedBudgetCounts × List Bool) :
    let input := encodeSteinerSeedDecoderFrame request
    let frame := encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts request.1 request.2)
    CountSeedRun (countSeedCfg (some countSeedFrameStart) input)
      (countSeedCfg (some countSeedDecodeStart) frame) (3*input.length) := by
  dsimp only
  let input := encodeSteinerSeedDecoderFrame request
  let frame := encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts request.1 request.2)
  have child : EvalsToInTime CountSeedFrame.step (initList CountSeedFrame input) (some (haltList CountSeedFrame frame))
      (3*input.length) := steinerSeedDecoderFrameMachine_run request
  have moved := iterate_map_some (base := CountSeedFrame.step) countSeedMounted (fun step => countSeedFrameStep step) child.steps child.evals_in_steps
  rw [countSeedFrameInit,countSeedFrameHalt] at moved
  exact ⟨⟨child.steps,moved⟩,child.steps_le_m⟩

private theorem countSeedDecoderInit (word : List CountSeedSymbol) :
    countSeedDecoderTag.configuration (initList CountSeedDecode word) = countSeedCfg (some countSeedDecodeStart) word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨some countSeedDecodeStart,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  funext i
  change ((initList CountSeedDecode word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem countSeedDecoderHalt (word : List CountSeedSymbol) :
    countSeedDecoderTag.configuration (haltList CountSeedDecode word) = countSeedCfg none word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨none,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  funext i
  change ((haltList CountSeedDecode word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private noncomputable def countSeedDecoderRun (input : SteinerPreparedSeedInput) :
    let frame := encodeSteinerPreparedSeedDecoder input
    CountSeedRun (countSeedCfg (some countSeedDecodeStart) frame) (countSeedCfg none (steinerPreparedSeedDecoderAnswer input))
      (steinerPreparedSeedDecoderTime frame.length) := by
  dsimp only
  let frame := encodeSteinerPreparedSeedDecoder input
  let result := steinerPreparedSeedDecoderAnswer input
  have child : EvalsToInTime CountSeedDecode.step (initList CountSeedDecode frame) (some (haltList CountSeedDecode result))
      (steinerPreparedSeedDecoderTime frame.length) := steinerPreparedSeedDecoderMachine_run input
  have lifted := countSeedDecoderTag.evaluation (base := CountSeedDecode.m) (host := countSeedProgram) (fun _ => rfl) child
  change EvalsToInTime steinerSeedCountsDecoderMachine.step (countSeedDecoderTag.configuration (initList CountSeedDecode frame))
    (some (countSeedDecoderTag.configuration (haltList CountSeedDecode result))) _ at lifted
  rw [countSeedDecoderInit,countSeedDecoderHalt] at lifted
  exact lifted

private theorem countSeedInit (word : List CountSeedSymbol) :
    initList steinerSeedCountsDecoderMachine word = countSeedCfg (some countSeedFrameStart) word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨some countSeedFrameStart,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem countSeedHalt (word : List CountSeedSymbol) :
    haltList steinerSeedCountsDecoderMachine word = countSeedCfg none word := by
  apply congrArg (fun tapes : Fin 12 → List CountSeedSymbol =>
    (⟨none,countSeedInitial,tapes⟩ : steinerSeedCountsDecoderMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem countSeedDecoderTime_eq (X : ℕ) :
    steinerPreparedSeedDecoderTime X = 35*X^2+85*X+40 := by
  change 3*X^2+5*X+10+2*(16*X^2+34*X+5)+12*X+20 = _
  ring

private theorem countSeedDecoderTime_mono : Monotone steinerPreparedSeedDecoderTime := by
  intro n m h
  rw [countSeedDecoderTime_eq,countSeedDecoderTime_eq]
  gcongr

/-- The time includes the linear frame conversion and the same decoder
on a frame within twice the original input length. -/
def steinerSeedCountsDecoderTime (X : ℕ) : ℕ := 3*X+steinerPreparedSeedDecoderTime (2*X)

/-- Run the native framing and exact seed decoder on the five-count input. -/
noncomputable def steinerSeedCountsDecoderMachine_run (request : SteinerUnarySeedBudgetCounts × List Bool) :
    let word := encodeSteinerSeedDecoderFrame request
    TM2OutputsInTime steinerSeedCountsDecoderMachine word (some (steinerSeedCountsDecoderAnswer request))
      (steinerSeedCountsDecoderTime word.length) := by
  let word := encodeSteinerSeedDecoderFrame request
  let input := steinerSeedDecoderInputOfCounts request.1 request.2
  have decoder := countSeedDecoderRun input
  have framed := countSeedFrameRun request
  have whole := EvalsToInTime.trans _ _ _ _ _ _ framed decoder
  have bound := countSeedDecoderTime_mono (steinerSeedDecoderFrame_length_le request.1 request.2)
  change CountSeedRun (initList steinerSeedCountsDecoderMachine word) (haltList steinerSeedCountsDecoderMachine (steinerSeedCountsDecoderAnswer request))
    (steinerSeedCountsDecoderTime word.length)
  rw [countSeedInit,countSeedHalt]
  refine ⟨whole.toEvalsTo,whole.steps_le_m.trans ?_⟩
  change steinerPreparedSeedDecoderTime (encodeSteinerPreparedSeedDecoder input).length+3*word.length ≤ steinerSeedCountsDecoderTime word.length
  unfold steinerSeedCountsDecoderTime
  change steinerPreparedSeedDecoderTime (encodeSteinerPreparedSeedDecoder input).length ≤ steinerPreparedSeedDecoderTime (2*word.length) at bound
  omega

/-- The composed decoder is quadratic in the five-field frame and tape length. -/
noncomputable def steinerSeedCountsDecoderMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerSeedDecoderFrame id steinerSeedCountsDecoderAnswer where
  tm := steinerSeedCountsDecoderMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+
    steinerPreparedSeedDecoderMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X)
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerPreparedSeedDecoderMachine_polytime,
      steinerSeedCountsDecoderTime,countSeedDecoderTime_eq] using steinerSeedCountsDecoderMachine_run request

/-- For the actual graph dimensions, the decoder's output encodes the
exact source seed result and its unread tape. -/
theorem steinerSeedCountsDecoderAnswer_source {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (coordinates : EarlySeedCoordinate G height ≃ Fin (Fintype.card (EarlySeedCoordinate G height)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : G ≃ Fin G.card) (bits : List Bool) :
    let width := (forestScale G height).log2+1
    steinerSeedCountsDecoderAnswer (steinerUnaryDimensionSeedBudgetCounts height (n,G.card,width),bits) =
      ((decodeCompleteSteinerSeed G height coordinates vertices arcs bits).map
        (fun value => encodeSteinerPreparedSeedFields (completeSteinerSeedFieldLists G height coordinates vertices arcs value))).getD [] := by
  simpa only [steinerSeedCountsDecoderAnswer,steinerSeedDecoderInputOfCounts,steinerUnaryDimensionSeedBudgetCounts,
    completeSteinerHubCount,Fintype.card_fin] using steinerPreparedSeedDecoderAnswer_refines G height coordinates vertices arcs bits

/-- The exact polynomial agrees with the concrete transition bound. -/
theorem steinerSeedCountsDecoderTime_eval (X : ℕ) :
    steinerSeedCountsDecoderMachine_polytime.time.eval X = steinerSeedCountsDecoderTime X := by
  simp only [steinerSeedCountsDecoderMachine_polytime,steinerPreparedSeedDecoderMachine_polytime,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerSeedCountsDecoderTime,countSeedDecoderTime_eq]

/-- A larger count-and-tape frame length bounds the composed run. -/
theorem steinerSeedCountsDecoderTime_mono : Monotone steinerSeedCountsDecoderTime := by
  intro a b le
  unfold steinerSeedCountsDecoderTime
  exact Nat.add_le_add (Nat.mul_le_mul_left _ le) (countSeedDecoderTime_mono (Nat.mul_le_mul_left _ le))

end OnlineReachabilityPreservers
