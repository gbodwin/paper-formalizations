import OnlineReachabilityPreservers.SteinerUnaryForestProposalWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphForestFramesMachine

/-! Compute the forest proposal width directly from the raw unary graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev RawProposalFrames (h : ℕ) := steinerUnaryGraphForestFramesMachine h
private abbrev RawProposalWidth := steinerUnaryForestProposalWidthMachine
private abbrev RawProposalSymbol := SteinerUnaryCappedRowsSymbol
private abbrev RawProposalFramesLabel := (RawProposalFrames 0).Λ
private abbrev RawProposalFramesRegister := (RawProposalFrames 0).σ
private instance : Fintype RawProposalFramesLabel := (RawProposalFrames 0).ΛFin
private instance : Fintype RawProposalWidth.Λ := RawProposalWidth.ΛFin
private instance : Fintype RawProposalFramesRegister := (RawProposalFrames 0).σFin
private instance : Fintype RawProposalWidth.σ := RawProposalWidth.σFin

private inductive RawProposalLabel where
  | frames (label : RawProposalFramesLabel)
  | width (label : RawProposalWidth.Λ)
  deriving Fintype

private abbrev RawProposalRegister := RawProposalFramesRegister × RawProposalWidth.σ
private abbrev RawProposalProgram := StackMachineTag.Program (Fin 20) RawProposalSymbol RawProposalLabel RawProposalRegister

private def rawProposalInitial : RawProposalRegister := ((RawProposalFrames 0).initialState,RawProposalWidth.initialState)

private def rawProposalFramesTag :
    StackMachineTag RawProposalSymbol RawProposalSymbol RawProposalFramesLabel RawProposalLabel
      RawProposalFramesRegister RawProposalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,RawProposalWidth.initialState)
  readRegister := Prod.fst
  writeLabel := .frames
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawProposalWidthTag :
    StackMachineTag RawProposalSymbol RawProposalSymbol RawProposalWidth.Λ RawProposalLabel
      RawProposalWidth.σ RawProposalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((RawProposalFrames 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .width
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawProposalStart : RawProposalLabel := .width RawProposalWidth.main

private def rawProposalSlots : Fin 13 ↪ Fin 20 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) h)

private def rawProposalWidthCode :
    RawProposalLabel → StackMachineTag.Program (Fin 13) RawProposalSymbol RawProposalLabel RawProposalRegister
  | .width label => rawProposalWidthTag.statement (RawProposalWidth.m label)
  | _ => Turing.TM2.Stmt.halt

private def rawProposalProgram (h : ℕ) : RawProposalLabel → RawProposalProgram
  | .frames label => rawProposalFramesTag.returningStatement rawProposalStart ((RawProposalFrames h).m label)
  | .width label => StackIndexEmbedding.statement rawProposalSlots (rawProposalWidthCode (.width label))

/-- The graph framing returns directly to scale and width evaluation
with the complete two-orientation input on the live tape. -/
abbrev steinerUnaryGraphForestProposalWidthMachine (h : ℕ) : FinTM2 where
  K := Fin 20
  k₀ := 5
  k₁ := 5
  Γ _ := RawProposalSymbol
  Λ := RawProposalLabel
  main := .frames (RawProposalFrames h).main
  σ := RawProposalRegister
  initialState := rawProposalInitial
  m := rawProposalProgram h

private def rawProposalReady (h : ℕ) (word : List RawProposalSymbol) : (steinerUnaryGraphForestProposalWidthMachine h).Cfg :=
  ⟨some rawProposalStart,rawProposalInitial,fun j => if j = 5 then word else []⟩

private theorem rawProposalFrames_init (h : ℕ) (word : List RawProposalSymbol) :
    rawProposalFramesTag.returningConfiguration rawProposalStart (initList (RawProposalFrames h) word) =
      initList (steinerUnaryGraphForestProposalWidthMachine h) word := by
  apply congrArg (fun tapes : Fin 20 → List RawProposalSymbol =>
    (⟨some (.frames (RawProposalFrames h).main),rawProposalInitial,tapes⟩ : (steinerUnaryGraphForestProposalWidthMachine h).Cfg))
  funext i
  change ((initList (RawProposalFrames h) word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem rawProposalFrames_halt (h : ℕ) (word : List RawProposalSymbol) :
    rawProposalFramesTag.returningConfiguration rawProposalStart (haltList (RawProposalFrames h) word) =
      rawProposalReady h word := by
  apply congrArg (fun tapes : Fin 20 → List RawProposalSymbol =>
    (⟨some rawProposalStart,rawProposalInitial,tapes⟩ : (steinerUnaryGraphForestProposalWidthMachine h).Cfg))
  funext i
  change ((haltList (RawProposalFrames h) word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private noncomputable def rawProposalMounted (h : ℕ) (c : RawProposalWidth.Cfg) :
    (steinerUnaryGraphForestProposalWidthMachine h).Cfg :=
  StackIndexEmbedding.configuration rawProposalSlots (fun _ => []) (rawProposalWidthTag.configuration c)

private theorem rawProposalWidth_step (h : ℕ) {a b : RawProposalWidth.Cfg} (move : RawProposalWidth.step a = some b) :
    (steinerUnaryGraphForestProposalWidthMachine h).step (rawProposalMounted h a) = some (rawProposalMounted h b) := by
  have tagged := rawProposalWidthTag.step_embedded (base := RawProposalWidth.m) (host := rawProposalWidthCode) (fun _ => rfl) a
  change Turing.TM2.step RawProposalWidth.m a = some b at move
  rw [move] at tagged
  have mounted := StackIndexEmbedding.step_on rawProposalSlots (base := rawProposalWidthCode)
    (fun _ => []) (rawProposalWidthTag.configuration a)
  rw [tagged] at mounted
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem rawProposalWidth_tapes (h : ℕ) (word : List RawProposalSymbol) (c : RawProposalWidth.Cfg)
    (shape : c.stk = fun i => if i = 5 then word else []) :
    (rawProposalMounted h c).stk = fun i => if i = 5 then word else [] := by
  funext i
  by_cases inside : ∃ j, rawProposalSlots j = i
  · obtain ⟨j,rfl⟩ := inside
    change StackIndexEmbedding.tapesAt rawProposalSlots (fun k => (c.stk k).map id) (fun _ => [])
      (rawProposalSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    have same : rawProposalSlots j = 5 ↔ j = 5 := by
      rw [← show rawProposalSlots 5 = 5 from rfl]
      exact rawProposalSlots.injective.eq_iff
    simp only [same]
  · change StackIndexEmbedding.tapesAt rawProposalSlots (fun k => (c.stk k).map id) (fun _ => []) i = _
    rw [StackIndexEmbedding.tapesAt_extra rawProposalSlots _ _ (fun j eq => inside ⟨j,eq⟩)]
    have unequal : i ≠ 5 := fun eq => inside ⟨5,eq.symm⟩
    simp only [unequal,ite_false]

private theorem rawProposalWidth_init (h : ℕ) (word : List RawProposalSymbol) :
    rawProposalMounted h (initList RawProposalWidth word) = rawProposalReady h word := by
  apply congrArg (fun tapes : Fin 20 → List RawProposalSymbol =>
    (⟨some rawProposalStart,rawProposalInitial,tapes⟩ : (steinerUnaryGraphForestProposalWidthMachine h).Cfg))
  exact rawProposalWidth_tapes h word _ (by funext i; fin_cases i <;> rfl)

private theorem rawProposalWidth_halt (h : ℕ) (word : List RawProposalSymbol) :
    rawProposalMounted h (haltList RawProposalWidth word) = haltList (steinerUnaryGraphForestProposalWidthMachine h) word := by
  apply congrArg (fun tapes : Fin 20 → List RawProposalSymbol =>
    (⟨none,rawProposalInitial,tapes⟩ : (steinerUnaryGraphForestProposalWidthMachine h).Cfg))
  refine (rawProposalWidth_tapes h word _ (by funext i; fin_cases i <;> rfl)).trans ?_
  funext i
  fin_cases i <;> rfl

private theorem rawProposalPoly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le i)

/-- The original unary graph suffices to compute the exact width of
the proposal scale used by the forest seed. -/
noncomputable def steinerUnaryGraphForestProposalWidthMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    let X := input.length
    let P := 2*steinerUnaryGraphHopTableSizeBound X+2*h+3
    TM2OutputsInTime (steinerUnaryGraphForestProposalWidthMachine h) input
      (some (encodeSteinerUnaryRoundTotal ((forestScale rows.toFinset h).log2+1)))
      (steinerUnaryGraphForestFramesTime h X+(steinerUnaryForestProposalWidthPolynomial h).eval P) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let frame := steinerUnaryGraphForestFramesAnswer h rows
  let answer := encodeSteinerUnaryRoundTotal ((forestScale rows.toFinset h).log2+1)
  let X := input.length
  let P := 2*steinerUnaryGraphHopTableSizeBound X+2*h+3
  let widthTime := steinerUnaryForestProposalWidthPolynomial h
  have frames := rawProposalFramesTag.evaluationReturning rawProposalStart
    (base := (RawProposalFrames h).m) (host := rawProposalProgram h) (fun _ => rfl)
    (steinerUnaryGraphForestFramesMachine_run h rows)
  change EvalsToInTime (steinerUnaryGraphForestProposalWidthMachine h).step
    (rawProposalFramesTag.returningConfiguration rawProposalStart (initList (RawProposalFrames h) input))
    (some (rawProposalFramesTag.returningConfiguration rawProposalStart (haltList (RawProposalFrames h) frame)))
    (steinerUnaryGraphForestFramesTime h X) at frames
  rw [rawProposalFrames_init,rawProposalFrames_halt] at frames
  let width := steinerUnaryForestProposalWidthMachine_hops rows.toFinset h
  have moved := iterate_map_some (rawProposalMounted h) (fun move => rawProposalWidth_step h move) width.steps width.evals_in_steps
  rw [rawProposalWidth_init,rawProposalWidth_halt] at moved
  have evaluated : EvalsToInTime (steinerUnaryGraphForestProposalWidthMachine h).step (rawProposalReady h frame)
      (some (haltList (steinerUnaryGraphForestProposalWidthMachine h) answer)) (widthTime.eval frame.length) :=
    ⟨⟨width.steps,moved⟩,width.steps_le_m⟩
  have run := EvalsToInTime.trans _ _ _ _ _ _ frames evaluated
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have size : frame.length ≤ P := steinerUnaryGraphForestFramesAnswer_length_le h rows
  have paid : widthTime.eval frame.length ≤ widthTime.eval P := rawProposalPoly_mono widthTime size
  change widthTime.eval frame.length+steinerUnaryGraphForestFramesTime h X ≤
    steinerUnaryGraphForestFramesTime h X+widthTime.eval P
  omega

/-- Computing the exact proposal width from an original unary graph
has a native transition polynomial at every fixed height. -/
noncomputable def steinerUnaryGraphForestProposalWidthMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      encodeSteinerUnaryRoundTotal (fun request => (forestScale request.2.toFinset h).log2+1) where
  tm := steinerUnaryGraphForestProposalWidthMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let C := Polynomial.C 3*(X^2+X+Polynomial.C 1)
    let B := C^3+Polynomial.C 2*C^2+Polynomial.C 2*C+Polynomial.C 1
    let P := Polynomial.C 2*B+Polynomial.C (2*h+3)
    (steinerUnaryGraphForestFramesMachine_polytime h).time+(steinerUnaryForestProposalWidthPolynomial h).comp P
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryGraphForestFramesTime_eval,
      steinerUnaryGraphHopTableSizeBound,Nat.add_assoc] using
      steinerUnaryGraphForestProposalWidthMachine_run h request.2

end OnlineReachabilityPreservers
