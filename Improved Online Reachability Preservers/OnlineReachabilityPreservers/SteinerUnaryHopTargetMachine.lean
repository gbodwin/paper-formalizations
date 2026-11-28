import OnlineReachabilityPreservers.SteinerUnaryHopTargetFrameMachine

/-! Compute exact distances to one target directly from the transfer matrix. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev HopTargetHostFrame := steinerUnaryHopTargetFrameMachine
private abbrev HopTargetHostRounds := steinerUnaryHopRoundLoopMachine
private abbrev HopTargetHostSymbol := SteinerUnaryCappedRowsSymbol
private instance : Fintype HopTargetHostFrame.Λ := HopTargetHostFrame.ΛFin
private instance : Fintype HopTargetHostRounds.Λ := HopTargetHostRounds.ΛFin

private inductive HopTargetHostLabel where
  | initialize (label : HopTargetHostFrame.Λ)
  | rounds (label : HopTargetHostRounds.Λ)
  deriving Fintype

private abbrev HopTargetHostRegister := HopTargetHostFrame.σ × HopTargetHostRounds.σ
private abbrev HopTargetHostProgram :=
  StackMachineTag.Program (Fin 13) HopTargetHostSymbol HopTargetHostLabel HopTargetHostRegister

private def hopTargetHostInitial : HopTargetHostRegister := (HopTargetHostFrame.initialState,HopTargetHostRounds.initialState)

private def hopTargetHostFrameTag :
    StackMachineTag HopTargetHostSymbol HopTargetHostSymbol HopTargetHostFrame.Λ HopTargetHostLabel
      HopTargetHostFrame.σ HopTargetHostRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,HopTargetHostRounds.initialState)
  readRegister := Prod.fst
  writeLabel := .initialize
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopTargetHostRoundsTag :
    StackMachineTag HopTargetHostSymbol HopTargetHostSymbol HopTargetHostRounds.Λ HopTargetHostLabel
      HopTargetHostRounds.σ HopTargetHostRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (HopTargetHostFrame.initialState,r)
  readRegister := Prod.snd
  writeLabel := .rounds
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopTargetHostStart : HopTargetHostLabel := .rounds HopTargetHostRounds.main

private def hopTargetHostSlots : Fin 6 ↪ Fin 13 where
  toFun := ![6,0,1,2,3,4]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def hopTargetHostFrameCode :
    HopTargetHostLabel → StackMachineTag.Program (Fin 6) HopTargetHostSymbol HopTargetHostLabel HopTargetHostRegister
  | .initialize label => hopTargetHostFrameTag.returningStatement hopTargetHostStart (HopTargetHostFrame.m label)
  | .rounds _ => Turing.TM2.Stmt.halt

private def hopTargetHostProgram : HopTargetHostLabel → HopTargetHostProgram
  | .initialize label => StackIndexEmbedding.statement hopTargetHostSlots (hopTargetHostFrameCode (.initialize label))
  | .rounds label => hopTargetHostRoundsTag.statement (HopTargetHostRounds.m label)

/-- Construct the initial column and perform an exact hop run using
the same live stack for the framed input and ordered unary output. -/
abbrev steinerUnaryHopTargetMachine : FinTM2 where
  K := Fin 13
  k₀ := 6
  k₁ := 6
  Γ _ := HopTargetHostSymbol
  Λ := HopTargetHostLabel
  main := .initialize HopTargetHostFrame.main
  σ := HopTargetHostRegister
  initialState := hopTargetHostInitial
  m := hopTargetHostProgram

private def hopTargetHostReady (word : List HopTargetHostSymbol) : steinerUnaryHopTargetMachine.Cfg :=
  ⟨some hopTargetHostStart,hopTargetHostInitial,fun i => if i = 6 then word else []⟩

private noncomputable def hopTargetHostMounted (c : HopTargetHostFrame.Cfg) : steinerUnaryHopTargetMachine.Cfg :=
  StackIndexEmbedding.configuration hopTargetHostSlots (fun _ => [])
    (hopTargetHostFrameTag.returningConfiguration hopTargetHostStart c)

private theorem hopTargetHost_step {a b : HopTargetHostFrame.Cfg} (move : HopTargetHostFrame.step a = some b) :
    steinerUnaryHopTargetMachine.step (hopTargetHostMounted a) = some (hopTargetHostMounted b) := by
  have tagged := hopTargetHostFrameTag.step_embedded_return hopTargetHostStart
    (base := HopTargetHostFrame.m) (host := hopTargetHostFrameCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on hopTargetHostSlots (base := hopTargetHostFrameCode) (fun _ => [])
    (hopTargetHostFrameTag.returningConfiguration hopTargetHostStart a)
  rw [tagged] at mounted
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem hopTargetHost_tapes (word : List HopTargetHostSymbol) (c : HopTargetHostFrame.Cfg)
    (shape : c.stk = fun i => if i = 0 then word else []) :
    (hopTargetHostMounted c).stk = fun i => if i = 6 then word else [] := by
  funext j
  by_cases inside : ∃ i, hopTargetHostSlots i = j
  · obtain ⟨i,rfl⟩ := inside
    change StackIndexEmbedding.tapesAt hopTargetHostSlots (fun i => (c.stk i).map id) (fun _ => [])
      (hopTargetHostSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    have atPort : hopTargetHostSlots i = 6 ↔ i = 0 := by
      rw [← show hopTargetHostSlots 0 = 6 from rfl]
      exact hopTargetHostSlots.injective.eq_iff
    simp only [atPort]
  · change StackIndexEmbedding.tapesAt hopTargetHostSlots (fun i => (c.stk i).map id) (fun _ => []) j = _
    rw [StackIndexEmbedding.tapesAt_extra hopTargetHostSlots _ _ (fun i eq => inside ⟨i,eq⟩)]
    have outside : j ≠ 6 := fun eq => inside ⟨0,eq.symm⟩
    simp only [outside,ite_false]

private theorem hopTargetHost_init (word : List HopTargetHostSymbol) :
    hopTargetHostMounted (initList HopTargetHostFrame word) = initList steinerUnaryHopTargetMachine word := by
  apply congrArg (fun tapes : Fin 13 → List HopTargetHostSymbol =>
    (⟨some (.initialize HopTargetHostFrame.main),hopTargetHostInitial,tapes⟩ : steinerUnaryHopTargetMachine.Cfg))
  refine (hopTargetHost_tapes word _ (by funext i; fin_cases i <;> rfl)).trans ?_
  funext i
  fin_cases i <;> rfl

private theorem hopTargetHost_return (word : List HopTargetHostSymbol) :
    hopTargetHostMounted (haltList HopTargetHostFrame word) = hopTargetHostReady word := by
  apply congrArg (fun tapes : Fin 13 → List HopTargetHostSymbol =>
    (⟨some hopTargetHostStart,hopTargetHostInitial,tapes⟩ : steinerUnaryHopTargetMachine.Cfg))
  exact hopTargetHost_tapes word _ (by funext i; fin_cases i <;> rfl)

private theorem hopTargetHostRounds_init (word : List HopTargetHostSymbol) :
    hopTargetHostRoundsTag.configuration (initList HopTargetHostRounds word) = hopTargetHostReady word := by
  apply congrArg (fun tapes : Fin 13 → List HopTargetHostSymbol =>
    (⟨some hopTargetHostStart,hopTargetHostInitial,tapes⟩ : steinerUnaryHopTargetMachine.Cfg))
  funext i
  change ((initList HopTargetHostRounds word).stk i).map id = _
  rw [List.map_id]
  fin_cases i <;> rfl

private theorem hopTargetHostRounds_halt (word : List HopTargetHostSymbol) :
    hopTargetHostRoundsTag.configuration (haltList HopTargetHostRounds word) = haltList steinerUnaryHopTargetMachine word := by
  apply congrArg (fun tapes : Fin 13 → List HopTargetHostSymbol =>
    (⟨none,hopTargetHostInitial,tapes⟩ : steinerUnaryHopTargetMachine.Cfg))
  funext i
  change ((haltList HopTargetHostRounds word).stk i).map id = _
  rw [List.map_id]
  rfl

/-- The transfer-code rows of the graph in source-then-successor order. -/
def encodeSteinerUnaryHopTargetCodeRows {n : ℕ} (G : Arcs (Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundDistances (List.ofFn fun source => List.ofFn fun next => steinerHopTransferCode G (source,next))

/-- The target index and the graph's transfer matrix are the compact
input used for the fixed-target computation. -/
def encodeSteinerUnaryHopTargetRequest {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryHopTargetFrame target (encodeSteinerUnaryHopTargetCodeRows G)

/-- Polynomial expansion of the uniform repeated-round transition bound. -/
theorem steinerUnaryHopRoundLoopTime_eq (X : ℕ) :
    steinerUnaryHopRoundLoopTime X = 240*X^5+240*X^4+256*X^3+108*X^2+21*X+5 := by
  change X+1+X*(4*X+(15*((2*X)^2+2*X)^2+45*((2*X)^2+2*X)+4*(2*X)^2+7*(2*X)+11)+7)+(2*X+4) = _
  ring

/-- The initialized target computation has a uniform input-length bound. -/
def steinerUnaryHopTargetTime (X : ℕ) : ℕ :=
  5*X^2+20*X+20+steinerUnaryHopRoundLoopTime (X^2+5*X+4)

/-- Compute every source's exact distance to one supplied target from
the transfer-code matrix, including construction of its starting column. -/
noncomputable def steinerUnaryHopTargetMachine_run {n : ℕ} (G : Arcs (Fin n)) (target : Fin n) :
    let input := encodeSteinerUnaryHopTargetRequest G target
    TM2OutputsInTime steinerUnaryHopTargetMachine input
      (some (encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => hops G source target)))
      (steinerUnaryHopTargetTime input.length) := by
  let input := encodeSteinerUnaryHopTargetRequest G target
  let matrix := encodeSteinerUnaryHopTargetCodeRows G
  let frame := encodeSteinerUnaryHopRoundLoop G target 0 n
  let output := encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => hops G source target)
  let X := input.length
  let P := X^2+5*X+4
  let prepare := steinerUnaryHopTargetFrameMachine_run target matrix
  have moved := iterate_map_some hopTargetHostMounted (fun move => hopTargetHost_step move) prepare.steps prepare.evals_in_steps
  rw [hopTargetHost_init,hopTargetHost_return] at moved
  have readied : EvalsToInTime steinerUnaryHopTargetMachine.step (initList steinerUnaryHopTargetMachine input)
      (some (hopTargetHostReady (steinerUnaryHopTargetFrameAnswer target matrix))) (5*X^2+20*X+20) :=
    ⟨⟨prepare.steps,moved⟩,prepare.steps_le_m⟩
  have frameEq : steinerUnaryHopTargetFrameAnswer target matrix = frame := steinerUnaryHopTargetFrameAnswer_hops G target
  rw [frameEq] at readied
  have computed := hopTargetHostRoundsTag.evaluation (base := HopTargetHostRounds.m) (host := hopTargetHostProgram)
    (fun _ => rfl) (steinerUnaryHopRoundLoopMachine_hops G target)
  change EvalsToInTime steinerUnaryHopTargetMachine.step
    (hopTargetHostRoundsTag.configuration (initList HopTargetHostRounds frame))
    (some (hopTargetHostRoundsTag.configuration (haltList HopTargetHostRounds output)))
    (steinerUnaryHopRoundLoopTime frame.length) at computed
  rw [hopTargetHostRounds_init,hopTargetHostRounds_halt] at computed
  have all := EvalsToInTime.trans _ _ _ _ _ _ readied computed
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have size := steinerUnaryHopTargetFrameAnswer_length_le target matrix
  rw [frameEq] at size
  change frame.length ≤ P at size
  have time : steinerUnaryHopRoundLoopTime frame.length ≤ steinerUnaryHopRoundLoopTime P := by
    rw [steinerUnaryHopRoundLoopTime_eq,steinerUnaryHopRoundLoopTime_eq]
    gcongr
  change steinerUnaryHopRoundLoopTime frame.length+(5*X^2+20*X+20) ≤ 5*X^2+20*X+20+steinerUnaryHopRoundLoopTime P
  omega

/-- The exact graph column has a native polynomial-time certificate
in the supplied code matrix and target index. -/
noncomputable def steinerUnaryHopTargetMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, Arcs (Fin n) × Fin n => encodeSteinerUnaryHopTargetRequest request.2.1 request.2.2)
      id (fun request => encodeSteinerUnaryCappedRowTallies (List.ofFn fun source => hops request.2.1 source request.2.2)) where
  tm := steinerUnaryHopTargetMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let P := X^2+Polynomial.C 5*X+Polynomial.C 4
    Polynomial.C 5*X^2+Polynomial.C 20*X+Polynomial.C 20+
      (Polynomial.C 240*P^5+Polynomial.C 240*P^4+Polynomial.C 256*P^3+
        Polynomial.C 108*P^2+Polynomial.C 21*P+Polynomial.C 5)
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,steinerUnaryHopTargetTime,steinerUnaryHopRoundLoopTime_eq] using
      steinerUnaryHopTargetMachine_run request.2.1 request.2.2

end OnlineReachabilityPreservers
