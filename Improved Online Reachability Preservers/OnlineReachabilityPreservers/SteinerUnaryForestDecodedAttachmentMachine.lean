import OnlineReachabilityPreservers.SteinerUnaryForestAttachmentFrameMachine

/-! Check a complete request attachment directly from the two decoded vertex records. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DecodedAttachmentFrame := steinerUnaryForestAttachmentFrameMachine
private abbrev DecodedAttachmentCheck := steinerUnaryForestAttachmentMachine
private abbrev DecodedAttachmentSymbol := SteinerForestArcHeaderSymbol

private instance : Fintype DecodedAttachmentFrame.Λ := DecodedAttachmentFrame.ΛFin
private instance : Fintype DecodedAttachmentFrame.σ := DecodedAttachmentFrame.σFin
private instance : Fintype DecodedAttachmentCheck.Λ := DecodedAttachmentCheck.ΛFin
private instance : Fintype DecodedAttachmentCheck.σ := DecodedAttachmentCheck.σFin

private inductive DecodedAttachmentLabel where
  | frame (state : DecodedAttachmentFrame.Λ)
  | check (state : DecodedAttachmentCheck.Λ)
  | finish
  deriving Fintype

private abbrev DecodedAttachmentRegister := DecodedAttachmentFrame.σ × DecodedAttachmentCheck.σ
private abbrev DecodedAttachmentTapes := Fin 8 → List DecodedAttachmentSymbol
private abbrev DecodedAttachmentCode :=
  StackMachineTag.Program (Fin 8) DecodedAttachmentSymbol DecodedAttachmentLabel DecodedAttachmentRegister

private def decodedAttachmentInitial : DecodedAttachmentRegister :=
  (DecodedAttachmentFrame.initialState,DecodedAttachmentCheck.initialState)

private def decodedAttachmentFrameSlots : Fin 6 ↪ Fin 8 where
  toFun port := port.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) same)

private def decodedAttachmentCheckSlots : Fin 8 ↪ Fin 8 := (Equiv.refl (Fin 8)).toEmbedding

private def decodedAttachmentFrameTag :
    StackMachineTag DecodedAttachmentSymbol DecodedAttachmentSymbol DecodedAttachmentFrame.Λ DecodedAttachmentLabel
      DecodedAttachmentFrame.σ DecodedAttachmentRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .frame
  writeRegister register := (register,DecodedAttachmentCheck.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedAttachmentCheckTag :
    StackMachineTag DecodedAttachmentSymbol DecodedAttachmentSymbol DecodedAttachmentCheck.Λ DecodedAttachmentLabel
      DecodedAttachmentCheck.σ DecodedAttachmentRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .check
  writeRegister register := (DecodedAttachmentFrame.initialState,register)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def decodedAttachmentProgram : DecodedAttachmentLabel → DecodedAttachmentCode
  | .frame state => StackIndexEmbedding.statement decodedAttachmentFrameSlots
      (decodedAttachmentFrameTag.returningStatement (.check DecodedAttachmentCheck.main) (DecodedAttachmentFrame.m state))
  | .check state => StackIndexEmbedding.statement decodedAttachmentCheckSlots
      (decodedAttachmentCheckTag.returningStatement .finish (DecodedAttachmentCheck.m state))
  | .finish => load (fun _ => decodedAttachmentInitial) halt

/-- Prepare and check the attachment from one terminal and the two decoded records on one host. -/
abbrev steinerUnaryForestDecodedAttachmentMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 7
  Γ _ := DecodedAttachmentSymbol
  Λ := DecodedAttachmentLabel
  σ := DecodedAttachmentRegister
  m := decodedAttachmentProgram
  main := .frame DecodedAttachmentFrame.main
  initialState := decodedAttachmentInitial

private def decodedAttachmentEmpty : DecodedAttachmentTapes := fun _ => []

private def decodedAttachmentCfg (state : Option DecodedAttachmentLabel) (port : Fin 8) (word : List DecodedAttachmentSymbol) :
    steinerUnaryForestDecodedAttachmentMachine.Cfg :=
  ⟨state,decodedAttachmentInitial,Function.update decodedAttachmentEmpty port word⟩

private abbrev DecodedAttachmentRun (a b : steinerUnaryForestDecodedAttachmentMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestDecodedAttachmentMachine.step a (some b) clock

private def decodedAttachmentThen {a b c : steinerUnaryForestDecodedAttachmentMachine.Cfg} {x y : ℕ}
    (first : DecodedAttachmentRun a b x) (next : DecodedAttachmentRun b c y) : DecodedAttachmentRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem decodedAttachmentInit (word : List DecodedAttachmentSymbol) :
    initList steinerUnaryForestDecodedAttachmentMachine word =
      decodedAttachmentCfg (some (.frame DecodedAttachmentFrame.main)) 0 word := by
  apply congrArg (fun tapes : DecodedAttachmentTapes =>
    (⟨some (.frame DecodedAttachmentFrame.main),decodedAttachmentInitial,tapes⟩ :
      steinerUnaryForestDecodedAttachmentMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private theorem decodedAttachmentDone (answer : List DecodedAttachmentSymbol) :
    haltList steinerUnaryForestDecodedAttachmentMachine answer = decodedAttachmentCfg none 7 answer := by
  apply congrArg (fun tapes : DecodedAttachmentTapes =>
    (⟨none,decodedAttachmentInitial,tapes⟩ : steinerUnaryForestDecodedAttachmentMachine.Cfg))
  funext port
  fin_cases port <;> rfl

private noncomputable def decodedAttachmentFrameRun (input : SteinerForestAttachmentInput) :
    let word := encodeSteinerUnaryForestAttachmentFrame input
    let packets := encodeSteinerUnaryForestAttachment input
    DecodedAttachmentRun (decodedAttachmentCfg (some (.frame DecodedAttachmentFrame.main)) 0 word)
      (decodedAttachmentCfg (some (.check DecodedAttachmentCheck.main)) 5 packets) (3*word.length+2) := by
  let word := encodeSteinerUnaryForestAttachmentFrame input
  let packets := encodeSteinerUnaryForestAttachment input
  let returnTo := DecodedAttachmentLabel.check DecodedAttachmentCheck.main
  have vacant (port : Fin 6) : decodedAttachmentEmpty (decodedAttachmentFrameSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton decodedAttachmentFrameSlots decodedAttachmentFrameTag
    returnTo decodedAttachmentEmpty vacant rfl (initList DecodedAttachmentFrame word) 0 word
    (.frame DecodedAttachmentFrame.main) decodedAttachmentInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedAttachmentFrameSlots decodedAttachmentFrameTag
    returnTo decodedAttachmentEmpty vacant rfl (haltList DecodedAttachmentFrame packets) 5 packets returnTo
    decodedAttachmentInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedAttachmentFrameSlots decodedAttachmentFrameTag returnTo
    decodedAttachmentEmpty (base := DecodedAttachmentFrame.m) (host := decodedAttachmentProgram) (fun _ => rfl)
    (steinerUnaryForestAttachmentFrameMachine_run input)
  rw [first,last] at run
  exact run

private noncomputable def decodedAttachmentCheckRun (input : SteinerForestAttachmentInput)
    (answer : List DecodedAttachmentSymbol)
    (checked : TM2OutputsInTime DecodedAttachmentCheck (encodeSteinerUnaryForestAttachment input) (some answer)
      (10*(encodeSteinerUnaryForestAttachment input).length+39)) :
    let packets := encodeSteinerUnaryForestAttachment input
    DecodedAttachmentRun (decodedAttachmentCfg (some (.check DecodedAttachmentCheck.main)) 5 packets)
      (decodedAttachmentCfg (some .finish) 7 answer) (10*packets.length+39) := by
  let packets := encodeSteinerUnaryForestAttachment input
  have vacant (port : Fin 8) : decodedAttachmentEmpty (decodedAttachmentCheckSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton decodedAttachmentCheckSlots decodedAttachmentCheckTag
    .finish decodedAttachmentEmpty vacant rfl (initList DecodedAttachmentCheck packets) 5 packets
    (.check DecodedAttachmentCheck.main) decodedAttachmentInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton decodedAttachmentCheckSlots decodedAttachmentCheckTag
    .finish decodedAttachmentEmpty vacant rfl (haltList DecodedAttachmentCheck answer) 7 answer .finish
    decodedAttachmentInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run decodedAttachmentCheckSlots decodedAttachmentCheckTag .finish
    decodedAttachmentEmpty (base := DecodedAttachmentCheck.m) (host := decodedAttachmentProgram) (fun _ => rfl) checked
  rw [first,last] at run
  exact run

private def decodedAttachmentFinish (answer : List DecodedAttachmentSymbol) :
    DecodedAttachmentRun (decodedAttachmentCfg (some .finish) 7 answer) (decodedAttachmentCfg none 7 answer) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def decodedAttachmentRun (input : SteinerForestAttachmentInput) (answer : List DecodedAttachmentSymbol)
    (checked : TM2OutputsInTime DecodedAttachmentCheck (encodeSteinerUnaryForestAttachment input) (some answer)
      (10*(encodeSteinerUnaryForestAttachment input).length+39)) :
    let word := encodeSteinerUnaryForestAttachmentFrame input
    TM2OutputsInTime steinerUnaryForestDecodedAttachmentMachine word (some answer) (23*word.length+42) := by
  have framed := decodedAttachmentFrameRun input
  have compared := decodedAttachmentCheckRun input answer checked
  have finish := decodedAttachmentFinish answer
  have run := decodedAttachmentThen (decodedAttachmentThen framed compared) finish
  have size := encodeSteinerUnaryForestAttachment_length_le input
  change DecodedAttachmentRun (initList _ _) (haltList _ _) _
  rw [decodedAttachmentInit,decodedAttachmentDone]
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- The two check packets pass directly from the framer to the checker on the same tape. -/
noncomputable def steinerUnaryForestDecodedAttachmentMachine_run (input : SteinerForestAttachmentInput) :
    let word := encodeSteinerUnaryForestAttachmentFrame input
    TM2OutputsInTime steinerUnaryForestDecodedAttachmentMachine word (some (steinerUnaryForestAttachmentAnswer input))
      (23*word.length+42) :=
  decodedAttachmentRun input (steinerUnaryForestAttachmentAnswer input) (steinerUnaryForestAttachmentMachine_run input)

/-- From one request terminal and the canonical decoded pair, return the true entry or exit membership bit. -/
noncomputable def steinerUnaryForestDecodedAttachmentMachine_run_index {n h : ℕ} (outward : Bool) (terminal : Fin n)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    let input : SteinerForestAttachmentInput :=
      ⟨outward,h,terminal.val,steinerForestRankFieldsAt arc.1,steinerForestRankFieldsAt arc.2⟩
    let word := encodeSteinerUnaryForestAttachmentFrame input
    let verdict := if outward then decide (arc ∈ forestNetworkExits terminal) else decide (arc ∈ forestNetworkEntries terminal)
    TM2OutputsInTime steinerUnaryForestDecodedAttachmentMachine word (some [Sum.inr (some verdict)])
      (23*word.length+42) :=
  decodedAttachmentRun _ _ (steinerUnaryForestAttachmentMachine_run_index outward terminal arc)

/-- Complete attachment checking from the decoded pair has a uniform linear transition polynomial. -/
noncomputable def steinerUnaryForestDecodedAttachmentMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestAttachmentFrame id steinerUnaryForestAttachmentAnswer where
  tm := steinerUnaryForestDecodedAttachmentMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 23*Polynomial.X+Polynomial.C 42
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryForestDecodedAttachmentMachine_run input

end OnlineReachabilityPreservers
