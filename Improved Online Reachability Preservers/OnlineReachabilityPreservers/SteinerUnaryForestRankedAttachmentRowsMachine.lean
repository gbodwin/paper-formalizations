import OnlineReachabilityPreservers.SteinerUnaryForestRankedAttachmentFramesMachine

/-! Evaluate native request attachment at every canonical forest pair in order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev AttachmentRowsSymbol := SteinerForestPriceFramesSymbol
private def attachmentRowsBoundary : AttachmentRowsSymbol := .inl ()
private def attachmentRowsWrap (word : SteinerForestArcHeaderSymbol) : AttachmentRowsSymbol :=
  .inr (embedSteinerUnaryForestRankSymbol word)
private def attachmentRowsReadSymbol : AttachmentRowsSymbol → Option SteinerForestArcHeaderSymbol
  | .inr symbol => readSteinerUnaryForestRankSymbol symbol
  | .inl _ => none
private def attachmentRowsFrame (word : List SteinerForestArcHeaderSymbol) : List AttachmentRowsSymbol :=
  word.map attachmentRowsWrap++[attachmentRowsBoundary]

/-- The exact typed entry or exit verdict at an ordered pair of canonical ranks. -/
noncomputable def steinerForestRankedAttachmentBit (input : SteinerForestRankedAttachmentInput) : Bool :=
  let labels := steinerForestNetworkIndex input.vertices input.height
  let arc := (labels.symm input.left,labels.symm input.right)
  if input.outward then decide (arc ∈ forestNetworkExits input.terminal)
  else decide (arc ∈ forestNetworkEntries input.terminal)

/-- The individually delimited packets accepted by the native rank attachment machine. -/
def encodeSteinerUnaryForestAttachmentRows (rows : List SteinerForestRankedAttachmentInput) : List AttachmentRowsSymbol :=
  rows.flatMap fun row => attachmentRowsFrame (encodeSteinerUnaryForestRankedAttachment row)

/-- Emit one typed attachment bit per candidate in the original order. -/
noncomputable def steinerUnaryForestAttachmentRowsAnswer (rows : List SteinerForestRankedAttachmentInput) : List AttachmentRowsSymbol :=
  rows.map fun row => attachmentRowsWrap (.inr (some (steinerForestRankedAttachmentBit row)))

private abbrev AttachmentRowsChild := steinerUnaryForestRankedAttachmentMachine
private instance : Fintype AttachmentRowsChild.Λ := AttachmentRowsChild.ΛFin
private instance : Fintype AttachmentRowsChild.σ := AttachmentRowsChild.σFin

private inductive AttachmentRowsLabel where
  | next | read | restore | check (state : AttachmentRowsChild.Λ) | collect | output
  deriving Fintype

private abbrev AttachmentRowsRegister := Option AttachmentRowsSymbol × AttachmentRowsChild.σ
private abbrev AttachmentRowsTapes := Fin 30 → List AttachmentRowsSymbol
private abbrev AttachmentRowsCode := StackMachineTag.Program (Fin 30) AttachmentRowsSymbol AttachmentRowsLabel AttachmentRowsRegister

private def attachmentRowsInitial : AttachmentRowsRegister := (none,AttachmentRowsChild.initialState)
private def attachmentRowsSlots : Fin 26 ↪ Fin 30 := Fin.castLEEmb (by decide)

private def attachmentRowsTag :
    StackMachineTag SteinerForestArcHeaderSymbol AttachmentRowsSymbol AttachmentRowsChild.Λ AttachmentRowsLabel AttachmentRowsChild.σ AttachmentRowsRegister where
  writeSymbol := attachmentRowsWrap
  readSymbol := attachmentRowsReadSymbol
  writeLabel := .check
  writeRegister register := (none,register)
  readRegister := Prod.snd
  read_written_symbol symbol := read_embedSteinerUnaryForestRankSymbol symbol
  read_written_register _ := rfl

private def attachmentRowsMove (source destination : Fin 30) (apart : source ≠ destination)
    (delimiter : Option AttachmentRowsSymbol) (insert : List AttachmentRowsSymbol)
    (again : AttachmentRowsLabel) (after : Option AttachmentRowsLabel) :
    StackPrefixMove (Fin 30) AttachmentRowsSymbol AttachmentRowsLabel AttachmentRowsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := attachmentRowsInitial
  record := fun seen => (seen,AttachmentRowsChild.initialState)
  read := Prod.fst
  read_record _ := rfl

private def attachmentRowsRead := attachmentRowsMove 26 27 (by decide) (some attachmentRowsBoundary) [] .read (some .restore)
private def attachmentRowsRestore := attachmentRowsMove 27 22 (by decide) none [] .restore (some (.check AttachmentRowsChild.main))
private def attachmentRowsOutput := attachmentRowsMove 28 29 (by decide) none [] .output none

private def attachmentRowsGoto (state : AttachmentRowsLabel) : AttachmentRowsCode :=
  load (fun _ => attachmentRowsInitial) (goto fun _ => state)

private def attachmentRowsProgram : AttachmentRowsLabel → AttachmentRowsCode
  | .next => peek 26 (fun _ seen => (seen,AttachmentRowsChild.initialState)) <|
    branch (fun r => r.1.isSome) (attachmentRowsGoto .read) (attachmentRowsGoto .output)
  | .read => attachmentRowsRead.code
  | .restore => attachmentRowsRestore.code
  | .check state => StackIndexEmbedding.statement attachmentRowsSlots
    (attachmentRowsTag.returningStatement .collect (AttachmentRowsChild.m state))
  | .collect => pop 7 (fun _ seen => (seen,AttachmentRowsChild.initialState)) <|
    push 28 (fun register => register.1.getD attachmentRowsBoundary) (attachmentRowsGoto .next)
  | .output => attachmentRowsOutput.code

/-- The ranked attachment child reads one packet and returns one bit while the stream remains on passive tapes. -/
abbrev steinerUnaryForestAttachmentRowsMachine : FinTM2 where
  K := Fin 30
  k₀ := 26
  k₁ := 29
  Γ _ := AttachmentRowsSymbol
  Λ := AttachmentRowsLabel
  σ := AttachmentRowsRegister
  m := attachmentRowsProgram
  main := .next
  initialState := attachmentRowsInitial

private def attachmentRowsPassive (raw saved : List AttachmentRowsSymbol) : AttachmentRowsTapes :=
  Function.update (Function.update (fun _ => []) 26 raw) 28 saved

private def attachmentRowsTapes (raw saved : List AttachmentRowsSymbol) (slot : Fin 30) (word : List AttachmentRowsSymbol) : AttachmentRowsTapes :=
  Function.update (attachmentRowsPassive raw saved) slot word

private def attachmentRowsCfg (state : Option AttachmentRowsLabel) (raw saved : List AttachmentRowsSymbol)
    (slot : Fin 30) (word : List AttachmentRowsSymbol) : steinerUnaryForestAttachmentRowsMachine.Cfg :=
  ⟨state,attachmentRowsInitial,attachmentRowsTapes raw saved slot word⟩

private abbrev AttachmentRowsRun (first last : steinerUnaryForestAttachmentRowsMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestAttachmentRowsMachine.step first (some last) clock

private def attachmentRowsOne {first last : steinerUnaryForestAttachmentRowsMachine.Cfg}
    (step : steinerUnaryForestAttachmentRowsMachine.step first = some last) : AttachmentRowsRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def attachmentRowsThen {a b c : steinerUnaryForestAttachmentRowsMachine.Cfg} {x y : ℕ}
    (first : AttachmentRowsRun a b x) (next : AttachmentRowsRun b c y) : AttachmentRowsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem attachmentRowsInit (word : List AttachmentRowsSymbol) :
    initList steinerUnaryForestAttachmentRowsMachine word = attachmentRowsCfg (some .next) word [] 27 [] := by
  apply congrArg (fun tapes : AttachmentRowsTapes =>
    (⟨some .next,attachmentRowsInitial,tapes⟩ : steinerUnaryForestAttachmentRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem attachmentRowsHalt (word : List AttachmentRowsSymbol) :
    haltList steinerUnaryForestAttachmentRowsMachine word = attachmentRowsCfg none [] [] 29 word := by
  apply congrArg (fun tapes : AttachmentRowsTapes => (⟨none,attachmentRowsInitial,tapes⟩ : steinerUnaryForestAttachmentRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def attachmentRowsPrepare (input : List SteinerForestArcHeaderSymbol) (rest saved : List AttachmentRowsSymbol) :
    AttachmentRowsRun (attachmentRowsCfg (some .next) (attachmentRowsFrame input++rest) saved 27 [])
      (attachmentRowsCfg (some (.check AttachmentRowsChild.main)) rest saved 22 (input.map attachmentRowsWrap)) (2*input.length+3) := by
  let W := input.map attachmentRowsWrap
  let raw := attachmentRowsFrame input++rest
  let initial := attachmentRowsTapes raw saved 27 []
  let middle := attachmentRowsTapes rest saved 27 W.reverse
  have go : AttachmentRowsRun (attachmentRowsCfg (some .next) raw saved 27 []) (attachmentRowsCfg (some .read) raw saved 27 []) 1 := by
    apply attachmentRowsOne
    cases input <;> rfl
  have before : initial 26 = W++attachmentRowsBoundary::rest := by
    simp [initial,attachmentRowsTapes,attachmentRowsPassive,raw,attachmentRowsFrame,W,List.append_assoc]
  have allowed (symbol : AttachmentRowsSymbol) (present : symbol ∈ W) : attachmentRowsRead.accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have read := attachmentRowsRead.run (host := attachmentRowsProgram) rfl W (attachmentRowsBoundary::rest) initial before allowed rfl
  have moved : attachmentRowsRead.afterTapes W (attachmentRowsBoundary::rest) initial = middle := by
    simp only [StackPrefixMove.afterTapes,attachmentRowsRead,attachmentRowsMove,List.nil_append,List.tail_cons,initial,middle,
      attachmentRowsTapes,attachmentRowsPassive,Function.update_self,Function.update_idem,List.append_nil]
    funext slot
    by_cases rawSlot : slot = 26 <;> by_cases scratchSlot : slot = 27 <;> simp [Function.update_apply,rawSlot,scratchSlot]
  rw [moved] at read
  have restore := attachmentRowsRestore.runAll (host := attachmentRowsProgram) rfl W.reverse middle rfl rfl
  have restored : attachmentRowsRestore.afterTapes W.reverse [] middle = attachmentRowsTapes rest saved 22 W := by
    simp only [StackPrefixMove.afterTapes,attachmentRowsRestore,attachmentRowsMove,List.nil_append,List.reverse_reverse,
      List.tail_nil,middle,attachmentRowsTapes,attachmentRowsPassive]
    funext slot
    by_cases scratchSlot : slot = 27
    · subst slot
      rfl
    by_cases childSlot : slot = 22
    · subst slot
      simp
    simp [scratchSlot,childSlot]
  rw [restored] at restore
  have both := attachmentRowsThen (attachmentRowsThen go read) restore
  change AttachmentRowsRun (attachmentRowsCfg (some .next) raw saved 27 []) (attachmentRowsCfg
    (some (.check AttachmentRowsChild.main)) rest saved 22 W) (1+(W.length+1)+(W.reverse.length+1)) at both
  simpa only [List.length_reverse,W,List.length_map,show 1+(input.length+1)+(input.length+1) = 2*input.length+3 by omega]
    using both

private theorem attachmentRowsVacant (raw saved : List AttachmentRowsSymbol) (slot : Fin 26) :
    attachmentRowsPassive raw saved (attachmentRowsSlots slot) = [] := by
  have rawSlot : attachmentRowsSlots slot ≠ 26 := by
    intro same
    have value := congrArg Fin.val same
    change slot.val = 26 at value
    omega
  have savedSlot : attachmentRowsSlots slot ≠ 28 := by
    intro same
    have value := congrArg Fin.val same
    change slot.val = 28 at value
    omega
  simp [attachmentRowsPassive,rawSlot,savedSlot]

private noncomputable def attachmentRowsEvaluate (input : SteinerForestRankedAttachmentInput) (raw saved : List AttachmentRowsSymbol) :
    let word := encodeSteinerUnaryForestRankedAttachment input
    let bit := attachmentRowsWrap (.inr (some (steinerForestRankedAttachmentBit input)))
    AttachmentRowsRun (attachmentRowsCfg (some (.check AttachmentRowsChild.main)) raw saved 22 (word.map attachmentRowsWrap))
      (attachmentRowsCfg (some .collect) raw saved 7 [bit]) (steinerUnaryForestRankedAttachmentTime input.height word.length) := by
  let word := encodeSteinerUnaryForestRankedAttachment input
  let bit : SteinerForestArcHeaderSymbol := .inr (some (steinerForestRankedAttachmentBit input))
  let passive := attachmentRowsPassive raw saved
  have vacant := attachmentRowsVacant raw saved
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentRowsSlots attachmentRowsTag .collect passive
    vacant (initList AttachmentRowsChild word) 22 word (.check AttachmentRowsChild.main) attachmentRowsInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentRowsSlots attachmentRowsTag .collect passive
    vacant (haltList AttachmentRowsChild [bit]) 7 [bit] .collect attachmentRowsInitial rfl rfl (fun _ => rfl)
  have phase : TM2OutputsInTime AttachmentRowsChild word (some [bit]) (steinerUnaryForestRankedAttachmentTime input.height word.length) :=
    steinerUnaryForestRankedAttachmentMachine_run_index input
  have run := StackIndexEmbedding.mountedReturn_run attachmentRowsSlots attachmentRowsTag .collect passive
    (base := AttachmentRowsChild.m) (host := attachmentRowsProgram) (fun _ => rfl) phase
  rw [first,last] at run
  exact run

private def attachmentRowsCollectRun (bit : AttachmentRowsSymbol) (raw saved : List AttachmentRowsSymbol) :
    AttachmentRowsRun (attachmentRowsCfg (some .collect) raw saved 7 [bit])
      (attachmentRowsCfg (some .next) raw (bit::saved) 27 []) 1 := by
  apply attachmentRowsOne
  change some (⟨some .next,attachmentRowsInitial,
    Function.update (Function.update (attachmentRowsTapes raw saved 7 [bit]) 7 []) 28 (bit::saved)⟩ :
      steinerUnaryForestAttachmentRowsMachine.Cfg) = some ⟨some .next,attachmentRowsInitial,attachmentRowsTapes raw (bit::saved) 27 []⟩
  apply congrArg (fun stk : AttachmentRowsTapes =>
    some (⟨some .next,attachmentRowsInitial,stk⟩ : steinerUnaryForestAttachmentRowsMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private def attachmentRowsOutputRun (output : List AttachmentRowsSymbol) :
    AttachmentRowsRun (attachmentRowsCfg (some .output) [] output.reverse 27 []) (attachmentRowsCfg none [] [] 29 output)
      (output.length+1) := by
  let initial := attachmentRowsTapes [] output.reverse 27 []
  have transfer := attachmentRowsOutput.runAll (host := attachmentRowsProgram) rfl output.reverse initial rfl rfl
  have tapes : attachmentRowsOutput.afterTapes output.reverse [] initial = attachmentRowsTapes [] [] 29 output := by
    simp only [StackPrefixMove.afterTapes,attachmentRowsOutput,attachmentRowsMove,List.nil_append,List.tail_nil,List.reverse_reverse,
      initial,attachmentRowsTapes,attachmentRowsPassive]
    funext slot
    by_cases source : slot = 28
    · subst slot
      rfl
    by_cases destination : slot = 29
    · subst slot
      simp
    simp [Function.update_apply,source,destination]
  rw [tapes,List.length_reverse] at transfer
  exact transfer

private theorem attachmentRowsCount_le (rows : List SteinerForestRankedAttachmentInput) :
    rows.length ≤ (encodeSteinerUnaryForestAttachmentRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    simp only [List.length_cons,encodeSteinerUnaryForestAttachmentRows,List.flatMap_cons,List.length_append,
      attachmentRowsFrame,List.length_map] at *
    omega

private theorem attachmentRowsChildTime_mono (height : ℕ) : Monotone (steinerUnaryForestRankedAttachmentTime height) := by
  intro a b fits
  have decode := steinerUnaryForestRankPairTime_mono height fits
  unfold steinerUnaryForestRankedAttachmentTime
  omega

private noncomputable def attachmentRowsLoop (height X : ℕ) (rows : List SteinerForestRankedAttachmentInput)
    (fits : (encodeSteinerUnaryForestAttachmentRows rows).length ≤ X)
    (heights : ∀ row ∈ rows, row.height = height) (archive : List AttachmentRowsSymbol) :
    AttachmentRowsRun (attachmentRowsCfg (some .next) (encodeSteinerUnaryForestAttachmentRows rows) archive 27 [])
      (attachmentRowsCfg (some .output) [] ((steinerUnaryForestAttachmentRowsAnswer rows).reverse++archive) 27 [])
      (2*(encodeSteinerUnaryForestAttachmentRows rows).length+rows.length*(steinerUnaryForestRankedAttachmentTime height X+2)+1) := by
  induction rows generalizing archive with
  | nil =>
    simp only [encodeSteinerUnaryForestAttachmentRows,steinerUnaryForestAttachmentRowsAnswer,List.flatMap_nil,List.map_nil,
      List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
    exact attachmentRowsOne (by rfl)
  | cons row rows ih =>
    let input := encodeSteinerUnaryForestRankedAttachment row
    let bit := attachmentRowsWrap (.inr (some (steinerForestRankedAttachmentBit row)))
    let rest := encodeSteinerUnaryForestAttachmentRows rows
    have shape : (encodeSteinerUnaryForestAttachmentRows (row::rows)).length = input.length+1+rest.length := by
      simp only [encodeSteinerUnaryForestAttachmentRows,List.flatMap_cons,attachmentRowsFrame,List.length_append,
        List.length_map,List.length_singleton,input,rest]
    have tailFits : rest.length ≤ X := by omega
    have inputFits : input.length ≤ X := by omega
    have heightEq := heights row List.mem_cons_self
    have prepare := attachmentRowsPrepare input rest archive
    have evaluate := attachmentRowsEvaluate row rest archive
    have collect := attachmentRowsCollectRun bit rest archive
    have more := ih tailFits (fun next mem => heights next (List.mem_cons_of_mem _ mem)) (bit::archive)
    have run := attachmentRowsThen (attachmentRowsThen (attachmentRowsThen prepare evaluate) collect) more
    simp only [steinerUnaryForestAttachmentRowsAnswer,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    have time := attachmentRowsChildTime_mono height inputFits
    change 2*input.length+3+steinerUnaryForestRankedAttachmentTime row.height input.length+1+
      (2*rest.length+rows.length*(steinerUnaryForestRankedAttachmentTime height X+2)+1) ≤ _
    rw [heightEq,shape,List.length_cons,Nat.add_mul rows.length 1,one_mul]
    omega

/-- The attachment stream evaluation uses its exact child clock at the whole input length. -/
def steinerUnaryForestAttachmentRowsTime (height X : ℕ) := X*(steinerUnaryForestRankedAttachmentTime height X+5)+2

/-- A single native run checks every supplied candidate attachment packet in order. -/
noncomputable def steinerUnaryForestAttachmentRowsMachine_run (height : ℕ) (rows : List SteinerForestRankedAttachmentInput)
    (heights : ∀ row ∈ rows, row.height = height) :
    let raw := encodeSteinerUnaryForestAttachmentRows rows
    TM2OutputsInTime steinerUnaryForestAttachmentRowsMachine raw (some (steinerUnaryForestAttachmentRowsAnswer rows))
      (steinerUnaryForestAttachmentRowsTime height raw.length) := by
  let raw := encodeSteinerUnaryForestAttachmentRows rows
  let output := steinerUnaryForestAttachmentRowsAnswer rows
  let X := raw.length
  have loop := attachmentRowsLoop height X rows le_rfl heights []
  rw [List.append_nil] at loop
  have finish := attachmentRowsOutputRun output
  have run := attachmentRowsThen loop finish
  change AttachmentRowsRun (initList _ raw) (haltList _ output) _
  rw [attachmentRowsInit,attachmentRowsHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have count : rows.length ≤ X := attachmentRowsCount_le rows
  have work := Nat.mul_le_mul_right (steinerUnaryForestRankedAttachmentTime height X+2) count
  have length : output.length = rows.length := List.length_map ..
  change 2*X+rows.length*(steinerUnaryForestRankedAttachmentTime height X+2)+1+(output.length+1) ≤
    steinerUnaryForestAttachmentRowsTime height X
  simp only [steinerUnaryForestAttachmentRowsTime,Nat.mul_add] at *
  omega

private theorem attachmentRowsChildTime_eval (height X : ℕ) :
    (steinerUnaryForestRankedAttachmentMachine_polytime height).time.eval X = steinerUnaryForestRankedAttachmentTime height X := by
  simp only [steinerUnaryForestRankedAttachmentMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,steinerUnaryForestRankPairTime_eval,steinerUnaryForestRankedAttachmentTime]

/-- A uniform native polynomial at fixed height covers the complete attachment packet stream. -/
noncomputable def steinerUnaryForestAttachmentRowsMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : {rows : List SteinerForestRankedAttachmentInput // ∀ row ∈ rows, row.height = height} =>
        encodeSteinerUnaryForestAttachmentRows input.val)
      id (fun input => steinerUnaryForestAttachmentRowsAnswer input.val) where
  tm := steinerUnaryForestAttachmentRowsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*((steinerUnaryForestRankedAttachmentMachine_polytime height).time+Polynomial.C 5)+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,attachmentRowsChildTime_eval,steinerUnaryForestAttachmentRowsTime]
      using steinerUnaryForestAttachmentRowsMachine_run height input.val input.property

/-- The output count is exactly the number of supplied candidate packets. -/
theorem steinerUnaryForestAttachmentRowsAnswer_length (rows : List SteinerForestRankedAttachmentInput) :
    (steinerUnaryForestAttachmentRowsAnswer rows).length = rows.length := List.length_map ..

/-- The shared framer's exact output is the input of the native attachment scan. -/
theorem encodeSteinerUnaryForestAttachmentRows_terminal_eq (input : SteinerForestAttachmentBatchInput) :
    encodeSteinerUnaryForestAttachmentRows (steinerForestAttachmentBatchRows input) =
      steinerUnaryForestPriceFramesAnswer (steinerUnaryForestAttachmentBatchFrameInput input) := by
  rw [steinerUnaryForestAttachmentBatchFrames_exact]
  simp only [encodeSteinerUnaryForestAttachmentRows,attachmentRowsFrame,List.map_map]
  rfl

/-- Evaluate the complete typed entry or exit column for one terminal from the framed candidates. -/
noncomputable def steinerUnaryForestAttachmentRowsMachine_run_terminal (input : SteinerForestAttachmentBatchInput) :
    let raw := steinerUnaryForestPriceFramesAnswer (steinerUnaryForestAttachmentBatchFrameInput input)
    TM2OutputsInTime steinerUnaryForestAttachmentRowsMachine raw
      (some (steinerUnaryForestAttachmentRowsAnswer (steinerForestAttachmentBatchRows input)))
      (steinerUnaryForestAttachmentRowsTime input.height raw.length) := by
  have uniform : ∀ row ∈ steinerForestAttachmentBatchRows input, row.height = input.height := by
    intro row present
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have run := steinerUnaryForestAttachmentRowsMachine_run input.height (steinerForestAttachmentBatchRows input) uniform
  rw [encodeSteinerUnaryForestAttachmentRows_terminal_eq] at run
  exact run

/-- Evaluate the fixed-height attachment stream polynomial at the concrete frame length. -/
theorem steinerUnaryForestAttachmentRowsTime_eval (height X : ℕ) :
    (steinerUnaryForestAttachmentRowsMachine_polytime height).time.eval X =
      steinerUnaryForestAttachmentRowsTime height X := by
  simp only [steinerUnaryForestAttachmentRowsMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,attachmentRowsChildTime_eval,steinerUnaryForestAttachmentRowsTime]

end OnlineReachabilityPreservers
