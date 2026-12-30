import OnlineReachabilityPreservers.SteinerUnaryForestTerminalTagMachine

/-! Check both endpoints of a request attachment on one native machine. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Use the source and inward leaf for entry, or the outward leaf and sink for exit. -/
structure SteinerForestAttachmentInput where
  outward : Bool
  height : ℕ
  terminal : ℕ
  left : SteinerForestRankFields
  right : SteinerForestRankFields

/-- The terminal tag stands on the left for entry and on the right for exit. -/
def steinerForestAttachmentTagInput (input : SteinerForestAttachmentInput) : SteinerForestTerminalTagInput :=
  ⟨input.outward,input.terminal,if input.outward then input.right else input.left⟩

/-- The copied leaf stands at the other endpoint, with the requested orientation and height. -/
def steinerForestAttachmentLeafInput (input : SteinerForestAttachmentInput) : SteinerForestLeafInput :=
  ⟨input.outward,input.height,input.terminal,if input.outward then input.left else input.right⟩

/-- Accept exactly when both endpoint tests succeed. -/
def steinerForestAttachmentTest (input : SteinerForestAttachmentInput) : Bool :=
  steinerForestTerminalTagTest (steinerForestAttachmentTagInput input) &&
    steinerForestCopiedLeafTest (steinerForestAttachmentLeafInput input)

/-- The ordered endpoint checks give the complete numeric entry or exit predicate. -/
theorem steinerForestAttachmentTest_iff (input : SteinerForestAttachmentInput) :
    steinerForestAttachmentTest input = true ↔
      if input.outward then steinerForestFieldsExit input.height input.terminal input.left input.right
      else steinerForestFieldsEntry input.height input.terminal input.left input.right := by
  rcases input with ⟨outward,height,terminal,left,right⟩
  cases outward <;>
    simp [steinerForestAttachmentTest,steinerForestAttachmentTagInput,steinerForestAttachmentLeafInput,
      steinerForestTerminalTagTest,steinerForestTerminalTagLayer,steinerForestFieldsEntry_iff_copiedLeafTest,
      steinerForestFieldsExit_iff_copiedLeafTest]

/-- At canonical ranks the two endpoint checks recognize precisely the genuine request attachments. -/
theorem steinerForestAttachmentTest_index {n h : ℕ} (outward : Bool) (terminal : Fin n)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    steinerForestAttachmentTest ⟨outward,h,terminal.val,steinerForestRankFieldsAt arc.1,steinerForestRankFieldsAt arc.2⟩ =
      true ↔ if outward then arc ∈ forestNetworkExits terminal else arc ∈ forestNetworkEntries terminal := by
  rw [steinerForestAttachmentTest_iff]
  cases outward
  · exact (steinerForestFieldsEntry_index terminal arc).symm
  · exact (steinerForestFieldsExit_index terminal arc).symm

private abbrev AttachmentSymbol := SteinerForestArcHeaderSymbol
private def attachmentBoundary : AttachmentSymbol := Sum.inl ()
private def attachmentBit (value : Bool) : AttachmentSymbol := Sum.inr (some value)

/-- A distinct outer separator divides the prepared terminal and copied-leaf frames. -/
def encodeSteinerUnaryForestAttachment (input : SteinerForestAttachmentInput) : List SteinerForestArcHeaderSymbol :=
  (encodeSteinerUnaryForestTerminalTag (steinerForestAttachmentTagInput input)).map Sum.inr ++
    attachmentBoundary :: (encodeSteinerUnaryForestLeaf (steinerForestAttachmentLeafInput input)).map Sum.inr

/-- Record the conjunction of the two native verdicts. -/
def steinerUnaryForestAttachmentAnswer (input : SteinerForestAttachmentInput) : List SteinerForestArcHeaderSymbol :=
  [attachmentBit (steinerForestAttachmentTest input)]

private abbrev AttachmentTag := steinerUnaryForestTerminalTagMachine
private abbrev AttachmentLeaf := steinerUnaryForestLeafMachine
private instance : Fintype AttachmentTag.Λ := AttachmentTag.ΛFin
private instance : Fintype AttachmentTag.σ := AttachmentTag.σFin
private instance : Fintype AttachmentLeaf.Λ := AttachmentLeaf.ΛFin
private instance : Fintype AttachmentLeaf.σ := AttachmentLeaf.σFin

private inductive AttachmentLabel where
  | split | restore | tag (state : AttachmentTag.Λ) | leaf (state : AttachmentLeaf.Λ) | finish
  deriving Fintype

private abbrev AttachmentRegister := Option AttachmentSymbol × Option AttachmentSymbol × AttachmentTag.σ × AttachmentLeaf.σ
private abbrev AttachmentTapes := Fin 8 → List AttachmentSymbol
private abbrev AttachmentCode := StackMachineTag.Program (Fin 8) AttachmentSymbol AttachmentLabel AttachmentRegister

private def attachmentRecord (value : Option AttachmentSymbol) : AttachmentRegister :=
  (value,none,AttachmentTag.initialState,AttachmentLeaf.initialState)
private def attachmentInitial : AttachmentRegister := attachmentRecord none

private def attachmentTagSlots : Fin 5 ↪ Fin 8 where
  toFun slot := slot.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) same)

private def attachmentLeafSlots : Fin 5 ↪ Fin 8 where
  toFun := ![5,1,2,3,7]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def attachmentTagMount :
    StackMachineTag (Option Bool) AttachmentSymbol AttachmentTag.Λ AttachmentLabel AttachmentTag.σ AttachmentRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := .tag
  writeRegister register := (none,none,register,AttachmentLeaf.initialState)
  readRegister := fun r => r.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def attachmentLeafMount :
    StackMachineTag (Option Bool) AttachmentSymbol AttachmentLeaf.Λ AttachmentLabel AttachmentLeaf.σ AttachmentRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeLabel := .leaf
  writeRegister register := (none,none,AttachmentTag.initialState,register)
  readRegister := fun r => r.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def attachmentFrameMove (split : Bool) :
    StackPrefixMove (Fin 8) AttachmentSymbol AttachmentLabel AttachmentRegister where
  source := if split then 5 else 6
  destination := if split then 6 else 0
  apart := by cases split <;> decide
  delimiter := if split then some attachmentBoundary else none
  insert := []
  again := if split then .split else .restore
  after := some (if split then .restore else .tag AttachmentTag.main)
  initial := attachmentInitial
  record := attachmentRecord
  read := Prod.fst
  read_record _ := rfl

private def attachmentProgram : AttachmentLabel → AttachmentCode
  | .split => (attachmentFrameMove true).code
  | .restore => (attachmentFrameMove false).code
  | .tag state => StackIndexEmbedding.statement attachmentTagSlots
      (attachmentTagMount.returningStatement (.leaf AttachmentLeaf.main) (AttachmentTag.m state))
  | .leaf state => StackIndexEmbedding.statement attachmentLeafSlots
      (attachmentLeafMount.returningStatement .finish (AttachmentLeaf.m state))
  | .finish => pop 4 (fun _ => attachmentRecord) <| pop 7 (fun r seen => (r.1,seen,r.2.2)) <|
      push 7 (fun r => attachmentBit (r.1 == some (attachmentBit true) && r.2.1 == some (attachmentBit true))) <|
        load (fun _ => attachmentInitial) halt

/-- Run both native attachment checks and combine their verdicts on one host. -/
abbrev steinerUnaryForestAttachmentMachine : FinTM2 where
  K := Fin 8
  k₀ := 5
  k₁ := 7
  Γ _ := AttachmentSymbol
  Λ := AttachmentLabel
  σ := AttachmentRegister
  m := attachmentProgram
  main := .split
  initialState := attachmentInitial

private def attachmentTapes (tag verdict leaf reversed output : List AttachmentSymbol) : AttachmentTapes :=
  ![tag,[],[],[],verdict,leaf,reversed,output]

private def attachmentCfg (state : Option AttachmentLabel) (tag verdict leaf reversed output : List AttachmentSymbol) :
    steinerUnaryForestAttachmentMachine.Cfg :=
  ⟨state,attachmentInitial,attachmentTapes tag verdict leaf reversed output⟩

private abbrev AttachmentRun (a b : steinerUnaryForestAttachmentMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestAttachmentMachine.step a (some b) clock

private def attachmentThen {a b c : steinerUnaryForestAttachmentMachine.Cfg} {x y : ℕ}
    (first : AttachmentRun a b x) (next : AttachmentRun b c y) : AttachmentRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def attachmentWithin {a b : steinerUnaryForestAttachmentMachine.Cfg} {x y : ℕ}
    (run : AttachmentRun a b x) (fits : x ≤ y) : AttachmentRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem attachmentCfg_ext {a b : steinerUnaryForestAttachmentMachine.Cfg}
    (state : a.l = b.l) (register : a.var = b.var) (tapes : ∀ i, a.stk i = b.stk i) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private def attachmentPrepare (tag leaf : List (Option Bool)) :
    let tagWord := tag.map (Sum.inr : Option Bool → AttachmentSymbol)
    let leafWord := leaf.map (Sum.inr : Option Bool → AttachmentSymbol)
    AttachmentRun (attachmentCfg (some .split) [] [] (tagWord++attachmentBoundary::leafWord) [] [])
      (attachmentCfg (some (.tag AttachmentTag.main)) tagWord [] leafWord [] []) (2*tag.length+2) := by
  let tagWord := tag.map (Sum.inr : Option Bool → AttachmentSymbol)
  let leafWord := leaf.map (Sum.inr : Option Bool → AttachmentSymbol)
  let raw := attachmentTapes [] [] (tagWord++attachmentBoundary::leafWord) [] []
  let staged := attachmentTapes [] [] leafWord tagWord.reverse []
  let final := attachmentTapes tagWord [] leafWord [] []
  let split := attachmentFrameMove true
  let restore := attachmentFrameMove false
  have allowed (symbol : AttachmentSymbol) (present : symbol ∈ tagWord) : split.accept (some symbol) = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
    rfl
  have read := split.run (host := attachmentProgram) rfl tagWord (attachmentBoundary::leafWord) raw rfl allowed rfl
  have readTapes : split.afterTapes tagWord (attachmentBoundary::leafWord) raw = staged := by
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  have restored := restore.runAll (host := attachmentProgram) rfl tagWord.reverse staged rfl rfl
  have restoredTapes : restore.afterTapes tagWord.reverse [] staged = final := by
    funext i
    fin_cases i <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse _)
  have size : tagWord.length = tag.length := List.length_map _
  rw [readTapes,size] at read
  rw [restoredTapes,List.length_reverse,size] at restored
  exact attachmentWithin (attachmentThen read restored) (by omega)

private noncomputable def attachmentRunTag (input : SteinerForestTerminalTagInput) (leafWord : List AttachmentSymbol) :
    let tagWord := encodeSteinerUnaryForestTerminalTag input
    let verdict := attachmentBit (steinerForestTerminalTagTest input)
    AttachmentRun (attachmentCfg (some (.tag AttachmentTag.main)) (tagWord.map Sum.inr) [] leafWord [] [])
      (attachmentCfg (some (.leaf AttachmentLeaf.main)) [] [verdict] leafWord [] []) (8*tagWord.length+26) := by
  let tagWord := encodeSteinerUnaryForestTerminalTag input
  let output := steinerUnaryForestTerminalTagAnswer input
  let verdict := attachmentBit (steinerForestTerminalTagTest input)
  let extra := attachmentTapes [] [] leafWord [] []
  let returnTo := AttachmentLabel.leaf AttachmentLeaf.main
  have vacant (i : Fin 5) : extra (attachmentTagSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentTagSlots attachmentTagMount returnTo
    extra vacant (initList AttachmentTag tagWord) 0 tagWord (.tag AttachmentTag.main) attachmentInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentTagSlots attachmentTagMount returnTo
    extra vacant (haltList AttachmentTag output) 4 output returnTo attachmentInitial rfl rfl (fun _ => rfl)
  have sub : TM2OutputsInTime AttachmentTag tagWord (some output) (8*tagWord.length+26) :=
    steinerUnaryForestTerminalTagMachine_run input
  have run := StackIndexEmbedding.mountedReturn_run attachmentTagSlots attachmentTagMount returnTo extra
    (base := AttachmentTag.m) (host := attachmentProgram) (fun _ => rfl) sub
  rw [first,last] at run
  have ready : Function.update extra (attachmentTagSlots 0) (tagWord.map attachmentTagMount.writeSymbol) =
      attachmentTapes (tagWord.map Sum.inr) [] leafWord [] [] := by
    funext i
    fin_cases i <;> rfl
  have done : Function.update extra (attachmentTagSlots 4) (output.map attachmentTagMount.writeSymbol) =
      attachmentTapes [] [verdict] leafWord [] [] := by
    funext i
    fin_cases i <;> rfl
  rw [ready,done] at run
  exact run

private noncomputable def attachmentRunLeaf (input : SteinerForestLeafInput) (tagBit : AttachmentSymbol) :
    let leafWord := encodeSteinerUnaryForestLeaf input
    let verdict := attachmentBit (steinerForestCopiedLeafTest input)
    AttachmentRun (attachmentCfg (some (.leaf AttachmentLeaf.main)) [] [tagBit] (leafWord.map Sum.inr) [] [])
      (attachmentCfg (some .finish) [] [tagBit] [] [] [verdict]) (6*leafWord.length+20) := by
  let leafWord := encodeSteinerUnaryForestLeaf input
  let output := steinerUnaryForestLeafAnswer input
  let verdict := attachmentBit (steinerForestCopiedLeafTest input)
  let extra := attachmentTapes [] [tagBit] [] [] []
  have vacant (i : Fin 5) : extra (attachmentLeafSlots i) = [] := by fin_cases i <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentLeafSlots attachmentLeafMount .finish
    extra vacant (initList AttachmentLeaf leafWord) 0 leafWord (.leaf AttachmentLeaf.main) attachmentInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton attachmentLeafSlots attachmentLeafMount .finish
    extra vacant (haltList AttachmentLeaf output) 4 output .finish attachmentInitial rfl rfl (fun _ => rfl)
  have sub : TM2OutputsInTime AttachmentLeaf leafWord (some output) (6*leafWord.length+20) :=
    steinerUnaryForestLeafMachine_run input
  have run := StackIndexEmbedding.mountedReturn_run attachmentLeafSlots attachmentLeafMount .finish extra
    (base := AttachmentLeaf.m) (host := attachmentProgram) (fun _ => rfl) sub
  rw [first,last] at run
  have ready : Function.update extra (attachmentLeafSlots 0) (leafWord.map attachmentLeafMount.writeSymbol) =
      attachmentTapes [] [tagBit] (leafWord.map Sum.inr) [] [] := by
    funext i
    fin_cases i <;> rfl
  have done : Function.update extra (attachmentLeafSlots 4) (output.map attachmentLeafMount.writeSymbol) =
      attachmentTapes [] [tagBit] [] [] [verdict] := by
    funext i
    fin_cases i <;> rfl
  rw [ready,done] at run
  exact run

private def attachmentFinish (tag leaf : Bool) :
    AttachmentRun (attachmentCfg (some .finish) [] [attachmentBit tag] [] [] [attachmentBit leaf])
      (attachmentCfg none [] [] [] [] [attachmentBit (tag && leaf)]) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  cases tag <;> cases leaf <;> apply congrArg some <;> apply attachmentCfg_ext <;>
    first | rfl | (intro i; fin_cases i <;> rfl)

private theorem attachmentInit (word : List AttachmentSymbol) :
    initList steinerUnaryForestAttachmentMachine word = attachmentCfg (some .split) [] [] word [] [] := by
  apply attachmentCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

private theorem attachmentDone (answer : List AttachmentSymbol) :
    haltList steinerUnaryForestAttachmentMachine answer = attachmentCfg none [] [] [] [] answer := by
  apply attachmentCfg_ext <;> first | rfl | (intro i; fin_cases i <;> rfl)

/-- The prepared terminal and leaf frames are checked together in one linear native run. -/
noncomputable def steinerUnaryForestAttachmentMachine_run (input : SteinerForestAttachmentInput) :
    let word := encodeSteinerUnaryForestAttachment input
    TM2OutputsInTime steinerUnaryForestAttachmentMachine word (some (steinerUnaryForestAttachmentAnswer input))
      (10*word.length+39) := by
  let tag := steinerForestAttachmentTagInput input
  let leaf := steinerForestAttachmentLeafInput input
  let A := encodeSteinerUnaryForestTerminalTag tag
  let B := encodeSteinerUnaryForestLeaf leaf
  let X := (encodeSteinerUnaryForestAttachment input).length
  have size : X = A.length+B.length+1 := by
    change (A.map (Sum.inr : Option Bool → AttachmentSymbol)++attachmentBoundary::B.map Sum.inr).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  let tagVerdict := steinerForestTerminalTagTest tag
  let leafVerdict := steinerForestCopiedLeafTest leaf
  have prepare := attachmentPrepare A B
  have tagged := attachmentRunTag tag (B.map Sum.inr)
  have copied := attachmentRunLeaf leaf (attachmentBit tagVerdict)
  have finish := attachmentFinish tagVerdict leafVerdict
  have run := attachmentThen (attachmentThen (attachmentThen prepare tagged) copied) finish
  change AttachmentRun (initList _ _) (haltList _ _) (10*X+39)
  rw [attachmentInit,attachmentDone]
  apply attachmentWithin run
  change 2*A.length+2+(8*A.length+26)+(6*B.length+20)+1 ≤ 10*X+39
  omega

/-- On canonical decoded vertices, the native result is the exact membership bit for the request attachment. -/
noncomputable def steinerUnaryForestAttachmentMachine_run_index {n h : ℕ} (outward : Bool) (terminal : Fin n)
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) :
    let input : SteinerForestAttachmentInput :=
      ⟨outward,h,terminal.val,steinerForestRankFieldsAt arc.1,steinerForestRankFieldsAt arc.2⟩
    let word := encodeSteinerUnaryForestAttachment input
    let verdict := if outward then decide (arc ∈ forestNetworkExits terminal) else decide (arc ∈ forestNetworkEntries terminal)
    TM2OutputsInTime steinerUnaryForestAttachmentMachine word (some [Sum.inr (some verdict)])
      (10*word.length+39) := by
  let input : SteinerForestAttachmentInput :=
    ⟨outward,h,terminal.val,steinerForestRankFieldsAt arc.1,steinerForestRankFieldsAt arc.2⟩
  let verdict := if outward then decide (arc ∈ forestNetworkExits terminal) else decide (arc ∈ forestNetworkEntries terminal)
  have typed := steinerForestAttachmentTest_index outward terminal arc
  have same : steinerForestAttachmentTest input = verdict := by
    apply Bool.eq_iff_iff.mpr
    cases outward <;> simpa [input,verdict] using typed
  have run := steinerUnaryForestAttachmentMachine_run input
  rw [steinerUnaryForestAttachmentAnswer,same] at run
  exact run

/-- Complete request attachment checking has a uniform linear transition polynomial on the prepared frames. -/
noncomputable def steinerUnaryForestAttachmentMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestAttachment id steinerUnaryForestAttachmentAnswer where
  tm := steinerUnaryForestAttachmentMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 10*Polynomial.X+Polynomial.C 39
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X] using steinerUnaryForestAttachmentMachine_run input

end OnlineReachabilityPreservers
