import OnlineReachabilityPreservers.SteinerUnaryForestDecodedAttachmentMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRankPairMachine

/-! Check a request attachment from one terminal and two canonical forest rank words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- One request orientation and terminal, and both bounded canonical ranks. -/
structure SteinerForestRankedAttachmentInput where
  vertices : ℕ
  height : ℕ
  outward : Bool
  terminal : Fin vertices
  left : Fin (steinerForestNetworkSize vertices height)
  right : Fin (steinerForestNetworkSize vertices height)

private abbrev RankedAttachmentSymbol := SteinerForestArcHeaderSymbol
private def rankedAttachmentBoundary : RankedAttachmentSymbol := Sum.inl ()

private def rankedAttachmentRequest (input : SteinerForestRankedAttachmentInput) : List RankedAttachmentSymbol :=
  encodeSteinerUnaryForestAttachmentRequest input.outward input.height input.terminal.val

private def rankedAttachmentRanks (input : SteinerForestRankedAttachmentInput) : List RankedAttachmentSymbol :=
  encodeSteinerUnaryForestRankPair input.height (input.vertices,input.left.val,input.right.val)

private def rankedAttachmentDecoded (input : SteinerForestRankedAttachmentInput) : SteinerForestAttachmentInput :=
  ⟨input.outward,input.height,input.terminal.val,
    steinerForestRankFields input.vertices input.height input.left.val,
    steinerForestRankFields input.vertices input.height input.right.val⟩

/-- A separated request header precedes the two original canonical rank words. -/
def encodeSteinerUnaryForestRankedAttachment (input : SteinerForestRankedAttachmentInput) : List SteinerForestArcHeaderSymbol :=
  rankedAttachmentRequest input++rankedAttachmentBoundary::rankedAttachmentRanks input

/-- The single bit is the exact entry or exit attachment verdict at the decoded ranks. -/
def steinerUnaryForestRankedAttachmentAnswer (input : SteinerForestRankedAttachmentInput) : List SteinerForestArcHeaderSymbol :=
  steinerUnaryForestAttachmentAnswer (rankedAttachmentDecoded input)

private abbrev RankedAttachmentPair := steinerUnaryForestRankPairMachine
private abbrev RankedAttachmentCheck := steinerUnaryForestDecodedAttachmentMachine
private instance : Fintype RankedAttachmentPair.Λ := RankedAttachmentPair.ΛFin
private instance : Fintype RankedAttachmentPair.σ := RankedAttachmentPair.σFin
private instance : Fintype RankedAttachmentCheck.Λ := RankedAttachmentCheck.ΛFin
private instance : Fintype RankedAttachmentCheck.σ := RankedAttachmentCheck.σFin

private inductive RankedAttachmentLabel where
  | request | pair (state : RankedAttachmentPair.Λ) | attach | check (state : RankedAttachmentCheck.Λ) | finish
  deriving Fintype

private abbrev RankedAttachmentRegister := Option RankedAttachmentSymbol × RankedAttachmentPair.σ × RankedAttachmentCheck.σ
private abbrev RankedAttachmentTapes := Fin 26 → List RankedAttachmentSymbol
private abbrev RankedAttachmentCode :=
  StackMachineTag.Program (Fin 26) RankedAttachmentSymbol RankedAttachmentLabel RankedAttachmentRegister

private def rankedAttachmentRecord (seen : Option RankedAttachmentSymbol) : RankedAttachmentRegister :=
  (seen,RankedAttachmentPair.initialState,RankedAttachmentCheck.initialState)
private def rankedAttachmentInitial : RankedAttachmentRegister := rankedAttachmentRecord none

private def rankedAttachmentPairSlots : Fin 25 ↪ Fin 26 where
  toFun port := port.castLE (by decide)
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) h)

private def rankedAttachmentSwap : Fin 26 ≃ Fin 26 := Equiv.swap 0 21
private def rankedAttachmentCheckSlots : Fin 8 ↪ Fin 26 where
  toFun port := rankedAttachmentSwap (port.castLE (by decide))
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) (rankedAttachmentSwap.injective h))

private def rankedAttachmentPairTag :
    StackMachineTag RankedAttachmentSymbol RankedAttachmentSymbol RankedAttachmentPair.Λ RankedAttachmentLabel
      RankedAttachmentPair.σ RankedAttachmentRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .pair
  writeRegister register := (none,register,RankedAttachmentCheck.initialState)
  readRegister := fun r => r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rankedAttachmentCheckTag :
    StackMachineTag RankedAttachmentSymbol RankedAttachmentSymbol RankedAttachmentCheck.Λ RankedAttachmentLabel
      RankedAttachmentCheck.σ RankedAttachmentRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .check
  writeRegister register := (none,RankedAttachmentPair.initialState,register)
  readRegister := fun r => r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rankedAttachmentRead : StackPrefixMove (Fin 26) RankedAttachmentSymbol RankedAttachmentLabel
    RankedAttachmentRegister where
  source := 22
  destination := 25
  apart := by decide
  delimiter := some rankedAttachmentBoundary
  insert := []
  again := .request
  after := some (.pair RankedAttachmentPair.main)
  initial := rankedAttachmentInitial
  record := rankedAttachmentRecord
  read := Prod.fst
  read_record _ := rfl

private def rankedAttachmentAttach : StackPrefixMove (Fin 26) RankedAttachmentSymbol RankedAttachmentLabel
    RankedAttachmentRegister where
  source := 25
  destination := 21
  apart := by decide
  delimiter := none
  insert := []
  again := .attach
  after := some (.check RankedAttachmentCheck.main)
  initial := rankedAttachmentInitial
  record := rankedAttachmentRecord
  read := Prod.fst
  read_record _ := rfl

private def rankedAttachmentProgram : RankedAttachmentLabel → RankedAttachmentCode
  | .request => rankedAttachmentRead.code
  | .pair state => StackIndexEmbedding.statement rankedAttachmentPairSlots
      (rankedAttachmentPairTag.returningStatement .attach (RankedAttachmentPair.m state))
  | .attach => rankedAttachmentAttach.code
  | .check state => StackIndexEmbedding.statement rankedAttachmentCheckSlots
      (rankedAttachmentCheckTag.returningStatement .finish (RankedAttachmentCheck.m state))
  | .finish => load (fun _ => rankedAttachmentInitial) halt

/-- Keep the request during the native rank decode, then check the exact attachment. -/
abbrev steinerUnaryForestRankedAttachmentMachine : FinTM2 where
  K := Fin 26
  k₀ := 22
  k₁ := 7
  Γ _ := RankedAttachmentSymbol
  Λ := RankedAttachmentLabel
  σ := RankedAttachmentRegister
  m := rankedAttachmentProgram
  main := .request
  initialState := rankedAttachmentInitial

private def rankedAttachmentArchive (word : List RankedAttachmentSymbol) : RankedAttachmentTapes :=
  Function.update (fun _ => []) 25 word

private def rankedAttachmentTapes (port : Fin 26) (word request : List RankedAttachmentSymbol) : RankedAttachmentTapes :=
  Function.update (rankedAttachmentArchive request) port word

private def rankedAttachmentCfg (state : Option RankedAttachmentLabel) (port : Fin 26)
    (word request : List RankedAttachmentSymbol) : steinerUnaryForestRankedAttachmentMachine.Cfg :=
  ⟨state,rankedAttachmentInitial,rankedAttachmentTapes port word request⟩

private abbrev RankedAttachmentRun (a b : steinerUnaryForestRankedAttachmentMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRankedAttachmentMachine.step a (some b) clock

private def rankedAttachmentThen {a b c : steinerUnaryForestRankedAttachmentMachine.Cfg} {x y : ℕ}
    (first : RankedAttachmentRun a b x) (next : RankedAttachmentRun b c y) : RankedAttachmentRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private theorem rankedAttachmentInit (word : List RankedAttachmentSymbol) :
    initList steinerUnaryForestRankedAttachmentMachine word = rankedAttachmentCfg (some .request) 22 word [] := by
  apply congrArg (fun tapes : RankedAttachmentTapes =>
    (⟨some .request,rankedAttachmentInitial,tapes⟩ : steinerUnaryForestRankedAttachmentMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem rankedAttachmentDone (word : List RankedAttachmentSymbol) :
    haltList steinerUnaryForestRankedAttachmentMachine word = rankedAttachmentCfg none 7 word [] := by
  apply congrArg (fun tapes : RankedAttachmentTapes =>
    (⟨none,rankedAttachmentInitial,tapes⟩ : steinerUnaryForestRankedAttachmentMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def rankedAttachmentDecodedPair (input : SteinerForestRankedAttachmentInput) : List RankedAttachmentSymbol :=
  encodeSteinerUnaryForestArcHeader ((rankedAttachmentDecoded input).left,(rankedAttachmentDecoded input).right)

private def rankedAttachmentReadRun (input : SteinerForestRankedAttachmentInput) :
    let request := rankedAttachmentRequest input
    let ranks := rankedAttachmentRanks input
    RankedAttachmentRun (rankedAttachmentCfg (some .request) 22 (encodeSteinerUnaryForestRankedAttachment input) [])
      (rankedAttachmentCfg (some (.pair RankedAttachmentPair.main)) 22 ranks request.reverse) (request.length+1) := by
  let request := rankedAttachmentRequest input
  let ranks := rankedAttachmentRanks input
  let before := rankedAttachmentTapes 22 (encodeSteinerUnaryForestRankedAttachment input) []
  let after := rankedAttachmentTapes 22 ranks request.reverse
  have allowed (symbol : RankedAttachmentSymbol) (present : symbol ∈ request) :
      rankedAttachmentRead.accept (some symbol) = true := by
    have different := encodeSteinerUnaryForestAttachmentRequest_ne_boundary input.outward input.height input.terminal.val present
    simp [rankedAttachmentRead,StackPrefixMove.accept,rankedAttachmentBoundary,different]
  have run := rankedAttachmentRead.run (host := rankedAttachmentProgram) rfl request
    (rankedAttachmentBoundary::ranks) before rfl allowed rfl
  have tapes : rankedAttachmentRead.afterTapes request (rankedAttachmentBoundary::ranks) before = after := by
    funext i
    fin_cases i <;> first | rfl | exact List.append_nil _
  rw [tapes] at run
  exact run

private noncomputable def rankedAttachmentPairRun (input : SteinerForestRankedAttachmentInput) :
    let word := rankedAttachmentRanks input
    let request := (rankedAttachmentRequest input).reverse
    RankedAttachmentRun (rankedAttachmentCfg (some (.pair RankedAttachmentPair.main)) 22 word request)
      (rankedAttachmentCfg (some .attach) 21 (rankedAttachmentDecodedPair input) request)
      (steinerUnaryForestRankPairTime input.height word.length) := by
  let word := rankedAttachmentRanks input
  let answer := rankedAttachmentDecodedPair input
  let request := (rankedAttachmentRequest input).reverse
  let extra := rankedAttachmentArchive request
  have vacant (port : Fin 25) : extra (rankedAttachmentPairSlots port) = [] := by
    have outside : rankedAttachmentPairSlots port ≠ 25 := by
      intro equal
      have bad : port.val = 25 := congrArg (Fin.val : Fin 26 → ℕ) equal
      omega
    exact Function.update_of_ne outside _ _
  have first := StackIndexEmbedding.mountedReturn_singleton rankedAttachmentPairSlots rankedAttachmentPairTag .attach
    extra vacant rfl (initList RankedAttachmentPair word) 22 word (.pair RankedAttachmentPair.main) rankedAttachmentInitial
    rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton rankedAttachmentPairSlots rankedAttachmentPairTag .attach
    extra vacant rfl (haltList RankedAttachmentPair answer) 21 answer .attach rankedAttachmentInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime RankedAttachmentPair word (some answer) (steinerUnaryForestRankPairTime input.height word.length) :=
    steinerUnaryForestRankPairMachine_run_index input.left input.right
  have run := StackIndexEmbedding.mountedReturn_run rankedAttachmentPairSlots rankedAttachmentPairTag .attach extra
    (base := RankedAttachmentPair.m) (host := rankedAttachmentProgram) (fun _ => rfl) stage
  rw [first,last] at run
  exact run

private def rankedAttachmentAttachRun (input : SteinerForestRankedAttachmentInput) :
    let request := rankedAttachmentRequest input
    let pair := rankedAttachmentDecodedPair input
    RankedAttachmentRun (rankedAttachmentCfg (some .attach) 21 pair request.reverse)
      (rankedAttachmentCfg (some (.check RankedAttachmentCheck.main)) 21
        (encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)) []) (request.length+1) := by
  let request := rankedAttachmentRequest input
  let pair := rankedAttachmentDecodedPair input
  let word := encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)
  let first := rankedAttachmentTapes 21 pair request.reverse
  let last := rankedAttachmentTapes 21 word []
  have moved := rankedAttachmentAttach.runAll (host := rankedAttachmentProgram) rfl request.reverse first rfl rfl
  have shape : word = request++pair := encodeSteinerUnaryForestAttachmentFrame_eq (rankedAttachmentDecoded input)
  have tapes : rankedAttachmentAttach.afterTapes request.reverse [] first = last := by
    funext i
    fin_cases i <;> first | rfl | exact (congrArg (·++pair) (List.reverse_reverse _)).trans shape.symm
  rw [tapes,List.length_reverse] at moved
  exact moved

private noncomputable def rankedAttachmentCheckRun (input : SteinerForestRankedAttachmentInput)
    (answer : List RankedAttachmentSymbol)
    (checked : TM2OutputsInTime RankedAttachmentCheck
      (encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)) (some answer)
      (23*(encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)).length+42)) :
    let word := encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)
    RankedAttachmentRun (rankedAttachmentCfg (some (.check RankedAttachmentCheck.main)) 21 word [])
      (rankedAttachmentCfg (some .finish) 7 answer []) (23*word.length+42) := by
  let word := encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)
  let extra := rankedAttachmentArchive []
  have vacant (port : Fin 8) : extra (rankedAttachmentCheckSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton rankedAttachmentCheckSlots rankedAttachmentCheckTag .finish
    extra vacant rfl (initList RankedAttachmentCheck word) 0 word (.check RankedAttachmentCheck.main) rankedAttachmentInitial
    rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton rankedAttachmentCheckSlots rankedAttachmentCheckTag .finish
    extra vacant rfl (haltList RankedAttachmentCheck answer) 7 answer .finish rankedAttachmentInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rankedAttachmentCheckSlots rankedAttachmentCheckTag .finish extra
    (base := RankedAttachmentCheck.m) (host := rankedAttachmentProgram) (fun _ => rfl) checked
  rw [first,last] at run
  exact run

private def rankedAttachmentFinish (answer : List RankedAttachmentSymbol) :
    RankedAttachmentRun (rankedAttachmentCfg (some .finish) 7 answer []) (rankedAttachmentCfg none 7 answer []) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private theorem rankedAttachmentInputLength (input : SteinerForestRankedAttachmentInput) :
    (encodeSteinerUnaryForestRankedAttachment input).length =
      (rankedAttachmentRequest input).length+(rankedAttachmentRanks input).length+1 := by
  simp only [encodeSteinerUnaryForestRankedAttachment,List.length_append,List.length_cons]
  omega

/-- The request and two original ranks have polynomial frame size at fixed forest height. -/
theorem encodeSteinerUnaryForestRankedAttachment_length_le (input : SteinerForestRankedAttachmentInput) :
    (encodeSteinerUnaryForestRankedAttachment input).length ≤
      input.height+input.vertices+2*(input.vertices+input.height+
        6*input.vertices*(input.vertices+1)^input.height+2)+5 := by
  rw [rankedAttachmentInputLength]
  have request : (rankedAttachmentRequest input).length = input.height+input.terminal.val+3 :=
    encodeSteinerUnaryForestAttachmentRequest_length input.outward input.height input.terminal.val
  have ranks : (rankedAttachmentRanks input).length ≤
      2*(input.vertices+input.height+6*input.vertices*(input.vertices+1)^input.height+2)+1 :=
    encodeSteinerUnaryForestRankPair_index_length_le input.left input.right
  have terminal := input.terminal.isLt
  omega

private theorem rankedAttachmentDecodedLength (input : SteinerForestRankedAttachmentInput) :
    (encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)).length ≤
      (encodeSteinerUnaryForestRankedAttachment input).length+1 := by
  have bounds := steinerUnaryForestRankPairAnswer_length_le input.height (input.vertices,input.left.val,input.right.val)
  rw [steinerUnaryForestRankPairAnswer_index input.left input.right] at bounds
  change (rankedAttachmentDecodedPair input).length ≤ (rankedAttachmentRanks input).length+2 at bounds
  rw [encodeSteinerUnaryForestAttachmentFrame_eq,List.length_append,rankedAttachmentInputLength]
  change (rankedAttachmentRequest input).length+(rankedAttachmentDecodedPair input).length ≤ _
  omega

/-- The native clock covers the pair decode and the linear request transfers and checks. -/
def steinerUnaryForestRankedAttachmentTime (height X : ℕ) : ℕ :=
  25*X+68+steinerUnaryForestRankPairTime height X

private noncomputable def rankedAttachmentRun (input : SteinerForestRankedAttachmentInput)
    (answer : List RankedAttachmentSymbol)
    (checked : TM2OutputsInTime RankedAttachmentCheck
      (encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)) (some answer)
      (23*(encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)).length+42)) :
    let word := encodeSteinerUnaryForestRankedAttachment input
    TM2OutputsInTime steinerUnaryForestRankedAttachmentMachine word (some answer)
      (steinerUnaryForestRankedAttachmentTime input.height word.length) := by
  let word := encodeSteinerUnaryForestRankedAttachment input
  let X := word.length
  let request := rankedAttachmentRequest input
  let ranks := rankedAttachmentRanks input
  let decoded := encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)
  have size : X = request.length+ranks.length+1 := rankedAttachmentInputLength input
  have frame : decoded.length ≤ X+1 := rankedAttachmentDecodedLength input
  have time := steinerUnaryForestRankPairTime_mono input.height (show ranks.length ≤ X by omega)
  have read := rankedAttachmentReadRun input
  have decode := rankedAttachmentPairRun input
  have attach := rankedAttachmentAttachRun input
  have check := rankedAttachmentCheckRun input answer checked
  have done := rankedAttachmentFinish answer
  have run := rankedAttachmentThen (rankedAttachmentThen (rankedAttachmentThen (rankedAttachmentThen read decode) attach) check) done
  change RankedAttachmentRun (initList _ word) (haltList _ answer) (steinerUnaryForestRankedAttachmentTime input.height X)
  rw [rankedAttachmentInit,rankedAttachmentDone]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change request.length+1+steinerUnaryForestRankPairTime input.height ranks.length+(request.length+1)+
    (23*decoded.length+42)+1 ≤ _
  unfold steinerUnaryForestRankedAttachmentTime
  omega

/-- A single native run checks the attachment from the original request and canonical rank words. -/
noncomputable def steinerUnaryForestRankedAttachmentMachine_run (input : SteinerForestRankedAttachmentInput) :
    let word := encodeSteinerUnaryForestRankedAttachment input
    TM2OutputsInTime steinerUnaryForestRankedAttachmentMachine word (some (steinerUnaryForestRankedAttachmentAnswer input))
      (steinerUnaryForestRankedAttachmentTime input.height word.length) :=
  rankedAttachmentRun input (steinerUnaryForestRankedAttachmentAnswer input)
    (steinerUnaryForestDecodedAttachmentMachine_run (rankedAttachmentDecoded input))

/-- The native answer equals membership in the original typed entry or exit set. -/
noncomputable def steinerUnaryForestRankedAttachmentMachine_run_index (input : SteinerForestRankedAttachmentInput) :
    let arc := ((steinerForestNetworkIndex input.vertices input.height).symm input.left,
      (steinerForestNetworkIndex input.vertices input.height).symm input.right)
    let verdict := if input.outward then decide (arc ∈ forestNetworkExits input.terminal)
      else decide (arc ∈ forestNetworkEntries input.terminal)
    let word := encodeSteinerUnaryForestRankedAttachment input
    TM2OutputsInTime steinerUnaryForestRankedAttachmentMachine word (some [Sum.inr (some verdict)])
      (steinerUnaryForestRankedAttachmentTime input.height word.length) := by
  let arc := ((steinerForestNetworkIndex input.vertices input.height).symm input.left,
    (steinerForestNetworkIndex input.vertices input.height).symm input.right)
  let decoded : SteinerForestAttachmentInput :=
    ⟨input.outward,input.height,input.terminal.val,steinerForestRankFieldsAt arc.1,steinerForestRankFieldsAt arc.2⟩
  let verdict := if input.outward then decide (arc ∈ forestNetworkExits input.terminal)
    else decide (arc ∈ forestNetworkEntries input.terminal)
  have same : rankedAttachmentDecoded input = decoded := by
    simp only [rankedAttachmentDecoded,decoded,arc,steinerForestRankFieldsAt,Equiv.apply_symm_apply]
  have checked : TM2OutputsInTime RankedAttachmentCheck
      (encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)) (some [Sum.inr (some verdict)])
      (23*(encodeSteinerUnaryForestAttachmentFrame (rankedAttachmentDecoded input)).length+42) := by
    rw [same]
    exact steinerUnaryForestDecodedAttachmentMachine_run_index input.outward input.terminal arc
  exact rankedAttachmentRun input [Sum.inr (some verdict)] checked

/-- The original-rank attachment computation has a uniform polynomial at fixed height. -/
noncomputable def steinerUnaryForestRankedAttachmentMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime (fun input : {source : SteinerForestRankedAttachmentInput // source.height = height} =>
      encodeSteinerUnaryForestRankedAttachment input.val) id (fun input => steinerUnaryForestRankedAttachmentAnswer input.val) where
  tm := steinerUnaryForestRankedAttachmentMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 25*Polynomial.X+Polynomial.C 68+(steinerUnaryForestRankPairMachine_polytime height).time
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryForestRankPairTime_eval,steinerUnaryForestRankedAttachmentTime,input.property]
      using steinerUnaryForestRankedAttachmentMachine_run input.val

end OnlineReachabilityPreservers
