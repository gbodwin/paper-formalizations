import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnarySccArcComparisonMachine

/-! Frame the exact native comparison from two consecutive directed arc rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccArcFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev SccArcFrameWord := List SccArcFrameSymbol
private def sccArcFrameTally : SccArcFrameSymbol := steinerGraphSeedWordSymbol (some true)
private def sccArcFrameEnd : SccArcFrameSymbol := steinerGraphSeedWordSymbol none
private def sccArcFrameKey (rank : ℕ) : SccArcFrameWord := List.replicate rank sccArcFrameTally++[sccArcFrameEnd]

/-- Two ordinary adjacency rows precede the opaque following word. -/
def encodeSteinerUnarySccArcComparisonFrame {n : ℕ} (left right : Fin n × Fin n)
    (suffix : SccArcFrameWord) : SccArcFrameWord :=
  encodeSteinerUnaryCutRowStream [left,right]++suffix

private theorem sccArcFrameInputShape {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcFrameWord) :
    encodeSteinerUnarySccArcComparisonFrame left right suffix =
      sccArcFrameKey left.1.val++(sccArcFrameKey left.2.val++
        (sccArcFrameKey right.1.val++(sccArcFrameKey right.2.val++suffix))) := by
  simp only [encodeSteinerUnarySccArcComparisonFrame,encodeSteinerUnaryCutRowStream,List.map_cons,
    steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,
    List.map_append,List.map_replicate,List.map_nil,sccArcFrameKey,sccArcFrameTally,sccArcFrameEnd,
    List.append_assoc,List.cons_append,List.nil_append]

private instance : DecidableEq SccArcFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccArcFrameSymbol := steinerUnarySccArcComparisonMachine.Γk₀Fin

private inductive SccArcFrameField where
  | leftSource | leftTarget | rightSource | rightTarget
  deriving DecidableEq

private instance : Fintype SccArcFrameField where
  elems := {.leftSource,.leftTarget,.rightSource,.rightTarget}
  complete field := by cases field <;> decide

private def sccArcFrameSlot : SccArcFrameField → Fin 7
  | .leftSource => 2
  | .leftTarget => 3
  | .rightSource => 4
  | .rightTarget => 5

private inductive SccArcFrameLabel where
  | capture (field : SccArcFrameField)
  | copy (field : SccArcFrameField) (restoring : Bool)
  deriving Fintype

private abbrev SccArcFrameRegister := Option SccArcFrameSymbol
private abbrev SccArcFrameCode := StackMachineTag.Program (Fin 7) SccArcFrameSymbol SccArcFrameLabel SccArcFrameRegister

private def sccArcFrameAfterCapture : SccArcFrameField → SccArcFrameLabel
  | .leftSource => .capture .leftTarget
  | .leftTarget => .capture .rightSource
  | .rightSource => .capture .rightTarget
  | .rightTarget => .copy .rightTarget false

private def sccArcFrameAfterCopy : SccArcFrameField → Option SccArcFrameLabel
  | .rightTarget => some (.copy .leftTarget false)
  | .leftTarget => some (.copy .rightSource false)
  | .rightSource => some (.copy .leftSource false)
  | .leftSource => none

private def sccArcFrameCapture (field : SccArcFrameField) :
    StackPrefixMove (Fin 7) SccArcFrameSymbol SccArcFrameLabel SccArcFrameRegister where
  source := 0
  destination := sccArcFrameSlot field
  apart := by cases field <;> decide
  delimiter := some sccArcFrameEnd
  insert := [sccArcFrameEnd]
  again := .capture field
  after := some (sccArcFrameAfterCapture field)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccArcFrameCopy (field : SccArcFrameField) :
    StackWordCopy (Fin 7) SccArcFrameSymbol SccArcFrameLabel SccArcFrameRegister where
  source := sccArcFrameSlot field
  scratch := 6
  destination := 1
  source_scratch := by cases field <;> decide
  source_destination := by cases field <;> decide
  scratch_destination := by decide
  scan := .copy field false
  restore := .copy field true
  after := sccArcFrameAfterCopy field
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccArcFrameProgram : SccArcFrameLabel → SccArcFrameCode
  | .capture field => (sccArcFrameCapture field).code
  | .copy field false => (sccArcFrameCopy field).scanCode
  | .copy field true => (sccArcFrameCopy field).restorePart.code

/-- Interleave the endpoint ranks and retain each complete original key in reverse. -/
abbrev steinerUnarySccArcComparisonFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 1
  Γ _ := SccArcFrameSymbol
  Λ := SccArcFrameLabel
  σ := SccArcFrameRegister
  main := .capture .leftSource
  initialState := none
  m := sccArcFrameProgram

private abbrev SccArcFrameHost := steinerUnarySccArcComparisonFrameMachine
private abbrev SccArcFrameTapes := Fin 7 → SccArcFrameWord
private def sccArcFrameTapes (input output : SccArcFrameWord) (saved : SccArcFrameField → SccArcFrameWord) : SccArcFrameTapes :=
  ![input,output,saved .leftSource,saved .leftTarget,saved .rightSource,saved .rightTarget,[]]
private def sccArcFrameCfg (label : Option SccArcFrameLabel) (input output : SccArcFrameWord)
    (saved : SccArcFrameField → SccArcFrameWord) : SccArcFrameHost.Cfg :=
  ⟨label,none,sccArcFrameTapes input output saved⟩

private abbrev SccArcFrameRun (first last : SccArcFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccArcFrameHost.step first (some last) ticks

private def sccArcFrameRanks {n : ℕ} (left right : Fin n × Fin n) : SccArcFrameField → ℕ
  | .leftSource => left.1.val
  | .leftTarget => left.2.val
  | .rightSource => right.1.val
  | .rightTarget => right.2.val

/-- Keep the suffix and comparison frame on tapes zero and one, and the four reversed keys on two through five. -/
def steinerUnarySccArcComparisonFrameHalted {n : ℕ} (left right : Fin n × Fin n) (suffix : SccArcFrameWord) :
    steinerUnarySccArcComparisonFrameMachine.Cfg :=
  sccArcFrameCfg none suffix (encodeSteinerUnarySccArcComparison left right [])
    (fun field => (sccArcFrameKey (sccArcFrameRanks left right field)).reverse)

private def sccArcFrameThen {first middle last : SccArcFrameHost.Cfg} {x y : ℕ}
    (before : SccArcFrameRun first middle x) (after : SccArcFrameRun middle last y) : SccArcFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccArcFrameSetInput (input output word : SccArcFrameWord) (saved : SccArcFrameField → SccArcFrameWord) :
    Function.update (sccArcFrameTapes input output saved) 0 word = sccArcFrameTapes word output saved := by
  funext i
  fin_cases i <;> rfl

private theorem sccArcFrameSetOutput (input output word : SccArcFrameWord) (saved : SccArcFrameField → SccArcFrameWord) :
    Function.update (sccArcFrameTapes input output saved) 1 word = sccArcFrameTapes input word saved := by
  funext i
  fin_cases i <;> rfl

private theorem sccArcFrameSetSaved (field : SccArcFrameField) (input output word : SccArcFrameWord)
    (saved : SccArcFrameField → SccArcFrameWord) :
    Function.update (sccArcFrameTapes input output saved) (sccArcFrameSlot field) word =
      sccArcFrameTapes input output (Function.update saved field word) := by
  funext i
  cases field <;> fin_cases i <;> rfl

private def sccArcFrameCaptureRun (field : SccArcFrameField) (rank : ℕ)
    (suffix output : SccArcFrameWord) (saved : SccArcFrameField → SccArcFrameWord) (vacant : saved field = []) :
    SccArcFrameRun (sccArcFrameCfg (some (.capture field)) (sccArcFrameKey rank++suffix) output saved)
      (sccArcFrameCfg (some (sccArcFrameAfterCapture field)) suffix output
        (Function.update saved field (sccArcFrameKey rank).reverse)) (rank+1) := by
  let part := sccArcFrameCapture field
  let tapes := sccArcFrameTapes (sccArcFrameKey rank++suffix) output saved
  have input : tapes part.source = List.replicate rank sccArcFrameTally++sccArcFrameEnd::suffix := by
    simp only [tapes,part,sccArcFrameCapture,sccArcFrameKey,List.append_assoc,List.singleton_append]
    rfl
  have destination : tapes part.destination = [] := by cases field <;> exact vacant
  have allowed : part.accept (some sccArcFrameTally) = true := rfl
  have stop : part.accept (sccArcFrameEnd::suffix).head? = false := rfl
  have captured := part.runUnary (host := sccArcFrameProgram) rfl sccArcFrameTally rank
    (sccArcFrameEnd::suffix) tapes input allowed stop
  have after :
      part.afterTapes (List.replicate rank sccArcFrameTally) (sccArcFrameEnd::suffix) tapes =
        sccArcFrameTapes suffix output (Function.update saved field (sccArcFrameKey rank).reverse) := by
    simp only [StackPrefixMove.afterTapes,destination,List.append_nil,List.tail_cons]
    change Function.update
      (Function.update (sccArcFrameTapes (sccArcFrameKey rank++suffix) output saved)
        (sccArcFrameSlot field) ([sccArcFrameEnd]++(List.replicate rank sccArcFrameTally).reverse))
      0 suffix = _
    rw [sccArcFrameSetSaved,sccArcFrameSetInput,sccArcFrameKey,List.reverse_append,List.reverse_singleton]
  rw [after] at captured
  exact captured

private def sccArcFrameCopyRun (field : SccArcFrameField) (rank : ℕ) (input output : SccArcFrameWord)
    (saved : SccArcFrameField → SccArcFrameWord) (stored : saved field = (sccArcFrameKey rank).reverse) :
    SccArcFrameRun (sccArcFrameCfg (some (.copy field false)) input output saved)
      (sccArcFrameCfg (sccArcFrameAfterCopy field) input (sccArcFrameKey rank++output) saved)
      (2*(sccArcFrameKey rank).length+2) := by
  let part := sccArcFrameCopy field
  let tapes := sccArcFrameTapes input output saved
  have source : tapes part.source = (sccArcFrameKey rank).reverse := by cases field <;> exact stored
  have vacant : tapes part.scratch = [] := rfl
  have copied := part.run (host := sccArcFrameProgram) rfl rfl (sccArcFrameKey rank).reverse tapes source vacant
  have after : Function.update tapes part.destination ((sccArcFrameKey rank).reverse.reverse++tapes part.destination) =
      sccArcFrameTapes input (sccArcFrameKey rank++output) saved := by
    change Function.update (sccArcFrameTapes input output saved) 1
      ((sccArcFrameKey rank).reverse.reverse++output) = _
    rw [List.reverse_reverse,sccArcFrameSetOutput]
  rw [after,List.length_reverse] at copied
  exact copied

/-- One capture and two copy scans per field, with two additional transitions per copy. -/
noncomputable def steinerUnarySccArcComparisonFrameClock : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C 8

/-- Reframe the two arcs for comparison, preserving both the original fields and the following word. -/
noncomputable def steinerUnarySccArcComparisonFrameMachine_run {n : ℕ} (left right : Fin n × Fin n)
    (suffix : SccArcFrameWord) :
    let input := encodeSteinerUnarySccArcComparisonFrame left right suffix
    let size := (encodeSteinerUnarySccArcComparisonFrame left right []).length
    SccArcFrameRun (initList steinerUnarySccArcComparisonFrameMachine input)
      (steinerUnarySccArcComparisonFrameHalted left right suffix)
      (steinerUnarySccArcComparisonFrameClock.eval size) := by
  intro input size
  let a := left.1.val
  let b := left.2.val
  let c := right.1.val
  let d := right.2.val
  let original := sccArcFrameKey a++(sccArcFrameKey b++(sccArcFrameKey c++(sccArcFrameKey d++suffix)))
  let empty : SccArcFrameField → SccArcFrameWord := fun _ => []
  let savedA := Function.update empty .leftSource (sccArcFrameKey a).reverse
  let savedB := Function.update savedA .leftTarget (sccArcFrameKey b).reverse
  let savedC := Function.update savedB .rightSource (sccArcFrameKey c).reverse
  let savedD := Function.update savedC .rightTarget (sccArcFrameKey d).reverse
  have captureA := sccArcFrameCaptureRun .leftSource a
    (sccArcFrameKey b++(sccArcFrameKey c++(sccArcFrameKey d++suffix))) [] empty rfl
  have captureB := sccArcFrameCaptureRun .leftTarget b
    (sccArcFrameKey c++(sccArcFrameKey d++suffix)) [] savedA rfl
  have captureC := sccArcFrameCaptureRun .rightSource c (sccArcFrameKey d++suffix) [] savedB rfl
  have captureD := sccArcFrameCaptureRun .rightTarget d suffix [] savedC rfl
  let frameD := sccArcFrameKey d++[]
  let frameB := sccArcFrameKey b++frameD
  let frameC := sccArcFrameKey c++frameB
  have copyD := sccArcFrameCopyRun .rightTarget d suffix [] savedD rfl
  have copyB := sccArcFrameCopyRun .leftTarget b suffix frameD savedD rfl
  have copyC := sccArcFrameCopyRun .rightSource c suffix frameB savedD rfl
  have copyA := sccArcFrameCopyRun .leftSource a suffix frameC savedD rfl
  have capture := sccArcFrameThen (sccArcFrameThen captureA captureB) (sccArcFrameThen captureC captureD)
  have copy := sccArcFrameThen (sccArcFrameThen copyD copyB) (sccArcFrameThen copyC copyA)
  have run := sccArcFrameThen capture copy
  have inputEq : input = original := sccArcFrameInputShape left right suffix
  have start : initList SccArcFrameHost input = sccArcFrameCfg (some (.capture .leftSource)) original [] empty := by
    rw [← inputEq]
    apply congrArg (fun tapes : SccArcFrameTapes =>
      (⟨some (.capture .leftSource),none,tapes⟩ : SccArcFrameHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have interleaved : sccArcFrameKey a++frameC = encodeSteinerUnarySccArcComparison left right [] := by
    simp only [a,b,c,d,frameC,frameB,frameD,sccArcFrameKey,sccArcFrameTally,sccArcFrameEnd,
      encodeSteinerUnarySccArcComparison,encodeSteinerUnarySccRankComparison,List.append_assoc,List.singleton_append]
    rfl
  have retained : savedD = fun field => (sccArcFrameKey (sccArcFrameRanks left right field)).reverse := by
    funext field
    cases field <;> rfl
  change SccArcFrameRun (sccArcFrameCfg (some (.capture .leftSource)) original [] empty)
    (sccArcFrameCfg none suffix (sccArcFrameKey a++frameC) savedD) _ at run
  rw [interleaved,retained] at run
  rw [start]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [size,sccArcFrameInputShape,sccArcFrameKey,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,a,b,c,d,steinerUnarySccArcComparisonFrameClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Interleaving the four complete fields preserves their total length. -/
theorem steinerUnarySccArcComparisonFrame_length {n : ℕ} (left right : Fin n × Fin n) :
    (encodeSteinerUnarySccArcComparisonFrame left right []).length =
      (encodeSteinerUnarySccArcComparison left right []).length := by
  rw [sccArcFrameInputShape]
  simp only [sccArcFrameKey,encodeSteinerUnarySccArcComparison,encodeSteinerUnarySccRankComparison,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

end OnlineReachabilityPreservers
