import OnlineReachabilityPreservers.SteinerUnaryThinTraceLayout
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Write one exact native thin demand packet from its live endpoint and shared fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPacketSymbol := SteinerThinTraceSymbol
private abbrev ThinPacketWord := List ThinPacketSymbol
private abbrev ThinPacketPorts := Fin 11
private abbrev ThinPacketPart := ThinPacketSymbol ⊕ SteinerThinTraceField
private abbrev ThinPacketFields := SteinerThinTraceField → List SteinerGraphSeedStartSymbol
private instance : Fintype ThinPacketSymbol := steinerUnaryThinTraceMachine.Γk₀Fin
private instance : DecidableEq ThinPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))

private def thinPacketWrapPart : SteinerThinTracePart → ThinPacketPart :=
  Sum.map Sum.inr id

private def thinPacketLayout : List ThinPacketPart :=
  steinerThinTracePrefixLayout.map thinPacketWrapPart ++ Sum.inl (Sum.inl ()) ::
    (steinerThinTraceSuffixLayout.map thinPacketWrapPart ++ [Sum.inl (Sum.inl ())])

private def thinPacketInstructions : List ThinPacketPart := thinPacketLayout.reverse
private abbrev ThinPacketCell := Fin thinPacketInstructions.length
private abbrev ThinPacketCursor := Fin (thinPacketInstructions.length+1)

private inductive ThinTracePacketWriterLabel where
  | write (cursor : ThinPacketCursor)
  | restore (cell : ThinPacketCell) (field : SteinerThinTraceField)
  deriving Fintype

private abbrev ThinPacketRegister := Option ThinPacketSymbol
private abbrev ThinPacketCode := StackMachineTag.Program ThinPacketPorts ThinPacketSymbol ThinTracePacketWriterLabel ThinPacketRegister

private def thinPacketPort : SteinerThinTraceField → ThinPacketPorts
  | .source => 0
  | .target => 1
  | .dimension => 2
  | .supply => 3
  | .arcs => 4
  | .tableKeys => 5
  | .ceiling => 6
  | .factor => 7
  | .samples => 8

private def thinPacketCopy (cell : ThinPacketCell) (field : SteinerThinTraceField) :
    StackWordCopy ThinPacketPorts ThinPacketSymbol ThinTracePacketWriterLabel ThinPacketRegister where
  source := thinPacketPort field
  scratch := 10
  destination := 9
  source_scratch := by cases field <;> decide
  source_destination := by cases field <;> decide
  scratch_destination := by decide
  scan := .write cell.castSucc
  restore := .restore cell field
  after := some (.write cell.succ)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinPacketWriteCell (cell : ThinPacketCell) : ThinPacketPart → ThinPacketCode
  | .inl literal => push 9 (fun _ => literal) (load (fun _ => none) (goto fun _ => .write cell.succ))
  | .inr field => (thinPacketCopy cell field).scanCode

private def thinPacketProgram : ThinTracePacketWriterLabel → ThinPacketCode
  | .write cursor => if within : cursor.val<thinPacketInstructions.length then
      thinPacketWriteCell ⟨cursor.val,within⟩ thinPacketInstructions[cursor.val]
    else load (fun _ => none) halt
  | .restore cell field => (thinPacketCopy cell field).restorePart.code

/-- Read the fields backwards and leave every field exactly where it was supplied. -/
abbrev steinerUnaryThinPacketWriterMachine : FinTM2 where
  K := ThinPacketPorts
  k₀ := 0
  k₁ := 9
  Γ _ := ThinPacketSymbol
  Λ := ThinTracePacketWriterLabel
  σ := ThinPacketRegister
  main := .write 0
  initialState := none
  m := thinPacketProgram

private abbrev ThinPacketHost := steinerUnaryThinPacketWriterMachine
private def thinPacketArchive (word : List SteinerGraphSeedStartSymbol) : ThinPacketWord := word.reverse.map Sum.inr
private def thinPacketTapes (fields : ThinPacketFields) (output : ThinPacketWord) : ThinPacketPorts → ThinPacketWord :=
  ![thinPacketArchive (fields .source),thinPacketArchive (fields .target),thinPacketArchive (fields .dimension),
    thinPacketArchive (fields .supply),thinPacketArchive (fields .arcs),thinPacketArchive (fields .tableKeys),
    thinPacketArchive (fields .ceiling),thinPacketArchive (fields .factor),thinPacketArchive (fields .samples),output,[]]

private def thinPacketCfg (label : Option ThinTracePacketWriterLabel) (fields : ThinPacketFields) (output : ThinPacketWord) : ThinPacketHost.Cfg :=
  ⟨label,none,thinPacketTapes fields output⟩
private abbrev ThinPacketRun (first last : ThinPacketHost.Cfg) (steps : ℕ) :=
  EvalsToInTime ThinPacketHost.step first (some last) steps

/-- Initialize the field stacks with reversed words and the destination with a pending suffix. -/
def steinerUnaryThinPacketWriterStart (fields : ThinPacketFields) (suffix : ThinPacketWord) : ThinPacketHost.Cfg :=
  thinPacketCfg (some ThinPacketHost.main) fields suffix

/-- Keep all input fields and return the complete forward packet ahead of the pending suffix. -/
def steinerUnaryThinPacketWriterHalted (fields : ThinPacketFields) (output : ThinPacketWord) : ThinPacketHost.Cfg :=
  thinPacketCfg none fields output

theorem steinerUnaryThinPacketWriterStart_output (fields : ThinPacketFields) (suffix : ThinPacketWord) :
    (steinerUnaryThinPacketWriterStart fields suffix).stk 9=suffix := rfl

theorem steinerUnaryThinPacketWriterHalted_output (fields : ThinPacketFields) (output : ThinPacketWord) :
    (steinerUnaryThinPacketWriterHalted fields output).stk 9=output := rfl

private theorem thinPacketSetOutput (fields : ThinPacketFields) (old new : ThinPacketWord) :
    Function.update (thinPacketTapes fields old) 9 new=thinPacketTapes fields new := by
  funext i
  fin_cases i <;> rfl

theorem steinerUnaryThinPacketWriterPreserves_stk (fields : ThinPacketFields) (output suffix : ThinPacketWord)
    (port : Fin 11) (apart : port≠9) :
    (steinerUnaryThinPacketWriterHalted fields output).stk port=
      (steinerUnaryThinPacketWriterStart fields suffix).stk port := by
  change thinPacketTapes fields output port=thinPacketTapes fields suffix port
  rw [← thinPacketSetOutput fields suffix output,Function.update_of_ne apart]

private theorem thinPacketReadField (fields : ThinPacketFields) (output : ThinPacketWord) (field : SteinerThinTraceField) :
    thinPacketTapes fields output (thinPacketPort field)=thinPacketArchive (fields field) := by
  cases field <;> rfl

private def thinPacketThen {first middle last : ThinPacketHost.Cfg} {x y : ℕ}
    (before : ThinPacketRun first middle x) (after : ThinPacketRun middle last y) : ThinPacketRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinPacketPiece (fields : ThinPacketFields) : ThinPacketPart → ThinPacketWord :=
  Sum.elim (fun literal => [literal]) (fun field => (fields field).map Sum.inr)

private def thinPacketCost (fields : ThinPacketFields) : ThinPacketPart → ℕ
  | .inl _ => 1
  | .inr field => 2*(fields field).length+2

private theorem thinPacketDispatch (cell : ThinPacketCell) (part : ThinPacketPart)
    (symbol : thinPacketInstructions[cell.val]=part) :
    thinPacketProgram (.write cell.castSucc)=thinPacketWriteCell cell part := by
  simp only [thinPacketProgram,Fin.val_castSucc,dite_eq_left cell.isLt,symbol]

private def thinPacketOne (fields : ThinPacketFields) (out : ThinPacketWord) (cell : ThinPacketCell)
    (part : ThinPacketPart) (symbol : thinPacketInstructions[cell.val]=part) :
    ThinPacketRun (thinPacketCfg (some (.write cell.castSucc)) fields out)
      (thinPacketCfg (some (.write cell.succ)) fields (thinPacketPiece fields part++out)) (thinPacketCost fields part) := by
  cases part with
  | inl literal =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinPacketProgram (.write cell.castSucc)) none (thinPacketTapes fields out))=_
    rw [thinPacketDispatch cell (.inl literal) symbol]
    change some (⟨some (.write cell.succ),none,Function.update (thinPacketTapes fields out) 9 (literal::out)⟩ : ThinPacketHost.Cfg)=_
    rw [thinPacketSetOutput]
    rfl
  | inr field =>
    let copy := thinPacketCopy cell field
    let input := thinPacketArchive (fields field)
    have run := copy.run (host := thinPacketProgram) (thinPacketDispatch cell (.inr field) symbol) rfl input
      (thinPacketTapes fields out) (thinPacketReadField fields out field) rfl
    change ThinPacketRun (thinPacketCfg (some (.write cell.castSucc)) fields out)
      ⟨some (.write cell.succ),none,Function.update (thinPacketTapes fields out) 9 (input.reverse++out)⟩ (2*input.length+2) at run
    rw [thinPacketSetOutput] at run
    simpa only [input,thinPacketArchive,List.map_reverse,List.reverse_reverse,List.length_map,List.length_reverse,
      thinPacketPiece,Sum.elim_inr,thinPacketCost,thinPacketCfg] using run

private def thinPacketDone (fields : ThinPacketFields) (out : ThinPacketWord) (cursor : ThinPacketCursor)
    (atEnd : thinPacketInstructions.length≤cursor.val) :
    ThinPacketRun (thinPacketCfg (some (.write cursor)) fields out) (thinPacketCfg none fields out) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (thinPacketProgram (.write cursor)) none (thinPacketTapes fields out))=_
  rw [thinPacketProgram,dite_eq_right (Nat.not_lt.mpr atEnd)]
  rfl

private def thinPacketWriteRest (fields : ThinPacketFields) (remaining : List ThinPacketPart) (out : ThinPacketWord)
    (cursor : ThinPacketCursor) (pending : thinPacketInstructions.drop cursor.val=remaining) :
    ThinPacketRun (thinPacketCfg (some (.write cursor)) fields out)
      (thinPacketCfg none fields (remaining.reverse.flatMap (thinPacketPiece fields)++out))
      ((remaining.map (thinPacketCost fields)).sum+1) := by
  induction remaining generalizing out cursor with
  | nil =>
    have length := congrArg List.length pending
    rw [List.length_drop,List.length_nil] at length
    exact thinPacketDone fields out cursor (by omega)
  | cons part rest ih =>
    have length := congrArg List.length pending
    rw [List.length_drop,List.length_cons] at length
    let cell : ThinPacketCell := ⟨cursor.val,by omega⟩
    have split := List.drop_eq_getElem_cons cell.isLt
    change (thinPacketInstructions.drop cursor.val)=thinPacketInstructions[cell.val]::thinPacketInstructions.drop cell.succ.val at split
    rw [pending] at split
    have same : cell.castSucc=cursor := Fin.ext rfl
    have first := thinPacketOne fields out cell part (List.cons.inj split).1.symm
    rw [same] at first
    have next := ih (thinPacketPiece fields part++out) cell.succ (List.cons.inj split).2.symm
    have joined := thinPacketThen first next
    simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,List.map_cons,
      List.sum_cons,Nat.add_assoc] using joined

/-- The complete trace packet has two separators from outside the demand alphabet. -/
def steinerUnaryThinPacketWriterAnswer (fields : ThinPacketFields) : ThinPacketWord :=
  (assembleSteinerThinTraceFragment fields steinerThinTracePrefixLayout).map Sum.inr ++ Sum.inl () ::
    ((assembleSteinerThinTraceFragment fields steinerThinTraceSuffixLayout).map Sum.inr ++ [Sum.inl ()])

private theorem thinPacketRender (fields : ThinPacketFields) (parts : List SteinerThinTracePart) :
    (parts.map thinPacketWrapPart).flatMap (thinPacketPiece fields) =
      (assembleSteinerThinTraceFragment fields parts).map Sum.inr := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    have piece : thinPacketPiece fields (thinPacketWrapPart part) =
        (Sum.elim (fun symbol => [symbol]) fields part).map Sum.inr := by
      cases part <;> rfl
    rw [List.map_cons,List.flatMap_cons,ih,piece]
    simp only [assembleSteinerThinTraceFragment,List.flatMap_cons,List.map_append]

private theorem thinPacketRenderLayout (fields : ThinPacketFields) :
    thinPacketLayout.flatMap (thinPacketPiece fields)=steinerUnaryThinPacketWriterAnswer fields := by
  rw [thinPacketLayout,List.flatMap_append,thinPacketRender,List.flatMap_cons,List.flatMap_append,thinPacketRender]
  rfl

private theorem thinPacketClockBound (fields : ThinPacketFields) (parts : List ThinPacketPart) :
    (parts.map (thinPacketCost fields)).sum≤2*(parts.flatMap (thinPacketPiece fields)).length+2*parts.length := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    have one : thinPacketCost fields part≤2*(thinPacketPiece fields part).length+2 := by
      cases part <;> simp [thinPacketPiece,thinPacketCost]
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Linear in the byte length of the written packet, independently of the suffix's length. -/
def steinerUnaryThinPacketWriterFixedCost : ℕ := 2*thinPacketLayout.length+1

/-- Each field is copied through scratch once for every use in the packet layout. -/
def steinerUnaryThinPacketWriterTime (fields : ThinPacketFields) : ℕ :=
  2*(steinerUnaryThinPacketWriterAnswer fields).length+steinerUnaryThinPacketWriterFixedCost

/-- One bounded native run writes both exact fragments and preserves every cached field and suffix. -/
def steinerUnaryThinPacketWriterMachine_run (fields : ThinPacketFields) (suffix : ThinPacketWord) :
    ThinPacketRun (steinerUnaryThinPacketWriterStart fields suffix)
      (steinerUnaryThinPacketWriterHalted fields (steinerUnaryThinPacketWriterAnswer fields++suffix))
      (steinerUnaryThinPacketWriterTime fields) := by
  have run := thinPacketWriteRest fields thinPacketInstructions suffix 0 rfl
  have reverseSum : (thinPacketInstructions.map (thinPacketCost fields)).sum = (thinPacketLayout.map (thinPacketCost fields)).sum := by
    rw [thinPacketInstructions,List.map_reverse,List.sum_reverse]
  have bound := thinPacketClockBound fields thinPacketLayout
  rw [thinPacketRenderLayout] at bound
  have rendered : thinPacketInstructions.reverse.flatMap (thinPacketPiece fields)=steinerUnaryThinPacketWriterAnswer fields := by
    rw [thinPacketInstructions,List.reverse_reverse,thinPacketRenderLayout]
  rw [rendered,reverseSum] at run
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by unfold steinerUnaryThinPacketWriterTime steinerUnaryThinPacketWriterFixedCost; omega)⟩

/-- For an original directed arrival, the written words match the solver's own exact input fragments. -/
theorem steinerUnaryThinPacketWriterAnswer_eq {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let fields := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    let frame := encodeSteinerUnaryThinDemandCellFrame arcs keys ceiling factor samples demand supply
    steinerUnaryThinPacketWriterAnswer fields = frame.1.map Sum.inr ++ Sum.inl () :: (frame.2.map Sum.inr ++ [Sum.inl ()]) := by
  intro fields frame
  have equal := steinerThinTraceLayouts_eq arcs keys ceiling factor samples demand supply
  have samePrefix : assembleSteinerThinTraceFragment fields steinerThinTracePrefixLayout=frame.1 := congrArg Prod.fst equal
  have sameSuffix : assembleSteinerThinTraceFragment fields steinerThinTraceSuffixLayout=frame.2 := congrArg Prod.snd equal
  unfold steinerUnaryThinPacketWriterAnswer
  rw [samePrefix,sameSuffix]

theorem steinerUnaryThinPacketWriterStart_stk (fields : ThinPacketFields) (suffix : ThinPacketWord) :
    (steinerUnaryThinPacketWriterStart fields suffix).stk =
      ![(fields .source).reverse.map Sum.inr,(fields .target).reverse.map Sum.inr,
        (fields .dimension).reverse.map Sum.inr,(fields .supply).reverse.map Sum.inr,
        (fields .arcs).reverse.map Sum.inr,(fields .tableKeys).reverse.map Sum.inr,
        (fields .ceiling).reverse.map Sum.inr,(fields .factor).reverse.map Sum.inr,
        (fields .samples).reverse.map Sum.inr,suffix,[]] := rfl

end OnlineReachabilityPreservers
