import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnarySccLiftConnectorsMachine

/-! Reuse the original dimension when preparing the computed quotient adjacency. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev QuotientFrameArc (n : ℕ) := Fin n × Fin n
private abbrev QuotientFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev QuotientFrameWord := List QuotientFrameSymbol
private def quotientFrameTally : QuotientFrameSymbol := steinerGraphSeedWordSymbol (some true)
private def quotientFrameEnd : QuotientFrameSymbol := steinerGraphSeedWordSymbol none

private instance : DecidableEq QuotientFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype QuotientFrameSymbol := steinerUnarySccLiftConnectorsMachine.Γk₀Fin

private inductive QuotientFrameLabel where
  | copy (quotient : Bool)
  | restore (quotient : Bool)
  | reorder | mark | dimension
  deriving Fintype

private abbrev QuotientFrameRegister := Option QuotientFrameSymbol
private abbrev QuotientFrameCode := StackMachineTag.Program (Fin 6) QuotientFrameSymbol QuotientFrameLabel QuotientFrameRegister

private def quotientFrameCopy (quotient : Bool) : StackWordCopy (Fin 6) QuotientFrameSymbol QuotientFrameLabel QuotientFrameRegister where
  source := if quotient then 1 else 0
  scratch := 4
  destination := if quotient then 5 else 3
  source_scratch := by cases quotient <;> decide
  source_destination := by cases quotient <;> decide
  scratch_destination := by cases quotient <;> decide
  scan := .copy quotient
  restore := .restore quotient
  after := some (if quotient then .reorder else .copy true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def quotientFrameTransfer (header : Bool) : StackPrefixMove (Fin 6) QuotientFrameSymbol QuotientFrameLabel QuotientFrameRegister where
  source := if header then 3 else 5
  destination := 2
  apart := by cases header <;> decide
  delimiter := if header then some quotientFrameEnd else none
  insert := []
  again := if header then .dimension else .reorder
  after := if header then none else some .mark
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def quotientFrameProgram : QuotientFrameLabel → QuotientFrameCode
  | .copy quotient => (quotientFrameCopy quotient).scanCode
  | .restore quotient => (quotientFrameCopy quotient).restorePart.code
  | .reorder => (quotientFrameTransfer false).code
  | .mark => push 2 (fun _ => quotientFrameEnd) (goto fun _ => .dimension)
  | .dimension => (quotientFrameTransfer true).code

/-- The graph archive and quotient adjacency supply the complete quotient graph word. -/
abbrev steinerUnarySccQuotientFrameMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 2
  Γ _ := QuotientFrameSymbol
  Λ := QuotientFrameLabel
  σ := QuotientFrameRegister
  m := quotientFrameProgram
  main := .copy false
  initialState := none

private abbrev QuotientFrameHost := steinerUnarySccQuotientFrameMachine
private abbrev QuotientFrameTapes := Fin 6 → QuotientFrameWord
private structure QuotientFrameFields where
  archive : QuotientFrameWord := []
  quotient : QuotientFrameWord := []
  output : QuotientFrameWord := []
  original : QuotientFrameWord := []
  reversed : QuotientFrameWord := []

private def quotientFrameTapes (f : QuotientFrameFields) : QuotientFrameTapes :=
  ![f.archive,f.quotient,f.output,f.original,[],f.reversed]
private def quotientFrameCfg (label : Option QuotientFrameLabel) (f : QuotientFrameFields) : QuotientFrameHost.Cfg :=
  ⟨label,none,quotientFrameTapes f⟩
private abbrev QuotientFrameRun (first last : QuotientFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime QuotientFrameHost.step first (some last) ticks

/-- The complete reversed original graph and the bare quotient enter separately. -/
def steinerUnarySccQuotientFrameStart (archive quotient : QuotientFrameWord) : QuotientFrameHost.Cfg :=
  quotientFrameCfg (some (.copy false)) {archive,quotient}

/-- Return the complete quotient and the bare original graph, preserving both input words. -/
def steinerUnarySccQuotientFrameHalted (archive quotient output original : QuotientFrameWord) : QuotientFrameHost.Cfg :=
  quotientFrameCfg none {archive,quotient,output,original}

private def quotientFrameThen {first middle last : QuotientFrameHost.Cfg} {x y : ℕ}
    (before : QuotientFrameRun first middle x) (after : QuotientFrameRun middle last y) :
    QuotientFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem quotientFrameSetOutput (f : QuotientFrameFields) (word : QuotientFrameWord) :
    Function.update (quotientFrameTapes f) 2 word=quotientFrameTapes {f with output := word} := by
  funext p
  fin_cases p <;> rfl

private theorem quotientFrameSetOriginal (f : QuotientFrameFields) (word : QuotientFrameWord) :
    Function.update (quotientFrameTapes f) 3 word=quotientFrameTapes {f with original := word} := by
  funext p
  fin_cases p <;> rfl

private theorem quotientFrameSetReversed (f : QuotientFrameFields) (word : QuotientFrameWord) :
    Function.update (quotientFrameTapes f) 5 word=quotientFrameTapes {f with reversed := word} := by
  funext p
  fin_cases p <;> rfl

private def quotientFrameCopies (raw quotient : QuotientFrameWord) :
    QuotientFrameRun (steinerUnarySccQuotientFrameStart raw.reverse quotient)
      (quotientFrameCfg (some .mark) {archive := raw.reverse,quotient,output := quotient,original := raw})
      (2*raw.length+3*quotient.length+5) := by
  let f : QuotientFrameFields := {archive := raw.reverse,quotient}
  let original := {f with original := raw}
  let copied := {original with reversed := quotient.reverse}
  have rev := (quotientFrameCopy false).run (host := quotientFrameProgram) rfl rfl raw.reverse (quotientFrameTapes f) rfl rfl
  change QuotientFrameRun (steinerUnarySccQuotientFrameStart raw.reverse quotient)
    ⟨some (.copy true),none,Function.update (quotientFrameTapes f) 3 (raw.reverse.reverse++[])⟩ (2*raw.reverse.length+2) at rev
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,quotientFrameSetOriginal] at rev
  have copy := (quotientFrameCopy true).run (host := quotientFrameProgram) rfl rfl quotient (quotientFrameTapes original) rfl rfl
  change QuotientFrameRun (quotientFrameCfg (some (.copy true)) original)
    ⟨some .reorder,none,Function.update (quotientFrameTapes original) 5 (quotient.reverse++[])⟩ (2*quotient.length+2) at copy
  simp only [List.append_nil,quotientFrameSetReversed] at copy
  have put := (quotientFrameTransfer false).runAll (host := quotientFrameProgram) rfl quotient.reverse (quotientFrameTapes copied) rfl rfl
  change QuotientFrameRun (quotientFrameCfg (some .reorder) copied)
    ⟨some .mark,none,Function.update
      (Function.update (quotientFrameTapes copied) 2 ([]++quotient.reverse.reverse++[])) 5 []⟩ (quotient.reverse.length+1) at put
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,quotientFrameSetOutput,quotientFrameSetReversed] at put
  have all := quotientFrameThen (quotientFrameThen rev copy) put
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem quotientFrameShape {n : ℕ} (rows : List (QuotientFrameArc n)) :
    steinerUnarySccConnectorGraphWord rows =
      List.replicate n quotientFrameTally++quotientFrameEnd::encodeSteinerUnaryCutRowStream rows := by
  change steinerUnaryOriginalLateGraph rows = _
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
  rfl

private def quotientFrameDimension {n : ℕ} (graph quotient : List (QuotientFrameArc n)) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let output := steinerUnarySccConnectorGraphWord quotient
    let bare := encodeSteinerUnaryCutRowStream graph
    let Q := encodeSteinerUnaryCutRowStream quotient
    QuotientFrameRun (quotientFrameCfg (some .mark) {archive := raw.reverse,quotient := Q,output := Q,original := raw})
      (steinerUnarySccQuotientFrameHalted raw.reverse Q output bare) (n+2) := by
  intro raw output bare Q
  let before : QuotientFrameFields := {archive := raw.reverse,quotient := Q,output := Q,original := raw}
  let marked := {before with output := quotientFrameEnd::Q}
  have mark : QuotientFrameRun (quotientFrameCfg (some .mark) before) (quotientFrameCfg (some .dimension) marked) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨some .dimension,none,Function.update (quotientFrameTapes before) 2 (quotientFrameEnd::Q)⟩ : QuotientFrameHost.Cfg)=_
    rw [quotientFrameSetOutput]
    rfl
  have header := (quotientFrameTransfer true).runUnary (host := quotientFrameProgram) rfl quotientFrameTally n
    (quotientFrameEnd::bare) (quotientFrameTapes marked) (quotientFrameShape graph) rfl rfl
  change QuotientFrameRun (quotientFrameCfg (some .dimension) marked)
    ⟨none,none,Function.update (Function.update (quotientFrameTapes marked) 2
      ([]++(List.replicate n quotientFrameTally).reverse++quotientFrameEnd::Q)) 3 bare⟩ (n+1) at header
  simp only [List.nil_append,List.reverse_replicate,quotientFrameSetOutput,quotientFrameSetOriginal] at header
  have shape : List.replicate n quotientFrameTally++quotientFrameEnd::Q=output := (quotientFrameShape quotient).symm
  rw [shape] at header
  have run := quotientFrameThen mark header
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- The transition bound is linear in the two input words. -/
noncomputable def steinerUnarySccQuotientFrameClock : Polynomial ℕ := Polynomial.C 3*Polynomial.X+Polynomial.C 7

/-- Produce the native quotient bytes at the original dimension, including isolated labels. -/
noncomputable def steinerUnarySccQuotientFrameMachine_run {n : ℕ} (graph quotient : List (QuotientFrameArc n)) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let Q := encodeSteinerUnaryCutRowStream quotient
    let size := raw.length+Q.length
    QuotientFrameRun (steinerUnarySccQuotientFrameStart raw.reverse Q)
      (steinerUnarySccQuotientFrameHalted raw.reverse Q (steinerUnarySccConnectorGraphWord quotient)
        (encodeSteinerUnaryCutRowStream graph)) (steinerUnarySccQuotientFrameClock.eval size) := by
  intro raw Q size
  have copies := quotientFrameCopies raw Q
  have unframe := quotientFrameDimension graph quotient
  have all := quotientFrameThen copies unframe
  have nFits : n≤raw.length := by
    change n≤(steinerUnarySccConnectorGraphWord graph).length
    rw [quotientFrameShape,List.length_append,List.length_replicate]
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 2*raw.length+3*Q.length+5+(n+2)≤_
  simp only [steinerUnarySccQuotientFrameClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,size]
  omega

end OnlineReachabilityPreservers
