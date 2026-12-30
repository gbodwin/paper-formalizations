import OnlineReachabilityPreservers.SteinerUnaryPriorityQueryRowsMachine

/-! Record a chosen directed edge and make its endpoint the next current vertex. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityPathAdvanceSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityPathAdvanceWord := List PriorityPathAdvanceSymbol
private instance : DecidableEq PriorityPathAdvanceSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityPathAdvanceSymbol := steinerUnaryPriorityQueryRowsMachine.Γk₀Fin

private inductive PriorityPathAdvanceLabel where
  | source | copy | restore | selected | next
  deriving DecidableEq

private instance : Fintype PriorityPathAdvanceLabel where
  elems := {.source,.copy,.restore,.selected,.next}
  complete phase := by cases phase <;> decide
private abbrev PriorityPathAdvanceRegister := Option PriorityPathAdvanceSymbol
private abbrev PriorityPathAdvanceProgram := StackMachineTag.Program (Fin 5) PriorityPathAdvanceSymbol
  PriorityPathAdvanceLabel PriorityPathAdvanceRegister

private def priorityPathAdvanceTransfer (source destination : Fin 5) (distinct : source≠destination)
    (again : PriorityPathAdvanceLabel) (after : Option PriorityPathAdvanceLabel) :
    StackPrefixMove (Fin 5) PriorityPathAdvanceSymbol PriorityPathAdvanceLabel PriorityPathAdvanceRegister where
  source
  destination
  apart := distinct
  delimiter := none
  insert := []
  again
  after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priorityPathAdvanceFrom := priorityPathAdvanceTransfer 0 2 (by decide) .source (some .copy)
private def priorityPathAdvanceAppend := priorityPathAdvanceTransfer 1 2 (by decide) .selected (some .next)
private def priorityPathAdvanceNext := priorityPathAdvanceTransfer 4 0 (by decide) .next none

private def priorityPathAdvanceCopy : StackWordCopy (Fin 5) PriorityPathAdvanceSymbol PriorityPathAdvanceLabel
    PriorityPathAdvanceRegister where
  source := 1
  scratch := 3
  destination := 4
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .selected
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priorityPathAdvanceProgram : PriorityPathAdvanceLabel → PriorityPathAdvanceProgram
  | .source => priorityPathAdvanceFrom.code
  | .copy => priorityPathAdvanceCopy.scanCode
  | .restore => priorityPathAdvanceCopy.restorePart.code
  | .selected => priorityPathAdvanceAppend.code
  | .next => priorityPathAdvanceNext.code

/-- Append the chosen edge to the reversed path and update the current vertex. -/
abbrev steinerUnaryPriorityPathAdvanceMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 2
  Γ _ := PriorityPathAdvanceSymbol
  Λ := PriorityPathAdvanceLabel
  σ := PriorityPathAdvanceRegister
  m := priorityPathAdvanceProgram
  main := .source
  initialState := none

private abbrev PriorityPathAdvanceHost := steinerUnaryPriorityPathAdvanceMachine
private abbrev PriorityPathAdvanceTapes := Fin 5 → PriorityPathAdvanceWord
private def priorityPathAdvanceTapes (source selected path saved : PriorityPathAdvanceWord) : PriorityPathAdvanceTapes :=
  ![source,selected,path,[],saved]
private def priorityPathAdvanceCfg (label : Option PriorityPathAdvanceLabel) (source selected path saved : PriorityPathAdvanceWord) :
    PriorityPathAdvanceHost.Cfg := ⟨label,none,priorityPathAdvanceTapes source selected path saved⟩
private abbrev PriorityPathAdvanceRun (first last : PriorityPathAdvanceHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityPathAdvanceHost.step first (some last) ticks

/-- The old key, new key and reversed path begin on tapes zero through two. -/
def steinerUnaryPriorityPathAdvanceStart (source selected path : PriorityPathAdvanceWord) :
    PriorityPathAdvanceHost.Cfg :=
  priorityPathAdvanceCfg (some .source) source selected path []

/-- The new key and expanded reversed path remain on tapes zero and two. -/
def steinerUnaryPriorityPathAdvanceHalted (next path : PriorityPathAdvanceWord) : PriorityPathAdvanceHost.Cfg :=
  priorityPathAdvanceCfg none next [] path []

private def priorityPathAdvanceThen {first middle last : PriorityPathAdvanceHost.Cfg} {x y : ℕ}
    (before : PriorityPathAdvanceRun first middle x) (after : PriorityPathAdvanceRun middle last y) :
    PriorityPathAdvanceRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityPathAdvancePutSource (u v path saved word : PriorityPathAdvanceWord) :
    Function.update (priorityPathAdvanceTapes u v path saved) 0 word=priorityPathAdvanceTapes word v path saved := by
  funext i
  fin_cases i <;> rfl
private theorem priorityPathAdvancePutSelected (u v path saved word : PriorityPathAdvanceWord) :
    Function.update (priorityPathAdvanceTapes u v path saved) 1 word=priorityPathAdvanceTapes u word path saved := by
  funext i
  fin_cases i <;> rfl
private theorem priorityPathAdvancePutPath (u v path saved word : PriorityPathAdvanceWord) :
    Function.update (priorityPathAdvanceTapes u v path saved) 2 word=priorityPathAdvanceTapes u v word saved := by
  funext i
  fin_cases i <;> rfl
private theorem priorityPathAdvancePutSaved (u v path saved word : PriorityPathAdvanceWord) :
    Function.update (priorityPathAdvanceTapes u v path saved) 4 word=priorityPathAdvanceTapes u v path word := by
  funext i
  fin_cases i <;> rfl

/-- Each appended pair takes linear time in the two key words. -/
noncomputable def steinerUnaryPriorityPathAdvanceClock : Polynomial ℕ :=
  Polynomial.C 4*Polynomial.X+Polynomial.C 5

/-- Append two keys as one reversed pair and make the second key current. -/
noncomputable def steinerUnaryPriorityPathAdvanceMachine_run_words (source selected path : PriorityPathAdvanceWord) :
    PriorityPathAdvanceRun (steinerUnaryPriorityPathAdvanceStart source selected path)
      (steinerUnaryPriorityPathAdvanceHalted selected ((source++selected).reverse++path))
      (steinerUnaryPriorityPathAdvanceClock.eval (source.length+selected.length)) := by
  let withSource := source.reverse++path
  let saved := selected.reverse
  let expanded := selected.reverse++withSource
  have first := priorityPathAdvanceFrom.runAll (host := priorityPathAdvanceProgram) rfl source
    (priorityPathAdvanceTapes source selected path []) rfl rfl
  change PriorityPathAdvanceRun (steinerUnaryPriorityPathAdvanceStart source selected path)
    ⟨some .copy,none,Function.update
      (Function.update (priorityPathAdvanceTapes source selected path []) 2 ([]++withSource)) 0 []⟩
    (source.length+1) at first
  simp only [List.nil_append,priorityPathAdvancePutPath,priorityPathAdvancePutSource] at first
  have copied := priorityPathAdvanceCopy.run (host := priorityPathAdvanceProgram) rfl rfl selected
    (priorityPathAdvanceTapes [] selected withSource []) rfl rfl
  change PriorityPathAdvanceRun (priorityPathAdvanceCfg (some .copy) [] selected withSource [])
    ⟨some .selected,none,Function.update (priorityPathAdvanceTapes [] selected withSource []) 4 (saved++[])⟩
    (2*selected.length+2) at copied
  simp only [List.append_nil,priorityPathAdvancePutSaved] at copied
  have append := priorityPathAdvanceAppend.runAll (host := priorityPathAdvanceProgram) rfl selected
    (priorityPathAdvanceTapes [] selected withSource saved) rfl rfl
  change PriorityPathAdvanceRun (priorityPathAdvanceCfg (some .selected) [] selected withSource saved)
    ⟨some .next,none,Function.update
      (Function.update (priorityPathAdvanceTapes [] selected withSource saved) 2 ([]++expanded)) 1 []⟩
    (selected.length+1) at append
  simp only [List.nil_append,priorityPathAdvancePutPath,priorityPathAdvancePutSelected] at append
  have next := priorityPathAdvanceNext.runAll (host := priorityPathAdvanceProgram) rfl saved
    (priorityPathAdvanceTapes [] [] expanded saved) rfl rfl
  change PriorityPathAdvanceRun (priorityPathAdvanceCfg (some .next) [] [] expanded saved)
    ⟨none,none,Function.update
      (Function.update (priorityPathAdvanceTapes [] [] expanded saved) 0 ([]++saved.reverse++[])) 4 []⟩
    (saved.length+1) at next
  simp only [List.nil_append,List.append_nil,saved,List.reverse_reverse,List.length_reverse,priorityPathAdvancePutSource,
    priorityPathAdvancePutSaved] at next
  have all := priorityPathAdvanceThen (priorityPathAdvanceThen (priorityPathAdvanceThen first copied) append) next
  have pathShape : (source++selected).reverse++path = expanded := by
    simp only [expanded,withSource,List.reverse_append,List.append_assoc]
  rw [pathShape]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryPriorityPathAdvanceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- For typed vertices, the emitted reversed pair is exactly the directed arc row. -/
noncomputable def steinerUnaryPriorityPathAdvanceMachine_run {n : ℕ} (source selected : Fin n) (path : PriorityPathAdvanceWord) :
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let v := encodeSteinerUnaryPriorityQueryKey selected.val
    let row := encodeSteinerUnaryCutRowStream [(source,selected)]
    PriorityPathAdvanceRun (steinerUnaryPriorityPathAdvanceStart u v path)
      (steinerUnaryPriorityPathAdvanceHalted v (row.reverse++path))
      (steinerUnaryPriorityPathAdvanceClock.eval (u.length+v.length)) := by
  intro u v row
  have shape : row=u++v := by
    simp only [row,u,v,encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,
      encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] from rfl,List.map_append,List.map_replicate,
      List.append_assoc,List.cons_append,List.nil_append,encodeSteinerUnaryPriorityQueryKey]
    rfl
  rw [shape]
  exact steinerUnaryPriorityPathAdvanceMachine_run_words u v path

end OnlineReachabilityPreservers
