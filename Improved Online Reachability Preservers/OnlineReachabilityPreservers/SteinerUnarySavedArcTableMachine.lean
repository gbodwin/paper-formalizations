import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryArcTableMachine
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine

/-! Query a saved directed adjacency without consuming the original adjacency word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SavedArcTableSymbol := SteinerGraphSeedStartSymbol
private abbrev SavedArcTableWord := List SavedArcTableSymbol
private abbrev SavedArcTableArc (n : ℕ) := Fin n × Fin n
private abbrev SavedArcTableChild := steinerUnaryArcTableMachine
private def savedArcTableDivider : SavedArcTableSymbol := steinerGraphSeedWordSymbol (some false)

private instance : DecidableEq SavedArcTableSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SavedArcTableSymbol := steinerUnaryCutRowsMachine.Γk₀Fin
private instance : Fintype SavedArcTableChild.Λ := SavedArcTableChild.ΛFin
private instance : Fintype SavedArcTableChild.σ := SavedArcTableChild.σFin

private inductive SavedArcTableLabel where
  | copy | restore | mark | loadGraph
  | table (state : SavedArcTableChild.Λ)
  | finish
  deriving Fintype

private abbrev SavedArcTableRegister := Option SavedArcTableSymbol × SavedArcTableChild.σ
private abbrev SavedArcTableCode := StackMachineTag.Program (Fin 11) SavedArcTableSymbol
  SavedArcTableLabel SavedArcTableRegister
private def savedArcTableInitial : SavedArcTableRegister := (none,SavedArcTableChild.initialState)
private def savedArcTableRecord (seen : Option SavedArcTableSymbol) : SavedArcTableRegister :=
  (seen,SavedArcTableChild.initialState)

private def savedArcTableCopy : StackWordCopy (Fin 11) SavedArcTableSymbol SavedArcTableLabel SavedArcTableRegister where
  source := 8
  scratch := 9
  destination := 10
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .mark
  initial := savedArcTableInitial
  record := savedArcTableRecord
  read := Prod.fst
  read_record _ := rfl

private def savedArcTableLoad : StackPrefixMove (Fin 11) SavedArcTableSymbol SavedArcTableLabel SavedArcTableRegister where
  source := 10
  destination := 4
  apart := by decide
  delimiter := none
  insert := []
  again := .loadGraph
  after := some (.table SavedArcTableChild.main)
  initial := savedArcTableInitial
  record := savedArcTableRecord
  read := Prod.fst
  read_record _ := rfl

private def savedArcTableSlots : Fin 8 ↪ Fin 11 where
  toFun slot := ⟨slot.val,slot.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) same)

private def savedArcTableTag : StackMachineTag (Option Bool) SavedArcTableSymbol
    SavedArcTableChild.Λ SavedArcTableLabel SavedArcTableChild.σ SavedArcTableRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr symbol)) => some symbol
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def savedArcTableProgram : SavedArcTableLabel → SavedArcTableCode
  | .copy => savedArcTableCopy.scanCode
  | .restore => savedArcTableCopy.restorePart.code
  | .mark => push 4 (fun _ => savedArcTableDivider) (goto fun _ => .loadGraph)
  | .loadGraph => savedArcTableLoad.code
  | .table state => StackIndexEmbedding.statement savedArcTableSlots <|
      savedArcTableTag.returningStatement .finish (SavedArcTableChild.m state)
  | .finish => halt

/-- Keep the adjacency on tape eight and replace the query rows on tape four by their membership flags. -/
abbrev steinerUnarySavedArcTableMachine : FinTM2 where
  K := Fin 11
  k₀ := 4
  k₁ := 4
  Γ _ := SavedArcTableSymbol
  Λ := SavedArcTableLabel
  σ := SavedArcTableRegister
  m := savedArcTableProgram
  main := .copy
  initialState := savedArcTableInitial

private abbrev SavedArcTableHost := steinerUnarySavedArcTableMachine
private abbrev SavedArcTableTapes := Fin 11 → SavedArcTableWord
private def savedArcTableTapes (saved work reversed : SavedArcTableWord) : SavedArcTableTapes :=
  fun p => if p=4 then work else if p=8 then saved else if p=10 then reversed else []
private def savedArcTableCfg (label : Option SavedArcTableLabel) (saved work reversed : SavedArcTableWord) :
    SavedArcTableHost.Cfg := ⟨label,savedArcTableInitial,savedArcTableTapes saved work reversed⟩
private abbrev SavedArcTableRun (first last : SavedArcTableHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SavedArcTableHost.step first (some last) ticks

/-- Supply the two bare unary row streams on separate tapes. -/
def steinerUnarySavedArcTableStart (saved queries : SavedArcTableWord) : SavedArcTableHost.Cfg :=
  savedArcTableCfg (some .copy) saved queries []

/-- Return the saved adjacency and the ordered tagged membership table. -/
def steinerUnarySavedArcTableHalted (saved answer : SavedArcTableWord) : SavedArcTableHost.Cfg :=
  savedArcTableCfg none saved answer []

private def savedArcTableOne {first last : SavedArcTableHost.Cfg} (step : SavedArcTableHost.step first=some last) :
    SavedArcTableRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def savedArcTableThen {first middle last : SavedArcTableHost.Cfg} {x y : ℕ}
    (before : SavedArcTableRun first middle x) (after : SavedArcTableRun middle last y) :
    SavedArcTableRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem savedArcTableSetWork (saved work reversed word : SavedArcTableWord) :
    Function.update (savedArcTableTapes saved work reversed) 4 word = savedArcTableTapes saved word reversed := by
  funext p
  by_cases same : p=4
  · subst p
    rfl
  · simp [savedArcTableTapes,same]

private theorem savedArcTableSetCopy (saved work reversed word : SavedArcTableWord) :
    Function.update (savedArcTableTapes saved work reversed) 10 word = savedArcTableTapes saved work word := by
  funext p
  by_cases same : p=10
  · subst p
    rfl
  · simp [savedArcTableTapes,same]

private def savedArcTablePrepare (saved queries : SavedArcTableWord) :
    SavedArcTableRun (steinerUnarySavedArcTableStart saved queries)
      (savedArcTableCfg (some (.table SavedArcTableChild.main)) saved (saved++savedArcTableDivider::queries) [])
      (3*saved.length+4) := by
  have copied := savedArcTableCopy.run (host := savedArcTableProgram) rfl rfl saved
    (savedArcTableTapes saved queries []) rfl rfl
  change SavedArcTableRun (steinerUnarySavedArcTableStart saved queries)
    ⟨some .mark,savedArcTableInitial,Function.update (savedArcTableTapes saved queries []) 10 (saved.reverse++[])⟩
    (2*saved.length+2) at copied
  simp only [List.append_nil,savedArcTableSetCopy] at copied
  have mark : SavedArcTableRun (savedArcTableCfg (some .mark) saved queries saved.reverse)
      (savedArcTableCfg (some .loadGraph) saved (savedArcTableDivider::queries) saved.reverse) 1 := by
    apply savedArcTableOne
    change some (⟨some .loadGraph,savedArcTableInitial,Function.update
      (savedArcTableTapes saved queries saved.reverse) 4 (savedArcTableDivider::queries)⟩ : SavedArcTableHost.Cfg) = _
    rw [savedArcTableSetWork]
    rfl
  have loadGraph := savedArcTableLoad.runAll (host := savedArcTableProgram) rfl saved.reverse
    (savedArcTableTapes saved (savedArcTableDivider::queries) saved.reverse) rfl rfl
  change SavedArcTableRun (savedArcTableCfg (some .loadGraph) saved (savedArcTableDivider::queries) saved.reverse)
    ⟨some (.table SavedArcTableChild.main),savedArcTableInitial,Function.update
      (Function.update (savedArcTableTapes saved (savedArcTableDivider::queries) saved.reverse) 4
        ([]++saved.reverse.reverse++savedArcTableDivider::queries)) 10 []⟩ (saved.reverse.length+1) at loadGraph
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,savedArcTableSetWork,savedArcTableSetCopy] at loadGraph
  have all := savedArcTableThen (savedArcTableThen copied mark) loadGraph
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem savedArcTableChildTapes (saved work : SavedArcTableWord) (t : Fin 8 → List (Option Bool))
    (active : ∀ i, (t i).map steinerGraphSeedWordSymbol = savedArcTableTapes saved work [] (savedArcTableSlots i)) :
    StackIndexEmbedding.tapesAt savedArcTableSlots (fun i => (t i).map steinerGraphSeedWordSymbol) (savedArcTableTapes saved [] []) =
      savedArcTableTapes saved work [] := by
  funext port
  by_cases low : port.val<8
  · let i : Fin 8 := ⟨port.val,low⟩
    have same : savedArcTableSlots i=port := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,active]
  · have outside (i : Fin 8) : savedArcTableSlots i≠port := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [savedArcTableTapes,show port ≠ 4 from (outside 4).symm,ite_false]

private noncomputable def savedArcTableRunChild {input answer : List (Option Bool)} {ticks : ℕ}
    (run : TM2OutputsInTime SavedArcTableChild input (some answer) ticks) (saved : SavedArcTableWord) :
    SavedArcTableRun (savedArcTableCfg (some (.table SavedArcTableChild.main)) saved (input.map steinerGraphSeedWordSymbol) [])
      (savedArcTableCfg (some .finish) saved (answer.map steinerGraphSeedWordSymbol) []) ticks := by
  let first := initList SavedArcTableChild input
  let last := haltList SavedArcTableChild answer
  let extra := savedArcTableTapes saved [] []
  let mount := StackIndexEmbedding.mountedReturn savedArcTableSlots savedArcTableTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run savedArcTableSlots savedArcTableTag .finish extra
    (base := SavedArcTableChild.m) (host := savedArcTableProgram) (fun _ => rfl) run
  have entered : mount first = savedArcTableCfg (some (.table SavedArcTableChild.main)) saved (input.map steinerGraphSeedWordSymbol) [] := by
    apply congrArg (fun t : SavedArcTableTapes =>
      (⟨some (.table SavedArcTableChild.main),savedArcTableInitial,t⟩ : SavedArcTableHost.Cfg))
    apply savedArcTableChildTapes saved _ first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = savedArcTableCfg (some .finish) saved (answer.map steinerGraphSeedWordSymbol) [] := by
    apply congrArg (fun t : SavedArcTableTapes => (⟨some .finish,savedArcTableInitial,t⟩ : SavedArcTableHost.Cfg))
    apply savedArcTableChildTapes saved _ last.stk
    intro i
    fin_cases i <;> rfl
  change SavedArcTableRun (mount first) (mount last) ticks at native
  rw [entered,returned] at native
  exact native

/-- Bound one saved adjacency copy and the resulting exact batched membership search. -/
noncomputable def steinerUnarySavedArcTableClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryArcTableMachine_polytime.time.comp (X+Polynomial.C 1)+Polynomial.C 3*X+Polynomial.C 5

/-- The exact tagged flags for every query are returned with the complete adjacency unchanged. -/
noncomputable def steinerUnarySavedArcTableMachine_run {n : ℕ} (arcs queries : List (SavedArcTableArc n)) :
    let saved := encodeSteinerUnaryCutRowStream arcs
    let queue := encodeSteinerUnaryCutRowStream queries
    let answer := (queries.map fun arc => some (decide (arc ∈ arcs.toFinset))).map steinerGraphSeedWordSymbol
    SavedArcTableRun (steinerUnarySavedArcTableStart saved queue) (steinerUnarySavedArcTableHalted saved answer)
      (steinerUnarySavedArcTableClock.eval (saved.length+queue.length)) := by
  intro saved queue answer
  let req : SteinerUnaryArcTable := (arcs.map steinerUnaryArcValues,queries.map steinerUnaryArcValues)
  let code := encodeSteinerUnaryArcTable req
  have shape : code.map steinerGraphSeedWordSymbol = saved++savedArcTableDivider::queue := by
    simp only [code,req,encodeSteinerUnaryArcTable,List.map_append,List.map_cons,saved,queue,encodeSteinerUnaryCutRowStream,
      savedArcTableDivider]
  have length : code.length=saved.length+queue.length+1 := by
    have same := congrArg List.length shape
    simp only [List.length_map,List.length_append,List.length_cons] at same
    omega
  have prep := savedArcTablePrepare saved queue
  have table := savedArcTableRunChild (steinerUnaryArcTableMachine_finset arcs queries) saved
  change SavedArcTableRun (savedArcTableCfg (some (.table SavedArcTableChild.main)) saved (code.map steinerGraphSeedWordSymbol) [])
    (savedArcTableCfg (some .finish) saved answer []) (5*code.length^2+14*code.length+4) at table
  rw [shape] at table
  have halt : SavedArcTableRun (savedArcTableCfg (some .finish) saved answer [])
      (steinerUnarySavedArcTableHalted saved answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := savedArcTableThen (savedArcTableThen prep table) halt
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 3*saved.length+4+(5*code.length^2+14*code.length+4)+1 ≤ _
  simp only [steinerUnarySavedArcTableClock,steinerUnaryArcTableMachine_polytime,Polynomial.eval_add,
    Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,length]
  omega

end OnlineReachabilityPreservers
