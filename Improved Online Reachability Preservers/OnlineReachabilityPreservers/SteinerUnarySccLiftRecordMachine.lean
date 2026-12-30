import OnlineReachabilityPreservers.SteinerUnarySccLiftArchiveMachine

/-! Read a chronological crossing record into separate original and projected arcs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftRecordArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftRecord (n : ℕ) := SccLiftRecordArc n × SccLiftRecordArc n
private abbrev SccLiftRecordSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftRecordWord := List SccLiftRecordSymbol
private def sccLiftRecordTally : SccLiftRecordSymbol := steinerGraphSeedWordSymbol (some true)
private def sccLiftRecordEnd : SccLiftRecordSymbol := steinerGraphSeedWordSymbol none
private def sccLiftRecordKey (rank : ℕ) : SccLiftRecordWord :=
  List.replicate rank sccLiftRecordTally++[sccLiftRecordEnd]

/-- The first complete crossing record precedes the unopened part of the stream. -/
def encodeSteinerUnarySccLiftRecord {n : ℕ} (row : SccLiftRecord n) (suffix : SccLiftRecordWord) : SccLiftRecordWord :=
  encodeSteinerUnarySccProjectionRecords [row]++suffix

/-- Expose one chronological record while retaining the whole following stream. -/
theorem steinerUnarySccLiftRecord_stream_cons {n : ℕ} (row : SccLiftRecord n) (rows : List (SccLiftRecord n))
    (suffix : SccLiftRecordWord) :
    encodeSteinerUnarySccCrossingStream (row::rows) suffix =
      encodeSteinerUnarySccLiftRecord row (encodeSteinerUnarySccCrossingStream rows suffix) := by
  simp only [encodeSteinerUnarySccCrossingStream,encodeSteinerUnarySccLiftRecord,
    encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

private theorem sccLiftRecordArcShape {n : ℕ} (arc : SccLiftRecordArc n) :
    encodeSteinerUnaryCutRowStream [arc] = sccLiftRecordKey arc.1.val++sccLiftRecordKey arc.2.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,List.map_nil,
    sccLiftRecordKey,sccLiftRecordTally,sccLiftRecordEnd,List.append_assoc,List.cons_append,List.nil_append]

private theorem sccLiftRecordInputShape {n : ℕ} (row : SccLiftRecord n) (suffix : SccLiftRecordWord) :
    encodeSteinerUnarySccLiftRecord row suffix =
      sccLiftRecordKey row.1.1.val++(sccLiftRecordKey row.1.2.val++
        (sccLiftRecordKey row.2.1.val++(sccLiftRecordKey row.2.2.val++suffix))) := by
  simp only [encodeSteinerUnarySccLiftRecord,encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,sccLiftRecordArcShape,List.append_assoc]

private instance : DecidableEq SccLiftRecordSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftRecordSymbol := steinerUnarySccLiftArchiveMachine.Γk₀Fin

private inductive SccLiftRecordLabel where
  | field (projected target : Bool)
  deriving Fintype

private abbrev SccLiftRecordRegister := Option SccLiftRecordSymbol
private abbrev SccLiftRecordCode :=
  StackMachineTag.Program (Fin 3) SccLiftRecordSymbol SccLiftRecordLabel SccLiftRecordRegister

private def sccLiftRecordAfter (projected target : Bool) : Option SccLiftRecordLabel :=
  if target then
    if projected then none else some (.field true false)
  else some (.field projected true)

private def sccLiftRecordPart (projected target : Bool) :
    StackPrefixMove (Fin 3) SccLiftRecordSymbol SccLiftRecordLabel SccLiftRecordRegister where
  source := 0
  destination := if projected then 2 else 1
  apart := by cases projected <;> decide
  delimiter := some sccLiftRecordEnd
  insert := [sccLiftRecordEnd]
  again := .field projected target
  after := sccLiftRecordAfter projected target
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccLiftRecordProgram : SccLiftRecordLabel → SccLiftRecordCode
  | .field projected target => (sccLiftRecordPart projected target).code

/-- Read four complete unary fields and archive the two rows separately in reverse. -/
abbrev steinerUnarySccLiftRecordMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := SccLiftRecordSymbol
  Λ := SccLiftRecordLabel
  σ := SccLiftRecordRegister
  main := .field false false
  initialState := none
  m := sccLiftRecordProgram

private abbrev SccLiftRecordHost := steinerUnarySccLiftRecordMachine
private abbrev SccLiftRecordTapes := Fin 3 → SccLiftRecordWord
private def sccLiftRecordTapes (input original projected : SccLiftRecordWord) : SccLiftRecordTapes :=
  ![input,original,projected]
private def sccLiftRecordCfg (label : Option SccLiftRecordLabel) (input original projected : SccLiftRecordWord) :
    SccLiftRecordHost.Cfg :=
  ⟨label,none,sccLiftRecordTapes input original projected⟩
private abbrev SccLiftRecordRun (first last : SccLiftRecordHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftRecordHost.step first (some last) ticks

/-- Tape zero retains the continuation. Tapes one and two hold the respective complete reversed rows. -/
def steinerUnarySccLiftRecordHalted {n : ℕ} (row : SccLiftRecord n) (suffix : SccLiftRecordWord) :
    steinerUnarySccLiftRecordMachine.Cfg :=
  sccLiftRecordCfg none suffix (encodeSteinerUnaryCutRowStream [row.1]).reverse
    (encodeSteinerUnaryCutRowStream [row.2]).reverse

private theorem sccLiftRecordSave (projected : Bool) (input tail original projection word : SccLiftRecordWord) :
    Function.update (Function.update (sccLiftRecordTapes input original projection)
      (if projected then 2 else 1) word) 0 tail =
      sccLiftRecordTapes tail (if projected then original else word) (if projected then word else projection) := by
  funext i
  cases projected <;> fin_cases i <;> rfl

private def sccLiftRecordCapture (projected target : Bool) (rank : ℕ) (suffix original projection : SccLiftRecordWord) :
    let updated := (sccLiftRecordKey rank).reverse++(if projected then projection else original)
    SccLiftRecordRun (sccLiftRecordCfg (some (.field projected target)) (sccLiftRecordKey rank++suffix) original projection)
      (sccLiftRecordCfg (sccLiftRecordAfter projected target) suffix (if projected then original else updated)
        (if projected then updated else projection)) (rank+1) := by
  intro updated
  let input := sccLiftRecordKey rank++suffix
  let tapes := sccLiftRecordTapes input original projection
  let part := sccLiftRecordPart projected target
  have source : tapes part.source = List.replicate rank sccLiftRecordTally++sccLiftRecordEnd::suffix := by
    change (List.replicate rank sccLiftRecordTally++[sccLiftRecordEnd])++suffix = _
    simp only [List.append_assoc,List.singleton_append]
  have destination : tapes part.destination = if projected then projection else original := by
    cases projected <;> rfl
  have run := part.runUnary (host := sccLiftRecordProgram) rfl sccLiftRecordTally rank
    (sccLiftRecordEnd::suffix) tapes source rfl rfl
  have saved :
      part.afterTapes (List.replicate rank sccLiftRecordTally) (sccLiftRecordEnd::suffix) tapes =
        sccLiftRecordTapes suffix (if projected then original else updated) (if projected then updated else projection) := by
    simp only [StackPrefixMove.afterTapes,destination,List.tail_cons]
    change Function.update (Function.update (sccLiftRecordTapes input original projection)
      (if projected then 2 else 1)
      ([sccLiftRecordEnd]++(List.replicate rank sccLiftRecordTally).reverse++
        (if projected then projection else original))) 0 suffix = _
    rw [sccLiftRecordSave]
    simp only [updated,sccLiftRecordKey,List.reverse_append,List.reverse_singleton,List.append_assoc]
  rw [saved] at run
  exact run

private def sccLiftRecordThen {first middle last : SccLiftRecordHost.Cfg} {x y : ℕ}
    (before : SccLiftRecordRun first middle x) (after : SccLiftRecordRun middle last y) : SccLiftRecordRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- One transition per unary symbol, including the four field boundaries. -/
noncomputable def steinerUnarySccLiftRecordClock : Polynomial ℕ := Polynomial.X

/-- Consume exactly one record, preserving its two arcs and the unopened stream. -/
noncomputable def steinerUnarySccLiftRecordMachine_run {n : ℕ} (row : SccLiftRecord n) (suffix : SccLiftRecordWord) :
    let input := encodeSteinerUnarySccLiftRecord row suffix
    let size := (encodeSteinerUnarySccLiftRecord row []).length
    SccLiftRecordRun (initList steinerUnarySccLiftRecordMachine input)
      (steinerUnarySccLiftRecordHalted row suffix) (steinerUnarySccLiftRecordClock.eval size) := by
  intro input size
  let a := row.1.1.val
  let b := row.1.2.val
  let c := row.2.1.val
  let d := row.2.2.val
  let first := sccLiftRecordKey a++(sccLiftRecordKey b++(sccLiftRecordKey c++(sccLiftRecordKey d++suffix)))
  let original := (sccLiftRecordKey b).reverse++(sccLiftRecordKey a).reverse
  let projection := (sccLiftRecordKey d).reverse++(sccLiftRecordKey c).reverse
  have readA := sccLiftRecordCapture false false a (sccLiftRecordKey b++(sccLiftRecordKey c++(sccLiftRecordKey d++suffix))) [] []
  have readB := sccLiftRecordCapture false true b (sccLiftRecordKey c++(sccLiftRecordKey d++suffix)) (sccLiftRecordKey a).reverse []
  have readC := sccLiftRecordCapture true false c (sccLiftRecordKey d++suffix) original []
  have readD := sccLiftRecordCapture true true d suffix original (sccLiftRecordKey c).reverse
  simp only [Bool.false_eq_true,ite_false,ite_true,List.append_nil] at readA readB readC readD
  have run := sccLiftRecordThen (sccLiftRecordThen readA readB) (sccLiftRecordThen readC readD)
  have start : initList SccLiftRecordHost input = sccLiftRecordCfg (some (.field false false)) first [] [] := by
    have inputEq : input = first := sccLiftRecordInputShape row suffix
    rw [← inputEq]
    apply congrArg (fun tapes : SccLiftRecordTapes =>
      (⟨some (.field false false),none,tapes⟩ : SccLiftRecordHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have last : sccLiftRecordCfg none suffix original projection = steinerUnarySccLiftRecordHalted row suffix := by
    rw [steinerUnarySccLiftRecordHalted,sccLiftRecordArcShape,sccLiftRecordArcShape,List.reverse_append,List.reverse_append]
  change SccLiftRecordRun (sccLiftRecordCfg (some (.field false false)) first [] [])
    (sccLiftRecordCfg none suffix original projection) _ at run
  rw [last] at run
  rw [start]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [size,sccLiftRecordInputShape,sccLiftRecordKey,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,a,b,c,d,steinerUnarySccLiftRecordClock,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
