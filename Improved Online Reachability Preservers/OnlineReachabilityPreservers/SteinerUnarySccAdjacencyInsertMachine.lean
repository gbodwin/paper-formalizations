import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnarySccProjectedArcsMachine

/-! Insert a new projected edge into the native adjacency list if it is absent. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccAdjacencySymbol := SteinerGraphSeedStartSymbol
private abbrev SccAdjacencyWord := List SccAdjacencySymbol
private abbrev SccAdjacencyQuery := steinerUnaryArcQueryMachine
private def sccAdjacencyDivider : SccAdjacencySymbol := steinerGraphSeedEarlyDivider

/-- The candidate and current directed adjacency list each end at a separate boundary. -/
def encodeSteinerUnarySccAdjacencyInsert {n : ℕ} (edge : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (suffix : SccAdjacencyWord) : SccAdjacencyWord :=
  encodeSteinerUnaryCutRowStream [edge]++sccAdjacencyDivider::
    (encodeSteinerUnaryCutRowStream seen++sccAdjacencyDivider::suffix)

/-- An existing edge keeps the list intact. A new directed edge goes at the head. -/
def steinerUnarySccAdjacencyInsertRows {n : ℕ} (edge : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  if edge ∈ seen then seen else edge::seen

/-- The native update is the same insertion used by the source condensation pass. -/
theorem steinerUnarySccAdjacencyInsertRows_source {n : ℕ}
    (edge : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    steinerUnarySccAdjacencyInsertRows edge seen = (insertListWithChecks [edge] seen).1 := by
  have test := (anyWithChecks_spec (fun row => decide (edge=row)) seen).1
  have agrees : (anyWithChecks (fun row => decide (edge=row)) seen).1 = decide (edge ∈ seen) := by
    rw [test]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨row,inside,same⟩ => same.symm ▸ inside,fun inside => ⟨edge,inside,rfl⟩⟩
  change (if edge ∈ seen then seen else edge::seen) =
    if (anyWithChecks (fun row => decide (edge=row)) seen).1 then seen else edge::seen
  simp only [agrees,decide_eq_true_eq]

private instance : DecidableEq SccAdjacencySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccAdjacencySymbol := steinerUnarySccProjectedArcsMachine.Γk₀Fin
private instance : Fintype SccAdjacencyQuery.Λ := SccAdjacencyQuery.ΛFin
private instance : Fintype SccAdjacencyQuery.σ := SccAdjacencyQuery.σFin

private inductive SccAdjacencyInsertLabel where
  | readArc | readSeen
  | copy (candidate restoring : Bool)
  | query (state : SccAdjacencyQuery.Λ)
  | choose
  | placeSeen (present : Bool)
  | placeArc | eraseArc
  deriving Fintype

private abbrev SccAdjacencyInsertRegister := Option SccAdjacencySymbol × SccAdjacencyQuery.σ
private abbrev SccAdjacencyInsertCode :=
  StackMachineTag.Program (Fin 8) SccAdjacencySymbol SccAdjacencyInsertLabel SccAdjacencyInsertRegister

private def sccAdjacencyInsertInitial : SccAdjacencyInsertRegister := (none,SccAdjacencyQuery.initialState)
private def sccAdjacencyInsertRecord (symbol : Option SccAdjacencySymbol) : SccAdjacencyInsertRegister :=
  (symbol,SccAdjacencyQuery.initialState)
private def sccAdjacencyInsertNext (label : SccAdjacencyInsertLabel) : SccAdjacencyInsertCode :=
  load (fun _ => sccAdjacencyInsertInitial) (goto fun _ => label)

private def sccAdjacencyInsertSlots : Fin 4 ↪ Fin 8 where
  toFun := ![1,2,3,6]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def sccAdjacencyInsertTag : StackMachineTag (Option Bool) SccAdjacencySymbol
    SccAdjacencyQuery.Λ SccAdjacencyInsertLabel SccAdjacencyQuery.σ SccAdjacencyInsertRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr symbol)) => some symbol
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccAdjacencyInsertMove (source destination : Fin 8) (apart : source ≠ destination)
    (delimiter : Option SccAdjacencySymbol) (again : SccAdjacencyInsertLabel)
    (after : Option SccAdjacencyInsertLabel) :
    StackPrefixMove (Fin 8) SccAdjacencySymbol SccAdjacencyInsertLabel SccAdjacencyInsertRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := again
  after := after
  initial := sccAdjacencyInsertInitial
  record := sccAdjacencyInsertRecord
  read := Prod.fst
  read_record _ := rfl

private def sccAdjacencyInsertRead (candidate : Bool) :
    StackPrefixMove (Fin 8) SccAdjacencySymbol SccAdjacencyInsertLabel SccAdjacencyInsertRegister :=
  if candidate then sccAdjacencyInsertMove 0 4 (by decide) (some sccAdjacencyDivider) .readArc (some .readSeen)
  else sccAdjacencyInsertMove 0 5 (by decide) (some sccAdjacencyDivider) .readSeen (some (.copy false false))

private def sccAdjacencyInsertCopy (candidate : Bool) :
    StackWordCopy (Fin 8) SccAdjacencySymbol SccAdjacencyInsertLabel SccAdjacencyInsertRegister where
  source := if candidate then 4 else 5
  scratch := 6
  destination := 1
  source_scratch := by cases candidate <;> decide
  source_destination := by cases candidate <;> decide
  scratch_destination := by decide
  scan := .copy candidate false
  restore := .copy candidate true
  after := some (if candidate then .query SccAdjacencyQuery.main else .copy true false)
  initial := sccAdjacencyInsertInitial
  record := sccAdjacencyInsertRecord
  read := Prod.fst
  read_record _ := rfl

private def sccAdjacencyInsertPlaceSeen (present : Bool) :=
  sccAdjacencyInsertMove 5 7 (by decide) none (.placeSeen present) (some (if present then .eraseArc else .placeArc))
private def sccAdjacencyInsertPlaceArc := sccAdjacencyInsertMove 4 7 (by decide) none .placeArc none

private def sccAdjacencyInsertProgram : SccAdjacencyInsertLabel → SccAdjacencyInsertCode
  | .readArc => (sccAdjacencyInsertRead true).code
  | .readSeen => (sccAdjacencyInsertRead false).code
  | .copy kind false => (sccAdjacencyInsertCopy kind).scanCode
  | .copy kind true => (sccAdjacencyInsertCopy kind).restorePart.code
  | .query state => StackIndexEmbedding.statement sccAdjacencyInsertSlots
      (sccAdjacencyInsertTag.returningStatement .choose (SccAdjacencyQuery.m state))
  | .choose => pop 1 (fun _ => sccAdjacencyInsertRecord) <|
      branch (fun r => decide (r.1 = some (steinerGraphSeedWordSymbol (some true))))
        (sccAdjacencyInsertNext (.placeSeen true)) (sccAdjacencyInsertNext (.placeSeen false))
  | .placeSeen present => (sccAdjacencyInsertPlaceSeen present).code
  | .placeArc => sccAdjacencyInsertPlaceArc.code
  | .eraseArc => pop 4 (fun _ => sccAdjacencyInsertRecord) <|
      branch (fun r => r.1.isSome) (sccAdjacencyInsertNext .eraseArc)
        (load (fun _ => sccAdjacencyInsertInitial) halt)

/-- Test directed arc membership using the existing native query, and insert on a miss. -/
abbrev steinerUnarySccAdjacencyInsertMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 7
  Γ _ := SccAdjacencySymbol
  Λ := SccAdjacencyInsertLabel
  σ := SccAdjacencyInsertRegister
  main := .readArc
  initialState := sccAdjacencyInsertInitial
  m := sccAdjacencyInsertProgram

private abbrev SccAdjacencyInsertHost := steinerUnarySccAdjacencyInsertMachine
private abbrev SccAdjacencyInsertTapes := Fin 8 → SccAdjacencyWord

private def sccAdjacencyInsertTapes (live query arc seen output : SccAdjacencyWord) : SccAdjacencyInsertTapes :=
  ![live,query,[],[],arc,seen,[],output]

private def sccAdjacencyInsertCfg (label : Option SccAdjacencyInsertLabel) (live query arc seen output : SccAdjacencyWord) :
    SccAdjacencyInsertHost.Cfg :=
  ⟨label,sccAdjacencyInsertInitial,sccAdjacencyInsertTapes live query arc seen output⟩

private abbrev SccAdjacencyInsertRun (first last : SccAdjacencyInsertHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccAdjacencyInsertHost.step first (some last) ticks

/-- Keep the entire updated adjacency list on tape seven and the opaque suffix on tape zero. -/
def steinerUnarySccAdjacencyInsertHalted (suffix answer : SccAdjacencyWord) :
    steinerUnarySccAdjacencyInsertMachine.Cfg := sccAdjacencyInsertCfg none suffix [] [] [] answer

private def sccAdjacencyInsertOne {first last : SccAdjacencyInsertHost.Cfg}
    (step : SccAdjacencyInsertHost.step first = some last) : SccAdjacencyInsertRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccAdjacencyInsertThen {first middle last : SccAdjacencyInsertHost.Cfg} {x y : ℕ}
    (before : SccAdjacencyInsertRun first middle x) (after : SccAdjacencyInsertRun middle last y) :
    SccAdjacencyInsertRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccAdjacencySetLive (live query arc seen output value : SccAdjacencyWord) :
    Function.update (sccAdjacencyInsertTapes live query arc seen output) 0 value =
      sccAdjacencyInsertTapes value query arc seen output := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencySetQuery (live query arc seen output value : SccAdjacencyWord) :
    Function.update (sccAdjacencyInsertTapes live query arc seen output) 1 value =
      sccAdjacencyInsertTapes live value arc seen output := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencySetArc (live query arc seen output value : SccAdjacencyWord) :
    Function.update (sccAdjacencyInsertTapes live query arc seen output) 4 value =
      sccAdjacencyInsertTapes live query value seen output := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencySetSeen (live query arc seen output value : SccAdjacencyWord) :
    Function.update (sccAdjacencyInsertTapes live query arc seen output) 5 value =
      sccAdjacencyInsertTapes live query arc value output := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencySetOutput (live query arc seen output value : SccAdjacencyWord) :
    Function.update (sccAdjacencyInsertTapes live query arc seen output) 7 value =
      sccAdjacencyInsertTapes live query arc seen value := by
  funext i
  fin_cases i <;> rfl

private theorem sccAdjacencyInsertSafe {n : ℕ} (arcs : List (Fin n × Fin n)) :
    sccAdjacencyDivider ∉ encodeSteinerUnaryCutRowStream arcs := by
  intro found
  rcases List.mem_map.mp found with ⟨code,_,same⟩
  cases same

private def sccAdjacencyInsertReadFrame (arc seen suffix : SccAdjacencyWord)
    (safeArc : sccAdjacencyDivider ∉ arc) (safeSeen : sccAdjacencyDivider ∉ seen) :
    let input := arc++sccAdjacencyDivider::(seen++sccAdjacencyDivider::suffix)
    SccAdjacencyInsertRun (initList SccAdjacencyInsertHost input)
      (sccAdjacencyInsertCfg (some (.copy false false)) suffix [] arc.reverse seen.reverse [])
      (arc.length+seen.length+2) := by
  intro input
  let tapes := sccAdjacencyInsertTapes input [] [] [] []
  have initial : initList SccAdjacencyInsertHost input = sccAdjacencyInsertCfg (some .readArc) input [] [] [] [] := by
    apply congrArg (fun stk : SccAdjacencyInsertTapes =>
      (⟨some .readArc,sccAdjacencyInsertInitial,stk⟩ : SccAdjacencyInsertHost.Cfg))
    funext i
    fin_cases i <;> rfl
  have accept (word : SccAdjacencyWord) (safe : sccAdjacencyDivider ∉ word) (symbol : SccAdjacencySymbol)
      (present : symbol ∈ word) : decide (some symbol ≠ some sccAdjacencyDivider) = true :=
    decide_eq_true fun same => safe (Option.some.inj same ▸ present)
  let following := seen++sccAdjacencyDivider::suffix
  have first := (sccAdjacencyInsertRead true).run (host := sccAdjacencyInsertProgram) rfl arc
    (sccAdjacencyDivider::following) tapes rfl (accept arc safeArc) rfl
  change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some .readArc) input [] [] [] [])
    ⟨some .readSeen,sccAdjacencyInsertInitial,Function.update (Function.update tapes 4 ([]++arc.reverse++[]))
      0 following⟩ (arc.length+1) at first
  simp only [tapes,List.nil_append,List.append_nil,sccAdjacencySetLive,sccAdjacencySetArc] at first
  let history := sccAdjacencyInsertTapes following [] arc.reverse [] []
  have second := (sccAdjacencyInsertRead false).run (host := sccAdjacencyInsertProgram) rfl seen
    (sccAdjacencyDivider::suffix) history rfl (accept seen safeSeen) rfl
  change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some .readSeen) following [] arc.reverse [] [])
    ⟨some (.copy false false),sccAdjacencyInsertInitial,Function.update (Function.update history 5
      ([]++seen.reverse++[])) 0 suffix⟩ (seen.length+1) at second
  simp only [history,List.nil_append,List.append_nil,sccAdjacencySetSeen,sccAdjacencySetLive] at second
  have joined := sccAdjacencyInsertThen first second
  have time : arc.length+1+(seen.length+1) = arc.length+seen.length+2 := by omega
  rw [time] at joined
  rw [initial]
  exact joined

private def sccAdjacencyInsertCopyFrame (arc seen suffix : SccAdjacencyWord) :
    SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some (.copy false false)) suffix [] arc.reverse seen.reverse [])
      (sccAdjacencyInsertCfg (some (.query SccAdjacencyQuery.main)) suffix (arc++seen) arc.reverse seen.reverse [])
      (2*arc.length+2*seen.length+4) := by
  let tapes := sccAdjacencyInsertTapes suffix [] arc.reverse seen.reverse []
  have history := (sccAdjacencyInsertCopy false).run (host := sccAdjacencyInsertProgram) rfl rfl seen.reverse tapes rfl rfl
  change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some (.copy false false)) suffix [] arc.reverse seen.reverse [])
    ⟨some (.copy true false),sccAdjacencyInsertInitial,Function.update tapes 1 (seen.reverse.reverse++[])⟩
    (2*seen.reverse.length+2) at history
  simp only [tapes,List.reverse_reverse,List.append_nil,List.length_reverse,sccAdjacencySetQuery] at history
  let withSeen := sccAdjacencyInsertTapes suffix seen arc.reverse seen.reverse []
  have candidate := (sccAdjacencyInsertCopy true).run (host := sccAdjacencyInsertProgram) rfl rfl arc.reverse withSeen rfl rfl
  change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some (.copy true false)) suffix seen arc.reverse seen.reverse [])
    ⟨some (.query SccAdjacencyQuery.main),sccAdjacencyInsertInitial,Function.update withSeen 1 (arc.reverse.reverse++seen)⟩
    (2*arc.reverse.length+2) at candidate
  simp only [withSeen,List.reverse_reverse,List.length_reverse,sccAdjacencySetQuery] at candidate
  have run := sccAdjacencyInsertThen history candidate
  have bound : 2*seen.length+2+(2*arc.length+2) = 2*arc.length+2*seen.length+4 := by omega
  rw [bound] at run
  exact run

private theorem sccAdjacencyInsertMountedTapes (suffix query arc seen : SccAdjacencyWord)
    (tapes : Fin 4 → List (Option Bool))
    (shape : ∀ i, (tapes i).map steinerGraphSeedWordSymbol = if i=0 then query else []) :
    StackIndexEmbedding.tapesAt sccAdjacencyInsertSlots (fun i => (tapes i).map steinerGraphSeedWordSymbol)
        (sccAdjacencyInsertTapes suffix [] arc seen []) =
      sccAdjacencyInsertTapes suffix query arc seen [] := by
  funext port
  by_cases mounted : ∃ i, sccAdjacencyInsertSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccAdjacencyInsertSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notQuery : port ≠ 1 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases port <;> first | rfl | exact (notQuery rfl).elim

private noncomputable def sccAdjacencyInsertRunQuery {n : ℕ} (edge : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (suffix : SccAdjacencyWord) :
    let arc := encodeSteinerUnaryCutRowStream [edge]
    let history := encodeSteinerUnaryCutRowStream seen
    let found := decide (edge ∈ seen)
    SccAdjacencyInsertRun
      (sccAdjacencyInsertCfg (some (.query SccAdjacencyQuery.main)) suffix (arc++history) arc.reverse history.reverse [])
      (sccAdjacencyInsertCfg (some .choose) suffix [steinerGraphSeedWordSymbol (some found)] arc.reverse history.reverse [])
      (3*(arc.length+history.length)+1) := by
  intro arc history found
  let request : SteinerUnaryArcQuery := (steinerUnaryArcValues edge,seen.map steinerUnaryArcValues)
  let word := encodeSteinerUnaryArcQuery request
  let childStart := initList SccAdjacencyQuery word
  let childStop := haltList SccAdjacencyQuery [some found]
  let extra := sccAdjacencyInsertTapes suffix [] arc.reverse history.reverse []
  let mount := StackIndexEmbedding.mountedReturn sccAdjacencyInsertSlots sccAdjacencyInsertTag .choose extra
  have native := steinerUnaryArcQueryMachine_finset edge seen
  have member : decide (edge ∈ seen.toFinset) = found := by
    simp only [found,List.mem_toFinset]
  change TM2OutputsInTime SccAdjacencyQuery word (some [some (decide (edge ∈ seen.toFinset))]) (3*word.length+1) at native
  rw [member] at native
  have traced := StackIndexEmbedding.mountedReturn_run sccAdjacencyInsertSlots sccAdjacencyInsertTag .choose extra
    (base := SccAdjacencyQuery.m) (host := sccAdjacencyInsertProgram) (fun _ => rfl) native
  have wordShape : word.map steinerGraphSeedWordSymbol = arc++history := by
    change (encodeSteinerUnaryArcQuery (steinerUnaryArcValues edge,seen.map steinerUnaryArcValues)).map
      steinerGraphSeedWordSymbol = _
    rw [encodeSteinerUnaryArcQuery_append,List.map_append]
    rfl
  have entered : mount childStart =
      sccAdjacencyInsertCfg (some (.query SccAdjacencyQuery.main)) suffix (arc++history) arc.reverse history.reverse [] := by
    apply congrArg (fun tapes : SccAdjacencyInsertTapes =>
      (⟨some (.query SccAdjacencyQuery.main),sccAdjacencyInsertInitial,tapes⟩ : SccAdjacencyInsertHost.Cfg))
    apply sccAdjacencyInsertMountedTapes
    intro i
    fin_cases i <;> first | exact wordShape | rfl
  have returned : mount childStop = sccAdjacencyInsertCfg (some .choose) suffix
      [steinerGraphSeedWordSymbol (some found)] arc.reverse history.reverse [] := by
    apply congrArg (fun tapes : SccAdjacencyInsertTapes =>
      (⟨some .choose,sccAdjacencyInsertInitial,tapes⟩ : SccAdjacencyInsertHost.Cfg))
    apply sccAdjacencyInsertMountedTapes
    intro i
    fin_cases i <;> rfl
  have wordLength : word.length = arc.length+history.length := by
    rw [← List.length_map (f := steinerGraphSeedWordSymbol),wordShape,List.length_append]
  change SccAdjacencyInsertRun (mount childStart) (mount childStop) (3*word.length+1) at traced
  rw [entered,returned,wordLength] at traced
  exact traced

private def sccAdjacencyInsertErase (suffix arc seen : SccAdjacencyWord) :
    SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some .eraseArc) suffix [] arc [] seen)
      (steinerUnarySccAdjacencyInsertHalted suffix seen) (arc.length+1) := by
  induction arc with
  | nil =>
    apply sccAdjacencyInsertOne
    change some (⟨none,sccAdjacencyInsertInitial,
      Function.update (sccAdjacencyInsertTapes suffix [] [] [] seen) 4 []⟩ : SccAdjacencyInsertHost.Cfg) = _
    rw [sccAdjacencySetArc]
    rfl
  | cons symbol later induction =>
    have tick : SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some .eraseArc) suffix [] (symbol::later) [] seen)
        (sccAdjacencyInsertCfg (some .eraseArc) suffix [] later [] seen) 1 := by
      apply sccAdjacencyInsertOne
      change some (⟨some .eraseArc,sccAdjacencyInsertInitial,
        Function.update (sccAdjacencyInsertTapes suffix [] (symbol::later) [] seen) 4 later⟩ : SccAdjacencyInsertHost.Cfg) = _
      rw [sccAdjacencySetArc]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using sccAdjacencyInsertThen tick induction

private def sccAdjacencyInsertDropOrPlace (present : Bool) (arc seen suffix : SccAdjacencyWord) :
    SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some (if present then .eraseArc else .placeArc))
      suffix [] arc.reverse [] seen)
      (steinerUnarySccAdjacencyInsertHalted suffix (if present then seen else arc++seen)) (arc.length+1) := by
  cases present with
  | true =>
    simpa only [List.length_reverse,ite_true] using sccAdjacencyInsertErase suffix arc.reverse seen
  | false =>
    let tapes := sccAdjacencyInsertTapes suffix [] arc.reverse [] seen
    have moved := sccAdjacencyInsertPlaceArc.runAll (host := sccAdjacencyInsertProgram) rfl arc.reverse tapes rfl rfl
    change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some .placeArc) suffix [] arc.reverse [] seen)
      ⟨none,sccAdjacencyInsertInitial,Function.update (Function.update tapes 7 ([]++arc.reverse.reverse++seen)) 4 []⟩
      (arc.reverse.length+1) at moved
    simpa only [tapes,List.nil_append,List.reverse_reverse,List.length_reverse,sccAdjacencySetArc,sccAdjacencySetOutput,
      steinerUnarySccAdjacencyInsertHalted,sccAdjacencyInsertCfg,ite_false,Bool.false_eq_true] using moved

private def sccAdjacencyInsertComplete (found : Bool) (arc seen suffix : SccAdjacencyWord) :
    SccAdjacencyInsertRun
      (sccAdjacencyInsertCfg (some .choose) suffix [steinerGraphSeedWordSymbol (some found)] arc.reverse seen.reverse [])
      (steinerUnarySccAdjacencyInsertHalted suffix (if found then seen else arc++seen))
      (arc.length+seen.length+3) := by
  have chosen : SccAdjacencyInsertRun
      (sccAdjacencyInsertCfg (some .choose) suffix [steinerGraphSeedWordSymbol (some found)] arc.reverse seen.reverse [])
      (sccAdjacencyInsertCfg (some (.placeSeen found)) suffix [] arc.reverse seen.reverse []) 1 := by
    apply sccAdjacencyInsertOne
    cases found <;>
      change some (⟨some (.placeSeen _),sccAdjacencyInsertInitial,
        Function.update (sccAdjacencyInsertTapes suffix [_] arc.reverse seen.reverse []) 1 []⟩ :
        SccAdjacencyInsertHost.Cfg) = _ <;>
      simp only [sccAdjacencySetQuery,sccAdjacencyInsertCfg] <;> rfl
  let tapes := sccAdjacencyInsertTapes suffix [] arc.reverse seen.reverse []
  have restored := (sccAdjacencyInsertPlaceSeen found).runAll (host := sccAdjacencyInsertProgram) rfl seen.reverse tapes rfl rfl
  change SccAdjacencyInsertRun (sccAdjacencyInsertCfg (some (.placeSeen found)) suffix [] arc.reverse seen.reverse [])
    ⟨some (if found then .eraseArc else .placeArc),sccAdjacencyInsertInitial,
      Function.update (Function.update tapes 7 ([]++seen.reverse.reverse++[])) 5 []⟩ (seen.reverse.length+1) at restored
  simp only [tapes,List.reverse_reverse,List.length_reverse,List.nil_append,List.append_nil,
    sccAdjacencySetOutput,sccAdjacencySetSeen] at restored
  have placed := sccAdjacencyInsertDropOrPlace found arc seen suffix
  have completed := sccAdjacencyInsertThen (sccAdjacencyInsertThen chosen restored) placed
  have time : 1+(seen.length+1)+(arc.length+1) = arc.length+seen.length+3 := by omega
  rw [time] at completed
  exact completed

private theorem sccAdjacencyInsertCons {n : ℕ} (edge : Fin n × Fin n) (seen : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (edge::seen) =
      encodeSteinerUnaryCutRowStream [edge]++encodeSteinerUnaryCutRowStream seen := by
  unfold encodeSteinerUnaryCutRowStream
  rw [show (edge::seen).map steinerUnaryArcValues = [steinerUnaryArcValues edge]++seen.map steinerUnaryArcValues from rfl,
    encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

/-- The clock is linear in the candidate and adjacency words, including their two boundaries. -/
noncomputable def steinerUnarySccAdjacencyInsertClock : Polynomial ℕ :=
  Polynomial.C 7*Polynomial.X

/-- A complete directed membership scan decides whether to prepend the candidate. The suffix remains on tape zero. -/
noncomputable def steinerUnarySccAdjacencyInsertMachine_run {n : ℕ} (edge : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (suffix : SccAdjacencyWord) :
    let input := encodeSteinerUnarySccAdjacencyInsert edge seen suffix
    let size := (encodeSteinerUnarySccAdjacencyInsert edge seen []).length
    SccAdjacencyInsertRun (initList steinerUnarySccAdjacencyInsertMachine input)
      (steinerUnarySccAdjacencyInsertHalted suffix (encodeSteinerUnaryCutRowStream (steinerUnarySccAdjacencyInsertRows edge seen)))
      (steinerUnarySccAdjacencyInsertClock.eval size) := by
  intro input size
  let arc := encodeSteinerUnaryCutRowStream [edge]
  let history := encodeSteinerUnaryCutRowStream seen
  have read := sccAdjacencyInsertReadFrame arc history suffix (sccAdjacencyInsertSafe [edge]) (sccAdjacencyInsertSafe seen)
  have copied := sccAdjacencyInsertCopyFrame arc history suffix
  have queried := sccAdjacencyInsertRunQuery edge seen suffix
  have placed := sccAdjacencyInsertComplete (decide (edge ∈ seen)) arc history suffix
  have output : (if decide (edge ∈ seen) then history else arc++history) =
      encodeSteinerUnaryCutRowStream (steinerUnarySccAdjacencyInsertRows edge seen) := by
    by_cases belongs : edge ∈ seen
    · simp only [belongs,decide_true,ite_true,steinerUnarySccAdjacencyInsertRows,history]
    · simp only [belongs,decide_false,Bool.false_eq_true,ite_false,steinerUnarySccAdjacencyInsertRows]
      exact (sccAdjacencyInsertCons edge seen).symm
  rw [output] at placed
  have run := sccAdjacencyInsertThen (sccAdjacencyInsertThen read copied) (sccAdjacencyInsertThen queried placed)
  have sizeEq : size = arc.length+history.length+2 := by
    simp only [size,encodeSteinerUnarySccAdjacencyInsert,arc,history,List.length_cons,List.length_append,List.length_nil]
    omega
  change SccAdjacencyInsertRun (initList SccAdjacencyInsertHost input)
    (steinerUnarySccAdjacencyInsertHalted suffix (encodeSteinerUnaryCutRowStream (steinerUnarySccAdjacencyInsertRows edge seen)))
    (arc.length+history.length+2+(2*arc.length+2*history.length+4)+
      (3*(arc.length+history.length)+1+(arc.length+history.length+3))) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccAdjacencyInsertClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
