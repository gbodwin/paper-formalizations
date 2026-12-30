import OnlineReachabilityPreservers.SteinerUnarySccLabelLookupMachine

/-! Project both original endpoints through the same native component table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccProjectionSymbol := SteinerGraphSeedStartSymbol
private abbrev SccProjectionWord := List SccProjectionSymbol
private abbrev SccProjectionLookup := steinerUnarySccLabelLookupMachine
private def sccProjectionDivider : SccProjectionSymbol := steinerGraphSeedEarlyDivider
private def sccProjectionEnd : SccProjectionSymbol := steinerGraphSeedWordSymbol none
private def sccProjectionTally : SccProjectionSymbol := steinerGraphSeedWordSymbol (some true)
private abbrev sccProjectionKey := steinerUnarySccLabelLookupReply

/-- The two original endpoint keys precede the shared canonical table. -/
def encodeSteinerUnarySccPairProjection {n : ℕ} (graph : List (Fin n × Fin n))
    (edge : Fin n × Fin n) (suffix : SccProjectionWord) : SccProjectionWord :=
  sccProjectionKey edge.1.val ++ encodeSteinerUnarySccCanonicalLabelLookup graph edge.2 suffix

/-- The left and right original endpoints are replaced by their component labels. -/
def steinerUnarySccPairProjectionAnswer {n : ℕ} (graph : List (Fin n × Fin n))
    (edge : Fin n × Fin n) : SccProjectionWord :=
  encodeSteinerUnaryCutRowStream [(componentLabel graph.toFinset edge.1,componentLabel graph.toFinset edge.2)]

/-- The projected row is exactly the corresponding row of the source SCC lift. -/
theorem steinerUnarySccPairProjectionAnswer_source {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n) :
    steinerUnarySccPairProjectionAnswer graph edge =
      encodeSteinerUnaryCutRowStream (projectPairsWithChecks
        (componentLabelTableWithWordWork graph (List.finRange n)).1 [edge]).1 := by
  rw [(componentLabelTableWithWordWork_spec graph (List.finRange n) (List.nodup_finRange n) (by simp)).1,
    (projectPairsWithChecks_spec (componentLabel graph.toFinset) (List.finRange n) [edge] (by simp)).1]
  rfl

private theorem sccProjectionKeyShape (value : ℕ) :
    sccProjectionKey value = List.replicate value sccProjectionTally ++ [sccProjectionEnd] := rfl

private theorem sccProjectionReplyShape {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n) :
    steinerUnarySccPairProjectionAnswer graph edge =
      sccProjectionKey (componentLabel graph.toFinset edge.1).val ++
      sccProjectionKey (componentLabel graph.toFinset edge.2).val := by
  let left := componentLabel graph.toFinset edge.1
  let right := componentLabel graph.toFinset edge.2
  change (encodeSteinerUnaryArcRows [(left.val,right.val)]).map steinerGraphSeedWordSymbol = _
  rw [encodeSteinerUnaryArcRows_cons,sccProjectionKeyShape,sccProjectionKeyShape]
  simp only [show encodeSteinerUnaryArcRows [] = [] from rfl,List.map_append,List.map_cons,List.map_replicate,
    List.map_nil,sccProjectionTally,sccProjectionEnd,List.append_assoc,List.singleton_append]
  rfl

private instance : DecidableEq SccProjectionSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccProjectionSymbol := SccProjectionLookup.Γk₀Fin
private instance : Fintype SccProjectionLookup.Λ := SccProjectionLookup.ΛFin
private instance : Fintype SccProjectionLookup.σ := SccProjectionLookup.σFin

private inductive SccProjectionSide where
  | source | target
  deriving DecidableEq

private instance : Fintype SccProjectionSide where
  elems := {.source,.target}
  complete side := by cases side <;> decide

private inductive SccProjectionLabel where
  | read (side : SccProjectionSide)
  | copy (side : SccProjectionSide)
  | restore (side : SccProjectionSide)
  | lookup (side : SccProjectionSide) (state : SccProjectionLookup.Λ)
  | holdSource | join
  deriving Fintype

private abbrev SccProjectionRegister := Option SccProjectionSymbol × SccProjectionLookup.σ
private abbrev SccProjectionCode := StackMachineTag.Program (Fin 8) SccProjectionSymbol
  SccProjectionLabel SccProjectionRegister
private def sccProjectionInitial : SccProjectionRegister := (none,SccProjectionLookup.initialState)
private def sccProjectionRecord (symbol : Option SccProjectionSymbol) : SccProjectionRegister :=
  (symbol,SccProjectionLookup.initialState)

private def sccProjectionSlots : Fin 4 ↪ Fin 8 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) equal)

private def sccProjectionTag (side : SccProjectionSide) : StackMachineTag SccProjectionSymbol SccProjectionSymbol
    SccProjectionLookup.Λ SccProjectionLabel SccProjectionLookup.σ SccProjectionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .lookup side
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccProjectionArchive : SccProjectionSide → Fin 8
  | .source => 4
  | .target => 5

private def sccProjectionAfterRead : SccProjectionSide → SccProjectionLabel
  | .source => .read .target
  | .target => .copy .source

private def sccProjectionAfterLookup : SccProjectionSide → SccProjectionLabel
  | .source => .holdSource
  | .target => .join

private def sccProjectionRead (side : SccProjectionSide) :
    StackPrefixMove (Fin 8) SccProjectionSymbol SccProjectionLabel SccProjectionRegister where
  source := 0
  destination := sccProjectionArchive side
  apart := by cases side <;> decide
  delimiter := some sccProjectionEnd
  insert := [sccProjectionEnd]
  again := .read side
  after := some (sccProjectionAfterRead side)
  initial := sccProjectionInitial
  record := sccProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def sccProjectionCopy (side : SccProjectionSide) :
    StackWordCopy (Fin 8) SccProjectionSymbol SccProjectionLabel SccProjectionRegister where
  source := sccProjectionArchive side
  scratch := 6
  destination := 0
  source_scratch := by cases side <;> decide
  source_destination := by cases side <;> decide
  scratch_destination := by decide
  scan := .copy side
  restore := .restore side
  after := some (.lookup side SccProjectionLookup.main)
  initial := sccProjectionInitial
  record := sccProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def sccProjectionMove (source destination : Fin 8) (apart : source ≠ destination)
    (start : SccProjectionLabel) (after : Option SccProjectionLabel) :
    StackPrefixMove (Fin 8) SccProjectionSymbol SccProjectionLabel SccProjectionRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := start
  after := after
  initial := sccProjectionInitial
  record := sccProjectionRecord
  read := Prod.fst
  read_record _ := rfl

private def sccProjectionHoldSource := sccProjectionMove 1 7 (by decide) .holdSource (some (.copy .target))
private def sccProjectionJoin := sccProjectionMove 7 1 (by decide) .join none

private def sccProjectionProgram : SccProjectionLabel → SccProjectionCode
  | .read side => (sccProjectionRead side).code
  | .copy side => (sccProjectionCopy side).scanCode
  | .restore side => (sccProjectionCopy side).restorePart.code
  | .lookup side state => StackIndexEmbedding.statement sccProjectionSlots
      ((sccProjectionTag side).returningStatement (sccProjectionAfterLookup side) (SccProjectionLookup.m state))
  | .holdSource => sccProjectionHoldSource.code
  | .join => sccProjectionJoin.code

/-- Look up both endpoints in the same unchanged native canonical table. -/
abbrev steinerUnarySccPairProjectionMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 1
  Γ _ := SccProjectionSymbol
  Λ := SccProjectionLabel
  σ := SccProjectionRegister
  main := .read .source
  initialState := sccProjectionInitial
  m := sccProjectionProgram

private abbrev SccProjectionHost := steinerUnarySccPairProjectionMachine
private def sccProjectionTapes (live answer source target held : SccProjectionWord) : Fin 8 → SccProjectionWord :=
  ![live,answer,[],[],source,target,[],held]
private def sccProjectionCfg (label : Option SccProjectionLabel) (live answer source target held : SccProjectionWord) :
    SccProjectionHost.Cfg := ⟨label,sccProjectionInitial,sccProjectionTapes live answer source target held⟩
private abbrev SccProjectionRun (first last : SccProjectionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccProjectionHost.step first (some last) ticks

/-- The table and suffix are on tape zero, the projected pair is on one,
and the reversed original endpoints are on tapes four and five. -/
def steinerUnarySccPairProjectionHalted (table answer source target : SccProjectionWord) :
    steinerUnarySccPairProjectionMachine.Cfg := sccProjectionCfg none table answer source target []

private def sccProjectionThen {first middle last : SccProjectionHost.Cfg} {x y : ℕ}
    (before : SccProjectionRun first middle x) (after : SccProjectionRun middle last y) :
    SccProjectionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccProjectionSet0 (live answer source target held word : SccProjectionWord) :
    Function.update (sccProjectionTapes live answer source target held) 0 word =
      sccProjectionTapes word answer source target held := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectionSet1 (live answer source target held word : SccProjectionWord) :
    Function.update (sccProjectionTapes live answer source target held) 1 word =
      sccProjectionTapes live word source target held := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectionSet4 (live answer source target held word : SccProjectionWord) :
    Function.update (sccProjectionTapes live answer source target held) 4 word =
      sccProjectionTapes live answer word target held := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectionSet5 (live answer source target held word : SccProjectionWord) :
    Function.update (sccProjectionTapes live answer source target held) 5 word =
      sccProjectionTapes live answer source word held := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectionSet7 (live answer source target held word : SccProjectionWord) :
    Function.update (sccProjectionTapes live answer source target held) 7 word =
      sccProjectionTapes live answer source target word := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectionKeyAppend (rank : ℕ) (rest : SccProjectionWord) :
    sccProjectionKey rank ++ rest = List.replicate rank sccProjectionTally ++ sccProjectionEnd :: rest := by
  simp only [sccProjectionKeyShape,List.append_assoc,List.singleton_append]

private theorem sccProjectionKeyLength (rank : ℕ) : (sccProjectionKey rank).length = rank+1 := by
  simp [sccProjectionKeyShape]

private def sccProjectionReadEndpoints (left right : ℕ) (table : SccProjectionWord) :
    let source := sccProjectionKey left
    let target := sccProjectionKey right
    SccProjectionRun (sccProjectionCfg (some (.read .source)) (source++(target++table)) [] [] [] [])
      (sccProjectionCfg (some (.copy .source)) table [] source.reverse target.reverse []) (source.length+target.length) := by
  intro source target
  let first := sccProjectionTapes (source++(target++table)) [] [] [] []
  have readSource := (sccProjectionRead .source).runUnary (host := sccProjectionProgram) rfl sccProjectionTally left
    (sccProjectionEnd::(target++table)) first (sccProjectionKeyAppend left (target++table)) rfl rfl
  change SccProjectionRun (sccProjectionCfg (some (.read .source)) (source++(target++table)) [] [] [] [])
    (⟨some (.read .target),sccProjectionInitial,Function.update (Function.update first 4
      ([sccProjectionEnd]++(List.replicate left sccProjectionTally).reverse++[])) 0 (target++table)⟩ :
      SccProjectionHost.Cfg) (left+1) at readSource
  have sourceShape : source.reverse = [sccProjectionEnd]++(List.replicate left sccProjectionTally).reverse := by
    simp only [source,sccProjectionKeyShape,List.reverse_append,List.reverse_singleton]
  simp only [first,List.append_nil,sccProjectionSet0,sccProjectionSet4,← sourceShape] at readSource
  let second := sccProjectionTapes (target++table) [] source.reverse [] []
  have readTarget := (sccProjectionRead .target).runUnary (host := sccProjectionProgram) rfl sccProjectionTally right
    (sccProjectionEnd::table) second (sccProjectionKeyAppend right table) rfl rfl
  change SccProjectionRun (sccProjectionCfg (some (.read .target)) (target++table) [] source.reverse [] [])
    (⟨some (.copy .source),sccProjectionInitial,Function.update (Function.update second 5
      ([sccProjectionEnd]++(List.replicate right sccProjectionTally).reverse++[])) 0 table⟩ :
      SccProjectionHost.Cfg) (right+1) at readTarget
  have targetShape : target.reverse = [sccProjectionEnd]++(List.replicate right sccProjectionTally).reverse := by
    simp only [target,sccProjectionKeyShape,List.reverse_append,List.reverse_singleton]
  simp only [second,List.append_nil,sccProjectionSet0,sccProjectionSet5,← targetShape] at readTarget
  rw [show source.length = left+1 from sccProjectionKeyLength left,show target.length = right+1 from sccProjectionKeyLength right]
  exact sccProjectionThen readSource readTarget

private def sccProjectionCopyEndpoint (side : SccProjectionSide)
    (key table source target held : SccProjectionWord)
    (present : (match side with | .source => source | .target => target) = key.reverse) :
    SccProjectionRun (sccProjectionCfg (some (.copy side)) table [] source target held)
      (sccProjectionCfg (some (.lookup side SccProjectionLookup.main)) (key++table) [] source target held)
      (2*key.length+2) := by
  let tapes := sccProjectionTapes table [] source target held
  have complete : tapes (sccProjectionCopy side).source = key.reverse := by cases side <;> exact present
  have move := (sccProjectionCopy side).run (host := sccProjectionProgram) rfl rfl key.reverse tapes complete rfl
  change SccProjectionRun (sccProjectionCfg (some (.copy side)) table [] source target held)
    (⟨some (.lookup side SccProjectionLookup.main),sccProjectionInitial,
      Function.update tapes 0 (key.reverse.reverse++table)⟩ : SccProjectionHost.Cfg) (2*key.reverse.length+2) at move
  simpa only [tapes,List.reverse_reverse,List.length_reverse,sccProjectionSet0,sccProjectionCfg] using move

private theorem sccProjectionMountedTapes (live answer source target held : SccProjectionWord) (active : Fin 4 → SccProjectionWord)
    (shape : ∀ i, active i = if i=0 then live else if i=1 then answer else []) :
    StackIndexEmbedding.tapesAt sccProjectionSlots (fun i => (active i).map id)
        (sccProjectionTapes [] [] source target held) =
      sccProjectionTapes live answer source target held := by
  funext port
  by_cases mounted : ∃ i, sccProjectionSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccProjectionSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notLive : port ≠ 0 := (outside 0).symm
    have notAnswer : port ≠ 1 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases port <;> first | contradiction | rfl

private noncomputable def sccProjectionLookupEndpoint {n : ℕ} (side : SccProjectionSide) (graph : List (Fin n × Fin n))
    (v : Fin n) (source target held suffix : SccProjectionWord) :
    let input := encodeSteinerUnarySccCanonicalLabelLookup graph v suffix
    let size := (encodeSteinerUnarySccCanonicalLabelLookup graph v []).length
    let table := steinerUnarySccLabelTableAnswer graph++sccProjectionDivider::suffix
    let answer := sccProjectionKey (componentLabel graph.toFinset v).val
    SccProjectionRun (sccProjectionCfg (some (.lookup side SccProjectionLookup.main)) input [] source target held)
      (sccProjectionCfg (some (sccProjectionAfterLookup side)) table answer source target held)
      (steinerUnarySccLabelLookupClock.eval size) := by
  intro input size table answer
  let passive := sccProjectionTapes [] [] source target held
  let next := sccProjectionAfterLookup side
  let childStart := initList SccProjectionLookup input
  let childStop := steinerUnarySccLabelLookupHalted table answer
  let mount := StackIndexEmbedding.mountedReturn sccProjectionSlots (sccProjectionTag side) next passive
  have run := steinerUnarySccLabelLookupMachine_run_canonical graph v suffix
  have lifted := StackIndexEmbedding.mountedReturn_run sccProjectionSlots (sccProjectionTag side) next passive
    (base := SccProjectionLookup.m) (host := sccProjectionProgram) (fun _ => rfl) run
  have entry : mount childStart = sccProjectionCfg (some (.lookup side SccProjectionLookup.main)) input [] source target held := by
    apply congrArg (fun tapes : Fin 8 → SccProjectionWord =>
      (⟨some (.lookup side SccProjectionLookup.main),sccProjectionInitial,tapes⟩ : SccProjectionHost.Cfg))
    apply sccProjectionMountedTapes
    intro i
    fin_cases i <;> rfl
  have exit : mount childStop = sccProjectionCfg (some next) table answer source target held := by
    apply congrArg (fun tapes : Fin 8 → SccProjectionWord => (⟨some next,sccProjectionInitial,tapes⟩ : SccProjectionHost.Cfg))
    apply sccProjectionMountedTapes
    intro i
    fin_cases i <;> rfl
  change EvalsToInTime SccProjectionHost.step (mount childStart) (some (mount childStop)) (steinerUnarySccLabelLookupClock.eval size)
    at lifted
  rw [entry,exit] at lifted
  exact lifted

private def sccProjectionHold (table answer source target : SccProjectionWord) :
    SccProjectionRun (sccProjectionCfg (some .holdSource) table answer source target [])
      (sccProjectionCfg (some (.copy .target)) table [] source target answer.reverse) (answer.length+1) := by
  let tapes := sccProjectionTapes table answer source target []
  have move := sccProjectionHoldSource.runAll (host := sccProjectionProgram) rfl answer tapes rfl rfl
  change SccProjectionRun (sccProjectionCfg (some .holdSource) table answer source target [])
    (⟨some (.copy .target),sccProjectionInitial,Function.update (Function.update tapes 7 (answer.reverse++[])) 1 []⟩ :
      SccProjectionHost.Cfg) (answer.length+1) at move
  simpa only [tapes,List.append_nil,sccProjectionSet7,sccProjectionSet1,sccProjectionCfg] using move

private def sccProjectionJoinAnswers (table left right source target : SccProjectionWord) :
    SccProjectionRun (sccProjectionCfg (some .join) table right source target left.reverse)
      (steinerUnarySccPairProjectionHalted table (left++right) source target) (left.length+1) := by
  let tapes := sccProjectionTapes table right source target left.reverse
  have run := sccProjectionJoin.runAll (host := sccProjectionProgram) rfl left.reverse tapes rfl rfl
  change SccProjectionRun (sccProjectionCfg (some .join) table right source target left.reverse)
    (⟨none,sccProjectionInitial,Function.update (Function.update tapes 1 (left.reverse.reverse++right)) 7 []⟩ :
      SccProjectionHost.Cfg) (left.reverse.length+1) at run
  simpa only [tapes,List.reverse_reverse,List.length_reverse,sccProjectionSet1,sccProjectionSet7,steinerUnarySccPairProjectionHalted,
    sccProjectionCfg] using run

private theorem sccProjectionLookupShape {n : ℕ} (graph : List (Fin n × Fin n)) (v : Fin n) (suffix : SccProjectionWord) :
    encodeSteinerUnarySccCanonicalLabelLookup graph v suffix =
      sccProjectionKey v.val ++ (steinerUnarySccLabelTableAnswer graph++sccProjectionDivider::suffix) := by
  simp only [encodeSteinerUnarySccCanonicalLabelLookup,steinerUnarySccLabelLookupReply,List.append_assoc]
  rfl

private theorem sccProjectionRowCount {n : ℕ} (rows : List (Fin n × Fin n)) :
    rows.length ≤ (encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rows previous =>
    rw [show row::rows = [row]++rows from rfl]
    simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append,List.length_map,List.length_append,
      List.length_singleton,List.map_singleton]
    have one : 1 ≤ (encodeSteinerUnaryArcRows [steinerUnaryArcValues row]).length := by
      rw [show steinerUnaryArcValues row = (row.1.val,row.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
      simp only [List.length_append,List.length_cons,List.length_replicate]
      omega
    change rows.length ≤ (encodeSteinerUnaryCutRowStream rows).length at previous
    have rest : rows.length ≤ (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).length := by
      simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using previous
    omega

private theorem sccProjectionTableLength {n : ℕ} (graph : List (Fin n × Fin n)) :
    n ≤ (steinerUnarySccLabelTableAnswer graph).length := by
  simpa only [List.length_map,List.length_finRange,steinerUnarySccLabelTableAnswer] using
    sccProjectionRowCount ((List.finRange n).map fun v => (v,componentLabel graph.toFinset v))

/-- Two linear lookups and the endpoint framing are linear in the framed pair and table. -/
noncomputable def steinerUnarySccPairProjectionClock : Polynomial ℕ := Polynomial.C 15*Polynomial.X+Polynomial.C 18

/-- Project both original endpoints, returning the exact source row and
preserving the canonical table, both original keys, and the opaque suffix. -/
noncomputable def steinerUnarySccPairProjectionMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (edge : Fin n × Fin n) (suffix : SccProjectionWord) :
    let input := encodeSteinerUnarySccPairProjection graph edge suffix
    let size := (encodeSteinerUnarySccPairProjection graph edge []).length
    let table := steinerUnarySccLabelTableAnswer graph++sccProjectionDivider::suffix
    SccProjectionRun (initList steinerUnarySccPairProjectionMachine input)
      (steinerUnarySccPairProjectionHalted table (steinerUnarySccPairProjectionAnswer graph edge)
        (sccProjectionKey edge.1.val).reverse (sccProjectionKey edge.2.val).reverse)
      (steinerUnarySccPairProjectionClock.eval size) := by
  intro input size table
  let rawSource := sccProjectionKey edge.1.val
  let rawTarget := sccProjectionKey edge.2.val
  let labelSource := sccProjectionKey (componentLabel graph.toFinset edge.1).val
  let labelTarget := sccProjectionKey (componentLabel graph.toFinset edge.2).val
  let sourceSize := (encodeSteinerUnarySccCanonicalLabelLookup graph edge.1 []).length
  let targetSize := (encodeSteinerUnarySccCanonicalLabelLookup graph edge.2 []).length
  have read := sccProjectionReadEndpoints edge.1.val edge.2.val table
  have sourceCopy := sccProjectionCopyEndpoint .source rawSource table rawSource.reverse rawTarget.reverse [] rfl
  have targetCopy := sccProjectionCopyEndpoint .target rawTarget table rawSource.reverse rawTarget.reverse labelSource.reverse rfl
  have sourceFrame : encodeSteinerUnarySccCanonicalLabelLookup graph edge.1 suffix = rawSource++table :=
    sccProjectionLookupShape graph edge.1 suffix
  have targetFrame : encodeSteinerUnarySccCanonicalLabelLookup graph edge.2 suffix = rawTarget++table :=
    sccProjectionLookupShape graph edge.2 suffix
  rw [← sourceFrame] at sourceCopy
  rw [← targetFrame] at targetCopy
  have lookupSource := sccProjectionLookupEndpoint .source graph edge.1 rawSource.reverse rawTarget.reverse [] suffix
  have lookupTarget := sccProjectionLookupEndpoint .target graph edge.2 rawSource.reverse rawTarget.reverse labelSource.reverse suffix
  have hold := sccProjectionHold table labelSource rawSource.reverse rawTarget.reverse
  have join := sccProjectionJoinAnswers table labelSource labelTarget rawSource.reverse rawTarget.reverse
  have trace := sccProjectionThen (sccProjectionThen (sccProjectionThen (sccProjectionThen (sccProjectionThen (sccProjectionThen
    read sourceCopy) lookupSource) hold) targetCopy) lookupTarget) join
  have original : input = rawSource++(rawTarget++table) := by
    simp only [input,encodeSteinerUnarySccPairProjection,targetFrame,rawSource]
  have begin : sccProjectionCfg (some (.read .source)) (rawSource++(rawTarget++table)) [] [] [] [] = initList SccProjectionHost input := by
    rw [← original]
    apply congrArg (fun tapes : Fin 8 → SccProjectionWord =>
      (⟨some (.read .source),sccProjectionInitial,tapes⟩ : SccProjectionHost.Cfg))
    funext port
    fin_cases port <;> rfl
  change SccProjectionRun (sccProjectionCfg (some (.read .source)) (rawSource++(rawTarget++table)) [] [] [] [])
    (steinerUnarySccPairProjectionHalted table (labelSource++labelTarget) rawSource.reverse rawTarget.reverse)
    (rawSource.length+rawTarget.length+(2*rawSource.length+2)+steinerUnarySccLabelLookupClock.eval sourceSize+
      (labelSource.length+1)+(2*rawTarget.length+2)+steinerUnarySccLabelLookupClock.eval targetSize+
      (labelSource.length+1)) at trace
  have output : steinerUnarySccPairProjectionAnswer graph edge = labelSource++labelTarget :=
    sccProjectionReplyShape graph edge
  rw [begin,← output] at trace
  have sizeShape : size = rawSource.length+rawTarget.length+(steinerUnarySccLabelTableAnswer graph).length+1 := by
    simp only [size,encodeSteinerUnarySccPairProjection,sccProjectionLookupShape,List.length_append,List.length_cons,
      List.length_nil,rawSource,rawTarget]
    omega
  have leftShape : sourceSize = rawSource.length+(steinerUnarySccLabelTableAnswer graph).length+1 := by
    simp only [sourceSize,sccProjectionLookupShape,List.length_append,List.length_cons,List.length_nil,rawSource]
    omega
  have rightShape : targetSize = rawTarget.length+(steinerUnarySccLabelTableAnswer graph).length+1 := by
    simp only [targetSize,sccProjectionLookupShape,List.length_append,List.length_cons,List.length_nil,rawTarget]
    omega
  have leftLabel : labelSource.length ≤ n := by
    rw [show labelSource.length = (componentLabel graph.toFinset edge.1).val+1 from sccProjectionKeyLength _]
    exact (componentLabel graph.toFinset edge.1).isLt
  have tableSize := sccProjectionTableLength graph
  refine ⟨trace.toEvalsTo, trace.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccPairProjectionClock,steinerUnarySccLabelLookupClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
