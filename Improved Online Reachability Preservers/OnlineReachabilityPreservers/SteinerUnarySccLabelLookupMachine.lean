import OnlineReachabilityPreservers.SteinerUnarySccLabelTableMachine

/-! Read a label by row rank while retaining the original SCC label table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLookupSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLookupWord := List SccLookupSymbol
private def sccLookupTally : SccLookupSymbol := steinerGraphSeedWordSymbol (some true)
private def sccLookupEnd : SccLookupSymbol := steinerGraphSeedWordSymbol none
private def sccLookupDivider : SccLookupSymbol := steinerGraphSeedEarlyDivider
private def sccLookupKey (value : ℕ) : SccLookupWord := List.replicate value sccLookupTally ++ [sccLookupEnd]

/-- Use the existing unary table encoding with the original row order. -/
def steinerUnarySccLookupTable (rows : List (ℕ × ℕ)) : SccLookupWord :=
  (encodeSteinerUnaryArcRows rows).map steinerGraphSeedWordSymbol

/-- The row rank comes first, followed by the table and an opaque suffix. -/
def encodeSteinerUnarySccLabelLookup (rank : ℕ) (rows : List (ℕ × ℕ)) (suffix : SccLookupWord) : SccLookupWord :=
  sccLookupKey rank ++ steinerUnarySccLookupTable rows ++ sccLookupDivider :: suffix

/-- The exact unary representative field, terminated as in the label table. -/
def steinerUnarySccLabelLookupReply (value : ℕ) : SccLookupWord := sccLookupKey value

private theorem sccLookupTableCons (key value : ℕ) (rows : List (ℕ × ℕ)) :
    steinerUnarySccLookupTable ((key,value)::rows) =
      sccLookupKey key ++ sccLookupKey value ++ steinerUnarySccLookupTable rows := by
  unfold steinerUnarySccLookupTable
  rw [encodeSteinerUnaryArcRows_cons]
  simp only [sccLookupKey,sccLookupTally,sccLookupEnd,List.map_append,List.map_cons,List.map_replicate,
    List.append_assoc,List.cons_append,List.nil_append]

private theorem sccLookupTableAppend (left right : List (ℕ × ℕ)) :
    steinerUnarySccLookupTable (left++right) = steinerUnarySccLookupTable left ++ steinerUnarySccLookupTable right := by
  simp only [steinerUnarySccLookupTable,encodeSteinerUnaryArcRows_append,List.map_append]

private instance : DecidableEq SccLookupSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLookupSymbol := steinerUnarySccLabelTableMachine.Γk₀Fin

private inductive SccLookupLabel where
  | readCount | choose
  | skipKey | skipValue | findKey | findValue
  | markEnd | placeValue | archiveValue | restoreValue | restoreTable
  deriving DecidableEq

private instance : Fintype SccLookupLabel where
  elems := {.readCount,.choose,.skipKey,.skipValue,.findKey,.findValue,.markEnd,.placeValue,.archiveValue,.restoreValue,.restoreTable}
  complete state := by cases state <;> decide

private abbrev SccLookupRegister := Option SccLookupSymbol
private abbrev SccLookupCode := StackMachineTag.Program (Fin 4) SccLookupSymbol SccLookupLabel SccLookupRegister
private def sccLookupNext (label : SccLookupLabel) : SccLookupCode := load (fun _ => none) (goto fun _ => label)

private def sccLookupMove (source destination : Fin 4) (apart : source ≠ destination)
    (delimiter : Option SccLookupSymbol) (insert : SccLookupWord) (again : SccLookupLabel) (after : Option SccLookupLabel) :
    StackPrefixMove (Fin 4) SccLookupSymbol SccLookupLabel SccLookupRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccLookupCount := sccLookupMove 0 1 (by decide) (some sccLookupEnd) [] .readCount (some .choose)
private def sccLookupSkipKey := sccLookupMove 0 2 (by decide) (some sccLookupEnd) [sccLookupEnd] .skipKey (some .skipValue)
private def sccLookupSkipValue := sccLookupMove 0 2 (by decide) (some sccLookupEnd) [sccLookupEnd] .skipValue (some .choose)
private def sccLookupFindKey := sccLookupMove 0 2 (by decide) (some sccLookupEnd) [sccLookupEnd] .findKey (some .findValue)
private def sccLookupFindValue := sccLookupMove 0 3 (by decide) (some sccLookupEnd) [] .findValue (some .markEnd)
private def sccLookupPlaceValue := sccLookupMove 3 1 (by decide) none [] .placeValue (some .archiveValue)
private def sccLookupRestore := sccLookupMove 2 0 (by decide) none [] .restoreTable none

private def sccLookupCopy : StackWordCopy (Fin 4) SccLookupSymbol SccLookupLabel SccLookupRegister where
  source := 1
  scratch := 3
  destination := 2
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .archiveValue
  restore := .restoreValue
  after := some .restoreTable
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccLookupProgram : SccLookupLabel → SccLookupCode
  | .readCount => sccLookupCount.code
  | .choose => pop 1 (fun _ => id) <|
      branch Option.isSome (sccLookupNext .skipKey) (sccLookupNext .findKey)
  | .skipKey => sccLookupSkipKey.code
  | .skipValue => sccLookupSkipValue.code
  | .findKey => sccLookupFindKey.code
  | .findValue => sccLookupFindValue.code
  | .markEnd => push 1 (fun _ => sccLookupEnd) (sccLookupNext .placeValue)
  | .placeValue => sccLookupPlaceValue.code
  | .archiveValue => sccLookupCopy.scanCode
  | .restoreValue => sccLookupCopy.restorePart.code
  | .restoreTable => sccLookupRestore.code

/-- Skip complete rows by unary rank, read the selected label, and
restore the visited table prefix without reading any later row. -/
abbrev steinerUnarySccLabelLookupMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := SccLookupSymbol
  Λ := SccLookupLabel
  σ := SccLookupRegister
  main := .readCount
  initialState := none
  m := sccLookupProgram

private abbrev SccLookupHost := steinerUnarySccLabelLookupMachine
private def sccLookupTapes (live value prefixArchive scratch : SccLookupWord) : Fin 4 → SccLookupWord :=
  ![live,value,prefixArchive,scratch]
private def sccLookupCfg (label : Option SccLookupLabel) (live value prefixArchive scratch : SccLookupWord) : SccLookupHost.Cfg :=
  ⟨label,none,sccLookupTapes live value prefixArchive scratch⟩
private abbrev SccLookupRun (first last : SccLookupHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLookupHost.step first (some last) ticks

/-- The table and its following fields are retained on tape zero. The
selected representative field is on tape one. -/
def steinerUnarySccLabelLookupHalted (table value : SccLookupWord) : steinerUnarySccLabelLookupMachine.Cfg :=
  sccLookupCfg none table value [] []

private def sccLookupOne {first last : SccLookupHost.Cfg} (step : SccLookupHost.step first = some last) :
    SccLookupRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccLookupThen {first middle last : SccLookupHost.Cfg} {x y : ℕ}
    (before : SccLookupRun first middle x) (after : SccLookupRun middle last y) : SccLookupRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLookupSet0 (live value prefixArchive scratch word : SccLookupWord) :
    Function.update (sccLookupTapes live value prefixArchive scratch) 0 word =
      sccLookupTapes word value prefixArchive scratch := by
  funext port
  fin_cases port <;> rfl

private theorem sccLookupSet1 (live value prefixArchive scratch word : SccLookupWord) :
    Function.update (sccLookupTapes live value prefixArchive scratch) 1 word =
      sccLookupTapes live word prefixArchive scratch := by
  funext port
  fin_cases port <;> rfl

private theorem sccLookupSet2 (live value prefixArchive scratch word : SccLookupWord) :
    Function.update (sccLookupTapes live value prefixArchive scratch) 2 word =
      sccLookupTapes live value word scratch := by
  funext port
  fin_cases port <;> rfl

private theorem sccLookupSet3 (live value prefixArchive scratch word : SccLookupWord) :
    Function.update (sccLookupTapes live value prefixArchive scratch) 3 word =
      sccLookupTapes live value prefixArchive word := by
  funext port
  fin_cases port <;> rfl

private theorem sccLookupKeyAppend (rank : ℕ) (rest : SccLookupWord) :
    sccLookupKey rank ++ rest = List.replicate rank sccLookupTally ++ sccLookupEnd :: rest := by
  simp only [sccLookupKey,List.append_assoc,List.singleton_append]

private theorem sccLookupKeyLength (rank : ℕ) : (sccLookupKey rank).length = rank+1 := by
  simp [sccLookupKey]

private def sccLookupRunCount (rank : ℕ) (body : SccLookupWord) :
    SccLookupRun (sccLookupCfg (some .readCount) (sccLookupKey rank++body) [] [] [])
      (sccLookupCfg (some .choose) body (List.replicate rank sccLookupTally) [] []) (rank+1) := by
  let tapes := sccLookupTapes (sccLookupKey rank++body) [] [] []
  have moved := sccLookupCount.runUnary (host := sccLookupProgram) rfl sccLookupTally rank
    (sccLookupEnd::body) tapes (sccLookupKeyAppend rank body) rfl rfl
  change SccLookupRun (sccLookupCfg (some .readCount) (sccLookupKey rank++body) [] [] [])
    (⟨some .choose,none,Function.update (Function.update tapes 1 ((List.replicate rank sccLookupTally).reverse++[]))
      0 body⟩ : SccLookupHost.Cfg) (rank+1) at moved
  simpa only [tapes,List.reverse_replicate,List.append_nil,sccLookupSet0,sccLookupSet1,sccLookupCfg] using moved

private def sccLookupChooseMore (live count archive : SccLookupWord) :
    SccLookupRun (sccLookupCfg (some .choose) live (sccLookupTally :: count) archive [])
      (sccLookupCfg (some .skipKey) live count archive []) 1 := by
  apply sccLookupOne
  change some (⟨some .skipKey,none,Function.update (sccLookupTapes live (sccLookupTally::count) archive []) 1 count⟩ :
    SccLookupHost.Cfg) = _
  rw [sccLookupSet1]
  rfl

private def sccLookupChooseFound (live archive : SccLookupWord) :
    SccLookupRun (sccLookupCfg (some .choose) live [] archive [])
      (sccLookupCfg (some .findKey) live [] archive []) 1 := by
  apply sccLookupOne
  change some (⟨some .findKey,none,Function.update (sccLookupTapes live [] archive []) 1 []⟩ : SccLookupHost.Cfg) = _
  rw [sccLookupSet1]
  rfl

private def sccLookupArchiveField (first last : SccLookupLabel) (rank : ℕ) (live count archive : SccLookupWord)
    (on : sccLookupProgram first =
      (sccLookupMove 0 2 (by decide) (some sccLookupEnd) [sccLookupEnd] first (some last)).code) :
    SccLookupRun (sccLookupCfg (some first) (sccLookupKey rank++live) count archive [])
      (sccLookupCfg (some last) live count ((sccLookupKey rank).reverse++archive) []) ((sccLookupKey rank).length) := by
  let move := sccLookupMove 0 2 (by decide) (some sccLookupEnd) [sccLookupEnd] first (some last)
  let tapes := sccLookupTapes (sccLookupKey rank++live) count archive []
  have took := move.runUnary (host := sccLookupProgram) on sccLookupTally rank
    (sccLookupEnd::live) tapes (sccLookupKeyAppend rank live) rfl rfl
  change SccLookupRun (sccLookupCfg (some first) (sccLookupKey rank++live) count archive [])
    (⟨some last,none,Function.update (Function.update tapes 2
      ([sccLookupEnd]++(List.replicate rank sccLookupTally).reverse++archive)) 0 live⟩ : SccLookupHost.Cfg) (rank+1) at took
  rw [sccLookupKeyLength]
  simpa only [tapes,sccLookupKey,List.reverse_append,List.reverse_singleton,sccLookupSet2,sccLookupSet0,sccLookupCfg] using took

private def sccLookupSkip (before : List (ℕ × ℕ)) (live archive : SccLookupWord) :
    let words := steinerUnarySccLookupTable before
    SccLookupRun (sccLookupCfg (some .choose) (words++live) (List.replicate before.length sccLookupTally) archive [])
      (sccLookupCfg (some .choose) live [] (words.reverse++archive) []) (before.length+words.length) := by
  induction before generalizing archive with
  | nil =>
    have start : steinerUnarySccLookupTable [] = [] := rfl
    simp only [start,List.replicate_zero,List.nil_append,List.reverse_nil,List.length_nil,Nat.zero_add]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons head rest tail =>
    rcases head with ⟨key, value⟩
    let remaining := steinerUnarySccLookupTable rest ++ live
    let count := List.replicate rest.length sccLookupTally
    let keyWord := sccLookupKey key
    let valueWord := sccLookupKey value
    have choose := sccLookupChooseMore (keyWord++(valueWord++remaining)) count archive
    have keyScan := sccLookupArchiveField .skipKey .skipValue key (valueWord++remaining) count archive rfl
    have valueScan := sccLookupArchiveField .skipValue .choose value remaining count (keyWord.reverse++archive) rfl
    have later := tail (valueWord.reverse++(keyWord.reverse++archive))
    have run := sccLookupThen (sccLookupThen (sccLookupThen choose keyScan) valueScan) later
    simp only [sccLookupTableCons,List.append_assoc,List.reverse_append,List.length_append,List.length_cons,List.replicate_succ]
    have bound : 1+keyWord.length+valueWord.length+(rest.length+(steinerUnarySccLookupTable rest).length) =
      rest.length+1+(keyWord.length+(valueWord.length+(steinerUnarySccLookupTable rest).length)) := by omega
    rw [bound] at run
    simpa only [remaining,count,keyWord,valueWord,List.append_assoc] using run

private def sccLookupFind (key value : ℕ) (rest archive : SccLookupWord) :
    let K := sccLookupKey key
    let V := sccLookupKey value
    SccLookupRun (sccLookupCfg (some .choose) (K++(V++rest)) [] archive [])
      (sccLookupCfg (some .restoreTable) rest V (V.reverse++(K.reverse++archive)) []) (K.length+4*V.length+4) := by
  intro K V
  let savedKey := K.reverse++archive
  let tallies := List.replicate value sccLookupTally
  have choose := sccLookupChooseFound (K++(V++rest)) archive
  have keepKey := sccLookupArchiveField .findKey .findValue key (V++rest) [] archive rfl
  let tapes := sccLookupTapes (V++rest) [] savedKey []
  have found := sccLookupFindValue.runUnary (host := sccLookupProgram) rfl sccLookupTally value
    (sccLookupEnd::rest) tapes (sccLookupKeyAppend value rest) rfl rfl
  change SccLookupRun (sccLookupCfg (some .findValue) (V++rest) [] savedKey [])
    (⟨some .markEnd,none,Function.update (Function.update tapes 3 (tallies.reverse++[])) 0 rest⟩ : SccLookupHost.Cfg)
    (value+1) at found
  simp only [tapes,tallies,List.reverse_replicate,List.append_nil,sccLookupSet3,sccLookupSet0] at found
  have mark : SccLookupRun (sccLookupCfg (some .markEnd) rest [] savedKey tallies)
      (sccLookupCfg (some .placeValue) rest [sccLookupEnd] savedKey tallies) 1 := by
    apply sccLookupOne
    change some (⟨some .placeValue,none,Function.update (sccLookupTapes rest [] savedKey tallies) 1 [sccLookupEnd]⟩ :
      SccLookupHost.Cfg) = _
    rw [sccLookupSet1]
    rfl
  let placement := sccLookupTapes rest [sccLookupEnd] savedKey tallies
  have put := sccLookupPlaceValue.runAll (host := sccLookupProgram) rfl tallies placement rfl rfl
  change SccLookupRun (sccLookupCfg (some .placeValue) rest [sccLookupEnd] savedKey tallies)
    (⟨some .archiveValue,none,Function.update
      (Function.update placement 1 (tallies.reverse++[sccLookupEnd])) 3 []⟩ : SccLookupHost.Cfg) (tallies.length+1) at put
  simp only [placement,tallies,List.reverse_replicate,List.length_replicate,sccLookupSet1,sccLookupSet3] at put
  have copied := sccLookupCopy.run (host := sccLookupProgram) rfl rfl V
    (sccLookupTapes rest V savedKey []) rfl rfl
  change SccLookupRun (sccLookupCfg (some .archiveValue) rest V savedKey [])
    (⟨some .restoreTable,none,Function.update (sccLookupTapes rest V savedKey []) 2 (V.reverse++savedKey)⟩ :
      SccLookupHost.Cfg) (2*V.length+2) at copied
  rw [sccLookupSet2] at copied
  have run := sccLookupThen (sccLookupThen (sccLookupThen (sccLookupThen (sccLookupThen choose keepKey) found) mark)
    put) copied
  change SccLookupRun (sccLookupCfg (some .choose) (K++(V++rest)) [] archive [])
    (sccLookupCfg (some .restoreTable) rest V (V.reverse++(K.reverse++archive)) [])
    (1+K.length+(value+1)+1+(value+1)+(2*V.length+2)) at run
  have size : V.length = value+1 := sccLookupKeyLength value
  have clock : 1+K.length+(value+1)+1+(value+1)+(2*V.length+2) = K.length+4*V.length+4 := by omega
  rw [clock] at run
  exact run

private def sccLookupRestoreAll (prefixWord rest value : SccLookupWord) :
    SccLookupRun (sccLookupCfg (some .restoreTable) rest value prefixWord.reverse [])
      (steinerUnarySccLabelLookupHalted (prefixWord++rest) value) (prefixWord.length+1) := by
  let tapes := sccLookupTapes rest value prefixWord.reverse []
  have restored := sccLookupRestore.runAll (host := sccLookupProgram) rfl prefixWord.reverse tapes rfl rfl
  change SccLookupRun (sccLookupCfg (some .restoreTable) rest value prefixWord.reverse [])
    (⟨none,none,Function.update (Function.update tapes 0 (prefixWord.reverse.reverse++rest)) 2 []⟩ : SccLookupHost.Cfg)
    (prefixWord.reverse.length+1) at restored
  simpa only [tapes,List.reverse_reverse,List.length_reverse,sccLookupSet0,sccLookupSet2,steinerUnarySccLabelLookupHalted,
    sccLookupCfg] using restored

/-- The lookup takes linear time in the rank and table prefix. -/
noncomputable def steinerUnarySccLabelLookupClock : Polynomial ℕ := Polynomial.C 5*Polynomial.X+Polynomial.C 6

/-- Read the row at the given prefix length. The table and opaque suffix
are restored exactly on tape zero. The representative is returned on tape one. -/
def steinerUnarySccLabelLookupMachine_run (before : List (ℕ × ℕ)) (key value : ℕ)
    (after : List (ℕ × ℕ)) (suffix : SccLookupWord) :
    let rows := before++(key,value)::after
    let input := encodeSteinerUnarySccLabelLookup before.length rows suffix
    let size := (encodeSteinerUnarySccLabelLookup before.length rows []).length
    let original := steinerUnarySccLookupTable rows++sccLookupDivider::suffix
    SccLookupRun (initList steinerUnarySccLabelLookupMachine input)
      (steinerUnarySccLabelLookupHalted original (steinerUnarySccLabelLookupReply value))
      (steinerUnarySccLabelLookupClock.eval size) := by
  intro rows input size original
  let beforeWord := steinerUnarySccLookupTable before
  let keyWord := sccLookupKey key
  let valueWord := sccLookupKey value
  let afterWord := steinerUnarySccLookupTable after
  let rest := afterWord++sccLookupDivider::suffix
  let live := keyWord++(valueWord++rest)
  let prefixWord := beforeWord++(keyWord++valueWord)
  have shape : steinerUnarySccLookupTable rows = beforeWord++(keyWord++(valueWord++afterWord)) := by
    simp only [rows,sccLookupTableAppend,sccLookupTableCons,beforeWord,keyWord,valueWord,afterWord,List.append_assoc]
  have originalShape : original = beforeWord++live := by
    simp only [original,shape,live,rest,List.append_assoc]
  have count := sccLookupRunCount before.length (beforeWord++live)
  have skipped := sccLookupSkip before live []
  simp only [List.append_nil] at skipped
  have find := sccLookupFind key value rest beforeWord.reverse
  have restore := sccLookupRestoreAll prefixWord rest valueWord
  have archive : prefixWord.reverse = valueWord.reverse++(keyWord.reverse++beforeWord.reverse) := by
    simp only [prefixWord,List.reverse_append,List.append_assoc]
  rw [archive] at restore
  have begin : sccLookupCfg (some .readCount) (sccLookupKey before.length++(beforeWord++live)) [] [] [] =
      initList SccLookupHost input := by
    have encoded : input = sccLookupKey before.length++(beforeWord++live) := by
      simp only [input,encodeSteinerUnarySccLabelLookup,shape,live,rest,List.append_assoc]
    apply congrArg (TM2.Cfg.mk (some SccLookupLabel.readCount) none)
    funext i
    rw [encoded]
    fin_cases i <;> rfl
  have finished : prefixWord++rest = original := by
    rw [originalShape]
    simp only [prefixWord,live,List.append_assoc]
  rw [begin] at count
  rw [finished] at restore
  have run := sccLookupThen (sccLookupThen (sccLookupThen count skipped) find) restore
  change SccLookupRun (initList SccLookupHost input) (steinerUnarySccLabelLookupHalted original valueWord)
    (before.length+1+(before.length+beforeWord.length)+(keyWord.length+4*valueWord.length+4)+
      (prefixWord.length+1)) at run
  have prefixLength : prefixWord.length = beforeWord.length+keyWord.length+valueWord.length := by
    simp only [prefixWord,List.length_append]
    omega
  have total : size = before.length+beforeWord.length+keyWord.length+valueWord.length+afterWord.length+2 := by
    simp only [size,encodeSteinerUnarySccLabelLookup,shape,List.length_append,List.length_cons,List.length_nil,sccLookupKeyLength]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccLabelLookupClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- Query the native canonical table using the original vertex rank. -/
def encodeSteinerUnarySccCanonicalLabelLookup {n : ℕ} (graph : List (Fin n × Fin n))
    (v : Fin n) (suffix : SccLookupWord) : SccLookupWord :=
  sccLookupKey v.val ++ steinerUnarySccLabelTableAnswer graph ++ sccLookupDivider::suffix

/-- An original vertex reads its exact canonical SCC representative from the table built by the native constructor. -/
def steinerUnarySccLabelLookupMachine_run_canonical {n : ℕ} (graph : List (Fin n × Fin n))
    (v : Fin n) (suffix : SccLookupWord) :
    let input := encodeSteinerUnarySccCanonicalLabelLookup graph v suffix
    let size := (encodeSteinerUnarySccCanonicalLabelLookup graph v []).length
    SccLookupRun (initList steinerUnarySccLabelLookupMachine input)
      (steinerUnarySccLabelLookupHalted (steinerUnarySccLabelTableAnswer graph++sccLookupDivider::suffix)
        (steinerUnarySccLabelLookupReply (componentLabel graph.toFinset v).val))
      (steinerUnarySccLabelLookupClock.eval size) := by
  intro input size
  let root := (componentLabel graph.toFinset v).val
  let entries := (List.finRange n).map fun u => (u.val,(componentLabel graph.toFinset u).val)
  have entriesCount : entries.length = n := by simp [entries]
  have valid : v.val < entries.length := entriesCount.symm ▸ v.isLt
  have exactRow : entries[v.val] = (v.val,root) := by
    simp only [entries,List.getElem_map,List.getElem_finRange,root]
    rfl
  let before := entries.take v.val
  let after := entries.drop (v.val+1)
  have rank : before.length = v.val := by simp [before,entriesCount]
  have split : before++(v.val,root)::after = entries := by
    have original := List.take_append_drop v.val entries
    rw [List.drop_eq_getElem_cons valid,exactRow] at original
    exact original
  have table : steinerUnarySccLookupTable entries = steinerUnarySccLabelTableAnswer graph := by
    simp only [steinerUnarySccLookupTable,steinerUnarySccLabelTableAnswer,encodeSteinerUnaryCutRowStream,List.map_map]
    rfl
  have run := steinerUnarySccLabelLookupMachine_run before v.val root after suffix
  dsimp only at run
  rw [rank,split] at run
  change SccLookupRun (initList SccLookupHost
    (sccLookupKey v.val++steinerUnarySccLookupTable entries++sccLookupDivider::suffix))
    (steinerUnarySccLabelLookupHalted (steinerUnarySccLookupTable entries++sccLookupDivider::suffix)
      (steinerUnarySccLabelLookupReply root))
    (steinerUnarySccLabelLookupClock.eval (sccLookupKey v.val++steinerUnarySccLookupTable entries++[sccLookupDivider]).length) at run
  rw [table] at run
  exact run

end OnlineReachabilityPreservers
