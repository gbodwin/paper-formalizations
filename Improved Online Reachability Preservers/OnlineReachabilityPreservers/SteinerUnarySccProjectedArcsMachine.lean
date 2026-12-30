import OnlineReachabilityPreservers.SteinerUnarySccCrossingStreamMachine

/-! Extract projected adjacency rows while archiving the complete crossing records. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccProjectedArcsSymbol := SteinerGraphSeedStartSymbol
private abbrev SccProjectedArcsWord := List SccProjectedArcsSymbol
private abbrev SccProjectedArcsRecord (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
private def sccProjectedArcsDivider : SccProjectedArcsSymbol := steinerGraphSeedEarlyDivider
private def sccProjectedArcsEnd : SccProjectedArcsSymbol := steinerGraphSeedWordSymbol none
private def sccProjectedArcsTally : SccProjectedArcsSymbol := steinerGraphSeedWordSymbol (some true)
private def sccProjectedArcsKey (rank : ℕ) : SccProjectedArcsWord :=
  List.replicate rank sccProjectedArcsTally++[sccProjectedArcsEnd]

/-- Each complete original/projected record contributes its projected pair. -/
def steinerUnarySccProjectedArcsAnswer {n : ℕ} (rows : List (SccProjectedArcsRecord n)) : SccProjectedArcsWord :=
  encodeSteinerUnaryCutRowStream (rows.map Prod.snd)

private theorem sccProjectedArcsCutCons {n : ℕ} (row : Fin n × Fin n) (later : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (row::later) =
      encodeSteinerUnaryCutRowStream [row]++encodeSteinerUnaryCutRowStream later := by
  unfold encodeSteinerUnaryCutRowStream
  rw [show (row::later).map steinerUnaryArcValues = [steinerUnaryArcValues row]++later.map steinerUnaryArcValues from rfl,
    encodeSteinerUnaryArcRows_append,List.map_append]
  rfl

private theorem sccProjectedArcsPairShape {n : ℕ} (pair : Fin n × Fin n) :
    encodeSteinerUnaryCutRowStream [pair] = sccProjectedArcsKey pair.1.val++sccProjectedArcsKey pair.2.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,List.map_nil,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,
    List.map_replicate,sccProjectedArcsKey,sccProjectedArcsTally,sccProjectedArcsEnd,
    List.append_assoc,List.map_cons,List.map_nil,List.cons_append,List.nil_append]

private theorem sccProjectedArcsRecordCons {n : ℕ} (row : SccProjectedArcsRecord n)
    (later : List (SccProjectedArcsRecord n)) :
    encodeSteinerUnarySccProjectionRecords (row::later) =
      (encodeSteinerUnaryCutRowStream [row.1]++encodeSteinerUnaryCutRowStream [row.2])++
        encodeSteinerUnarySccProjectionRecords later := by
  rcases row with ⟨_,_⟩
  rfl

private theorem sccProjectedArcsReverseStep (rank : ℕ) (saved : SccProjectedArcsWord) :
    (sccProjectedArcsKey rank).reverse++sccProjectedArcsTally::saved =
      (sccProjectedArcsKey (rank+1)).reverse++saved := by
  have shape : sccProjectedArcsKey (rank+1) = sccProjectedArcsTally::sccProjectedArcsKey rank := rfl
  rw [shape,List.reverse_cons,List.append_assoc,List.singleton_append]

private instance : DecidableEq SccProjectedArcsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccProjectedArcsSymbol := steinerUnarySccCrossingStreamMachine.Γk₀Fin

private inductive SccProjectedArcsField where
  | originalSource | originalTarget | projectedSource | projectedTarget
  deriving DecidableEq

private instance : Fintype SccProjectedArcsField where
  elems := {.originalSource,.originalTarget,.projectedSource,.projectedTarget}
  complete field := by cases field <;> decide

private def sccProjectedArcsRetain : SccProjectedArcsField → Bool
  | .originalSource | .originalTarget => false
  | .projectedSource | .projectedTarget => true

private inductive SccProjectedArcsLabel where
  | next
  | field (part : SccProjectedArcsField)
  | finish
  deriving Fintype

private def sccProjectedArcsAfter : SccProjectedArcsField → SccProjectedArcsLabel
  | .originalSource => .field .originalTarget
  | .originalTarget => .field .projectedSource
  | .projectedSource => .field .projectedTarget
  | .projectedTarget => .next

private abbrev SccProjectedArcsRegister := Option SccProjectedArcsSymbol
private abbrev SccProjectedArcsCode :=
  StackMachineTag.Program (Fin 4) SccProjectedArcsSymbol SccProjectedArcsLabel SccProjectedArcsRegister

private def sccProjectedArcsNext (label : SccProjectedArcsLabel) : SccProjectedArcsCode :=
  load (fun _ => none) (goto fun _ => label)

private def sccProjectedArcsSave (field : SccProjectedArcsField) (symbol : SccProjectedArcsSymbol)
    (successor : SccProjectedArcsLabel) : SccProjectedArcsCode :=
  push 2 (fun _ => symbol) <|
    if sccProjectedArcsRetain field then push 3 (fun _ => symbol) (sccProjectedArcsNext successor)
    else sccProjectedArcsNext successor

private def sccProjectedArcsFinish :
    StackPrefixMove (Fin 4) SccProjectedArcsSymbol SccProjectedArcsLabel SccProjectedArcsRegister where
  source := 3
  destination := 1
  apart := by decide
  delimiter := none
  insert := []
  again := .finish
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccProjectedArcsProgram : SccProjectedArcsLabel → SccProjectedArcsCode
  | .next => peek 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some sccProjectedArcsDivider))
        (sccProjectedArcsNext .finish) (sccProjectedArcsNext (.field .originalSource))
  | .field part => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some sccProjectedArcsTally))
        (sccProjectedArcsSave part sccProjectedArcsTally (.field part))
        (sccProjectedArcsSave part sccProjectedArcsEnd (sccProjectedArcsAfter part))
  | .finish => sccProjectedArcsFinish.code

/-- Copy the projected fields to the adjacency tape and archive each complete original record. -/
abbrev steinerUnarySccProjectedArcsMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := SccProjectedArcsSymbol
  Λ := SccProjectedArcsLabel
  σ := SccProjectedArcsRegister
  main := .next
  initialState := none
  m := sccProjectedArcsProgram

private abbrev SccProjectedArcsHost := steinerUnarySccProjectedArcsMachine
private abbrev SccProjectedArcsTapes := Fin 4 → SccProjectedArcsWord

private def sccProjectedArcsTapes (input output archive reversed : SccProjectedArcsWord) : SccProjectedArcsTapes :=
  ![input,output,archive,reversed]

private def sccProjectedArcsCfg (label : Option SccProjectedArcsLabel) (input output archive reversed : SccProjectedArcsWord) :
    SccProjectedArcsHost.Cfg := ⟨label,none,sccProjectedArcsTapes input output archive reversed⟩

private abbrev SccProjectedArcsRun (first last : SccProjectedArcsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccProjectedArcsHost.step first (some last) ticks

/-- The adjacency rows, reversed complete record archive, and following word are on tapes 1, 2, and 0. -/
def steinerUnarySccProjectedArcsHalted (following answer archive : SccProjectedArcsWord) :
    steinerUnarySccProjectedArcsMachine.Cfg :=
  sccProjectedArcsCfg none following answer archive []

private def sccProjectedArcsOne {first last : SccProjectedArcsHost.Cfg}
    (step : SccProjectedArcsHost.step first = some last) : SccProjectedArcsRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccProjectedArcsThen {first middle last : SccProjectedArcsHost.Cfg} {x y : ℕ}
    (before : SccProjectedArcsRun first middle x) (after : SccProjectedArcsRun middle last y) :
    SccProjectedArcsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccProjectedArcsSetInput (input output archive reversed word : SccProjectedArcsWord) :
    Function.update (sccProjectedArcsTapes input output archive reversed) 0 word =
      sccProjectedArcsTapes word output archive reversed := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectedArcsSetOutput (input output archive reversed word : SccProjectedArcsWord) :
    Function.update (sccProjectedArcsTapes input output archive reversed) 1 word =
      sccProjectedArcsTapes input word archive reversed := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectedArcsSetArchive (input output archive reversed word : SccProjectedArcsWord) :
    Function.update (sccProjectedArcsTapes input output archive reversed) 2 word =
      sccProjectedArcsTapes input output word reversed := by
  funext i
  fin_cases i <;> rfl

private theorem sccProjectedArcsSetReversed (input output archive reversed word : SccProjectedArcsWord) :
    Function.update (sccProjectedArcsTapes input output archive reversed) 3 word =
      sccProjectedArcsTapes input output archive word := by
  funext i
  fin_cases i <;> rfl

private def sccProjectedArcsFieldStep (field : SccProjectedArcsField) (last : Bool)
    (later archive reversed : SccProjectedArcsWord) :
    let symbol := if last then sccProjectedArcsEnd else sccProjectedArcsTally
    SccProjectedArcsRun (sccProjectedArcsCfg (some (.field field)) (symbol::later) [] archive reversed)
      (sccProjectedArcsCfg (some (if last then sccProjectedArcsAfter field else .field field)) later []
        (symbol::archive) (if sccProjectedArcsRetain field then symbol::reversed else reversed)) 1 := by
  intro symbol
  apply sccProjectedArcsOne
  change some (TM2.stepAux (sccProjectedArcsProgram (.field field)) none
    (sccProjectedArcsTapes (symbol::later) [] archive reversed)) = _
  have read : sccProjectedArcsTapes (symbol::later) [] archive reversed 0 = symbol::later := rfl
  simp only [sccProjectedArcsProgram,TM2.stepAux,read,List.head?_cons,List.tail_cons,id_eq]
  have onArchive (input output archive reversed : SccProjectedArcsWord) :
      sccProjectedArcsTapes input output archive reversed 2 = archive := rfl
  have onReversed (input output archive reversed : SccProjectedArcsWord) :
      sccProjectedArcsTapes input output archive reversed 3 = reversed := rfl
  cases field <;> cases last <;>
    simp [symbol,sccProjectedArcsSave,sccProjectedArcsRetain,sccProjectedArcsNext,sccProjectedArcsCfg,
      sccProjectedArcsEnd,sccProjectedArcsTally,steinerGraphSeedWordSymbol,TM2.stepAux,sccProjectedArcsSetInput,
      sccProjectedArcsSetArchive,sccProjectedArcsSetReversed,onArchive,onReversed] <;> rfl

private def sccProjectedArcsFieldRun (field : SccProjectedArcsField) (rank : ℕ)
    (later archive reversed : SccProjectedArcsWord) :
    SccProjectedArcsRun (sccProjectedArcsCfg (some (.field field)) (sccProjectedArcsKey rank++later) [] archive reversed)
      (sccProjectedArcsCfg (some (sccProjectedArcsAfter field)) later [] ((sccProjectedArcsKey rank).reverse++archive)
        (if sccProjectedArcsRetain field then (sccProjectedArcsKey rank).reverse++reversed else reversed)) (rank+1) := by
  induction rank generalizing archive reversed with
  | zero => exact sccProjectedArcsFieldStep field true later archive reversed
  | succ rank induction =>
    let pending := sccProjectedArcsKey rank++later
    have tick := sccProjectedArcsFieldStep field false pending archive reversed
    have run := sccProjectedArcsThen tick
      (induction (sccProjectedArcsTally::archive)
        (if sccProjectedArcsRetain field then sccProjectedArcsTally::reversed else reversed))
    change SccProjectedArcsRun (sccProjectedArcsCfg (some (.field field)) (sccProjectedArcsTally::pending) [] archive reversed)
      (sccProjectedArcsCfg (some (sccProjectedArcsAfter field)) later [] ((sccProjectedArcsKey (rank+1)).reverse++archive)
        (if sccProjectedArcsRetain field then (sccProjectedArcsKey (rank+1)).reverse++reversed else reversed)) (rank+1+1)
    cases part : sccProjectedArcsRetain field <;>
      simpa only [part,Bool.false_eq_true,ite_false,ite_true,sccProjectedArcsReverseStep,Nat.add_comm 1] using run

private theorem sccProjectedArcsSingleton {n : ℕ} (row : SccProjectedArcsRecord n) :
    encodeSteinerUnarySccProjectionRecords [row] =
      encodeSteinerUnaryCutRowStream [row.1]++encodeSteinerUnaryCutRowStream [row.2] := by
  rcases row with ⟨original,projected⟩
  simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_nil,List.flatMap_cons,List.append_nil]

private theorem sccProjectedArcsRecordShape {n : ℕ} (row : SccProjectedArcsRecord n) :
    encodeSteinerUnarySccProjectionRecords [row] =
      (sccProjectedArcsKey row.1.1.val++sccProjectedArcsKey row.1.2.val)++
        (sccProjectedArcsKey row.2.1.val++sccProjectedArcsKey row.2.2.val) := by
  rw [sccProjectedArcsSingleton,sccProjectedArcsPairShape,sccProjectedArcsPairShape]

private def sccProjectedArcsRecordRun {n : ℕ} (row : SccProjectedArcsRecord n)
    (pending archived held : SccProjectedArcsWord) :
    let full := encodeSteinerUnarySccProjectionRecords [row]
    let projected := encodeSteinerUnaryCutRowStream [row.2]
    SccProjectedArcsRun
      (sccProjectedArcsCfg (some (.field .originalSource)) (full++pending) [] archived held)
      (sccProjectedArcsCfg (some .next) pending [] (full.reverse++archived) (projected.reverse++held))
      full.length := by
  intro full projected
  let source := row.1.1.val
  let target := row.1.2.val
  let left := row.2.1.val
  let right := row.2.2.val
  let saveSource := (sccProjectedArcsKey source).reverse++archived
  let saveTarget := (sccProjectedArcsKey target).reverse++saveSource
  let saveLeft := (sccProjectedArcsKey left).reverse++saveTarget
  let projectLeft := (sccProjectedArcsKey left).reverse++held
  have first := sccProjectedArcsFieldRun .originalSource source
    (sccProjectedArcsKey target++(sccProjectedArcsKey left++(sccProjectedArcsKey right++pending))) archived held
  have second := sccProjectedArcsFieldRun .originalTarget target
    (sccProjectedArcsKey left++(sccProjectedArcsKey right++pending)) saveSource held
  have third := sccProjectedArcsFieldRun .projectedSource left (sccProjectedArcsKey right++pending) saveTarget held
  have fourth := sccProjectedArcsFieldRun .projectedTarget right pending saveLeft projectLeft
  have run := sccProjectedArcsThen (sccProjectedArcsThen first second) (sccProjectedArcsThen third fourth)
  have fullShape : full = (sccProjectedArcsKey source++sccProjectedArcsKey target)++
      (sccProjectedArcsKey left++sccProjectedArcsKey right) := sccProjectedArcsRecordShape row
  have projectedShape : projected = sccProjectedArcsKey left++sccProjectedArcsKey right := sccProjectedArcsPairShape row.2
  rw [fullShape,projectedShape]
  simp only [List.length_append,List.reverse_append,List.append_assoc]
  have lengthOfKey (rank : ℕ) : (sccProjectedArcsKey rank).length = rank+1 := by simp [sccProjectedArcsKey]
  simp only [lengthOfKey]
  simpa only [saveLeft,saveTarget,saveSource,projectLeft,sccProjectedArcsAfter,sccProjectedArcsRetain,
    ite_true,Nat.add_assoc] using run

private def sccProjectedArcsGate (queue archived reversed : SccProjectedArcsWord) (finished : Bool)
    (isBoundary : decide (queue.head? = some sccProjectedArcsDivider) = finished) :
    SccProjectedArcsRun (sccProjectedArcsCfg (some .next) queue [] archived reversed)
      (sccProjectedArcsCfg (some (if finished then .finish else .field .originalSource)) queue [] archived reversed) 1 := by
  apply sccProjectedArcsOne
  change some (TM2.stepAux (sccProjectedArcsProgram .next) none (sccProjectedArcsTapes queue [] archived reversed)) = _
  simp only [sccProjectedArcsProgram,TM2.stepAux,show sccProjectedArcsTapes queue [] archived reversed 0 = queue by rfl,
    id_eq,isBoundary]
  cases finished <;> rfl

private def sccProjectedArcsFinishRun (queue archived reversed : SccProjectedArcsWord) :
    SccProjectedArcsRun (sccProjectedArcsCfg (some .finish) queue [] archived reversed)
      (steinerUnarySccProjectedArcsHalted queue reversed.reverse archived) (reversed.length+1) := by
  let tapes := sccProjectedArcsTapes queue [] archived reversed
  have run := sccProjectedArcsFinish.runAll (host := sccProjectedArcsProgram) rfl reversed tapes rfl rfl
  change SccProjectedArcsRun (sccProjectedArcsCfg (some .finish) queue [] archived reversed)
    ⟨none,none,Function.update (Function.update tapes 1 ([]++reversed.reverse++[])) 3 []⟩
    (reversed.length+1) at run
  simpa only [tapes,List.nil_append,List.append_nil,sccProjectedArcsSetOutput,sccProjectedArcsSetReversed,
    steinerUnarySccProjectedArcsHalted,sccProjectedArcsCfg] using run

private theorem sccProjectedArcsHead {n : ℕ} (row : SccProjectedArcsRecord n) (queue : SccProjectedArcsWord) :
    decide ((encodeSteinerUnarySccProjectionRecords [row]++queue).head? = some sccProjectedArcsDivider) = false := by
  rw [sccProjectedArcsRecordShape,List.append_assoc]
  generalize row.1.1.val = rank
  cases rank <;> rfl

private theorem sccProjectedArcsCons {n : ℕ} (row : SccProjectedArcsRecord n) (rows : List (SccProjectedArcsRecord n)) :
    steinerUnarySccProjectedArcsAnswer (row::rows) =
      encodeSteinerUnaryCutRowStream [row.2]++steinerUnarySccProjectedArcsAnswer rows := by
  simp only [steinerUnarySccProjectedArcsAnswer,List.map_cons,sccProjectedArcsCutCons row.2 (rows.map Prod.snd)]

private def sccProjectedArcsLoop {n : ℕ} (rows : List (SccProjectedArcsRecord n))
    (suffix archived reversed : SccProjectedArcsWord) :
    let raw := encodeSteinerUnarySccProjectionRecords rows
    let result := steinerUnarySccProjectedArcsAnswer rows
    SccProjectedArcsRun (sccProjectedArcsCfg (some .next) (encodeSteinerUnarySccCrossingStream rows suffix) [] archived reversed)
      (steinerUnarySccProjectedArcsHalted (sccProjectedArcsDivider::suffix) (reversed.reverse++result)
        (raw.reverse++archived)) (3*raw.length+reversed.length+2) := by
  intro raw result
  induction rows generalizing archived reversed with
  | nil =>
    have gate := sccProjectedArcsGate (sccProjectedArcsDivider::suffix) archived reversed true rfl
    have run := sccProjectedArcsThen gate (sccProjectedArcsFinishRun (sccProjectedArcsDivider::suffix) archived reversed)
    change SccProjectedArcsRun (sccProjectedArcsCfg (some .next) (sccProjectedArcsDivider::suffix) [] archived reversed)
      (steinerUnarySccProjectedArcsHalted (sccProjectedArcsDivider::suffix) (reversed.reverse++[]) ([]++archived))
      (0+reversed.length+2)
    simpa only [Nat.zero_add,Nat.add_comm 1,Nat.add_assoc,List.append_nil,List.nil_append] using run
  | cons row rows induction =>
    let firstWord := encodeSteinerUnarySccProjectionRecords [row]
    let firstProjected := encodeSteinerUnaryCutRowStream [row.2]
    let remaining := encodeSteinerUnarySccProjectionRecords rows
    let queue := encodeSteinerUnarySccCrossingStream rows suffix
    have firstShape : firstWord = encodeSteinerUnaryCutRowStream [row.1]++firstProjected :=
      sccProjectedArcsSingleton row
    have rawShape : raw = firstWord++remaining := by
      rw [firstShape]
      exact sccProjectedArcsRecordCons row rows
    have queueShape : encodeSteinerUnarySccCrossingStream (row::rows) suffix = firstWord++queue := by
      change raw++sccProjectedArcsDivider::suffix = firstWord++(remaining++sccProjectedArcsDivider::suffix)
      rw [rawShape,List.append_assoc]
    have gate := sccProjectedArcsGate (firstWord++queue) archived reversed false (sccProjectedArcsHead row queue)
    have one := sccProjectedArcsRecordRun row queue archived reversed
    have rest := induction (firstWord.reverse++archived) (firstProjected.reverse++reversed)
    have run := sccProjectedArcsThen (sccProjectedArcsThen gate one) rest
    have out : (firstProjected.reverse++reversed).reverse++steinerUnarySccProjectedArcsAnswer rows =
        reversed.reverse++result := by
      change _ = reversed.reverse++steinerUnarySccProjectedArcsAnswer (row::rows)
      rw [sccProjectedArcsCons]
      simp only [List.reverse_append,List.reverse_reverse,List.append_assoc,firstProjected]
    have archive : remaining.reverse++(firstWord.reverse++archived) = raw.reverse++archived := by
      rw [rawShape,List.reverse_append,List.append_assoc]
    rw [out,archive] at run
    have projectedSize : firstProjected.length ≤ firstWord.length := by
      rw [firstShape,List.length_append]
      exact Nat.le_add_left _ _
    have positive : 1 ≤ firstWord.length := by
      rw [show firstWord = _ from sccProjectedArcsRecordShape row]
      simp only [List.length_append,sccProjectedArcsKey,List.length_replicate,List.length_singleton]
      omega
    rw [queueShape]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 1+firstWord.length+(3*remaining.length+(firstProjected.reverse++reversed).length+2) ≤
      3*raw.length+reversed.length+2
    rw [rawShape,List.length_append]
    simp only [List.length_append,List.length_reverse]
    omega

/-- One scan copies the records, and one backward pass returns the projected pairs in order. -/
noncomputable def steinerUnarySccProjectedArcsClock : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X+Polynomial.C 2

/-- Read the complete crossing records in order and return their adjacency word with the complete archive. -/
def steinerUnarySccProjectedArcsMachine_run {n : ℕ} (rows : List (SccProjectedArcsRecord n))
    (suffix : SccProjectedArcsWord) :
    let input := encodeSteinerUnarySccCrossingStream rows suffix
    let raw := encodeSteinerUnarySccProjectionRecords rows
    SccProjectedArcsRun (initList steinerUnarySccProjectedArcsMachine input)
      (steinerUnarySccProjectedArcsHalted (sccProjectedArcsDivider::suffix)
        (steinerUnarySccProjectedArcsAnswer rows) raw.reverse)
      (steinerUnarySccProjectedArcsClock.eval raw.length) := by
  intro input raw
  have initial : initList SccProjectedArcsHost input = sccProjectedArcsCfg (some .next) input [] [] [] := by
    apply congrArg (fun tapes : SccProjectedArcsTapes => (⟨some .next,none,tapes⟩ : SccProjectedArcsHost.Cfg))
    funext port
    fin_cases port <;> rfl
  rw [initial]
  simpa only [steinerUnarySccProjectedArcsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,List.reverse_nil,List.nil_append,List.append_nil,List.length_nil,Nat.add_zero] using
      sccProjectedArcsLoop rows suffix [] []

end OnlineReachabilityPreservers
