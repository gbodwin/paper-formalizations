import OnlineReachabilityPreservers.SteinerUnaryIntervalRowsMachine
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Count a native interval vertex list and return its first vertex, if any. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev IntervalVertexSummarySymbol := SteinerGraphSeedStartSymbol
private abbrev IntervalVertexSummaryWord := List IntervalVertexSummarySymbol
private def intervalVertexSummaryTally : IntervalVertexSummarySymbol := steinerGraphSeedWordSymbol (some true)
private def intervalVertexSummaryEnd : IntervalVertexSummarySymbol := steinerGraphSeedWordSymbol none
private def intervalVertexSummaryPresent (present : Bool) : IntervalVertexSummarySymbol := Sum.inr (Sum.inl present)
private def intervalVertexSummaryTallies (value : ℕ) : IntervalVertexSummaryWord := List.replicate value intervalVertexSummaryTally
private def intervalVertexSummaryField (value : ℕ) : IntervalVertexSummaryWord := intervalVertexSummaryTallies value++[intervalVertexSummaryEnd]

/-- A count field, followed by absence or the first vertex's exact unary field. -/
def steinerUnaryIntervalVertexSummaryReply {n : ℕ} (count : ℕ) (first : Option (Fin n)) : IntervalVertexSummaryWord :=
  intervalVertexSummaryField count++match first with
    | none => [intervalVertexSummaryPresent false]
    | some v => intervalVertexSummaryPresent true::intervalVertexSummaryField v.val

/-- Use the native interval loop's output code for diagonal pairs. -/
def encodeSteinerUnaryIntervalVertexSummary {n : ℕ} (vertices : List (Fin n)) : IntervalVertexSummaryWord :=
  encodeSteinerUnaryCutRowStream (vertices.map fun v => (v,v))

private theorem intervalVertexSummaryRows_cons {n : ℕ} (row : Fin n × Fin n) (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (row::rows) = intervalVertexSummaryField row.1.val++
      (intervalVertexSummaryField row.2.val++encodeSteinerUnaryCutRowStream rows) := by
  unfold encodeSteinerUnaryCutRowStream
  rw [List.map_cons,show steinerUnaryArcValues row = (row.1.val,row.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
  simp only [intervalVertexSummaryField,intervalVertexSummaryTallies,intervalVertexSummaryTally,intervalVertexSummaryEnd,
    List.map_append,List.map_replicate,List.map_cons,List.append_assoc,List.cons_append,List.nil_append]

private instance : DecidableEq IntervalVertexSummarySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype IntervalVertexSummarySymbol := steinerUnaryIntervalRowsMachine.Γk₀Fin

private inductive IntervalVertexSummaryLabel where
  | start | first
  | scan (target : Bool)
  | writeVertex | restoreVertex | markCount | restoreCount
  deriving Fintype

private abbrev IntervalVertexSummaryRegister := Option IntervalVertexSummarySymbol
private abbrev IntervalVertexSummaryCode := StackMachineTag.Program (Fin 3) IntervalVertexSummarySymbol
  IntervalVertexSummaryLabel IntervalVertexSummaryRegister

private def intervalVertexSummaryMove (source destination : Fin 3) (apart : source ≠ destination)
    (delimiter : Option IntervalVertexSummarySymbol) (insert : IntervalVertexSummaryWord) (again : IntervalVertexSummaryLabel)
    (after : Option IntervalVertexSummaryLabel) :
    StackPrefixMove (Fin 3) IntervalVertexSummarySymbol IntervalVertexSummaryLabel IntervalVertexSummaryRegister where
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

private def intervalVertexSummaryCopyFirst := intervalVertexSummaryMove 0 2 (by decide) (some intervalVertexSummaryEnd) []
  .first (some (.scan true))
private def intervalVertexSummaryRestoreVertex := intervalVertexSummaryMove 2 0 (by decide) none [intervalVertexSummaryPresent true]
  .restoreVertex (some .markCount)
private def intervalVertexSummaryRestoreCount := intervalVertexSummaryMove 1 0 (by decide) none [] .restoreCount none

private def intervalVertexSummaryNext (label : IntervalVertexSummaryLabel) : IntervalVertexSummaryCode :=
  load (fun _ => none) (goto fun _ => label)

private def intervalVertexSummaryProgram : IntervalVertexSummaryLabel → IntervalVertexSummaryCode
  | .start => peek 0 (fun _ => id) <|
      branch Option.isSome (intervalVertexSummaryNext .first)
        (push 0 (fun _ => intervalVertexSummaryPresent false) (intervalVertexSummaryNext .markCount))
  | .first => intervalVertexSummaryCopyFirst.code
  | .scan false => pop 0 (fun _ => id) <|
      branch Option.isSome
        (branch (fun seen => decide (seen = some intervalVertexSummaryEnd))
          (intervalVertexSummaryNext (.scan true)) (intervalVertexSummaryNext (.scan false)))
        (intervalVertexSummaryNext .writeVertex)
  | .scan true => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some intervalVertexSummaryEnd))
        (push 1 (fun _ => intervalVertexSummaryTally) (intervalVertexSummaryNext (.scan false)))
        (intervalVertexSummaryNext (.scan true))
  | .writeVertex => push 0 (fun _ => intervalVertexSummaryEnd) (intervalVertexSummaryNext .restoreVertex)
  | .restoreVertex => intervalVertexSummaryRestoreVertex.code
  | .markCount => push 0 (fun _ => intervalVertexSummaryEnd) (intervalVertexSummaryNext .restoreCount)
  | .restoreCount => intervalVertexSummaryRestoreCount.code

/-- The native scan returns the count and the first value of an encoded interval vertex list. -/
abbrev steinerUnaryIntervalVertexSummaryMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := IntervalVertexSummarySymbol
  Λ := IntervalVertexSummaryLabel
  main := .start
  σ := IntervalVertexSummaryRegister
  initialState := none
  m := intervalVertexSummaryProgram

private abbrev IntervalVertexSummaryHost := steinerUnaryIntervalVertexSummaryMachine
private def intervalVertexSummaryTapes (live count vertex : IntervalVertexSummaryWord) : Fin 3 → IntervalVertexSummaryWord :=
  fun k => if k = 0 then live else if k = 1 then count else vertex
private def intervalVertexSummaryCfg (label : Option IntervalVertexSummaryLabel) (live count vertex : IntervalVertexSummaryWord) :
    IntervalVertexSummaryHost.Cfg := ⟨label,none,intervalVertexSummaryTapes live count vertex⟩

private abbrev IntervalVertexSummaryRun (first last : IntervalVertexSummaryHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime IntervalVertexSummaryHost.step first (some last) ticks

private def intervalVertexSummaryOne {first last : IntervalVertexSummaryHost.Cfg}
    (step : IntervalVertexSummaryHost.step first = some last) : IntervalVertexSummaryRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def intervalVertexSummaryThen {first middle last : IntervalVertexSummaryHost.Cfg} {x y : ℕ}
    (before : IntervalVertexSummaryRun first middle x) (after : IntervalVertexSummaryRun middle last y) :
    IntervalVertexSummaryRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem intervalVertexSummarySetLive (live count vertex word : IntervalVertexSummaryWord) :
    Function.update (intervalVertexSummaryTapes live count vertex) 0 word = intervalVertexSummaryTapes word count vertex := by
  funext k
  fin_cases k <;> rfl
private theorem intervalVertexSummarySetCount (live count vertex word : IntervalVertexSummaryWord) :
    Function.update (intervalVertexSummaryTapes live count vertex) 1 word = intervalVertexSummaryTapes live word vertex := by
  funext k
  fin_cases k <;> rfl
private theorem intervalVertexSummarySetVertex (live count vertex word : IntervalVertexSummaryWord) :
    Function.update (intervalVertexSummaryTapes live count vertex) 2 word = intervalVertexSummaryTapes live count word := by
  funext k
  fin_cases k <;> rfl

private def intervalVertexSummaryStartEmpty : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .start) [] [] [])
    (intervalVertexSummaryCfg (some .markCount) [intervalVertexSummaryPresent false] [] []) 1 := by
  apply intervalVertexSummaryOne
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some IntervalVertexSummaryLabel.markCount) none)
  funext k
  fin_cases k <;> rfl

private def intervalVertexSummaryStartRow (first : IntervalVertexSummarySymbol) (tail : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .start) (first::tail) [] [])
      (intervalVertexSummaryCfg (some .first) (first::tail) [] []) 1 := intervalVertexSummaryOne rfl

private def intervalVertexSummarySaveFirst (value : ℕ) (live : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .first) (intervalVertexSummaryField value++live) [] [])
      (intervalVertexSummaryCfg (some (.scan true)) live [] (intervalVertexSummaryTallies value)) (value+1) := by
  let word := intervalVertexSummaryTallies value
  let tapes := intervalVertexSummaryTapes (intervalVertexSummaryField value++live) [] []
  have shape : tapes 0 = List.replicate value intervalVertexSummaryTally++intervalVertexSummaryEnd::live := by
    simp only [tapes,intervalVertexSummaryTapes,ite_true,intervalVertexSummaryField,intervalVertexSummaryTallies,
      List.append_assoc,List.singleton_append]
  have run := intervalVertexSummaryCopyFirst.runUnary (host := intervalVertexSummaryProgram) rfl intervalVertexSummaryTally value
    (intervalVertexSummaryEnd::live) tapes shape rfl rfl
  change IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .first) (intervalVertexSummaryField value++live) [] [])
    ⟨some (.scan true),none,Function.update (Function.update tapes 2 ([]++word.reverse++[])) 0 live⟩ (value+1) at run
  simpa only [intervalVertexSummaryCfg,tapes,word,intervalVertexSummaryTallies,List.reverse_replicate,List.nil_append,List.append_nil,
    intervalVertexSummarySetVertex,intervalVertexSummarySetLive] using run

private def intervalVertexSummarySkipTally (target : Bool) (live count vertex : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some (.scan target)) (intervalVertexSummaryTally::live) count vertex)
      (intervalVertexSummaryCfg (some (.scan target)) live count vertex) 1 := by
  cases target <;> apply intervalVertexSummaryOne <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ none)
    funext k
    fin_cases k <;> rfl

private def intervalVertexSummaryFieldDone (target : Bool) (live count vertex : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some (.scan target)) (intervalVertexSummaryEnd::live) count vertex)
      (intervalVertexSummaryCfg (some (.scan (!target))) live (if target then intervalVertexSummaryTally::count else count) vertex)
      1 := by
  cases target <;> apply intervalVertexSummaryOne <;> apply congrArg some
  all_goals
    apply congrArg (TM2.Cfg.mk _ none)
    funext k
    fin_cases k <;> rfl

private def intervalVertexSummaryScanField (target : Bool) (value : ℕ) (live count vertex : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some (.scan target)) (intervalVertexSummaryField value++live) count vertex)
      (intervalVertexSummaryCfg (some (.scan (!target))) live (if target then intervalVertexSummaryTally::count else count) vertex)
      (value+1) := by
  induction value with
  | zero => exact intervalVertexSummaryFieldDone target live count vertex
  | succ value ih =>
    have first := intervalVertexSummarySkipTally target (intervalVertexSummaryField value++live) count vertex
    have joined := intervalVertexSummaryThen first ih
    simpa only [intervalVertexSummaryField,intervalVertexSummaryTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1]
      using joined

private def intervalVertexSummaryScanDone (count vertex : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some (.scan false)) [] count vertex)
      (intervalVertexSummaryCfg (some .writeVertex) [] count vertex) 1 := by
  apply intervalVertexSummaryOne
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some IntervalVertexSummaryLabel.writeVertex) none)
  funext k
  fin_cases k <;> rfl

private def intervalVertexSummaryScanRows {n : ℕ} (rows : List (Fin n × Fin n)) (count : ℕ) (vertex : IntervalVertexSummaryWord) :
    let input := encodeSteinerUnaryCutRowStream rows
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some (.scan false)) input (intervalVertexSummaryTallies count) vertex)
      (intervalVertexSummaryCfg (some .writeVertex) [] (intervalVertexSummaryTallies (count+rows.length)) vertex) (input.length+1) := by
  induction rows generalizing count with
  | nil => exact intervalVertexSummaryScanDone (intervalVertexSummaryTallies count) vertex
  | cons row rest ih =>
    let next := encodeSteinerUnaryCutRowStream rest
    let tailField := intervalVertexSummaryField row.2.val
    have scanSource := intervalVertexSummaryScanField false row.1.val (tailField++next) (intervalVertexSummaryTallies count) vertex
    have scanTarget := intervalVertexSummaryScanField true row.2.val next (intervalVertexSummaryTallies count) vertex
    have scanRest := ih (count+1)
    have joined := intervalVertexSummaryThen (intervalVertexSummaryThen scanSource scanTarget) scanRest
    rw [intervalVertexSummaryRows_cons]
    simpa only [next,tailField,intervalVertexSummaryField,intervalVertexSummaryTallies,List.length_append,List.length_replicate,
      List.length_singleton,List.length_cons,List.length_nil,show count+1+rest.length = count+(rest.length+1) by omega,
      show row.1.val+1+(row.2.val+1)+((encodeSteinerUnaryCutRowStream rest).length+1) =
        row.1.val+1+(row.2.val+1+(encodeSteinerUnaryCutRowStream rest).length)+1 by omega] using joined

private def intervalVertexSummaryWriteVertex (count : ℕ) (value : ℕ) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .writeVertex) [] (intervalVertexSummaryTallies count)
      (intervalVertexSummaryTallies value))
      (intervalVertexSummaryCfg (some .markCount) (intervalVertexSummaryPresent true::intervalVertexSummaryField value)
        (intervalVertexSummaryTallies count) []) (value+2) := by
  let storedCount := intervalVertexSummaryTallies count
  let storedValue := intervalVertexSummaryTallies value
  let tapes := intervalVertexSummaryTapes [intervalVertexSummaryEnd] storedCount storedValue
  have mark : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .writeVertex) [] storedCount storedValue)
      (intervalVertexSummaryCfg (some .restoreVertex) [intervalVertexSummaryEnd] storedCount storedValue) 1 := by
    apply intervalVertexSummaryOne
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some IntervalVertexSummaryLabel.restoreVertex) none)
    funext k
    fin_cases k <;> rfl
  have move := intervalVertexSummaryRestoreVertex.runAll (host := intervalVertexSummaryProgram) rfl storedValue tapes rfl rfl
  change IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .restoreVertex) [intervalVertexSummaryEnd] storedCount storedValue)
    ⟨some .markCount,none,Function.update (Function.update tapes 0
      ([intervalVertexSummaryPresent true]++storedValue.reverse++[intervalVertexSummaryEnd])) 2 []⟩ (storedValue.length+1) at move
  have normalize : IntervalVertexSummaryRun
      (intervalVertexSummaryCfg (some .restoreVertex) [intervalVertexSummaryEnd] storedCount storedValue)
      (intervalVertexSummaryCfg (some .markCount) (intervalVertexSummaryPresent true::intervalVertexSummaryField value) storedCount [])
      (value+1) := by
    simpa only [intervalVertexSummaryCfg,tapes,storedValue,intervalVertexSummaryField,intervalVertexSummaryTallies,
      List.length_replicate,List.reverse_replicate,List.singleton_append,List.cons_append,List.nil_append,intervalVertexSummarySetLive,
      intervalVertexSummarySetVertex] using move
  have joined := intervalVertexSummaryThen mark normalize
  simpa only [storedCount,storedValue,show 1+(value+1) = value+2 by omega] using joined

private def intervalVertexSummaryWriteCount (count : ℕ) (reply : IntervalVertexSummaryWord) :
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .markCount) reply (intervalVertexSummaryTallies count) [])
      (intervalVertexSummaryCfg none (intervalVertexSummaryField count++reply) [] []) (count+2) := by
  let stored := intervalVertexSummaryTallies count
  let tapes := intervalVertexSummaryTapes (intervalVertexSummaryEnd::reply) stored []
  have mark : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .markCount) reply stored [])
      (intervalVertexSummaryCfg (some .restoreCount) (intervalVertexSummaryEnd::reply) stored []) 1 := by
    apply intervalVertexSummaryOne
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some IntervalVertexSummaryLabel.restoreCount) none)
    funext k
    fin_cases k <;> rfl
  have move := intervalVertexSummaryRestoreCount.runAll (host := intervalVertexSummaryProgram) rfl stored tapes rfl rfl
  change IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .restoreCount) (intervalVertexSummaryEnd::reply) stored [])
    ⟨none,none,Function.update (Function.update tapes 0 ([]++stored.reverse++intervalVertexSummaryEnd::reply)) 1 []⟩
    (stored.length+1) at move
  have done : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .restoreCount) (intervalVertexSummaryEnd::reply) stored [])
      (intervalVertexSummaryCfg none (intervalVertexSummaryField count++reply) [] []) (count+1) := by
    simpa only [intervalVertexSummaryCfg,tapes,stored,intervalVertexSummaryField,intervalVertexSummaryTallies,List.length_replicate,
      List.reverse_replicate,List.nil_append,List.append_assoc,List.singleton_append,intervalVertexSummarySetLive,
      intervalVertexSummarySetCount] using move
  have joined := intervalVertexSummaryThen mark done
  simpa only [stored,show 1+(count+1) = count+2 by omega] using joined

private theorem intervalVertexSummaryFieldLength (value : ℕ) : (intervalVertexSummaryField value).length = value+1 := by
  simp only [intervalVertexSummaryField,intervalVertexSummaryTallies,List.length_append,List.length_replicate,List.length_singleton]

/-- The encoded vertex contributes its two unary fields, including both delimiters. -/
theorem encodeSteinerUnaryIntervalVertexSummary_cons_length {n : ℕ} (v : Fin n) (rest : List (Fin n)) :
    (encodeSteinerUnaryIntervalVertexSummary (v::rest)).length =
      2*(v.val+1)+(encodeSteinerUnaryIntervalVertexSummary rest).length := by
  change (encodeSteinerUnaryCutRowStream ((v,v)::rest.map fun u => (u,u))).length = _
  rw [intervalVertexSummaryRows_cons]
  simp only [List.length_append,intervalVertexSummaryFieldLength,encodeSteinerUnaryIntervalVertexSummary]
  omega

private theorem intervalVertexSummaryCountBound {n : ℕ} (rows : List (Fin n × Fin n)) :
    rows.length ≤ (encodeSteinerUnaryCutRowStream rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row tail ih =>
    simp only [List.length_cons,intervalVertexSummaryRows_cons,List.length_append,intervalVertexSummaryFieldLength]
    omega

private def intervalVertexSummaryRunNonempty {n : ℕ} (first : Fin n) (rest : List (Fin n)) :
    let input := encodeSteinerUnaryIntervalVertexSummary (first::rest)
    let output := steinerUnaryIntervalVertexSummaryReply (rest.length+1) (some first)
    IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .start) input [] [])
      (intervalVertexSummaryCfg none output [] []) (3*input.length+6) := by
  intro input output
  let word := intervalVertexSummaryField first.val
  let pending := encodeSteinerUnaryIntervalVertexSummary rest
  let vertex := intervalVertexSummaryTallies first.val
  have shape : input = word++(word++pending) := intervalVertexSummaryRows_cons (first,first) (rest.map fun v => (v,v))
  have openGate : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .start) input [] [])
      (intervalVertexSummaryCfg (some .first) input [] []) 1 := by
    cases body : input with
    | nil =>
      rw [body] at shape
      have size := congrArg List.length shape
      simp only [List.length_nil,List.length_append,word,intervalVertexSummaryFieldLength] at size
      omega
    | cons symbol tail => exact intervalVertexSummaryStartRow symbol tail
  have store := intervalVertexSummarySaveFirst first.val (word++pending)
  have firstTarget := intervalVertexSummaryScanField true first.val pending [] vertex
  have scan := intervalVertexSummaryScanRows (rest.map fun v => (v,v)) 1 vertex
  have finishVertex := intervalVertexSummaryWriteVertex (rest.length+1) first.val
  have finishCount := intervalVertexSummaryWriteCount (rest.length+1) (intervalVertexSummaryPresent true::word)
  rw [← shape] at store
  change IntervalVertexSummaryRun
    (intervalVertexSummaryCfg (some (.scan false)) pending (intervalVertexSummaryTallies 1) vertex)
    (intervalVertexSummaryCfg (some .writeVertex) [] (intervalVertexSummaryTallies (1+(rest.map fun v => (v,v)).length)) vertex)
    (pending.length+1) at scan
  simp only [List.length_map,Nat.add_comm 1] at scan
  have ran := intervalVertexSummaryThen (intervalVertexSummaryThen (intervalVertexSummaryThen (intervalVertexSummaryThen
    (intervalVertexSummaryThen openGate store) firstTarget) scan) finishVertex) finishCount
  have inputLength : input.length = 2*(first.val+1)+pending.length := encodeSteinerUnaryIntervalVertexSummary_cons_length first rest
  have count := intervalVertexSummaryCountBound (rest.map fun v => (v,v))
  change (rest.map fun v => (v,v)).length ≤ pending.length at count
  simp only [List.length_map] at count
  refine ⟨ran.toEvalsTo,ran.steps_le_m.trans ?_⟩
  omega

/-- Count and read the first interval vertex in linear time in the returned row word. -/
def steinerUnaryIntervalVertexSummaryMachine_run {n : ℕ} (vertices : List (Fin n)) :
    let input := encodeSteinerUnaryIntervalVertexSummary vertices
    let output := steinerUnaryIntervalVertexSummaryReply vertices.length vertices.head?
    TM2OutputsInTime steinerUnaryIntervalVertexSummaryMachine input (some output) (3*input.length+6) := by
  intro input output
  have native : IntervalVertexSummaryRun (intervalVertexSummaryCfg (some .start) input [] [])
      (intervalVertexSummaryCfg none output [] []) (3*input.length+6) := by
    cases vertices with
    | nil =>
      have ran := intervalVertexSummaryThen intervalVertexSummaryStartEmpty
        (intervalVertexSummaryWriteCount 0 [intervalVertexSummaryPresent false])
      have fits : 1+(0+2) ≤ 3*0+6 := by omega
      exact ⟨ran.toEvalsTo,ran.steps_le_m.trans fits⟩
    | cons first rest => exact intervalVertexSummaryRunNonempty first rest
  have start : intervalVertexSummaryCfg (some .start) input [] [] = initList IntervalVertexSummaryHost input := by
    apply congrArg (TM2.Cfg.mk (some IntervalVertexSummaryLabel.start) none)
    funext k
    fin_cases k <;> rfl
  have stop : intervalVertexSummaryCfg none output [] [] = haltList IntervalVertexSummaryHost output := by
    apply congrArg (TM2.Cfg.mk none none)
    funext k
    fin_cases k <;> rfl
  rwa [start,stop] at native

end OnlineReachabilityPreservers
