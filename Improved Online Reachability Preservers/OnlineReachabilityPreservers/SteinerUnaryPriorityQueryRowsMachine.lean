import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Pair one saved vertex with each member of an ordered unary rank stream. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityRowsWord := List PriorityRowsSymbol
private def priorityRowsTally : PriorityRowsSymbol := steinerGraphSeedWordSymbol (some true)
private def priorityRowsEnd : PriorityRowsSymbol := steinerGraphSeedWordSymbol none
/-- Encode one fixed endpoint in the native unary rank format. -/
def encodeSteinerUnaryPriorityQueryKey (rank : ℕ) : PriorityRowsWord := List.replicate rank priorityRowsTally++[priorityRowsEnd]

private instance : DecidableEq PriorityRowsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityRowsSymbol := steinerUnaryCutRowsMachine.Γk₀Fin

/-- Put the saved endpoint first for outgoing-edge tests and second for reachability tests. -/
def steinerUnaryPriorityQueryRows {n : ℕ} (fixedFirst : Bool) (fixed : Fin n) (vertices : List (Fin n)) :
    List (Fin n × Fin n) :=
  vertices.map fun v => if fixedFirst then (fixed,v) else (v,fixed)

private inductive PriorityRowsLabel where
  | next (fixedFirst : Bool)
  | copy (fixedFirst : Bool)
  | restore (fixedFirst : Bool)
  | take (fixedFirst : Bool)
  | emit
  deriving Fintype

private abbrev PriorityRowsRegister := Option PriorityRowsSymbol
private abbrev PriorityRowsProgram := StackMachineTag.Program (Fin 5) PriorityRowsSymbol
  PriorityRowsLabel PriorityRowsRegister

private def priorityRowsCopy (fixedFirst : Bool) : StackWordCopy (Fin 5) PriorityRowsSymbol
    PriorityRowsLabel PriorityRowsRegister where
  source := 1
  scratch := 2
  destination := 3
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy fixedFirst
  restore := .restore fixedFirst
  after := some (if fixedFirst then .take true else .next false)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priorityRowsTake (fixedFirst : Bool) : StackPrefixMove (Fin 5) PriorityRowsSymbol
    PriorityRowsLabel PriorityRowsRegister where
  source := 0
  destination := 3
  apart := by decide
  delimiter := some priorityRowsEnd
  insert := [priorityRowsEnd]
  again := .take fixedFirst
  after := some (if fixedFirst then .next true else .copy false)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priorityRowsEmit : StackPrefixMove (Fin 5) PriorityRowsSymbol PriorityRowsLabel PriorityRowsRegister where
  source := 3
  destination := 4
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def priorityRowsProgram : PriorityRowsLabel → PriorityRowsProgram
  | .next fixedFirst =>
      peek 0 (fun _ seen => seen) <|
        branch Option.isSome
          (load (fun _ => none) (goto fun _ => if fixedFirst then .copy true else .take false))
          (load (fun _ => none) (goto fun _ => .emit))
  | .copy fixedFirst => (priorityRowsCopy fixedFirst).scanCode
  | .restore fixedFirst => (priorityRowsCopy fixedFirst).restorePart.code
  | .take fixedFirst => (priorityRowsTake fixedFirst).code
  | .emit => priorityRowsEmit.code

/-- Generate the pairs in candidate order while keeping the fixed endpoint on its original tape. -/
abbrev steinerUnaryPriorityQueryRowsMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 4
  Γ _ := PriorityRowsSymbol
  Λ := PriorityRowsLabel
  σ := PriorityRowsRegister
  m := priorityRowsProgram
  main := .next true
  initialState := none

private abbrev PriorityRowsHost := steinerUnaryPriorityQueryRowsMachine
private abbrev PriorityRowsTapes := Fin 5 → PriorityRowsWord
private def priorityRowsTapes (pending fixed reversed answer : PriorityRowsWord) : PriorityRowsTapes :=
  ![pending,fixed,[],reversed,answer]
private def priorityRowsCfg (label : Option PriorityRowsLabel) (pending fixed reversed answer : PriorityRowsWord) :
    PriorityRowsHost.Cfg := ⟨label,none,priorityRowsTapes pending fixed reversed answer⟩
private abbrev PriorityRowsRun (first last : PriorityRowsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityRowsHost.step first (some last) ticks

/-- Start with the unary candidate stream on tape zero and the fixed rank key on tape one. -/
def steinerUnaryPriorityQueryRowsStart (fixedFirst : Bool) (pending fixed : PriorityRowsWord) : PriorityRowsHost.Cfg :=
  priorityRowsCfg (some (.next fixedFirst)) pending fixed [] []

/-- Keep the fixed endpoint alongside the complete ordered query stream. -/
def steinerUnaryPriorityQueryRowsHalted (fixed answer : PriorityRowsWord) : PriorityRowsHost.Cfg :=
  priorityRowsCfg none [] fixed [] answer

private def priorityRowsOne {first last : PriorityRowsHost.Cfg} (step : PriorityRowsHost.step first=some last) :
    PriorityRowsRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityRowsThen {first middle last : PriorityRowsHost.Cfg} {x y : ℕ}
    (before : PriorityRowsRun first middle x) (after : PriorityRowsRun middle last y) :
    PriorityRowsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityRowsRankWords_cons (v : ℕ) (vs : List ℕ) :
    encodeSteinerUnaryVertexRanks (v::vs) = encodeSteinerUnaryPriorityQueryKey v++encodeSteinerUnaryVertexRanks vs := rfl

private theorem priorityRowsKeyReverse (v : ℕ) :
    (encodeSteinerUnaryPriorityQueryKey v).reverse = priorityRowsEnd::List.replicate v priorityRowsTally := by
  simp only [encodeSteinerUnaryPriorityQueryKey,List.reverse_append,List.reverse_replicate,List.reverse_singleton,List.singleton_append]

private theorem priorityRowsSetPending (p f r a word : PriorityRowsWord) :
    Function.update (priorityRowsTapes p f r a) 0 word = priorityRowsTapes word f r a := by
  funext i
  fin_cases i <;> rfl
private theorem priorityRowsSetReversed (p f r a word : PriorityRowsWord) :
    Function.update (priorityRowsTapes p f r a) 3 word = priorityRowsTapes p f word a := by
  funext i
  fin_cases i <;> rfl
private theorem priorityRowsSetAnswer (p f r a word : PriorityRowsWord) :
    Function.update (priorityRowsTapes p f r a) 4 word = priorityRowsTapes p f r word := by
  funext i
  fin_cases i <;> rfl

private def priorityRowsBegin (fixedFirst : Bool) (rank : ℕ) (pending fixed reversed : PriorityRowsWord) :
    PriorityRowsRun (priorityRowsCfg (some (.next fixedFirst)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
      (priorityRowsCfg (some (if fixedFirst then .copy true else .take false))
        (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed []) 1 := by
  apply priorityRowsOne
  cases fixedFirst <;> cases rank <;> rfl

private def priorityRowsSave (fixedFirst : Bool) (pending fixed reversed : PriorityRowsWord) :
    PriorityRowsRun (priorityRowsCfg (some (.copy fixedFirst)) pending fixed reversed [])
      (priorityRowsCfg (priorityRowsCopy fixedFirst).after pending fixed (fixed.reverse++reversed) [])
      (2*fixed.length+2) := by
  have copied := (priorityRowsCopy fixedFirst).run (host := priorityRowsProgram) rfl rfl fixed
    (priorityRowsTapes pending fixed reversed []) rfl rfl
  change PriorityRowsRun (priorityRowsCfg (some (.copy fixedFirst)) pending fixed reversed [])
    ⟨(priorityRowsCopy fixedFirst).after,none,Function.update
      (priorityRowsTapes pending fixed reversed []) 3 (fixed.reverse++reversed)⟩ (2*fixed.length+2) at copied
  rw [priorityRowsSetReversed] at copied
  exact copied

private def priorityRowsRead (fixedFirst : Bool) (rank : ℕ) (pending fixed reversed : PriorityRowsWord) :
    PriorityRowsRun (priorityRowsCfg (some (.take fixedFirst)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
      (priorityRowsCfg (priorityRowsTake fixedFirst).after pending fixed ((encodeSteinerUnaryPriorityQueryKey rank).reverse++reversed) [])
      (rank+1) := by
  have shape : priorityRowsTapes (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [] 0 =
      List.replicate rank priorityRowsTally++priorityRowsEnd::pending := by
    simp only [priorityRowsTapes,Matrix.cons_val_zero,encodeSteinerUnaryPriorityQueryKey,List.append_assoc,List.singleton_append]
  have read := (priorityRowsTake fixedFirst).runUnary (host := priorityRowsProgram) rfl priorityRowsTally rank
    (priorityRowsEnd::pending) (priorityRowsTapes (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed []) shape rfl rfl
  change PriorityRowsRun (priorityRowsCfg (some (.take fixedFirst)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
    ⟨(priorityRowsTake fixedFirst).after,none,Function.update
      (Function.update (priorityRowsTapes (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed []) 3
        ([priorityRowsEnd]++(List.replicate rank priorityRowsTally).reverse++reversed)) 0 pending⟩ (rank+1) at read
  simp only [List.reverse_replicate,List.singleton_append,priorityRowsSetReversed,priorityRowsSetPending,
    priorityRowsKeyReverse] at read ⊢
  exact read

private theorem priorityRowsPairWord {n : ℕ} (fixedFirst : Bool) (fixed v : Fin n) (vs : List (Fin n)) :
    encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed (v::vs)) =
      (if fixedFirst then encodeSteinerUnaryPriorityQueryKey fixed.val++encodeSteinerUnaryPriorityQueryKey v.val else encodeSteinerUnaryPriorityQueryKey v.val++encodeSteinerUnaryPriorityQueryKey fixed.val)++
        encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed vs) := by
  cases fixedFirst <;>
    simp only [steinerUnaryPriorityQueryRows,Bool.false_eq_true,ite_false,ite_true,List.map_cons,encodeSteinerUnaryCutRowStream,
      steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
      encodeSteinerUnaryPriorityQueryKey,List.append_assoc,List.cons_append,List.nil_append,priorityRowsEnd,priorityRowsTally]

private def priorityRowsOnePair (fixedFirst : Bool) (rank : ℕ) (pending fixed reversed : PriorityRowsWord) :
    let word := if fixedFirst then fixed++encodeSteinerUnaryPriorityQueryKey rank else encodeSteinerUnaryPriorityQueryKey rank++fixed
    PriorityRowsRun (priorityRowsCfg (some (.next fixedFirst)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
      (priorityRowsCfg (some (.next fixedFirst)) pending fixed (word.reverse++reversed) [])
      (2*fixed.length+rank+4) := by
  intro word
  have first := priorityRowsBegin fixedFirst rank pending fixed reversed
  cases fixedFirst
  · have ascending := priorityRowsRead false rank pending fixed reversed
    have fixedPart := priorityRowsSave false pending fixed ((encodeSteinerUnaryPriorityQueryKey rank).reverse++reversed)
    have all := priorityRowsThen (priorityRowsThen first ascending) fixedPart
    change PriorityRowsRun (priorityRowsCfg (some (.next false)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
      (priorityRowsCfg (some (.next false)) pending fixed (fixed.reverse++((encodeSteinerUnaryPriorityQueryKey rank).reverse++reversed)) [])
      (1+(rank+1)+(2*fixed.length+2)) at all
    simp only [word,Bool.false_eq_true,ite_false,List.reverse_append,List.append_assoc]
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
  · have fixedPart := priorityRowsSave true (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed
    have ascending := priorityRowsRead true rank pending fixed (fixed.reverse++reversed)
    have all := priorityRowsThen (priorityRowsThen first fixedPart) ascending
    change PriorityRowsRun (priorityRowsCfg (some (.next true)) (encodeSteinerUnaryPriorityQueryKey rank++pending) fixed reversed [])
      (priorityRowsCfg (some (.next true)) pending fixed ((encodeSteinerUnaryPriorityQueryKey rank).reverse++(fixed.reverse++reversed)) [])
      (1+(2*fixed.length+2)+(rank+1)) at all
    simp only [word,ite_true,List.reverse_append,List.append_assoc]
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private noncomputable def priorityRowsLoop {n : ℕ} (fixedFirst : Bool) (fixed : Fin n) (vertices : List (Fin n))
    (reversed : PriorityRowsWord) :
    let f := encodeSteinerUnaryPriorityQueryKey fixed.val
    let pending := encodeSteinerUnaryVertexRanks (vertices.map Fin.val)
    let output := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed vertices)
    PriorityRowsRun (priorityRowsCfg (some (.next fixedFirst)) pending f reversed [])
      (priorityRowsCfg (some .emit) [] f (output.reverse++reversed) [])
      ((2*f.length+3)*vertices.length+pending.length+1) := by
  induction vertices generalizing reversed with
  | nil =>
    intro f pending output
    change PriorityRowsRun (priorityRowsCfg (some (.next fixedFirst)) [] f reversed [])
      (priorityRowsCfg (some .emit) [] f reversed []) 1
    exact priorityRowsOne rfl
  | cons first rest ih =>
    intro f pending output
    let tail := encodeSteinerUnaryVertexRanks (rest.map Fin.val)
    let row := if fixedFirst then f++encodeSteinerUnaryPriorityQueryKey first.val else encodeSteinerUnaryPriorityQueryKey first.val++f
    let smaller := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed rest)
    have step := priorityRowsOnePair fixedFirst first.val tail f reversed
    have later := ih (row.reverse++reversed)
    have all := priorityRowsThen step later
    have pendingShape : pending=encodeSteinerUnaryPriorityQueryKey first.val++tail := priorityRowsRankWords_cons _ _
    have outputShape : output=row++smaller := priorityRowsPairWord fixedFirst fixed first rest
    change PriorityRowsRun (priorityRowsCfg (some (.next fixedFirst)) (encodeSteinerUnaryPriorityQueryKey first.val++tail) f reversed [])
      (priorityRowsCfg (some .emit) [] f (smaller.reverse++(row.reverse++reversed)) [])
      ((2*f.length+first.val+4)+((2*f.length+3)*rest.length+tail.length+1)) at all
    have collected : smaller.reverse++(row.reverse++reversed)=output.reverse++reversed := by
      rw [outputShape,List.reverse_append,List.append_assoc]
    rw [←pendingShape,collected] at all
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    rw [pendingShape,List.length_append,List.length_cons,Nat.mul_succ]
    simp only [encodeSteinerUnaryPriorityQueryKey,List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Each returned row contains one candidate key and one fixed key. -/
theorem steinerUnaryPriorityQueryRows_length {n : ℕ} (fixedFirst : Bool) (fixed : Fin n) (vertices : List (Fin n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed vertices)).length =
      (encodeSteinerUnaryPriorityQueryKey fixed.val).length*vertices.length+(encodeSteinerUnaryVertexRanks (vertices.map Fin.val)).length := by
  induction vertices with
  | nil => rfl
  | cons v vs previous =>
    rw [priorityRowsPairWord,List.length_append,previous,List.map_cons,priorityRowsRankWords_cons,List.length_append,
      List.length_cons,Nat.mul_succ]
    cases fixedFirst <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.length_append] <;> omega

/-- The candidate word contains at least one terminator per vertex. -/
theorem steinerUnaryPriorityQueryCandidateCount_le {n : ℕ} (vertices : List (Fin n)) :
    vertices.length ≤ (encodeSteinerUnaryVertexRanks (vertices.map Fin.val)).length := by
  induction vertices with
  | nil => exact Nat.zero_le _
  | cons v vs smaller =>
    rw [List.map_cons,priorityRowsRankWords_cons,List.length_append,List.length_cons]
    simp only [encodeSteinerUnaryPriorityQueryKey,List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Copying a fixed key into every pair and returning their chronological order takes quadratic time. -/
noncomputable def steinerUnaryPriorityQueryRowsClock : Polynomial ℕ :=
  Polynomial.C 3*Polynomial.X^2+Polynomial.C 5*Polynomial.X+Polynomial.C 2

/-- Generate all requested query rows, in the exact original candidate order and orientation. -/
noncomputable def steinerUnaryPriorityQueryRowsMachine_run {n : ℕ} (fixedFirst : Bool) (fixed : Fin n)
    (vertices : List (Fin n)) :
    let f := encodeSteinerUnaryPriorityQueryKey fixed.val
    let pending := encodeSteinerUnaryVertexRanks (vertices.map Fin.val)
    let answer := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityQueryRows fixedFirst fixed vertices)
    PriorityRowsRun (steinerUnaryPriorityQueryRowsStart fixedFirst pending f)
      (steinerUnaryPriorityQueryRowsHalted f answer) (steinerUnaryPriorityQueryRowsClock.eval (f.length+pending.length)) := by
  intro f pending answer
  have batch := priorityRowsLoop fixedFirst fixed vertices []
  change PriorityRowsRun (steinerUnaryPriorityQueryRowsStart fixedFirst pending f)
    (priorityRowsCfg (some .emit) [] f (answer.reverse++[]) []) ((2*f.length+3)*vertices.length+pending.length+1) at batch
  rw [List.append_nil] at batch
  have emit := priorityRowsEmit.runAll (host := priorityRowsProgram) rfl answer.reverse
    (priorityRowsTapes [] f answer.reverse []) rfl rfl
  change PriorityRowsRun (priorityRowsCfg (some .emit) [] f answer.reverse [])
    ⟨none,none,Function.update (Function.update (priorityRowsTapes [] f answer.reverse []) 4
      ([]++answer.reverse.reverse++[])) 3 []⟩ (answer.reverse.length+1) at emit
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,priorityRowsSetAnswer,priorityRowsSetReversed] at emit
  have all := priorityRowsThen batch emit
  have sizes : answer.length=f.length*vertices.length+pending.length := steinerUnaryPriorityQueryRows_length fixedFirst fixed vertices
  let X := f.length+pending.length
  have verticesFit : vertices.length≤X := (steinerUnaryPriorityQueryCandidateCount_le vertices).trans (Nat.le_add_left _ _)
  have fixedFit : f.length≤X := Nat.le_add_right _ _
  have factor : f.length*vertices.length≤X^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul fixedFit verticesFit
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change ((2*f.length+3)*vertices.length+pending.length+1)+(answer.length+1) ≤
    steinerUnaryPriorityQueryRowsClock.eval X
  rw [sizes]
  simp only [steinerUnaryPriorityQueryRowsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Nat.add_mul,Nat.mul_assoc]
  dsimp only [X] at verticesFit factor ⊢
  omega

end OnlineReachabilityPreservers
