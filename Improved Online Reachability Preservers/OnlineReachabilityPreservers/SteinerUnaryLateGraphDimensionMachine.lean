import OnlineReachabilityPreservers.SteinerUnaryLateIntervalOriginalMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Read the original graph once and retain its dimension for both probe preparations. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateGraphDimensionSymbol := SteinerGraphSeedStartSymbol
private abbrev LateGraphDimensionWord := List LateGraphDimensionSymbol
private def lateGraphDimensionTally : LateGraphDimensionSymbol := steinerGraphSeedWordSymbol (some true)
private def lateGraphDimensionSeparator : LateGraphDimensionSymbol := steinerGraphSeedWordSymbol none
private def lateGraphDimensionBoundary : LateGraphDimensionSymbol := steinerGraphSeedEarlyDivider
private abbrev lateGraphDimensionTallies (count : ℕ) := List.replicate count lateGraphDimensionTally
private def lateGraphDimensionRows {n : ℕ} (graph : List (Fin n × Fin n)) : LateGraphDimensionWord :=
  (encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

/-- The late-stage graph retains the original dimension and arc order. -/
theorem steinerUnaryOriginalLateGraph_dimension_and_rows {n : ℕ} (graph : List (Fin n × Fin n)) :
    steinerUnaryOriginalLateGraph graph = encodeSteinerUnaryAllVertexCandidates n ++
      steinerGraphSeedWordSymbol none :: (encodeSteinerUnaryArcRows (graph.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol := by
  simp only [steinerUnaryOriginalLateGraph,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.map_map,List.map_append,List.map_cons,List.map_replicate,Function.comp_def]
  rfl

/-- One original graph precedes the rest of the late request input. -/
def encodeSteinerUnaryLateGraphDimension {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : LateGraphDimensionWord) : LateGraphDimensionWord :=
  steinerUnaryOriginalLateGraph graph ++ lateGraphDimensionBoundary :: suffix

private instance : DecidableEq LateGraphDimensionSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateGraphDimensionSymbol := steinerUnaryLateIntervalOriginalMachine.Γk₀Fin

private inductive LateGraphDimensionLabel where
  | count
  | rows
  deriving DecidableEq

private instance : Fintype LateGraphDimensionLabel where
  elems := {.count,.rows}
  complete label := by cases label <;> decide

private abbrev LateGraphDimensionRegister := Option LateGraphDimensionSymbol
private abbrev LateGraphDimensionCode := StackMachineTag.Program (Fin 4) LateGraphDimensionSymbol
  LateGraphDimensionLabel LateGraphDimensionRegister

private def lateGraphDimensionMove : StackPrefixMove (Fin 4) LateGraphDimensionSymbol LateGraphDimensionLabel LateGraphDimensionRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some lateGraphDimensionBoundary
  insert := []
  again := .rows
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def lateGraphDimensionNext (label : LateGraphDimensionLabel) : LateGraphDimensionCode :=
  load (fun _ => none) (goto fun _ => label)

private def lateGraphDimensionProgram : LateGraphDimensionLabel → LateGraphDimensionCode
  | .count => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some lateGraphDimensionTally))
        (push 1 (fun _ => lateGraphDimensionTally) (push 2 (fun _ => lateGraphDimensionTally)
          (push 3 (fun _ => lateGraphDimensionTally) (lateGraphDimensionNext .count))))
        (push 1 (fun _ => lateGraphDimensionSeparator) (lateGraphDimensionNext .rows))
  | .rows => lateGraphDimensionMove.code

/-- Keep the exact reversed graph and two independent copies of its unary dimension. -/
abbrev steinerUnaryLateGraphDimensionMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := LateGraphDimensionSymbol
  Λ := LateGraphDimensionLabel
  main := .count
  σ := LateGraphDimensionRegister
  initialState := none
  m := lateGraphDimensionProgram

private abbrev LateGraphDimensionHost := steinerUnaryLateGraphDimensionMachine
private def lateGraphDimensionCfg (label : Option LateGraphDimensionLabel) (live graph first second : LateGraphDimensionWord) :
    LateGraphDimensionHost.Cfg := ⟨label,none,![live, graph, first, second]⟩
private abbrev LateGraphDimensionRun (first last : LateGraphDimensionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime LateGraphDimensionHost.step first (some last) ticks

private def lateGraphDimensionOne {first last : LateGraphDimensionHost.Cfg}
    (step : LateGraphDimensionHost.step first = some last) : LateGraphDimensionRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def lateGraphDimensionThen {first middle last : LateGraphDimensionHost.Cfg} {x y : ℕ}
    (firstRun : LateGraphDimensionRun first middle x) (lastRun : LateGraphDimensionRun middle last y) :
    LateGraphDimensionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ firstRun lastRun

private theorem lateGraphDimensionSetLive (live graph first second word : LateGraphDimensionWord) :
    Function.update (![live,graph,first,second] : Fin 4 → LateGraphDimensionWord) 0 word = ![word,graph,first,second] := by
  funext port
  fin_cases port <;> rfl
private theorem lateGraphDimensionSetGraph (live graph first second word : LateGraphDimensionWord) :
    Function.update (![live,graph,first,second] : Fin 4 → LateGraphDimensionWord) 1 word = ![live,word,first,second] := by
  funext port
  fin_cases port <;> rfl
private theorem lateGraphDimensionSetFirst (live graph first second word : LateGraphDimensionWord) :
    Function.update (![live,graph,first,second] : Fin 4 → LateGraphDimensionWord) 2 word = ![live,graph,word,second] := by
  funext port
  fin_cases port <;> rfl
private theorem lateGraphDimensionSetSecond (live graph first second word : LateGraphDimensionWord) :
    Function.update (![live,graph,first,second] : Fin 4 → LateGraphDimensionWord) 3 word = ![live,graph,first,word] := by
  funext port
  fin_cases port <;> rfl

private theorem lateGraphDimensionNextTally (live graph first second : LateGraphDimensionWord) :
    LateGraphDimensionHost.step (lateGraphDimensionCfg (some .count) (lateGraphDimensionTally :: live) graph first second) =
      some (lateGraphDimensionCfg (some .count) live (lateGraphDimensionTally :: graph)
        (lateGraphDimensionTally :: first) (lateGraphDimensionTally :: second)) := by
  let tapes : Fin 4 → LateGraphDimensionWord := ![lateGraphDimensionTally :: live,graph,first,second]
  change some (⟨some .count,none,Function.update (Function.update (Function.update (Function.update tapes 0 live)
    1 (lateGraphDimensionTally :: graph)) 2 (lateGraphDimensionTally :: first)) 3 (lateGraphDimensionTally :: second)⟩ : LateGraphDimensionHost.Cfg) = _
  simp only [tapes,lateGraphDimensionSetLive,lateGraphDimensionSetGraph,lateGraphDimensionSetFirst,lateGraphDimensionSetSecond,lateGraphDimensionCfg]
  rfl

private theorem lateGraphDimensionEndCount (live graph first second : LateGraphDimensionWord) :
    LateGraphDimensionHost.step (lateGraphDimensionCfg (some .count) (lateGraphDimensionSeparator :: live) graph first second) =
      some (lateGraphDimensionCfg (some .rows) live (lateGraphDimensionSeparator :: graph) first second) := by
  let tapes : Fin 4 → LateGraphDimensionWord := ![lateGraphDimensionSeparator :: live,graph,first,second]
  change some (⟨some .rows,none,Function.update (Function.update tapes 0 live)
    1 (lateGraphDimensionSeparator :: graph)⟩ : LateGraphDimensionHost.Cfg) = _
  simp only [tapes,lateGraphDimensionSetLive,lateGraphDimensionSetGraph,lateGraphDimensionCfg]
  rfl

private def lateGraphDimensionReadCount (remaining seen : ℕ) (live : LateGraphDimensionWord) :
    LateGraphDimensionRun (lateGraphDimensionCfg (some .count)
      (lateGraphDimensionTallies remaining ++ lateGraphDimensionSeparator :: live)
      (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen))
      (lateGraphDimensionCfg (some .rows) live (lateGraphDimensionSeparator :: lateGraphDimensionTallies (remaining+seen))
        (lateGraphDimensionTallies (remaining+seen)) (lateGraphDimensionTallies (remaining+seen))) (remaining+1) := by
  induction remaining generalizing seen with
  | zero =>
    simpa only [lateGraphDimensionTallies,List.replicate_zero,List.nil_append,Nat.zero_add] using
      lateGraphDimensionOne (lateGraphDimensionEndCount live (lateGraphDimensionTallies seen)
        (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen))
  | succ remaining previous =>
    have first := lateGraphDimensionOne (lateGraphDimensionNextTally
      (lateGraphDimensionTallies remaining ++ lateGraphDimensionSeparator :: live)
      (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen))
    have later := previous (seen+1)
    rw [show remaining+(seen+1) = remaining+1+seen by omega] at later
    change LateGraphDimensionRun (lateGraphDimensionCfg (some .count)
      (lateGraphDimensionTally :: (lateGraphDimensionTallies remaining ++ lateGraphDimensionSeparator :: live))
      (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen) (lateGraphDimensionTallies seen)) _ _
    simpa only [show 1+(remaining+1) = remaining+1+1 by omega] using lateGraphDimensionThen first later

private def lateGraphDimensionReadRows {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : LateGraphDimensionWord) :
    let count := lateGraphDimensionTallies n
    let rows := lateGraphDimensionRows graph
    LateGraphDimensionRun (lateGraphDimensionCfg (some .rows) (rows ++ lateGraphDimensionBoundary :: suffix)
      (lateGraphDimensionSeparator :: count) count count)
      (lateGraphDimensionCfg none suffix (rows.reverse ++ lateGraphDimensionSeparator :: count) count count) (rows.length+1) := by
  intro count rows
  let header := lateGraphDimensionSeparator :: count
  let source : Fin 4 → LateGraphDimensionWord := ![rows ++ lateGraphDimensionBoundary :: suffix,header,count,count]
  have allowed (symbol : LateGraphDimensionSymbol) (inside : symbol ∈ rows) :
      lateGraphDimensionMove.accept (some symbol) = true := by
    rcases List.mem_map.mp inside with ⟨digit,_,rfl⟩
    change decide (some (steinerGraphSeedWordSymbol digit) ≠ some lateGraphDimensionBoundary) = true
    exact decide_eq_true fun equal => by cases equal
  have run := lateGraphDimensionMove.run (host := lateGraphDimensionProgram) rfl rows (lateGraphDimensionBoundary :: suffix)
    source rfl allowed rfl
  change EvalsToInTime LateGraphDimensionHost.step (lateGraphDimensionCfg (some .rows) _ header count count)
    (some ⟨none,none,Function.update (Function.update source 1 (rows.reverse ++ header)) 0 suffix⟩) (rows.length+1) at run
  simpa only [source,lateGraphDimensionSetGraph,lateGraphDimensionSetLive,lateGraphDimensionCfg] using run

/-- The graph is read in one pass while keeping the two unary counts and leaving the following fields untouched. -/
def steinerUnaryLateGraphDimensionMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (suffix : LateGraphDimensionWord) :
    let input := encodeSteinerUnaryLateGraphDimension graph suffix
    let dimension := encodeSteinerUnaryAllVertexCandidates n
    let graphWord := steinerUnaryOriginalLateGraph graph
    EvalsToInTime steinerUnaryLateGraphDimensionMachine.step (initList steinerUnaryLateGraphDimensionMachine input)
      (some ⟨none,none,![suffix,graphWord.reverse,dimension,dimension]⟩) (graphWord.length+1) := by
  intro input dimension graphWord
  let rows := lateGraphDimensionRows graph
  have shape : graphWord = dimension ++ lateGraphDimensionSeparator :: rows := steinerUnaryOriginalLateGraph_dimension_and_rows graph
  have archive : graphWord.reverse = rows.reverse ++ lateGraphDimensionSeparator :: dimension := by
    rw [shape]
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    change rows.reverse ++ lateGraphDimensionSeparator :: (lateGraphDimensionTallies n).reverse = _
    rw [show (lateGraphDimensionTallies n).reverse = dimension from List.reverse_replicate]
  have count := lateGraphDimensionReadCount n 0 (rows ++ lateGraphDimensionBoundary :: suffix)
  simp only [Nat.add_zero,List.replicate_zero] at count
  have move := lateGraphDimensionReadRows graph suffix
  have joined := lateGraphDimensionThen count move
  have inputShape : input = dimension ++ lateGraphDimensionSeparator :: (rows ++ lateGraphDimensionBoundary :: suffix) := by
    change graphWord ++ lateGraphDimensionBoundary :: suffix = _
    rw [shape,List.append_assoc,List.cons_append]
  have entry : lateGraphDimensionCfg (some .count) input [] [] [] = initList LateGraphDimensionHost input := by
    apply congrArg (TM2.Cfg.mk (some LateGraphDimensionLabel.count) none)
    funext port
    fin_cases port <;> rfl
  have time : n+1+(rows.length+1) = graphWord.length+1 := by
    rw [shape]
    change n+1+(rows.length+1) = ((lateGraphDimensionTallies n) ++ lateGraphDimensionSeparator :: rows).length+1
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  change LateGraphDimensionRun
    (lateGraphDimensionCfg (some .count) (dimension ++ lateGraphDimensionSeparator :: (rows ++ lateGraphDimensionBoundary :: suffix)) [] [] [])
    (lateGraphDimensionCfg none suffix (rows.reverse ++ lateGraphDimensionSeparator :: dimension) dimension dimension)
    (n+1+(rows.length+1)) at joined
  rw [← inputShape,← archive,entry,time] at joined
  exact joined

end OnlineReachabilityPreservers
