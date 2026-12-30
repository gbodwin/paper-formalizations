import OnlineReachabilityPreservers.SteinerUnaryDimensionSeedBudgetMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphArcCountMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphForestProposalWidthMachine

/-! Compute the exact fair-bit budget directly from the original unary graph rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphSeedWidth (h : ℕ) := steinerUnaryGraphForestProposalWidthMachine h
private abbrev GraphSeedArcs := steinerUnaryGraphArcCountMachine
private abbrev GraphSeedBudget (h : ℕ) := steinerUnaryDimensionSeedBudgetMachine h
private abbrev GraphSeedWidthLabel := (GraphSeedWidth 0).Λ
private abbrev GraphSeedWidthRegister := (GraphSeedWidth 0).σ
private abbrev GraphSeedBudgetLabel := (GraphSeedBudget 0).Λ
private abbrev GraphSeedBudgetRegister := (GraphSeedBudget 0).σ
private instance : Fintype GraphSeedWidthLabel := (GraphSeedWidth 0).ΛFin
private instance : Fintype GraphSeedWidthRegister := (GraphSeedWidth 0).σFin
private instance : Fintype GraphSeedArcs.Λ := GraphSeedArcs.ΛFin
private instance : Fintype GraphSeedArcs.σ := GraphSeedArcs.σFin
private instance : Fintype GraphSeedBudgetLabel := (GraphSeedBudget 0).ΛFin
private instance : Fintype GraphSeedBudgetRegister := (GraphSeedBudget 0).σFin

private inductive GraphSeedLabel where
  | header | rows | feedWidth | width (label : GraphSeedWidthLabel) | saveWidth
  | feedArcs | arcs (label : GraphSeedArcs.Λ) | stageWidth | stageArcs | stageVertices | budget (label : GraphSeedBudgetLabel)
  deriving Fintype

private abbrev GraphSeedSymbol := SteinerUnaryCappedRowsSymbol
private abbrev GraphSeedRegister := Option GraphSeedSymbol × GraphSeedWidthRegister × GraphSeedArcs.σ × GraphSeedBudgetRegister
private abbrev GraphSeedProgram := StackMachineTag.Program (Fin 26) GraphSeedSymbol GraphSeedLabel GraphSeedRegister

private def graphSeedTally : GraphSeedSymbol := Sum.inr (some true)
private def graphSeedDelimiter : GraphSeedSymbol := Sum.inr none
private def graphSeedInitial : GraphSeedRegister := (none,(GraphSeedWidth 0).initialState,GraphSeedArcs.initialState,(GraphSeedBudget 0).initialState)
private def graphSeedNext (label : GraphSeedLabel) : GraphSeedProgram := load (fun _ => graphSeedInitial) (goto fun _ => label)
private def graphSeedPop (slot : Fin 26) (code : GraphSeedProgram) : GraphSeedProgram :=
  pop slot (fun _ seen => (seen,(GraphSeedWidth 0).initialState,GraphSeedArcs.initialState,(GraphSeedBudget 0).initialState)) code
private def graphSeedRaw (slot : Fin 26) (code : GraphSeedProgram) : GraphSeedProgram :=
  push slot (fun r => r.1.getD graphSeedDelimiter) code
private def graphSeedTrue (slot : Fin 26) (code : GraphSeedProgram) : GraphSeedProgram := push slot (fun _ => graphSeedTally) code
private def graphSeedField (code : GraphSeedProgram) : GraphSeedProgram := push 0 (fun _ => graphSeedDelimiter) code

private def graphSeedCopy (source dest : Fin 26) (again : GraphSeedLabel) (finish : GraphSeedProgram) : GraphSeedProgram :=
  graphSeedPop source <| branch (fun r => r.1.isSome) (graphSeedRaw dest (graphSeedNext again)) finish

private def graphSeedTransfer (source dest : Fin 26) (again : GraphSeedLabel) (finish : GraphSeedProgram) : GraphSeedProgram :=
  graphSeedPop source <| branch (fun r => r.1.isSome) (graphSeedTrue dest (graphSeedNext again)) finish

private def graphSeedSlots (k : ℕ) (fits : k ≤ 26) : Fin k ↪ Fin 26 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) h)

private abbrev graphSeedWidthSlots := graphSeedSlots 20 (by decide)
private abbrev graphSeedArcSlots := graphSeedSlots 8 (by decide)
private abbrev graphSeedBudgetSlots := graphSeedSlots 22 (by decide)

private def graphSeedRead : GraphSeedSymbol → Option (Option Bool)
  | Sum.inr bit => some bit
  | Sum.inl _ => none

private def graphSeedWidthTag :
    StackMachineTag GraphSeedSymbol GraphSeedSymbol GraphSeedWidthLabel GraphSeedLabel GraphSeedWidthRegister GraphSeedRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,GraphSeedArcs.initialState,(GraphSeedBudget 0).initialState)
  readRegister r := r.2.1
  writeLabel := .width
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphSeedArcTag :
    StackMachineTag (Option Bool) GraphSeedSymbol GraphSeedArcs.Λ GraphSeedLabel GraphSeedArcs.σ GraphSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := graphSeedRead
  writeRegister r := (none,(GraphSeedWidth 0).initialState,r,(GraphSeedBudget 0).initialState)
  readRegister r := r.2.2.1
  writeLabel := .arcs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphSeedBudgetTag :
    StackMachineTag (Option Bool) GraphSeedSymbol GraphSeedBudgetLabel GraphSeedLabel GraphSeedBudgetRegister GraphSeedRegister where
  writeSymbol := Sum.inr
  readSymbol := graphSeedRead
  writeRegister r := (none,(GraphSeedWidth 0).initialState,GraphSeedArcs.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .budget
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphSeedWidthCode (h : ℕ) : GraphSeedLabel → StackMachineTag.Program (Fin 20) GraphSeedSymbol GraphSeedLabel GraphSeedRegister
  | .width label => graphSeedWidthTag.returningStatement .saveWidth ((GraphSeedWidth h).m label)
  | _ => halt

private def graphSeedArcCode : GraphSeedLabel → StackMachineTag.Program (Fin 8) GraphSeedSymbol GraphSeedLabel GraphSeedRegister
  | .arcs label => graphSeedArcTag.returningStatement .stageWidth (GraphSeedArcs.m label)
  | _ => halt

private def graphSeedBudgetCode (h : ℕ) : GraphSeedLabel → StackMachineTag.Program (Fin 22) GraphSeedSymbol GraphSeedLabel GraphSeedRegister
  | .budget label => graphSeedBudgetTag.statement ((GraphSeedBudget h).m label)
  | _ => halt

private def graphSeedWidthStart : GraphSeedLabel := .width (GraphSeedWidth 0).main
private def graphSeedArcStart : GraphSeedLabel := .arcs GraphSeedArcs.main
private def graphSeedBudgetStart : GraphSeedLabel := .budget (GraphSeedBudget 0).main

private def graphSeedProgram (h : ℕ) : GraphSeedLabel → GraphSeedProgram
  | .header => graphSeedPop 5 <| branch (fun r => r.1.isSome)
      (graphSeedRaw 23 <| graphSeedRaw 24 <| branch (fun r => r.1 == some graphSeedTally)
        (graphSeedTrue 22 (graphSeedNext .header)) (graphSeedNext .rows)) (graphSeedNext .feedWidth)
  | .rows => graphSeedPop 5 <| branch (fun r => r.1.isSome)
      (graphSeedRaw 23 <| graphSeedRaw 24 (graphSeedNext .rows)) (graphSeedNext .feedWidth)
  | .feedWidth => graphSeedCopy 23 5 .feedWidth (graphSeedNext graphSeedWidthStart)
  | .width label => StackIndexEmbedding.statement graphSeedWidthSlots (graphSeedWidthCode h (.width label))
  | .saveWidth => graphSeedTransfer 5 25 .saveWidth (graphSeedNext .feedArcs)
  | .feedArcs => graphSeedCopy 24 5 .feedArcs (graphSeedNext graphSeedArcStart)
  | .arcs label => StackIndexEmbedding.statement graphSeedArcSlots (graphSeedArcCode (.arcs label))
  | .stageWidth => graphSeedTransfer 25 0 .stageWidth (graphSeedField (graphSeedNext .stageArcs))
  | .stageArcs => graphSeedTransfer 4 0 .stageArcs (graphSeedField (graphSeedNext .stageVertices))
  | .stageVertices => graphSeedTransfer 22 0 .stageVertices (graphSeedNext graphSeedBudgetStart)
  | .budget label => StackIndexEmbedding.statement graphSeedBudgetSlots (graphSeedBudgetCode h (.budget label))

/-- Archive the original count and both graph input copies, then compute
and use the exact proposal width and distinct arc count. -/
abbrev steinerUnaryGraphSeedBudgetMachine (h : ℕ) : FinTM2 where
  K := Fin 26
  k₀ := 5
  k₁ := 4
  Γ _ := GraphSeedSymbol
  Λ := GraphSeedLabel
  main := .header
  σ := GraphSeedRegister
  initialState := graphSeedInitial
  m := graphSeedProgram h

private def graphSeedTallies (n : ℕ) : List GraphSeedSymbol := List.replicate n graphSeedTally

private def graphSeedTapes (word result live n widthCopy arcCopy width : List GraphSeedSymbol) : Fin 26 → List GraphSeedSymbol :=
  ![word,[],[],[],result,live,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],n,widthCopy,arcCopy,width]

private def graphSeedCfg (h : ℕ) (label : Option GraphSeedLabel)
    (word result live n widthCopy arcCopy width : List GraphSeedSymbol) : (steinerUnaryGraphSeedBudgetMachine h).Cfg :=
  ⟨label,graphSeedInitial,graphSeedTapes word result live n widthCopy arcCopy width⟩

private abbrev GraphSeedRun {h : ℕ} (a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedBudgetMachine h).step a (some b) time

private def graphSeedOne {h : ℕ} {a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryGraphSeedBudgetMachine h).step a = some b) : GraphSeedRun (h := h) a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def graphSeedThen {h : ℕ} {a b c : (steinerUnaryGraphSeedBudgetMachine h).Cfg} {x y : ℕ}
    (first : GraphSeedRun (h := h) a b x) (second : GraphSeedRun (h := h) b c y) : GraphSeedRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def graphSeedRelax {h : ℕ} {a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg} {x y : ℕ}
    (run : GraphSeedRun (h := h) a b x) (bound : x ≤ y) : GraphSeedRun (h := h) a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

/-- The fair-bit budget of the arc set represented by the typed rows. -/
def steinerUnaryGraphSeedBudgetAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : List GraphSeedSymbol :=
  graphSeedTallies (steinerBitBudget rows.toFinset h)

private theorem graphSeedUpdate0 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 0 new = graphSeedTapes new result live n widthCopy arcCopy width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate4 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 4 new = graphSeedTapes word new live n widthCopy arcCopy width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate5 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 5 new = graphSeedTapes word result new n widthCopy arcCopy width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate22 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 22 new = graphSeedTapes word result live new widthCopy arcCopy width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate23 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 23 new = graphSeedTapes word result live n new arcCopy width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate24 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 24 new = graphSeedTapes word result live n widthCopy new width := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedUpdate25 (word result live n widthCopy arcCopy width new : List GraphSeedSymbol) :
    Function.update (graphSeedTapes word result live n widthCopy arcCopy width) 25 new = graphSeedTapes word result live n widthCopy arcCopy new := by
  funext i
  fin_cases i <;> simp [graphSeedTapes,Function.update]

private theorem graphSeedAppend_push (n : ℕ) (tail : List GraphSeedSymbol) :
    graphSeedTallies n++graphSeedTally::tail = graphSeedTallies (n+1)++tail := by
  simp only [graphSeedTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem graphSeedHeader_push (h : ℕ) (word n widthCopy arcCopy : List GraphSeedSymbol) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedCfg h (some .header) [] [] (graphSeedTally::word) n widthCopy arcCopy []) =
      some (graphSeedCfg h (some .header) [] [] word (graphSeedTally::n) (graphSeedTally::widthCopy) (graphSeedTally::arcCopy) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
    graphSeedPop,graphSeedRaw,graphSeedTrue,graphSeedNext,graphSeedUpdate5,graphSeedUpdate22,graphSeedUpdate23,graphSeedUpdate24]
  rfl

private theorem graphSeedHeader_end (h : ℕ) (word n widthCopy arcCopy : List GraphSeedSymbol) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedCfg h (some .header) [] [] (graphSeedDelimiter::word) n widthCopy arcCopy []) =
      some (graphSeedCfg h (some .rows) [] [] word n (graphSeedDelimiter::widthCopy) (graphSeedDelimiter::arcCopy) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
    graphSeedPop,graphSeedRaw,graphSeedTrue,graphSeedNext,graphSeedUpdate5,graphSeedUpdate22,graphSeedUpdate23,graphSeedUpdate24]
  rfl

private def graphSeedHeader (h k : ℕ) (word n widthCopy arcCopy : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .header) [] [] (graphSeedTallies k++graphSeedDelimiter::word) n widthCopy arcCopy [])
      (graphSeedCfg h (some .rows) [] [] word (graphSeedTallies k++n) (graphSeedDelimiter::(graphSeedTallies k++widthCopy))
        (graphSeedDelimiter::(graphSeedTallies k++arcCopy)) []) (k+1) := by
  induction k generalizing n widthCopy arcCopy with
  | zero => exact graphSeedOne (graphSeedHeader_end h word n widthCopy arcCopy)
  | succ k ih =>
    have run := graphSeedThen (graphSeedOne (graphSeedHeader_push h _ n widthCopy arcCopy))
      (ih (graphSeedTally::n) (graphSeedTally::widthCopy) (graphSeedTally::arcCopy))
    rw [graphSeedAppend_push,graphSeedAppend_push,graphSeedAppend_push] at run
    exact graphSeedRelax run (by omega)

private theorem graphSeedRows_push (h : ℕ) (symbol : GraphSeedSymbol) (word n widthCopy arcCopy : List GraphSeedSymbol) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedCfg h (some .rows) [] [] (symbol::word) n widthCopy arcCopy []) =
      some (graphSeedCfg h (some .rows) [] [] word n (symbol::widthCopy) (symbol::arcCopy) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
    graphSeedPop,graphSeedRaw,graphSeedNext,graphSeedUpdate5,graphSeedUpdate23,graphSeedUpdate24]
  rfl

private theorem graphSeedRows_end (h : ℕ) (n widthCopy arcCopy : List GraphSeedSymbol) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedCfg h (some .rows) [] [] [] n widthCopy arcCopy []) =
      some (graphSeedCfg h (some .feedWidth) [] [] [] n widthCopy arcCopy []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
    graphSeedPop,graphSeedRaw,graphSeedNext,graphSeedUpdate5,graphSeedUpdate23,graphSeedUpdate24]
  rfl

private def graphSeedRows (h : ℕ) (word n widthCopy arcCopy : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .rows) [] [] word n widthCopy arcCopy [])
      (graphSeedCfg h (some .feedWidth) [] [] [] n (word.reverse++widthCopy) (word.reverse++arcCopy) []) (word.length+1) := by
  induction word generalizing widthCopy arcCopy with
  | nil => exact graphSeedOne (graphSeedRows_end h n widthCopy arcCopy)
  | cons symbol word ih =>
    have run := graphSeedThen (graphSeedOne (graphSeedRows_push h symbol word n widthCopy arcCopy))
      (ih (symbol::widthCopy) (symbol::arcCopy))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def graphSeedMoveWord (h : ℕ)
    (phase : List GraphSeedSymbol → List GraphSeedSymbol → (steinerUnaryGraphSeedBudgetMachine h).Cfg)
    (done : List GraphSeedSymbol → (steinerUnaryGraphSeedBudgetMachine h).Cfg)
    (move : ∀ s src dst, (steinerUnaryGraphSeedBudgetMachine h).step (phase (s::src) dst) = some (phase src (s::dst)))
    (finish : ∀ dst, (steinerUnaryGraphSeedBudgetMachine h).step (phase [] dst) = some (done dst))
    (src dst : List GraphSeedSymbol) : GraphSeedRun (h := h) (phase src dst) (done (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact graphSeedOne (finish dst)
  | cons symbol src ih =>
    have run := graphSeedThen (graphSeedOne (move symbol src dst)) (ih (symbol::dst))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def graphSeedMoveTallies (h : ℕ)
    (phase : List GraphSeedSymbol → List GraphSeedSymbol → (steinerUnaryGraphSeedBudgetMachine h).Cfg)
    (done : List GraphSeedSymbol → (steinerUnaryGraphSeedBudgetMachine h).Cfg)
    (move : ∀ src dst, (steinerUnaryGraphSeedBudgetMachine h).step (phase (graphSeedTally::src) dst) = some (phase src (graphSeedTally::dst)))
    (finish : ∀ dst, (steinerUnaryGraphSeedBudgetMachine h).step (phase [] dst) = some (done dst))
    (n : ℕ) (dst : List GraphSeedSymbol) : GraphSeedRun (h := h) (phase (graphSeedTallies n) dst) (done (graphSeedTallies n++dst)) (n+1) := by
  induction n generalizing dst with
  | zero => exact graphSeedOne (finish dst)
  | succ n ih =>
    have run := graphSeedThen (graphSeedOne (move _ dst)) (ih (graphSeedTally::dst))
    rw [graphSeedAppend_push] at run
    exact graphSeedRelax run (by omega)

private def graphSeedFeedWidth (h : ℕ) (src dst n arcCopy : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .feedWidth) [] [] dst n src arcCopy [])
      (graphSeedCfg h (some graphSeedWidthStart) [] [] (src.reverse++dst) n [] arcCopy []) (src.length+1) := by
  refine graphSeedMoveWord h (fun remaining output => graphSeedCfg h (some .feedWidth) [] [] output n remaining arcCopy [])
    (fun output => graphSeedCfg h (some graphSeedWidthStart) [] [] output n [] arcCopy []) ?_ ?_ src dst
  · intro symbol remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedCopy,graphSeedRaw,graphSeedPop,graphSeedNext,graphSeedUpdate23, graphSeedUpdate5]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedCopy,graphSeedRaw,graphSeedPop,graphSeedNext,graphSeedUpdate23, graphSeedUpdate5]
    rfl

private def graphSeedSaveWidth (h k : ℕ) (dst n arcCopy : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .saveWidth) [] [] (graphSeedTallies k) n [] arcCopy dst)
      (graphSeedCfg h (some .feedArcs) [] [] [] n [] arcCopy (graphSeedTallies k++dst)) (k+1) := by
  refine graphSeedMoveTallies h (fun remaining output => graphSeedCfg h (some .saveWidth) [] [] remaining n [] arcCopy output)
    (fun output => graphSeedCfg h (some .feedArcs) [] [] [] n [] arcCopy output) ?_ ?_ k dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedUpdate5, graphSeedUpdate25]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedUpdate5, graphSeedUpdate25]
    rfl

private def graphSeedFeedArcs (h : ℕ) (src dst n width : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .feedArcs) [] [] dst n [] src width)
      (graphSeedCfg h (some graphSeedArcStart) [] [] (src.reverse++dst) n [] [] width) (src.length+1) := by
  refine graphSeedMoveWord h (fun remaining output => graphSeedCfg h (some .feedArcs) [] [] output n [] remaining width)
    (fun output => graphSeedCfg h (some graphSeedArcStart) [] [] output n [] [] width) ?_ ?_ src dst
  · intro symbol remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedCopy,graphSeedRaw,graphSeedPop,graphSeedNext,graphSeedUpdate24, graphSeedUpdate5]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedCopy,graphSeedRaw,graphSeedPop,graphSeedNext,graphSeedUpdate24, graphSeedUpdate5]
    rfl

private def graphSeedStageWidth (h k : ℕ) (dst result n : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .stageWidth) dst result [] n [] [] (graphSeedTallies k))
      (graphSeedCfg h (some .stageArcs) (graphSeedDelimiter::(graphSeedTallies k++dst)) result [] n [] [] []) (k+1) := by
  refine graphSeedMoveTallies h (fun remaining output => graphSeedCfg h (some .stageWidth) output result [] n [] [] remaining)
    (fun output => graphSeedCfg h (some .stageArcs) (graphSeedDelimiter::output) result [] n [] [] []) ?_ ?_ k dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedField,graphSeedUpdate25, graphSeedUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedField,graphSeedUpdate25, graphSeedUpdate0]
    rfl

private def graphSeedStageArcs (h k : ℕ) (dst n : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .stageArcs) dst (graphSeedTallies k) [] n [] [] [])
      (graphSeedCfg h (some .stageVertices) (graphSeedDelimiter::(graphSeedTallies k++dst)) [] [] n [] [] []) (k+1) := by
  refine graphSeedMoveTallies h (fun remaining output => graphSeedCfg h (some .stageArcs) output remaining [] n [] [] [])
    (fun output => graphSeedCfg h (some .stageVertices) (graphSeedDelimiter::output) [] [] n [] [] []) ?_ ?_ k dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedField,graphSeedUpdate4, graphSeedUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedField,graphSeedUpdate4, graphSeedUpdate0]
    rfl

private def graphSeedStageVertices (h k : ℕ) (dst : List GraphSeedSymbol) :
    GraphSeedRun (h := h) (graphSeedCfg h (some .stageVertices) dst [] [] (graphSeedTallies k) [] [] [])
      (graphSeedCfg h (some graphSeedBudgetStart) (graphSeedTallies k++dst) [] [] [] [] [] []) (k+1) := by
  refine graphSeedMoveTallies h (fun remaining output => graphSeedCfg h (some .stageVertices) output [] [] remaining [] [] [])
    (fun output => graphSeedCfg h (some graphSeedBudgetStart) output [] [] [] [] [] []) ?_ ?_ k dst
  · intro remaining output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedUpdate22, graphSeedUpdate0]
    rfl
  · intro output
    simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedUpdate22, graphSeedUpdate0]
    rfl

private theorem graphSeedMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 26)
    (active : Fin k → List GraphSeedSymbol) (extra expected : Fin 26 → List GraphSeedSymbol)
    (inside : ∀ i, active i = expected (slots i)) (outside : ∀ j, (∀ i, slots i ≠ j) → extra j = expected j) :
    StackIndexEmbedding.tapesAt slots active extra = expected := by
  funext j
  by_cases found : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := found
    rw [StackIndexEmbedding.tapesAt_image]
    exact inside i
  · have absent : ∀ i, slots i ≠ j := fun i same => found ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra slots _ _ absent]
    exact outside j absent

private def graphSeedLift {h : ℕ} {C : Type} {base : C → Option C}
    (mounted : C → (steinerUnaryGraphSeedBudgetMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryGraphSeedBudgetMachine h).step (mounted a) = some (mounted b))
    {a b : C} {entry exit : (steinerUnaryGraphSeedBudgetMachine h).Cfg} {time : ℕ}
    (initial : mounted a = entry) (terminal : mounted b = exit)
    (run : EvalsToInTime base a (some b) time) : GraphSeedRun (h := h) entry exit time := by
  have moved := iterate_map_some (base := base) mounted (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def graphSeedWidthMounted (h : ℕ) (n arcCopy : List GraphSeedSymbol) (c : (GraphSeedWidth h).Cfg) :
    (steinerUnaryGraphSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration graphSeedWidthSlots (graphSeedTapes [] [] [] n [] arcCopy []) (graphSeedWidthTag.returningConfiguration .saveWidth c)

private theorem graphSeedWidthStep (h : ℕ) (n arcCopy : List GraphSeedSymbol) {a b : (GraphSeedWidth h).Cfg}
    (move : (GraphSeedWidth h).step a = some b) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedWidthMounted h n arcCopy a) = some (graphSeedWidthMounted h n arcCopy b) := by
  have tagged := graphSeedWidthTag.step_embedded_return .saveWidth (base := (GraphSeedWidth h).m)
    (host := (graphSeedWidthCode h)) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on graphSeedWidthSlots (base := (graphSeedWidthCode h)) (graphSeedTapes [] [] [] n [] arcCopy []) (graphSeedWidthTag.returningConfiguration .saveWidth a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem graphSeedWidthTapes (h : ℕ) (word : List GraphSeedSymbol) (n arcCopy : List GraphSeedSymbol) (c : (GraphSeedWidth h).Cfg)
    (shape : c.stk = ![[],[],[],[],[],word,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) :
    (graphSeedWidthMounted h n arcCopy c).stk = graphSeedTapes [] [] word n [] arcCopy [] := by
  change StackIndexEmbedding.tapesAt graphSeedWidthSlots (fun k => (c.stk k).map id) (graphSeedTapes [] [] [] n [] arcCopy []) = _
  apply graphSeedMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outsideIn : j ≠ 5 := fun same => outside 5 same.symm
    have sameIn := congrFun (graphSeedUpdate5 [] [] [] n [] arcCopy [] word) j
    rw [Function.update_of_ne outsideIn] at sameIn
    exact sameIn

private theorem graphSeedWidthInit (h : ℕ) (word : List GraphSeedSymbol) (n arcCopy : List GraphSeedSymbol) :
    graphSeedWidthMounted h n arcCopy (initList (GraphSeedWidth h) word) = graphSeedCfg h (some graphSeedWidthStart) [] [] word n [] arcCopy [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some graphSeedWidthStart,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedWidthTapes h word n arcCopy _ (by funext i; fin_cases i <;> rfl)

private theorem graphSeedWidthHalt (h : ℕ) (result : List GraphSeedSymbol) (n arcCopy : List GraphSeedSymbol) :
    graphSeedWidthMounted h n arcCopy (haltList (GraphSeedWidth h) result) = graphSeedCfg h (some .saveWidth) [] [] result n [] arcCopy [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some .saveWidth,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedWidthTapes h result n arcCopy _ (by funext i; fin_cases i <;> rfl)

private noncomputable def graphSeedArcMounted (h : ℕ) (n width : List GraphSeedSymbol) (c : GraphSeedArcs.Cfg) :
    (steinerUnaryGraphSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration graphSeedArcSlots (graphSeedTapes [] [] [] n [] [] width) (graphSeedArcTag.returningConfiguration .stageWidth c)

private theorem graphSeedArcStep (h : ℕ) (n width : List GraphSeedSymbol) {a b : GraphSeedArcs.Cfg}
    (move : GraphSeedArcs.step a = some b) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedArcMounted h n width a) = some (graphSeedArcMounted h n width b) := by
  have tagged := graphSeedArcTag.step_embedded_return .stageWidth (base := GraphSeedArcs.m)
    (host := graphSeedArcCode) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on graphSeedArcSlots (base := graphSeedArcCode) (graphSeedTapes [] [] [] n [] [] width) (graphSeedArcTag.returningConfiguration .stageWidth a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem graphSeedArcTapes (h : ℕ) (word result : List (Option Bool)) (n width : List GraphSeedSymbol) (c : GraphSeedArcs.Cfg)
    (shape : c.stk = ![[],[],[],[],result,word,[],[]]) :
    (graphSeedArcMounted h n width c).stk = graphSeedTapes [] (result.map Sum.inr) (word.map Sum.inr) n [] [] width := by
  change StackIndexEmbedding.tapesAt graphSeedArcSlots (fun k => (c.stk k).map Sum.inr) (graphSeedTapes [] [] [] n [] [] width) = _
  apply graphSeedMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outsideIn : j ≠ 5 := fun same => outside 5 same.symm
    have sameIn := congrFun (graphSeedUpdate5 [] [] [] n [] [] width (word.map Sum.inr)) j
    rw [Function.update_of_ne outsideIn] at sameIn
    have outsideOut : j ≠ 4 := fun same => outside 4 same.symm
    have sameOut := congrFun (graphSeedUpdate4 [] [] (word.map Sum.inr) n [] [] width (result.map Sum.inr)) j
    rw [Function.update_of_ne outsideOut] at sameOut
    exact sameIn.trans sameOut

private theorem graphSeedArcInit (h : ℕ) (word : List (Option Bool)) (n width : List GraphSeedSymbol) :
    graphSeedArcMounted h n width (initList GraphSeedArcs word) = graphSeedCfg h (some graphSeedArcStart) [] [] (word.map Sum.inr) n [] [] width := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some graphSeedArcStart,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedArcTapes h word [] n width _ (by funext i; fin_cases i <;> rfl)

private theorem graphSeedArcHalt (h : ℕ) (result : List (Option Bool)) (n width : List GraphSeedSymbol) :
    graphSeedArcMounted h n width (haltList GraphSeedArcs result) = graphSeedCfg h (some .stageWidth) [] (result.map Sum.inr) [] n [] [] width := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some .stageWidth,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedArcTapes h [] result n width _ (by funext i; fin_cases i <;> rfl)

private noncomputable def graphSeedBudgetMounted (h : ℕ) (c : (GraphSeedBudget h).Cfg) :
    (steinerUnaryGraphSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration graphSeedBudgetSlots (graphSeedTapes [] [] [] [] [] [] []) (graphSeedBudgetTag.configuration c)

private theorem graphSeedBudgetStep (h : ℕ) {a b : (GraphSeedBudget h).Cfg}
    (move : (GraphSeedBudget h).step a = some b) :
    (steinerUnaryGraphSeedBudgetMachine h).step (graphSeedBudgetMounted h a) = some (graphSeedBudgetMounted h b) := by
  have tagged := graphSeedBudgetTag.step_embedded (base := (GraphSeedBudget h).m) (host := (graphSeedBudgetCode h)) (fun _ => rfl) a
  change TM2.step (GraphSeedBudget h).m a = some b at move
  rw [move] at tagged
  have host := StackIndexEmbedding.step_on graphSeedBudgetSlots (base := (graphSeedBudgetCode h)) (graphSeedTapes [] [] [] [] [] [] []) (graphSeedBudgetTag.configuration a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem graphSeedBudgetTapes (h : ℕ) (word result : List (Option Bool)) (c : (GraphSeedBudget h).Cfg)
    (shape : c.stk = ![word,[],[],[],result,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) :
    (graphSeedBudgetMounted h c).stk = graphSeedTapes (word.map Sum.inr) (result.map Sum.inr) [] [] [] [] [] := by
  change StackIndexEmbedding.tapesAt graphSeedBudgetSlots (fun k => (c.stk k).map Sum.inr) (graphSeedTapes [] [] [] [] [] [] []) = _
  apply graphSeedMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outsideIn : j ≠ 0 := fun same => outside 0 same.symm
    have sameIn := congrFun (graphSeedUpdate0 [] [] [] [] [] [] [] (word.map Sum.inr)) j
    rw [Function.update_of_ne outsideIn] at sameIn
    have outsideOut : j ≠ 4 := fun same => outside 4 same.symm
    have sameOut := congrFun (graphSeedUpdate4 (word.map Sum.inr) [] [] [] [] [] [] (result.map Sum.inr)) j
    rw [Function.update_of_ne outsideOut] at sameOut
    exact sameIn.trans sameOut

private theorem graphSeedBudgetInit (h : ℕ) (word : List (Option Bool)) :
    graphSeedBudgetMounted h (initList (GraphSeedBudget h) word) = graphSeedCfg h (some graphSeedBudgetStart) (word.map Sum.inr) [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some graphSeedBudgetStart,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedBudgetTapes h word [] _ (by funext i; fin_cases i <;> rfl)

private theorem graphSeedBudgetHalt (h : ℕ) (result : List (Option Bool)) :
    graphSeedBudgetMounted h (haltList (GraphSeedBudget h) result) = graphSeedCfg h (none) [] (result.map Sum.inr) [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨none,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  exact graphSeedBudgetTapes h [] result _ (by funext i; fin_cases i <;> rfl)

private theorem graphSeedInputRows {n : ℕ} (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes rows = graphSeedTallies n++graphSeedDelimiter::
      ((encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map Sum.inr) := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,graphSeedTallies,graphSeedTally,graphSeedDelimiter]

private def graphSeedReadBody (h n : ℕ) (suffix : List GraphSeedSymbol) :
    let input := graphSeedTallies n++graphSeedDelimiter::suffix
    GraphSeedRun (h := h) (graphSeedCfg h (some .header) [] [] input [] [] [] [])
      (graphSeedCfg h (some .feedWidth) [] [] [] (graphSeedTallies n) input.reverse input.reverse []) (input.length+1) := by
  let input := graphSeedTallies n++graphSeedDelimiter::suffix
  have header := graphSeedHeader h n suffix [] [] []
  simp only [List.append_nil] at header
  have copy := graphSeedRows h suffix (graphSeedTallies n) (graphSeedDelimiter::graphSeedTallies n) (graphSeedDelimiter::graphSeedTallies n)
  have reversed : input.reverse = suffix.reverse++graphSeedDelimiter::graphSeedTallies n := by
    simp only [input,graphSeedTallies,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.singleton_append]
  simp only [← reversed] at copy
  have run := graphSeedThen header copy
  change GraphSeedRun (h := h) (graphSeedCfg h (some .header) [] [] input [] [] [] []) _ (input.length+1)
  refine graphSeedRelax run ?_
  have length : input.length = n+1+suffix.length := by
    simp only [input,graphSeedTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  omega

private def graphSeedReadGraph (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    GraphSeedRun (h := h) (graphSeedCfg h (some .header) [] [] input [] [] [] [])
      (graphSeedCfg h (some .feedWidth) [] [] [] (graphSeedTallies n) input.reverse input.reverse []) (input.length+1) := by
  dsimp only
  rw [graphSeedInputRows]
  exact graphSeedReadBody h n _

private noncomputable def graphSeedWidthTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphForestFramesTime h X+(steinerUnaryForestProposalWidthPolynomial h).eval (2*steinerUnaryGraphHopTableSizeBound X+2*h+3)

private theorem graphSeedWidthTime_eval (h X : ℕ) :
    (steinerUnaryGraphForestProposalWidthMachine_polytime h).time.eval X = graphSeedWidthTime h X := by
  simp only [steinerUnaryGraphForestProposalWidthMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryGraphForestFramesTime_eval,
    steinerUnaryGraphHopTableSizeBound,graphSeedWidthTime,Nat.add_assoc]

private noncomputable def graphSeedWidthRun (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (count arcCopy : List GraphSeedSymbol) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    GraphSeedRun (h := h) (graphSeedCfg h (some graphSeedWidthStart) [] [] input count [] arcCopy [])
      (graphSeedCfg h (some .saveWidth) [] [] (graphSeedTallies ((forestScale rows.toFinset h).log2+1)) count [] arcCopy [])
      (graphSeedWidthTime h input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let w := (forestScale rows.toFinset h).log2+1
  have output : encodeSteinerUnaryRoundTotal w = graphSeedTallies w := rfl
  have run := graphSeedLift (h := h) (base := (GraphSeedWidth h).step) (graphSeedWidthMounted h count arcCopy)
    (fun move => graphSeedWidthStep h count arcCopy move) (graphSeedWidthInit h input count arcCopy)
    (graphSeedWidthHalt h (encodeSteinerUnaryRoundTotal w) count arcCopy) (steinerUnaryGraphForestProposalWidthMachine_run h rows)
  change GraphSeedRun (h := h) _ _ (graphSeedWidthTime h input.length) at run
  simpa only [output,w] using run

private def graphSeedArcTime (X : ℕ) : ℕ :=
  let C := X^3+X^2+X
  5*C^2+16*C+2*X^3+5*X^2+9*X+13

private theorem graphSeedArcTime_eval (X : ℕ) : steinerUnaryGraphArcCountMachine_polytime.time.eval X = graphSeedArcTime X := by
  simp only [steinerUnaryGraphArcCountMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,graphSeedArcTime]

private noncomputable def graphSeedArcRun (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (count width : List GraphSeedSymbol) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    GraphSeedRun (h := h) (graphSeedCfg h (some graphSeedArcStart) [] [] input count [] [] width)
      (graphSeedCfg h (some .stageWidth) [] (graphSeedTallies rows.toFinset.card) [] count [] [] width)
      (graphSeedArcTime input.length) := by
  let input := encodeSteinerUnaryGraphQueryFrame (n,rows.map steinerUnaryArcValues)
  have frame : input.map Sum.inr = encodeSteinerUnaryGraphHopCodes rows := rfl
  have size : input.length = (encodeSteinerUnaryGraphHopCodes rows).length := by
    rw [← frame,List.length_map]
  have output : (List.replicate rows.toFinset.card (some true)).map Sum.inr = graphSeedTallies rows.toFinset.card := by
    simp only [graphSeedTallies,graphSeedTally,List.map_replicate]
  have run := graphSeedLift (h := h) (base := GraphSeedArcs.step) (graphSeedArcMounted h count width)
    (fun move => graphSeedArcStep h count width move) (graphSeedArcInit h input count width)
    (graphSeedArcHalt h (List.replicate rows.toFinset.card (some true)) count width) (steinerUnaryGraphArcCountMachine_finset rows)
  change GraphSeedRun (h := h) _ _ (graphSeedArcTime input.length) at run
  have bounded := graphSeedRelax run (congrArg graphSeedArcTime size).le
  simpa only [frame,output] using bounded

private theorem graphSeedDimensionsFrame (n m w : ℕ) : (encodeSteinerUnaryDimensionSeedBudget (n,m,w)).map Sum.inr =
    graphSeedTallies n++graphSeedDelimiter::(graphSeedTallies m++graphSeedDelimiter::graphSeedTallies w) := by
  change (List.replicate n (some true)++none::(List.replicate m (some true)++none::List.replicate w (some true))).map Sum.inr = _
  simp only [graphSeedTallies,graphSeedTally,graphSeedDelimiter,List.map_append,List.map_cons,List.map_replicate]

private theorem graphSeedDimensionsLength (n m w : ℕ) : (encodeSteinerUnaryDimensionSeedBudget (n,m,w)).length = n+m+w+2 := by
  have length : ((encodeSteinerUnaryDimensionSeedBudget (n,m,w)).map (Sum.inr : Option Bool → GraphSeedSymbol)).length =
      (encodeSteinerUnaryDimensionSeedBudget (n,m,w)).length := by simp only [List.length_map]
  rw [← length,graphSeedDimensionsFrame]
  simp only [graphSeedTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

private noncomputable def graphSeedBudgetRun (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let w := (forestScale rows.toFinset h).log2+1
    let m := rows.toFinset.card
    GraphSeedRun (h := h) (graphSeedCfg h (some graphSeedBudgetStart)
      (graphSeedTallies n++graphSeedDelimiter::(graphSeedTallies m++graphSeedDelimiter::graphSeedTallies w)) [] [] [] [] [] [])
      (graphSeedCfg h none [] (steinerUnaryGraphSeedBudgetAnswer h rows) [] [] [] [] [])
      (steinerUnaryDimensionSeedBudgetTime h (n+m+w+2)) := by
  let w := (forestScale rows.toFinset h).log2+1
  let m := rows.toFinset.card
  let word := encodeSteinerUnaryDimensionSeedBudget (n,m,w)
  let answer := List.replicate (steinerBitBudget rows.toFinset h) (some true)
  have output : answer.map Sum.inr = steinerUnaryGraphSeedBudgetAnswer h rows := by
    simp only [answer,steinerUnaryGraphSeedBudgetAnswer,graphSeedTallies,graphSeedTally,List.map_replicate]
  have input : word.map Sum.inr = graphSeedTallies n++graphSeedDelimiter::(graphSeedTallies m++graphSeedDelimiter::graphSeedTallies w) :=
    graphSeedDimensionsFrame n m w
  have size : word.length = n+m+w+2 := graphSeedDimensionsLength n m w
  have run := graphSeedLift (h := h) (base := (GraphSeedBudget h).step) (graphSeedBudgetMounted h)
    (fun move => graphSeedBudgetStep h move) (graphSeedBudgetInit h word) (graphSeedBudgetHalt h answer)
    (steinerUnaryDimensionSeedBudgetMachine_source rows.toFinset h w rfl)
  have bounded := graphSeedRelax run (congrArg (steinerUnaryDimensionSeedBudgetTime h) size).le
  simpa only [input,output] using bounded

private def graphSeedWidthBound (h X : ℕ) : ℕ := 1+2*X*(X+1)^(h+1)

private theorem graphSeedWidth_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    (forestScale G h).log2+1 ≤ graphSeedWidthBound h n := by
  let dist := fun p : Fin n × Fin n => hops G p.1 p.2
  have scale : forestScale G h ≤ graphSeedWidthBound h n := by
    rw [← forestScaleFromDistanceRounds_eq G dist (fun _ => rfl) h]
    exact forestScaleFromDistanceRounds_le dist h
  have positive : 1 ≤ (forestScale G h).size := Nat.size_pos.mpr (forestScale_pos G h)
  rw [← max_size_eq_log2_add_one,max_eq_right positive]
  exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := forestScale G h))).trans scale

private theorem graphSeedVertices_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    n ≤ (encodeSteinerUnaryGraphHopCodes rows).length := by
  rw [graphSeedInputRows]
  simp only [graphSeedTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem graphSeedArc_le {n : ℕ} (G : Arcs (Fin n)) : G.card ≤ n^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Finset.card_le_univ G

/-- The three dimensions occupy at most this many symbols after framing the raw graph. -/
def steinerUnaryGraphSeedBudgetFrameBound (h X : ℕ) : ℕ := X+X^2+graphSeedWidthBound h X+2

/-- The transition bound for the original typed unary graph at a fixed height. -/
noncomputable def steinerUnaryGraphSeedBudgetTime (h X : ℕ) : ℕ :=
  graphSeedWidthTime h X+graphSeedArcTime X+steinerUnaryDimensionSeedBudgetTime h (steinerUnaryGraphSeedBudgetFrameBound h X)+
    4*X+2*graphSeedWidthBound h X+X^2+7

private theorem graphSeedInit (h : ℕ) (word : List GraphSeedSymbol) :
    initList (steinerUnaryGraphSeedBudgetMachine h) word = graphSeedCfg h (some .header) [] [] word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨some .header,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private theorem graphSeedHalt (h : ℕ) (result : List GraphSeedSymbol) :
    haltList (steinerUnaryGraphSeedBudgetMachine h) result = graphSeedCfg h none [] result [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 26 → List GraphSeedSymbol =>
    (⟨none,graphSeedInitial,tapes⟩ : (steinerUnaryGraphSeedBudgetMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

/-- Compute the exact graph-dependent budget directly from the original unary rows. -/
noncomputable def steinerUnaryGraphSeedBudgetMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let word := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime (steinerUnaryGraphSeedBudgetMachine h) word (some (steinerUnaryGraphSeedBudgetAnswer h rows))
      (steinerUnaryGraphSeedBudgetTime h word.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let X := input.length
  let m := rows.toFinset.card
  let w := (forestScale rows.toFinset h).log2+1
  have read := graphSeedReadGraph h rows
  have feedW := graphSeedFeedWidth h input.reverse [] (graphSeedTallies n) input.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedW
  have computeW := graphSeedWidthRun h rows (graphSeedTallies n) input.reverse
  have saveW := graphSeedSaveWidth h w [] (graphSeedTallies n) input.reverse
  rw [List.append_nil] at saveW
  have feedM := graphSeedFeedArcs h input.reverse [] (graphSeedTallies n) (graphSeedTallies w)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedM
  have computeM := graphSeedArcRun h rows (graphSeedTallies n) (graphSeedTallies w)
  have stageW := graphSeedStageWidth h w [] (graphSeedTallies m) (graphSeedTallies n)
  rw [List.append_nil] at stageW
  have stageM := graphSeedStageArcs h m (graphSeedDelimiter::graphSeedTallies w) (graphSeedTallies n)
  have stageN := graphSeedStageVertices h n (graphSeedDelimiter::(graphSeedTallies m++graphSeedDelimiter::graphSeedTallies w))
  have width := graphSeedThen (graphSeedThen feedW computeW) saveW
  have arcs := graphSeedThen feedM computeM
  have sizeFields := graphSeedThen (graphSeedThen stageW stageM) stageN
  have all := graphSeedThen (graphSeedThen (graphSeedThen (graphSeedThen read width) arcs) sizeFields) (graphSeedBudgetRun h rows)
  have nLe : n ≤ X := graphSeedVertices_le rows
  have mLe : m ≤ X^2 := (graphSeedArc_le rows.toFinset).trans (Nat.pow_le_pow_left nLe 2)
  have wLe : w ≤ graphSeedWidthBound h X := (graphSeedWidth_le rows.toFinset h).trans (by unfold graphSeedWidthBound; gcongr)
  have fieldLen : n+m+w+2 ≤ steinerUnaryGraphSeedBudgetFrameBound h X := by
    unfold steinerUnaryGraphSeedBudgetFrameBound
    omega
  have budgetLe := steinerUnaryDimensionSeedBudgetTime_mono h fieldLen
  change GraphSeedRun (h := h) (initList (steinerUnaryGraphSeedBudgetMachine h) input)
    (haltList (steinerUnaryGraphSeedBudgetMachine h) (steinerUnaryGraphSeedBudgetAnswer h rows)) (steinerUnaryGraphSeedBudgetTime h X)
  rw [graphSeedInit,graphSeedHalt]
  refine graphSeedRelax all ?_
  change ((X+1)+((X+1)+graphSeedWidthTime h X+(w+1))+(X+1+graphSeedArcTime X)+(w+1+(m+1)+(n+1)))+
      steinerUnaryDimensionSeedBudgetTime h (n+m+w+2) ≤ steinerUnaryGraphSeedBudgetTime h X
  unfold steinerUnaryGraphSeedBudgetTime
  omega

/-- The original unary graph has a native graph-to-budget transition polynomial at each fixed height. -/
noncomputable def steinerUnaryGraphSeedBudgetMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      id (fun request => steinerUnaryGraphSeedBudgetAnswer h request.2) where
  tm := steinerUnaryGraphSeedBudgetMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let width := Polynomial.C 1+Polynomial.C 2*X*(X+Polynomial.C 1)^(h+1)
    let frame := X+X^2+width+Polynomial.C 2
    (steinerUnaryGraphForestProposalWidthMachine_polytime h).time+steinerUnaryGraphArcCountMachine_polytime.time+
      (steinerUnaryDimensionSeedBudgetMachine_polytime h).time.comp frame+Polynomial.C 4*X+Polynomial.C 2*width+X^2+Polynomial.C 7
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_comp,graphSeedWidthTime_eval,graphSeedArcTime_eval,steinerUnaryDimensionSeedBudgetTime_eval,
      steinerUnaryGraphSeedBudgetTime,steinerUnaryGraphSeedBudgetFrameBound,graphSeedWidthBound] using
      steinerUnaryGraphSeedBudgetMachine_run h request.2

/-- Evaluating the graph-to-budget polynomial recovers the concrete bound. -/
theorem steinerUnaryGraphSeedBudgetTime_eval (h X : ℕ) :
    (steinerUnaryGraphSeedBudgetMachine_polytime h).time.eval X = steinerUnaryGraphSeedBudgetTime h X := by
  simp only [steinerUnaryGraphSeedBudgetMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,graphSeedWidthTime_eval,graphSeedArcTime_eval,
    steinerUnaryDimensionSeedBudgetTime_eval,steinerUnaryGraphSeedBudgetTime,steinerUnaryGraphSeedBudgetFrameBound,graphSeedWidthBound]

private theorem graphSeedPolynomial_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound i)

/-- The transition budget is monotone in the original graph length at fixed height. -/
theorem steinerUnaryGraphSeedBudgetTime_mono (h : ℕ) : Monotone (steinerUnaryGraphSeedBudgetTime h) := by
  intro a b bound
  change steinerUnaryGraphSeedBudgetTime h a ≤ steinerUnaryGraphSeedBudgetTime h b
  rw [← steinerUnaryGraphSeedBudgetTime_eval,← steinerUnaryGraphSeedBudgetTime_eval]
  exact graphSeedPolynomial_mono (steinerUnaryGraphSeedBudgetMachine_polytime h).time bound

/-- The graph row length bounds both the output tally and the number of requested bits. -/
def steinerUnaryGraphSeedBudgetValueBound (h X : ℕ) : ℕ := completeSteinerSeedPolynomial X (X^2) h*X^2

/-- The native output length satisfies the original polynomial bit-budget bound. -/
theorem steinerUnaryGraphSeedBudgetValue_le (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerBitBudget rows.toFinset h ≤ steinerUnaryGraphSeedBudgetValueBound h (encodeSteinerUnaryGraphHopCodes rows).length := by
  let X := (encodeSteinerUnaryGraphHopCodes rows).length
  let m := rows.toFinset.card
  have nLe : n ≤ X := graphSeedVertices_le rows
  have mLe : m ≤ X^2 := (graphSeedArc_le rows.toFinset).trans (Nat.pow_le_pow_left nLe 2)
  have polynomial : completeSteinerSeedPolynomial n m h ≤ completeSteinerSeedPolynomial X (X^2) h := by
    dsimp only [completeSteinerSeedPolynomial]
    gcongr
  have budget := steinerBitBudget_polynomial rows.toFinset h
  rw [Fintype.card_fin] at budget
  exact budget.trans (Nat.mul_le_mul polynomial mLe)

/-- The numerical budget bound is a polynomial in the original row length. -/
noncomputable def steinerUnaryGraphSeedBudgetValuePolynomial (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let m := X^2
  let history := Polynomial.C (h+1)*X^h
  let forest := X*Polynomial.C 2*history
  let scale := Polynomial.C 1+X*forest^2
  (Polynomial.C (16*(h+1)^2)*(X+Polynomial.C 1)*X*((scale+Polynomial.C 1)^2*(Polynomial.C 2*history+Polynomial.C 1))+
    (Polynomial.C 4*(X+Polynomial.C 1)*X+Polynomial.C 1)*(Polynomial.C 2*X)+m*(Polynomial.C 2*m))*m

/-- Evaluation of the numerical polynomial agrees with the bit-budget majorant. -/
theorem steinerUnaryGraphSeedBudgetValuePolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedBudgetValuePolynomial h).eval X = steinerUnaryGraphSeedBudgetValueBound h X := by
  simp only [steinerUnaryGraphSeedBudgetValuePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryGraphSeedBudgetValueBound,completeSteinerSeedPolynomial]

/-- A larger length cap also bounds the number of requested bits. -/
theorem steinerUnaryGraphSeedBudgetValueBound_mono (h : ℕ) : Monotone (steinerUnaryGraphSeedBudgetValueBound h) := by
  intro a b bound
  change steinerUnaryGraphSeedBudgetValueBound h a ≤ steinerUnaryGraphSeedBudgetValueBound h b
  rw [← steinerUnaryGraphSeedBudgetValuePolynomial_eval,← steinerUnaryGraphSeedBudgetValuePolynomial_eval]
  exact graphSeedPolynomial_mono (steinerUnaryGraphSeedBudgetValuePolynomial h) bound


private def graphSeedDimensionsProgram (h : ℕ) : GraphSeedLabel → GraphSeedProgram
  | .stageVertices => graphSeedTransfer 22 0 .stageVertices (load (fun _ => graphSeedInitial) halt)
  | label => graphSeedProgram h label

/-- Run the graph preparation and return the exact vertex count, distinct
arc count and proposal width at the existing budget-input boundary. -/
abbrev steinerUnaryGraphDimensionsMachine (h : ℕ) : FinTM2 where
  K := Fin 26
  k₀ := 5
  k₁ := 0
  Γ _ := GraphSeedSymbol
  Λ := GraphSeedLabel
  main := .header
  σ := GraphSeedRegister
  initialState := graphSeedInitial
  m := graphSeedDimensionsProgram h

/-- The unary three-field frame already used by the exact seed-budget machine. -/
def steinerUnaryGraphDimensionsAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : List GraphSeedSymbol :=
  (encodeSteinerUnaryDimensionSeedBudget (n,rows.toFinset.card,(forestScale rows.toFinset h).log2+1)).map Sum.inr

private def graphSeedIsPreparation : Option GraphSeedLabel → Prop
  | none => False
  | some (.budget _) => False
  | some _ => True

private theorem graphSeedBudgetLabels (code : StackMachineTag.Program (Fin 22) (Option Bool) GraphSeedBudgetLabel GraphSeedBudgetRegister)
    (r : GraphSeedRegister) (tapes : Fin 26 → List GraphSeedSymbol) :
    ¬ graphSeedIsPreparation
      (TM2.stepAux (StackIndexEmbedding.statement graphSeedBudgetSlots (graphSeedBudgetTag.statement code)) r tapes).l := by
  induction code generalizing r tapes with
  | push k f next ih => exact ih _ _
  | peek k f next ih => exact ih _ _
  | pop k f next ih => exact ih _ _
  | load f next ih => exact ih _ _
  | branch choose yes no left right =>
    simp only [StackMachineTag.statement,StackIndexEmbedding.statement,TM2.stepAux]
    cases choose (graphSeedBudgetTag.readRegister r) <;> first | exact right _ _ | exact left _ _
  | goto f => exact id
  | halt => exact id

private theorem graphSeedPreparationBackward (h : ℕ) {a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryGraphSeedBudgetMachine h).step a = some b) (last : graphSeedIsPreparation b.l) :
    graphSeedIsPreparation a.l := by
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label =>
    cases label <;> try exact True.intro
    case budget l =>
      have same : TM2.stepAux (StackIndexEmbedding.statement graphSeedBudgetSlots
          (graphSeedBudgetTag.statement ((GraphSeedBudget h).m l))) r tapes = b :=
        Option.some.inj move
      rw [← same] at last
      exact False.elim (graphSeedBudgetLabels ((GraphSeedBudget h).m l) r tapes last)

private theorem graphSeedDimensionsStep (h : ℕ) {a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryGraphSeedBudgetMachine h).step a = some b) (last : graphSeedIsPreparation b.l) :
    (steinerUnaryGraphDimensionsMachine h).step a = some b := by
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => exact move
  | some label =>
    cases label <;> try exact move
    case stageVertices =>
      cases upper : tapes 22 with
      | nil =>
        have next := congrArg TM2.Cfg.l (Option.some.inj move)
        change (TM2.stepAux (graphSeedProgram h .stageVertices) r tapes).l = b.l at next
        simp only [graphSeedProgram,graphSeedTransfer,graphSeedPop,TM2.stepAux,upper,List.head?_nil,
          Option.isSome_none,Bool.cond_false,graphSeedNext] at next
        rw [← next] at last
        exact False.elim last
      | cons mark rest =>
        change some (TM2.stepAux (graphSeedProgram h .stageVertices) r tapes) = some b at move
        change some (TM2.stepAux (graphSeedDimensionsProgram h .stageVertices) r tapes) = some b
        simpa only [graphSeedProgram,graphSeedDimensionsProgram,graphSeedTransfer,graphSeedPop,TM2.stepAux,upper,
          List.head?_cons,Option.isSome_some,Bool.cond_true] using move

private theorem graphSeedDimensionsIterate (h steps : ℕ) {a b : (steinerUnaryGraphSeedBudgetMachine h).Cfg}
    (trace : (flip bind (steinerUnaryGraphSeedBudgetMachine h).step)^[steps] (some a) = some b)
    (last : graphSeedIsPreparation b.l) :
    graphSeedIsPreparation a.l ∧
      (flip bind (steinerUnaryGraphDimensionsMachine h).step)^[steps] (some a) = some b := by
  induction steps generalizing a with
  | zero =>
    simp only [Function.iterate_zero,id_eq] at trace ⊢
    obtain rfl := Option.some.inj trace
    exact ⟨last,rfl⟩
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at trace ⊢
    change (flip bind (steinerUnaryGraphSeedBudgetMachine h).step)^[steps]
      ((steinerUnaryGraphSeedBudgetMachine h).step a) = some b at trace
    change graphSeedIsPreparation a.l ∧ (flip bind (steinerUnaryGraphDimensionsMachine h).step)^[steps]
      ((steinerUnaryGraphDimensionsMachine h).step a) = some b
    cases step : (steinerUnaryGraphSeedBudgetMachine h).step a with
    | none =>
      rw [step] at trace
      have fixed : (flip bind (steinerUnaryGraphSeedBudgetMachine h).step)^[steps] none = none :=
        Function.iterate_fixed (f := flip bind (steinerUnaryGraphSeedBudgetMachine h).step) rfl steps
      rw [fixed] at trace
      contradiction
    | some mid =>
      rw [step] at trace
      obtain ⟨middle,replay⟩ := ih trace
      rw [graphSeedDimensionsStep h step middle]
      exact ⟨graphSeedPreparationBackward h step middle,replay⟩

private def graphSeedMoveVertices (h count : ℕ) (word : List GraphSeedSymbol) :
    GraphSeedRun (h := h)
      (graphSeedCfg h (some .stageVertices) word [] [] (graphSeedTallies count) [] [] [])
      (graphSeedCfg h (some .stageVertices) (graphSeedTallies count++word) [] [] [] [] [] []) count := by
  induction count generalizing word with
  | zero =>
    simp only [graphSeedTallies,List.replicate_zero,List.nil_append]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ count ih =>
    have tick : (steinerUnaryGraphSeedBudgetMachine h).step
          (graphSeedCfg h (some .stageVertices) word [] [] (graphSeedTallies (count+1)) [] [] []) =
        some (graphSeedCfg h (some .stageVertices) (graphSeedTally::word) [] [] (graphSeedTallies count) [] [] []) := by
      simp only [FinTM2.step,steinerUnaryGraphSeedBudgetMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedProgram,
        graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedNext,graphSeedUpdate22,graphSeedUpdate0]
      rfl
    simpa only [graphSeedTallies,List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_comm] using
      graphSeedThen (graphSeedOne tick) (ih (graphSeedTally::word))

private theorem graphSeedDimensionsFinish (h : ℕ) (word : List GraphSeedSymbol) :
    (steinerUnaryGraphDimensionsMachine h).step (graphSeedCfg h (some .stageVertices) word [] [] [] [] [] []) =
      some (haltList (steinerUnaryGraphDimensionsMachine h) word) := by
  have done : (steinerUnaryGraphDimensionsMachine h).step (graphSeedCfg h (some .stageVertices) word [] [] [] [] [] []) =
      some (graphSeedCfg h none word [] [] [] [] [] []) := by
    simp only [FinTM2.step,steinerUnaryGraphDimensionsMachine,graphSeedCfg,TM2.step,TM2.stepAux,graphSeedDimensionsProgram,
      graphSeedTransfer,graphSeedTrue,graphSeedPop,graphSeedUpdate22]
    rfl
  rw [done]
  apply congrArg some
  apply congrArg (fun stk : Fin 26 → List GraphSeedSymbol =>
    (⟨none,graphSeedInitial,stk⟩ : (steinerUnaryGraphDimensionsMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private noncomputable def graphSeedDimensionsPrefixTime (h X : ℕ) : ℕ :=
  graphSeedWidthTime h X+graphSeedArcTime X+4*X+2*graphSeedWidthBound h X+X^2+6

/-- Bound the transitions used by graph framing, width computation and arc counting. -/
noncomputable def steinerUnaryGraphDimensionsTime (h X : ℕ) : ℕ := graphSeedDimensionsPrefixTime h X+1

private theorem graphSeedDimensionSizeBounds (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryGraphHopCodes rows).length
    n ≤ X ∧ rows.toFinset.card ≤ X^2 ∧ (forestScale rows.toFinset h).log2+1 ≤ graphSeedWidthBound h X := by
  dsimp only
  have nLe := graphSeedVertices_le rows
  refine ⟨nLe,(graphSeedArc_le rows.toFinset).trans (Nat.pow_le_pow_left nLe 2),?_⟩
  exact (graphSeedWidth_le rows.toFinset h).trans (by unfold graphSeedWidthBound; gcongr)

private noncomputable def graphSeedDimensionsPrefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    GraphSeedRun (h := h) (initList (steinerUnaryGraphSeedBudgetMachine h) input)
      (graphSeedCfg h (some .stageVertices) (steinerUnaryGraphDimensionsAnswer h rows) [] [] [] [] [] [])
      (graphSeedDimensionsPrefixTime h input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let X := input.length
  let m := rows.toFinset.card
  let w := (forestScale rows.toFinset h).log2+1
  have read := graphSeedReadGraph h rows
  have feedW := graphSeedFeedWidth h input.reverse [] (graphSeedTallies n) input.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedW
  have width := graphSeedWidthRun h rows (graphSeedTallies n) input.reverse
  have saveW := graphSeedSaveWidth h w [] (graphSeedTallies n) input.reverse
  rw [List.append_nil] at saveW
  have feedM := graphSeedFeedArcs h input.reverse [] (graphSeedTallies n) (graphSeedTallies w)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedM
  have arcs := graphSeedArcRun h rows (graphSeedTallies n) (graphSeedTallies w)
  have stageW := graphSeedStageWidth h w [] (graphSeedTallies m) (graphSeedTallies n)
  rw [List.append_nil] at stageW
  have stageM := graphSeedStageArcs h m (graphSeedDelimiter::graphSeedTallies w) (graphSeedTallies n)
  have stageN := graphSeedMoveVertices h n (graphSeedDelimiter::(graphSeedTallies m++graphSeedDelimiter::graphSeedTallies w))
  have computeW := graphSeedThen (graphSeedThen feedW width) saveW
  have computeM := graphSeedThen feedM arcs
  have sizes := graphSeedThen (graphSeedThen stageW stageM) stageN
  have all := graphSeedThen (graphSeedThen (graphSeedThen read computeW) computeM) sizes
  obtain ⟨nLe,mLe,wLe⟩ := graphSeedDimensionSizeBounds h rows
  change n ≤ X at nLe
  change m ≤ X^2 at mLe
  change w ≤ graphSeedWidthBound h X at wLe
  change GraphSeedRun (h := h) (initList (steinerUnaryGraphSeedBudgetMachine h) input)
    (graphSeedCfg h (some .stageVertices) ((encodeSteinerUnaryDimensionSeedBudget (n,m,w)).map Sum.inr) [] [] [] [] [] [])
    (graphSeedDimensionsPrefixTime h X)
  rw [graphSeedInit,graphSeedDimensionsFrame]
  refine graphSeedRelax all ?_
  change X+1+(X+1+graphSeedWidthTime h X+(w+1))+(X+1+graphSeedArcTime X)+(w+1+(m+1)+n) ≤ graphSeedDimensionsPrefixTime h X
  unfold graphSeedDimensionsPrefixTime
  omega

/-- The exact prepared dimensions fit a polynomial-sized unary frame. -/
theorem steinerUnaryGraphDimensionsAnswer_length_le (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryGraphDimensionsAnswer h rows).length ≤ steinerUnaryGraphSeedBudgetFrameBound h (encodeSteinerUnaryGraphHopCodes rows).length := by
  obtain ⟨size,arcs,width⟩ := graphSeedDimensionSizeBounds h rows
  rw [steinerUnaryGraphDimensionsAnswer,List.length_map,graphSeedDimensionsLength]
  unfold steinerUnaryGraphSeedBudgetFrameBound
  omega

/-- Return the actual graph's counts and proposal width directly from its unary rows. -/
noncomputable def steinerUnaryGraphDimensionsMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime (steinerUnaryGraphDimensionsMachine h) input (some (steinerUnaryGraphDimensionsAnswer h rows))
      (steinerUnaryGraphDimensionsTime h input.length) := by
  dsimp only
  let input := encodeSteinerUnaryGraphHopCodes rows
  let answer := steinerUnaryGraphDimensionsAnswer h rows
  let prepared := graphSeedCfg h (some .stageVertices) answer [] [] [] [] [] []
  have certificate : GraphSeedRun (h := h) (initList (steinerUnaryGraphSeedBudgetMachine h) input) prepared
      (graphSeedDimensionsPrefixTime h input.length) := graphSeedDimensionsPrefix h rows
  have replay := (graphSeedDimensionsIterate h certificate.steps certificate.evals_in_steps (show graphSeedIsPreparation prepared.l from True.intro)).2
  have start : initList (steinerUnaryGraphDimensionsMachine h) input = initList (steinerUnaryGraphSeedBudgetMachine h) input := rfl
  have build : EvalsToInTime (steinerUnaryGraphDimensionsMachine h).step (initList (steinerUnaryGraphDimensionsMachine h) input)
      (some prepared) (graphSeedDimensionsPrefixTime h input.length) := by
    rw [start]
    exact ⟨⟨certificate.steps,replay⟩,certificate.steps_le_m⟩
  have haltRun : EvalsToInTime (steinerUnaryGraphDimensionsMachine h).step prepared
      (some (haltList (steinerUnaryGraphDimensionsMachine h) answer)) 1 :=
    ⟨⟨1,graphSeedDimensionsFinish h answer⟩,le_rfl⟩
  change EvalsToInTime (steinerUnaryGraphDimensionsMachine h).step (initList (steinerUnaryGraphDimensionsMachine h) input)
    (some (haltList (steinerUnaryGraphDimensionsMachine h) answer)) (steinerUnaryGraphDimensionsTime h input.length)
  simpa only [steinerUnaryGraphDimensionsTime,Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ build haltRun

/-- The original graph-to-dimensions computation is polynomial at fixed height. -/
noncomputable def steinerUnaryGraphDimensionsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      id (fun request => steinerUnaryGraphDimensionsAnswer h request.2) where
  tm := steinerUnaryGraphDimensionsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let width := Polynomial.C 1+Polynomial.C 2*X*(X+Polynomial.C 1)^(h+1)
    (steinerUnaryGraphForestProposalWidthMachine_polytime h).time+steinerUnaryGraphArcCountMachine_polytime.time+
      Polynomial.C 4*X+Polynomial.C 2*width+X^2+Polynomial.C 6+Polynomial.C 1
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,graphSeedWidthTime_eval,graphSeedArcTime_eval,
      steinerUnaryGraphDimensionsTime,graphSeedDimensionsPrefixTime,graphSeedWidthBound] using steinerUnaryGraphDimensionsMachine_run h request.2

/-- The transition polynomial evaluates to the stated framing bound. -/
theorem steinerUnaryGraphDimensionsTime_eval (h X : ℕ) :
    (steinerUnaryGraphDimensionsMachine_polytime h).time.eval X = steinerUnaryGraphDimensionsTime h X := by
  simp only [steinerUnaryGraphDimensionsMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,graphSeedWidthTime_eval,graphSeedArcTime_eval,steinerUnaryGraphDimensionsTime,
    graphSeedDimensionsPrefixTime,graphSeedWidthBound]

/-- A larger graph frame length bounds the same fixed-height computation. -/
theorem steinerUnaryGraphDimensionsTime_mono (h : ℕ) : Monotone (steinerUnaryGraphDimensionsTime h) := by
  intro a b le
  change steinerUnaryGraphDimensionsTime h a ≤ steinerUnaryGraphDimensionsTime h b
  rw [← steinerUnaryGraphDimensionsTime_eval,← steinerUnaryGraphDimensionsTime_eval]
  exact graphSeedPolynomial_mono _ le
end OnlineReachabilityPreservers
