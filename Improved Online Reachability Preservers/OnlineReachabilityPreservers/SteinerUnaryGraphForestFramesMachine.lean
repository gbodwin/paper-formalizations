import OnlineReachabilityPreservers.SteinerUnaryForestScaleMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphHopTableMachine
import OnlineReachabilityPreservers.SteinerUnaryReverseGraphMachine

/-! Compute the two distance orders required by the height-forest evaluator. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ForestFramesSymbol := SteinerUnaryCappedRowsSymbol
private abbrev ForestFramesTable := steinerUnaryGraphHopTableMachine
private abbrev ForestFramesReverse := steinerUnaryReverseGraphMachine
private instance : Fintype ForestFramesTable.Λ := ForestFramesTable.ΛFin
private instance : Fintype ForestFramesReverse.Λ := ForestFramesReverse.ΛFin

private inductive ForestFramesLabel where
  | read | restoreFirst | restoreSecond
  | table (forward : Bool) (label : ForestFramesTable.Λ)
  | reverse (label : ForestFramesReverse.Λ)
  | header (forward : Bool) | collect (forward : Bool) | finish
  deriving Fintype

private abbrev ForestFramesRegister := Option ForestFramesSymbol × ForestFramesTable.σ × ForestFramesReverse.σ
private abbrev ForestFramesProgram := StackMachineTag.Program (Fin 20) ForestFramesSymbol ForestFramesLabel ForestFramesRegister

private def forestFramesTally : ForestFramesSymbol := Sum.inr (some true)
private def forestFramesBound : ForestFramesSymbol := Sum.inl false
private def forestFramesSeparator : ForestFramesSymbol := Sum.inr (some false)
private def forestFramesRegister (seen : Option ForestFramesSymbol) : ForestFramesRegister :=
  (seen,ForestFramesTable.initialState,ForestFramesReverse.initialState)
private def forestFramesNext (label : ForestFramesLabel) : ForestFramesProgram :=
  load (fun _ => forestFramesRegister none) (goto fun _ => label)
private def forestFramesPop (slot : Fin 20) (code : ForestFramesProgram) : ForestFramesProgram :=
  pop slot (fun _ seen => forestFramesRegister seen) code
private def forestFramesSeen (r : ForestFramesRegister) : ForestFramesSymbol := r.1.getD forestFramesBound

private def forestFramesTableTag (forward : Bool) :
    StackMachineTag ForestFramesSymbol ForestFramesSymbol ForestFramesTable.Λ ForestFramesLabel
      ForestFramesTable.σ ForestFramesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ForestFramesReverse.initialState)
  readRegister r := r.2.1
  writeLabel := .table forward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestFramesReverseTag :
    StackMachineTag ForestFramesSymbol ForestFramesSymbol ForestFramesReverse.Λ ForestFramesLabel
      ForestFramesReverse.σ ForestFramesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ForestFramesTable.initialState,r)
  readRegister r := r.2.2
  writeLabel := .reverse
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def forestFramesTableStart (forward : Bool) : ForestFramesLabel := .table forward ForestFramesTable.main
private def forestFramesReverseStart : ForestFramesLabel := .reverse ForestFramesReverse.main

private def forestFramesTableSlots : Fin 17 ↪ Fin 20 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) h)

private def forestFramesReverseSlots : Fin 3 ↪ Fin 20 where
  toFun := ![5,0,1]
  inj' := by intro a b same; fin_cases a <;> fin_cases b <;> simp_all

private def forestFramesTableCode :
    ForestFramesLabel → StackMachineTag.Program (Fin 17) ForestFramesSymbol ForestFramesLabel ForestFramesRegister
  | .table forward label => (forestFramesTableTag forward).returningStatement (.header forward) (ForestFramesTable.m label)
  | _ => halt

private def forestFramesReverseCode :
    ForestFramesLabel → StackMachineTag.Program (Fin 3) ForestFramesSymbol ForestFramesLabel ForestFramesRegister
  | .reverse label => forestFramesReverseTag.returningStatement (forestFramesTableStart false) (ForestFramesReverse.m label)
  | _ => halt

private def forestFramesHeader : ℕ → ForestFramesProgram → ForestFramesProgram
  | 0, next => push 19 (fun _ => forestFramesBound) next
  | h+1, next => push 19 (fun _ => forestFramesTally) (forestFramesHeader h next)

private def forestFramesCollectEnd : Bool → ForestFramesProgram
  | true => push 19 (fun _ => forestFramesSeparator) (forestFramesNext .restoreSecond)
  | false => forestFramesNext .finish

private def forestFramesProgram (height : ℕ) : ForestFramesLabel → ForestFramesProgram
  | .read => forestFramesPop 5 <| branch (fun r => r.1.isSome)
      (push 17 forestFramesSeen <| push 18 forestFramesSeen (forestFramesNext .read)) (forestFramesNext .restoreFirst)
  | .restoreFirst => forestFramesPop 17 <| branch (fun r => r.1.isSome)
      (push 5 forestFramesSeen (forestFramesNext .restoreFirst)) (forestFramesNext (forestFramesTableStart true))
  | .restoreSecond => forestFramesPop 18 <| branch (fun r => r.1.isSome)
      (push 5 forestFramesSeen (forestFramesNext .restoreSecond)) (forestFramesNext forestFramesReverseStart)
  | .table forward label => StackIndexEmbedding.statement forestFramesTableSlots (forestFramesTableCode (.table forward label))
  | .reverse label => StackIndexEmbedding.statement forestFramesReverseSlots (forestFramesReverseCode (.reverse label))
  | .header forward => forestFramesHeader height (forestFramesNext (.collect forward))
  | .collect forward => forestFramesPop 6 <| branch (fun r => r.1.isSome)
      (push 19 forestFramesSeen (forestFramesNext (.collect forward))) (forestFramesCollectEnd forward)
  | .finish => forestFramesPop 19 <| branch (fun r => r.1.isSome)
      (push 5 forestFramesSeen (forestFramesNext .finish)) (load (fun _ => forestFramesRegister none) halt)

/-- Compute the exact framed inward and outward distance inputs
from a single unary graph, with height fixed in the control program. -/
abbrev steinerUnaryGraphForestFramesMachine (height : ℕ) : FinTM2 where
  K := Fin 20
  k₀ := 5
  k₁ := 5
  Γ _ := ForestFramesSymbol
  Λ := ForestFramesLabel
  main := .read
  σ := ForestFramesRegister
  initialState := forestFramesRegister none
  m := forestFramesProgram height

private def forestFramesTapes (input table work saved out : List ForestFramesSymbol) : Fin 20 → List ForestFramesSymbol :=
  ![[],[],[],[],[],input,table,[],[],[],[],[],[],[],[],[],[],work,saved,out]

private def forestFramesCfg (h : ℕ) (label : Option ForestFramesLabel)
    (input table work saved out : List ForestFramesSymbol) : (steinerUnaryGraphForestFramesMachine h).Cfg :=
  ⟨label,forestFramesRegister none,forestFramesTapes input table work saved out⟩

private theorem forestFramesUpdate5 (input table work saved out word : List ForestFramesSymbol) :
    Function.update (forestFramesTapes input table work saved out) 5 word =
      forestFramesTapes word table work saved out := by
  funext i
  fin_cases i <;> simp [forestFramesTapes,Function.update]

private theorem forestFramesUpdate6 (input table work saved out word : List ForestFramesSymbol) :
    Function.update (forestFramesTapes input table work saved out) 6 word =
      forestFramesTapes input word work saved out := by
  funext i
  fin_cases i <;> simp [forestFramesTapes,Function.update]

private theorem forestFramesUpdate17 (input table work saved out word : List ForestFramesSymbol) :
    Function.update (forestFramesTapes input table work saved out) 17 word =
      forestFramesTapes input table word saved out := by
  funext i
  fin_cases i <;> simp [forestFramesTapes,Function.update]

private theorem forestFramesUpdate18 (input table work saved out word : List ForestFramesSymbol) :
    Function.update (forestFramesTapes input table work saved out) 18 word =
      forestFramesTapes input table work word out := by
  funext i
  fin_cases i <;> simp [forestFramesTapes,Function.update]

private theorem forestFramesUpdate19 (input table work saved out word : List ForestFramesSymbol) :
    Function.update (forestFramesTapes input table work saved out) 19 word =
      forestFramesTapes input table work saved word := by
  funext i
  fin_cases i <;> simp [forestFramesTapes,Function.update]

private abbrev ForestFramesRun {height : ℕ} (a b : (steinerUnaryGraphForestFramesMachine height).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphForestFramesMachine height).step a (some b) time

private def forestFramesOne {height : ℕ} {a b : (steinerUnaryGraphForestFramesMachine height).Cfg}
    (move : (steinerUnaryGraphForestFramesMachine height).step a = some b) : ForestFramesRun (height := height) a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def forestFramesThen {height : ℕ} {a b c : (steinerUnaryGraphForestFramesMachine height).Cfg} {x y : ℕ}
    (first : ForestFramesRun (height := height) a b x) (second : ForestFramesRun (height := height) b c y) :
    ForestFramesRun (height := height) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def forestFramesRelax {height : ℕ} {a b : (steinerUnaryGraphForestFramesMachine height).Cfg} {x y : ℕ}
    (run : ForestFramesRun (height := height) a b x) (bound : x ≤ y) : ForestFramesRun (height := height) a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem forestFramesRead_push (h : ℕ) (symbol : ForestFramesSymbol) (i w s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some .read) (symbol::i) [] w s o) =
      some (forestFramesCfg h (some .read) i [] (symbol::w) (symbol::s) o) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    forestFramesProgram,forestFramesPop,forestFramesSeen,forestFramesNext,forestFramesUpdate5,forestFramesUpdate17,forestFramesUpdate18]
  rfl

private theorem forestFramesRead_end (h : ℕ) (w s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some .read) [] [] w s o) =
      some (forestFramesCfg h (some .restoreFirst) [] [] w s o) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    forestFramesProgram,forestFramesPop,forestFramesNext,forestFramesUpdate5]
  rfl

private def forestFramesRead (h : ℕ) (word w s o : List ForestFramesSymbol) :
    ForestFramesRun (height := h) (forestFramesCfg h (some .read) word [] w s o)
      (forestFramesCfg h (some .restoreFirst) [] [] (word.reverse++w) (word.reverse++s) o) (word.length+1) := by
  induction word generalizing w s with
  | nil => exact forestFramesOne (forestFramesRead_end h w s o)
  | cons symbol word ih =>
    have run := forestFramesThen (forestFramesOne (forestFramesRead_push h symbol word w s o)) (ih (symbol::w) (symbol::s))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def forestFramesMoveLabel : Bool → ForestFramesLabel
  | true => .restoreFirst
  | false => .restoreSecond

private def forestFramesMoveReturn : Bool → ForestFramesLabel
  | true => forestFramesTableStart true
  | false => forestFramesReverseStart

private def forestFramesMoveCfg (h : ℕ) : Bool → ForestFramesLabel →
    List ForestFramesSymbol → List ForestFramesSymbol → List ForestFramesSymbol → List ForestFramesSymbol →
    (steinerUnaryGraphForestFramesMachine h).Cfg
  | true,label,i,w,s,o => forestFramesCfg h (some label) i [] w s o
  | false,label,i,w,s,o => forestFramesCfg h (some label) i [] s w o

private theorem forestFramesRestore_push (h : ℕ) (forward : Bool) (symbol : ForestFramesSymbol)
    (i w s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesMoveCfg h forward (forestFramesMoveLabel forward) i (symbol::w) s o) =
      some (forestFramesMoveCfg h forward (forestFramesMoveLabel forward) (symbol::i) w s o) := by
  cases forward <;> simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesMoveCfg,forestFramesMoveLabel,
    forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,forestFramesProgram,forestFramesPop,forestFramesSeen,
    forestFramesNext,forestFramesUpdate5,forestFramesUpdate17,forestFramesUpdate18] <;> rfl

private theorem forestFramesRestore_end (h : ℕ) (forward : Bool) (i s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesMoveCfg h forward (forestFramesMoveLabel forward) i [] s o) =
      some (forestFramesMoveCfg h forward (forestFramesMoveReturn forward) i [] s o) := by
  cases forward <;> simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesMoveCfg,forestFramesMoveLabel,
    forestFramesMoveReturn,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,forestFramesProgram,forestFramesPop,
    forestFramesNext,forestFramesUpdate17,forestFramesUpdate18] <;> rfl

private def forestFramesRestore (h : ℕ) (forward : Bool) (i w s o : List ForestFramesSymbol) :
    ForestFramesRun (height := h) (forestFramesMoveCfg h forward (forestFramesMoveLabel forward) i w s o)
      (forestFramesMoveCfg h forward (forestFramesMoveReturn forward) (w.reverse++i) [] s o) (w.length+1) := by
  induction w generalizing i with
  | nil => exact forestFramesOne (forestFramesRestore_end h forward i s o)
  | cons symbol w ih =>
    have run := forestFramesThen (forestFramesOne (forestFramesRestore_push h forward symbol i w s o)) (ih (symbol::i))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def forestFramesHeightWord (h : ℕ) : List ForestFramesSymbol :=
  List.replicate h forestFramesTally++[forestFramesBound]

private theorem forestFramesHeaderAux (h : ℕ) (code : ForestFramesProgram) (r : ForestFramesRegister)
    (i t w s o : List ForestFramesSymbol) :
    Turing.TM2.stepAux (forestFramesHeader h code) r (forestFramesTapes i t w s o) =
      Turing.TM2.stepAux code r (forestFramesTapes i t w s ((forestFramesHeightWord h).reverse++o)) := by
  induction h generalizing o with
  | zero =>
    simp only [forestFramesHeader,Turing.TM2.stepAux,forestFramesUpdate19]
    rfl
  | succ h ih =>
    simp only [forestFramesHeader,Turing.TM2.stepAux,forestFramesUpdate19]
    rw [ih]
    have shaped : (forestFramesHeightWord h).reverse++forestFramesTally::o =
        (forestFramesHeightWord (h+1)).reverse++o := by
      simp only [forestFramesHeightWord,List.replicate_succ,List.cons_append,List.reverse_cons,List.append_assoc,List.nil_append]
    have tape : forestFramesTapes i t w s o 19 = o := rfl
    rw [tape,shaped]

private theorem forestFramesHeader_step (h : ℕ) (forward : Bool) (t s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some (.header forward)) [] t [] s o) =
      some (forestFramesCfg h (some (.collect forward)) [] t [] s ((forestFramesHeightWord h).reverse++o)) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,forestFramesProgram]
  rw [forestFramesHeaderAux]
  rfl

private def forestFramesAfterCollect : Bool → ForestFramesLabel
  | true => .restoreSecond
  | false => .finish

private def forestFramesSeparated : Bool → List ForestFramesSymbol → List ForestFramesSymbol
  | true, out => forestFramesSeparator::out
  | false, out => out

private theorem forestFramesCollect_push (h : ℕ) (forward : Bool) (symbol : ForestFramesSymbol) (t s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some (.collect forward)) [] (symbol::t) [] s o) =
      some (forestFramesCfg h (some (.collect forward)) [] t [] s (symbol::o)) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    forestFramesProgram,forestFramesPop,forestFramesSeen,forestFramesNext,forestFramesUpdate6,forestFramesUpdate19]
  rfl

private theorem forestFramesCollect_end (h : ℕ) (forward : Bool) (s o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some (.collect forward)) [] [] [] s o) =
      some (forestFramesCfg h (some (forestFramesAfterCollect forward)) [] [] [] s (forestFramesSeparated forward o)) := by
  cases forward <;> simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,
    Turing.TM2.stepAux,forestFramesProgram,forestFramesPop,forestFramesCollectEnd,forestFramesNext,forestFramesUpdate6,
    forestFramesUpdate19] <;> rfl

private def forestFramesCollect (h : ℕ) (forward : Bool) (t s o : List ForestFramesSymbol) :
    ForestFramesRun (height := h) (forestFramesCfg h (some (.collect forward)) [] t [] s o)
      (forestFramesCfg h (some (forestFramesAfterCollect forward)) [] [] [] s (forestFramesSeparated forward (t.reverse++o)))
      (t.length+1) := by
  induction t generalizing o with
  | nil => exact forestFramesOne (forestFramesCollect_end h forward s o)
  | cons symbol t ih =>
    have run := forestFramesThen (forestFramesOne (forestFramesCollect_push h forward symbol t s o)) (ih (symbol::o))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem forestFramesFinish_push (h : ℕ) (symbol : ForestFramesSymbol) (i o : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some .finish) i [] [] [] (symbol::o)) =
      some (forestFramesCfg h (some .finish) (symbol::i) [] [] [] o) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    forestFramesProgram,forestFramesPop,forestFramesSeen,forestFramesNext,forestFramesUpdate5,forestFramesUpdate19]
  rfl

private theorem forestFramesFinish_end (h : ℕ) (i : List ForestFramesSymbol) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesCfg h (some .finish) i [] [] [] []) =
      some (forestFramesCfg h none i [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryGraphForestFramesMachine,forestFramesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    forestFramesProgram,forestFramesPop,forestFramesUpdate19]
  rfl

private def forestFramesFinish (h : ℕ) (i o : List ForestFramesSymbol) :
    ForestFramesRun (height := h) (forestFramesCfg h (some .finish) i [] [] [] o)
      (forestFramesCfg h none (o.reverse++i) [] [] [] []) (o.length+1) := by
  induction o generalizing i with
  | nil => exact forestFramesOne (forestFramesFinish_end h i)
  | cons symbol o ih =>
    have run := forestFramesThen (forestFramesOne (forestFramesFinish_push h symbol i o)) (ih (symbol::i))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private theorem forestFramesMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 20)
    (active : Fin k → List ForestFramesSymbol) (extra expected : Fin 20 → List ForestFramesSymbol)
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

private noncomputable def forestFramesTableMounted (h : ℕ) (forward : Bool) (s o : List ForestFramesSymbol)
    (c : ForestFramesTable.Cfg) : (steinerUnaryGraphForestFramesMachine h).Cfg :=
  StackIndexEmbedding.configuration forestFramesTableSlots (forestFramesTapes [] [] [] s o)
    ((forestFramesTableTag forward).returningConfiguration (.header forward) c)

private theorem forestFramesTable_step (h : ℕ) (forward : Bool) (s o : List ForestFramesSymbol)
    {a b : ForestFramesTable.Cfg} (move : ForestFramesTable.step a = some b) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesTableMounted h forward s o a) =
      some (forestFramesTableMounted h forward s o b) := by
  have tagged := (forestFramesTableTag forward).step_embedded_return (.header forward)
    (base := ForestFramesTable.m) (host := forestFramesTableCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on forestFramesTableSlots (base := forestFramesTableCode)
    (forestFramesTapes [] [] [] s o) ((forestFramesTableTag forward).returningConfiguration (.header forward) a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem forestFramesTable_tapes (h : ℕ) (forward : Bool) (i t s o : List ForestFramesSymbol)
    (c : ForestFramesTable.Cfg) (shape : c.stk = ![[],[],[],[],[],i,t,[],[],[],[],[],[],[],[],[],[]]) :
    (forestFramesTableMounted h forward s o c).stk = forestFramesTapes i t [] s o := by
  change StackIndexEmbedding.tapesAt forestFramesTableSlots (fun k => (c.stk k).map id)
    (forestFramesTapes [] [] [] s o) = _
  apply forestFramesMountedTapes
  · intro j
    rw [List.map_id,shape]
    fin_cases j <;> rfl
  · intro j outside
    have outside5 : j ≠ 5 := fun same => outside 5 same.symm
    have outside6 : j ≠ 6 := fun same => outside 6 same.symm
    have same5 := congrFun (forestFramesUpdate5 [] [] [] s o i) j
    have same6 := congrFun (forestFramesUpdate6 i [] [] s o t) j
    rw [Function.update_of_ne outside5] at same5
    rw [Function.update_of_ne outside6] at same6
    exact same5.trans same6

private theorem forestFramesTable_init (h : ℕ) (forward : Bool) (i s o : List ForestFramesSymbol) :
    forestFramesTableMounted h forward s o (initList ForestFramesTable i) =
      forestFramesCfg h (some (forestFramesTableStart forward)) i [] [] s o := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨some (forestFramesTableStart forward),forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  exact forestFramesTable_tapes h forward i [] s o _ (by funext j; fin_cases j <;> rfl)

private theorem forestFramesTable_halt (h : ℕ) (forward : Bool) (t s o : List ForestFramesSymbol) :
    forestFramesTableMounted h forward s o (haltList ForestFramesTable t) =
      forestFramesCfg h (some (.header forward)) [] t [] s o := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨some (.header forward),forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  exact forestFramesTable_tapes h forward [] t s o _ (by funext j; fin_cases j <;> rfl)

private noncomputable def forestFramesTableRun (h : ℕ) (forward : Bool) {n : ℕ} (rows : List (Fin n × Fin n))
    (s o : List ForestFramesSymbol) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    let answer := steinerUnaryHopTableAnswer rows.toFinset
    ForestFramesRun (height := h) (forestFramesCfg h (some (forestFramesTableStart forward)) input [] [] s o)
      (forestFramesCfg h (some (.header forward)) [] answer [] s o) (steinerUnaryGraphHopTableTime input.length) := by
  let run := steinerUnaryGraphHopTableMachine_run rows
  have moved := iterate_map_some (forestFramesTableMounted h forward s o)
    (fun move => forestFramesTable_step h forward s o move) run.steps run.evals_in_steps
  rw [forestFramesTable_init,forestFramesTable_halt] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def forestFramesReverseMounted (h : ℕ) (o : List ForestFramesSymbol) (c : ForestFramesReverse.Cfg) :
    (steinerUnaryGraphForestFramesMachine h).Cfg :=
  StackIndexEmbedding.configuration forestFramesReverseSlots (forestFramesTapes [] [] [] [] o)
    (forestFramesReverseTag.returningConfiguration (forestFramesTableStart false) c)

private theorem forestFramesReverse_step (h : ℕ) (o : List ForestFramesSymbol) {a b : ForestFramesReverse.Cfg}
    (move : ForestFramesReverse.step a = some b) :
    (steinerUnaryGraphForestFramesMachine h).step (forestFramesReverseMounted h o a) =
      some (forestFramesReverseMounted h o b) := by
  have tagged := forestFramesReverseTag.step_embedded_return (forestFramesTableStart false)
    (base := ForestFramesReverse.m) (host := forestFramesReverseCode) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on forestFramesReverseSlots (base := forestFramesReverseCode)
    (forestFramesTapes [] [] [] [] o) (forestFramesReverseTag.returningConfiguration (forestFramesTableStart false) a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem forestFramesReverse_tapes (h : ℕ) (word o : List ForestFramesSymbol)
    (c : ForestFramesReverse.Cfg) (shape : c.stk = ![word,[],[]]) :
    (forestFramesReverseMounted h o c).stk = forestFramesTapes word [] [] [] o := by
  change StackIndexEmbedding.tapesAt forestFramesReverseSlots (fun k => (c.stk k).map id)
    (forestFramesTapes [] [] [] [] o) = _
  apply forestFramesMountedTapes
  · intro j
    rw [List.map_id,shape]
    fin_cases j <;> rfl
  · intro j outside
    have absent : j ≠ 5 := fun same => outside 0 same.symm
    have updated := congrFun (forestFramesUpdate5 [] [] [] [] o word) j
    rw [Function.update_of_ne absent] at updated
    exact updated

private theorem forestFramesReverse_init (h : ℕ) (word o : List ForestFramesSymbol) :
    forestFramesReverseMounted h o (initList ForestFramesReverse word) =
      forestFramesCfg h (some forestFramesReverseStart) word [] [] [] o := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨some forestFramesReverseStart,forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  exact forestFramesReverse_tapes h word o _ (by funext j; fin_cases j <;> rfl)

private theorem forestFramesReverse_halt (h : ℕ) (word o : List ForestFramesSymbol) :
    forestFramesReverseMounted h o (haltList ForestFramesReverse word) =
      forestFramesCfg h (some (forestFramesTableStart false)) word [] [] [] o := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨some (forestFramesTableStart false),forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  exact forestFramesReverse_tapes h word o _ (by funext j; fin_cases j <;> rfl)

private def forestFramesReverseRun (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (out : List ForestFramesSymbol) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    ForestFramesRun (height := h) (forestFramesCfg h (some forestFramesReverseStart) input [] [] [] out)
      (forestFramesCfg h (some (forestFramesTableStart false)) (encodeSteinerUnaryGraphHopCodes (rows.map Prod.swap)) [] [] [] out)
      (3*input.length+2) := by
  let run := steinerUnaryReverseGraphMachine_run (n,rows.map steinerUnaryArcValues)
  have moved := iterate_map_some (forestFramesReverseMounted h out)
    (fun move => forestFramesReverse_step h out move) run.steps run.evals_in_steps
  rw [forestFramesReverse_init,forestFramesReverse_halt] at moved
  have executed : ForestFramesRun (height := h) _ _ _ := ⟨⟨run.steps,moved⟩,run.steps_le_m⟩
  simpa only [steinerUnaryReverseGraphAnswer_fin,encodeSteinerUnaryReverseGraph,encodeSteinerUnaryGraphHopCodes] using executed

private theorem forestFramesGraphReverseLength {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryGraphHopCodes (rows.map Prod.swap)).length = (encodeSteinerUnaryGraphHopCodes rows).length := by
  have same := steinerUnaryReverseGraphAnswer_length (n,rows.map steinerUnaryArcValues)
  simpa only [steinerUnaryReverseGraphAnswer_fin,encodeSteinerUnaryReverseGraph,encodeSteinerUnaryGraphHopCodes] using same

/-- Cubic distance framing after the quadratic graph-to-code encoding. -/
def steinerUnaryGraphHopTableSizeBound (X : ℕ) : ℕ :=
  let C := 3*(X^2+X+1)
  C^3+2*C^2+2*C+1

theorem steinerUnaryGraphHopTableAnswer_length_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryHopTableAnswer rows.toFinset).length ≤ steinerUnaryGraphHopTableSizeBound (encodeSteinerUnaryGraphHopCodes rows).length := by
  refine (steinerUnaryHopTableAnswer_length_le rows.toFinset).trans ?_
  have codeLength := steinerUnaryGraphHopTableCodeSize rows
  dsimp only [steinerUnaryGraphHopTableSizeBound] at codeLength ⊢
  gcongr

/-- The exact forest input from one raw graph includes both hop orders. -/
def steinerUnaryGraphForestFramesAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : List ForestFramesSymbol :=
  encodeSteinerUnaryForestScaleInput (fun pair => hops rows.toFinset pair.1 pair.2) h

private theorem forestFramesHeightTable (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) :
    forestFramesHeightWord h++steinerUnaryHopTableAnswer G =
      encodeSteinerUnaryDistanceHeight (fun pair => hops G pair.1 pair.2) h := by
  rw [steinerUnaryHopTableAnswer_columns]
  change (List.replicate h forestFramesTally++[forestFramesBound])++
    (encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances (List.ofFn fun target => List.ofFn fun source => hops G source target)) =
    List.replicate h forestFramesTally++forestFramesBound::
      (encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances (List.ofFn fun target => List.ofFn fun source => hops G source target))
  rw [List.append_assoc,List.singleton_append]

private theorem forestFramesAnswer_eq (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerUnaryGraphForestFramesAnswer h rows =
      (forestFramesHeightWord h++steinerUnaryHopTableAnswer rows.toFinset)++
        forestFramesSeparator::(forestFramesHeightWord h++steinerUnaryHopTableAnswer (rows.map Prod.swap).toFinset) := by
  rw [forestFramesHeightTable,forestFramesHeightTable,toFinset_map_swap_reverseArcs]
  have swapped : (fun pair : Fin n × Fin n => hops (reverseArcs rows.toFinset) pair.1 pair.2) =
      fun pair => hops rows.toFinset pair.2 pair.1 :=
    funext fun pair => hops_reverseArcs_all rows.toFinset pair.2 pair.1
  rw [swapped]
  rfl

private theorem forestFramesHeight_length (h : ℕ) : (forestFramesHeightWord h).length = h+1 := by
  simp only [forestFramesHeightWord,List.length_append,List.length_replicate,List.length_singleton]

theorem steinerUnaryGraphForestFramesAnswer_length_le (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let X := (encodeSteinerUnaryGraphHopCodes rows).length
    (steinerUnaryGraphForestFramesAnswer h rows).length ≤ 2*steinerUnaryGraphHopTableSizeBound X+2*h+3 := by
  have first := steinerUnaryGraphHopTableAnswer_length_le rows
  have second := steinerUnaryGraphHopTableAnswer_length_le (rows.map Prod.swap)
  rw [forestFramesGraphReverseLength] at second
  dsimp only
  rw [forestFramesAnswer_eq]
  simp only [List.length_append,List.length_cons,forestFramesHeight_length]
  omega

private theorem forestFrames_init (h : ℕ) (word : List ForestFramesSymbol) :
    initList (steinerUnaryGraphForestFramesMachine h) word = forestFramesCfg h (some .read) word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨some .read,forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  funext j
  fin_cases j <;> rfl

private theorem forestFrames_halt (h : ℕ) (word : List ForestFramesSymbol) :
    haltList (steinerUnaryGraphForestFramesMachine h) word = forestFramesCfg h none word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 20 → List ForestFramesSymbol =>
    (⟨none,forestFramesRegister none,tapes⟩ : (steinerUnaryGraphForestFramesMachine h).Cfg))
  funext j
  fin_cases j <;> rfl

/-- Two directed table computations and the linear assembly of their frames. -/
def steinerUnaryGraphForestFramesTime (h X : ℕ) : ℕ :=
  2*steinerUnaryGraphHopTableTime X+6*X+4*steinerUnaryGraphHopTableSizeBound X+2*h+13

/-- From one original unary graph, calculate the exact two frames used
by the native forest scale computation. -/
noncomputable def steinerUnaryGraphForestFramesMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime (steinerUnaryGraphForestFramesMachine h) input
      (some (steinerUnaryGraphForestFramesAnswer h rows)) (steinerUnaryGraphForestFramesTime h input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let reversed := rows.map Prod.swap
  let first := steinerUnaryHopTableAnswer rows.toFinset
  let second := steinerUnaryHopTableAnswer reversed.toFinset
  let pref := forestFramesHeightWord h
  let joined := forestFramesSeparator::(first.reverse++pref.reverse)
  let answer := steinerUnaryGraphForestFramesAnswer h rows
  let X := input.length
  have staged := forestFramesRead h input [] [] []
  simp only [List.append_nil] at staged
  have restore := forestFramesRestore h true [] input.reverse input.reverse []
  simp only [forestFramesMoveCfg,forestFramesMoveLabel,forestFramesMoveReturn,List.reverse_reverse,
    List.append_nil,List.length_reverse] at restore
  have table₁ := forestFramesTableRun h true rows input.reverse []
  have header₁ := forestFramesOne (forestFramesHeader_step h true first input.reverse [])
  rw [List.append_nil] at header₁
  have collect₁ := forestFramesCollect h true first input.reverse pref.reverse
  simp only [forestFramesAfterCollect,forestFramesSeparated] at collect₁
  have restoreOther := forestFramesRestore h false [] input.reverse [] joined
  simp only [forestFramesMoveCfg,forestFramesMoveLabel,forestFramesMoveReturn,
    List.reverse_reverse,List.append_nil,List.length_reverse] at restoreOther
  have reverse := forestFramesReverseRun h rows joined
  have table₂ := forestFramesTableRun h false reversed [] joined
  dsimp only [reversed] at table₂
  rw [forestFramesGraphReverseLength] at table₂
  have header₂ := forestFramesOne (forestFramesHeader_step h false second [] joined)
  have collect₂ := forestFramesCollect h false second [] (pref.reverse++joined)
  simp only [forestFramesAfterCollect,forestFramesSeparated] at collect₂
  have archive : second.reverse++(pref.reverse++joined) = answer.reverse := by
    dsimp only [answer,joined,pref,first,second,reversed]
    rw [forestFramesAnswer_eq]
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  rw [archive] at collect₂
  have finish := forestFramesFinish h [] answer.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at finish
  have twoCopies := forestFramesThen staged restore
  have firstRun := forestFramesThen (forestFramesThen table₁ header₁) collect₁
  have secondInput := forestFramesThen restoreOther reverse
  have secondRun := forestFramesThen (forestFramesThen table₂ header₂) collect₂
  have run := forestFramesThen (forestFramesThen (forestFramesThen (forestFramesThen twoCopies firstRun) secondInput) secondRun) finish
  change ForestFramesRun (height := h) (initList (steinerUnaryGraphForestFramesMachine h) input)
    (haltList (steinerUnaryGraphForestFramesMachine h) answer) (steinerUnaryGraphForestFramesTime h X)
  rw [forestFrames_init,forestFrames_halt]
  refine forestFramesRelax run ?_
  have length₁ : first.length ≤ steinerUnaryGraphHopTableSizeBound X :=
    steinerUnaryGraphHopTableAnswer_length_le rows
  have length₂ := steinerUnaryGraphHopTableAnswer_length_le reversed
  dsimp only [reversed] at length₂
  rw [forestFramesGraphReverseLength] at length₂
  change second.length ≤ steinerUnaryGraphHopTableSizeBound X at length₂
  have answerSize : answer.length ≤ 2*steinerUnaryGraphHopTableSizeBound X+2*h+3 :=
    steinerUnaryGraphForestFramesAnswer_length_le h rows
  change (X+1+(X+1))+(steinerUnaryGraphHopTableTime X+1+(first.length+1))+
    (X+1+(3*X+2))+(steinerUnaryGraphHopTableTime X+1+(second.length+1))+(answer.length+1) ≤ _
  unfold steinerUnaryGraphForestFramesTime
  omega

private theorem forestFramesGraphTime_eval (X : ℕ) :
    steinerUnaryGraphHopTableMachine_polytime.time.eval X = steinerUnaryGraphHopTableTime X := by
  simp only [steinerUnaryGraphHopTableMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryHopTableTime_eval,steinerUnaryGraphHopTableTime]

/-- At every fixed height, building the complete two-orientation forest
input has a native polynomial transition certificate. -/
noncomputable def steinerUnaryGraphForestFramesMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      id (fun request => steinerUnaryGraphForestFramesAnswer h request.2) where
  tm := steinerUnaryGraphForestFramesMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let C := Polynomial.C 3*(X^2+X+Polynomial.C 1)
    let B := C^3+Polynomial.C 2*C^2+Polynomial.C 2*C+Polynomial.C 1
    Polynomial.C 2*steinerUnaryGraphHopTableMachine_polytime.time+
      Polynomial.C 6*X+Polynomial.C 4*B+Polynomial.C (2*h+13)
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,forestFramesGraphTime_eval,steinerUnaryGraphForestFramesTime,
      steinerUnaryGraphHopTableSizeBound,Nat.add_assoc] using
      steinerUnaryGraphForestFramesMachine_run h request.2

/-- The graph-to-forest framing polynomial evaluates to the native bound. -/
theorem steinerUnaryGraphForestFramesTime_eval (h X : ℕ) :
    (steinerUnaryGraphForestFramesMachine_polytime h).time.eval X = steinerUnaryGraphForestFramesTime h X := by
  simp only [steinerUnaryGraphForestFramesMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,forestFramesGraphTime_eval,steinerUnaryGraphForestFramesTime,
    steinerUnaryGraphHopTableSizeBound,Nat.add_assoc]

end OnlineReachabilityPreservers
