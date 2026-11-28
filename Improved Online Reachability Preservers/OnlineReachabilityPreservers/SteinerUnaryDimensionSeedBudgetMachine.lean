import OnlineReachabilityPreservers.SteinerUnaryCountSeedBudgetMachine
import OnlineReachabilityPreservers.SteinerUnaryEarlyCoordinateMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexHubCountMachine

/-! Compute a fixed-height fair-bit budget from the graph dimensions and proposal width. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev DimensionHub := steinerUnaryVertexHubCountMachine
private abbrev DimensionEarly (h : ℕ) := steinerUnaryEarlyCoordinateMachine h
private abbrev DimensionBudget := steinerUnaryCountSeedBudgetMachine
private abbrev DimensionEarlyLabel := (DimensionEarly 0).Λ
private abbrev DimensionEarlyRegister := (DimensionEarly 0).σ
private instance : Fintype DimensionHub.Λ := DimensionHub.ΛFin
private instance : Fintype DimensionHub.σ := DimensionHub.σFin
private instance : Fintype DimensionEarlyLabel := (DimensionEarly 0).ΛFin
private instance : Fintype DimensionEarlyRegister := (DimensionEarly 0).σFin
private instance : Fintype DimensionBudget.Λ := DimensionBudget.ΛFin
private instance : Fintype DimensionBudget.σ := DimensionBudget.σFin

private inductive DimensionBudgetLabel where
  | vertices | arcs | width | feedHub | hub (label : DimensionHub.Λ) | saveHub
  | feedEarlyWidth | feedEarlyVertex | early (label : DimensionEarlyLabel) | beginFields
  | stageHub | stageWidth | stageEarly | stageVertex | stageArc | budget (label : DimensionBudget.Λ)
  deriving Fintype

private abbrev DimensionBudgetSymbol := Option Bool
private abbrev DimensionBudgetRegister := Option DimensionBudgetSymbol × DimensionHub.σ × DimensionEarlyRegister × DimensionBudget.σ
private abbrev DimensionBudgetProgram := StackMachineTag.Program (Fin 22) DimensionBudgetSymbol DimensionBudgetLabel DimensionBudgetRegister

private def dimensionBudgetInitial : DimensionBudgetRegister :=
  (none,DimensionHub.initialState,(DimensionEarly 0).initialState,DimensionBudget.initialState)
private def dimensionBudgetNext (label : DimensionBudgetLabel) : DimensionBudgetProgram :=
  load (fun _ => dimensionBudgetInitial) (goto fun _ => label)
private def dimensionBudgetPop (slot : Fin 22) (code : DimensionBudgetProgram) : DimensionBudgetProgram :=
  pop slot (fun _ seen => (seen,DimensionHub.initialState,(DimensionEarly 0).initialState,DimensionBudget.initialState)) code
private def dimensionBudgetPush (slot : Fin 22) (code : DimensionBudgetProgram) : DimensionBudgetProgram :=
  push slot (fun _ => some true) code
private def dimensionBudgetField (code : DimensionBudgetProgram) : DimensionBudgetProgram := push 0 (fun _ => some false) code
private def dimensionBudgetIsTally (r : DimensionBudgetRegister) : Bool := r.1 == some (some true)

private def dimensionBudgetTransfer (source dest : Fin 22) (again : DimensionBudgetLabel)
    (finish : DimensionBudgetProgram) : DimensionBudgetProgram :=
  dimensionBudgetPop source <| branch (fun r => r.1.isSome) (dimensionBudgetPush dest (dimensionBudgetNext again)) finish

private def dimensionBudgetSlots (k : ℕ) (fits : k ≤ 22) : Fin k ↪ Fin 22 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) h)

private abbrev dimensionBudgetHubSlots := dimensionBudgetSlots 15 (by decide)
private abbrev dimensionBudgetEarlySlots := dimensionBudgetSlots 13 (by decide)
private abbrev dimensionBudgetFinalSlots := dimensionBudgetSlots 10 (by decide)

private def dimensionBudgetHubTag :
    StackMachineTag DimensionBudgetSymbol DimensionBudgetSymbol DimensionHub.Λ DimensionBudgetLabel DimensionHub.σ DimensionBudgetRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,(DimensionEarly 0).initialState,DimensionBudget.initialState)
  readRegister r := r.2.1
  writeLabel := .hub
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def dimensionBudgetEarlyTag :
    StackMachineTag Bool DimensionBudgetSymbol DimensionEarlyLabel DimensionBudgetLabel DimensionEarlyRegister DimensionBudgetRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,DimensionHub.initialState,r,DimensionBudget.initialState)
  readRegister r := r.2.2.1
  writeLabel := .early
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def dimensionBudgetFinalTag :
    StackMachineTag Bool DimensionBudgetSymbol DimensionBudget.Λ DimensionBudgetLabel DimensionBudget.σ DimensionBudgetRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,DimensionHub.initialState,(DimensionEarly 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .budget
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def dimensionBudgetHubCode : DimensionBudgetLabel → StackMachineTag.Program (Fin 15) DimensionBudgetSymbol DimensionBudgetLabel DimensionBudgetRegister
  | .hub label => dimensionBudgetHubTag.returningStatement .saveHub (DimensionHub.m label)
  | _ => halt

private def dimensionBudgetEarlyCode (h : ℕ) : DimensionBudgetLabel → StackMachineTag.Program (Fin 13) DimensionBudgetSymbol DimensionBudgetLabel DimensionBudgetRegister
  | .early label => dimensionBudgetEarlyTag.returningStatement .beginFields ((DimensionEarly h).m label)
  | _ => halt

private def dimensionBudgetFinalCode : DimensionBudgetLabel → StackMachineTag.Program (Fin 10) DimensionBudgetSymbol DimensionBudgetLabel DimensionBudgetRegister
  | .budget label => dimensionBudgetFinalTag.statement (DimensionBudget.m label)
  | _ => halt

private def dimensionBudgetHubStart : DimensionBudgetLabel := .hub DimensionHub.main
private def dimensionBudgetEarlyStart : DimensionBudgetLabel := .early (DimensionEarly 0).main
private def dimensionBudgetFinalStart : DimensionBudgetLabel := .budget DimensionBudget.main

private def dimensionBudgetProgram (h : ℕ) : DimensionBudgetLabel → DimensionBudgetProgram
  | .vertices => dimensionBudgetPop 0 <| branch dimensionBudgetIsTally
      (dimensionBudgetPush 15 <| dimensionBudgetPush 16 <| dimensionBudgetPush 17 (dimensionBudgetNext .vertices))
      (dimensionBudgetNext .arcs)
  | .arcs => dimensionBudgetPop 0 <| branch dimensionBudgetIsTally
      (dimensionBudgetPush 18 (dimensionBudgetNext .arcs)) (dimensionBudgetNext .width)
  | .width => dimensionBudgetPop 0 <| branch (fun r => r.1.isSome)
      (dimensionBudgetPush 19 <| dimensionBudgetPush 20 (dimensionBudgetNext .width)) (dimensionBudgetNext .feedHub)
  | .feedHub => dimensionBudgetTransfer 17 0 .feedHub (dimensionBudgetNext dimensionBudgetHubStart)
  | .hub label => StackIndexEmbedding.statement dimensionBudgetHubSlots (dimensionBudgetHubCode (.hub label))
  | .saveHub => dimensionBudgetTransfer 0 21 .saveHub (dimensionBudgetNext .feedEarlyWidth)
  | .feedEarlyWidth => dimensionBudgetTransfer 20 0 .feedEarlyWidth (dimensionBudgetField (dimensionBudgetNext .feedEarlyVertex))
  | .feedEarlyVertex => dimensionBudgetTransfer 16 0 .feedEarlyVertex (dimensionBudgetNext dimensionBudgetEarlyStart)
  | .early label => StackIndexEmbedding.statement dimensionBudgetEarlySlots (dimensionBudgetEarlyCode h (.early label))
  | .beginFields => dimensionBudgetField (dimensionBudgetNext .stageHub)
  | .stageHub => dimensionBudgetTransfer 21 0 .stageHub (dimensionBudgetField (dimensionBudgetNext .stageWidth))
  | .stageWidth => dimensionBudgetTransfer 19 0 .stageWidth (dimensionBudgetField (dimensionBudgetNext .stageEarly))
  | .stageEarly => dimensionBudgetTransfer 4 0 .stageEarly (dimensionBudgetField (dimensionBudgetNext .stageVertex))
  | .stageVertex => dimensionBudgetTransfer 15 0 .stageVertex (dimensionBudgetField (dimensionBudgetNext .stageArc))
  | .stageArc => dimensionBudgetTransfer 18 0 .stageArc (dimensionBudgetNext dimensionBudgetFinalStart)
  | .budget label => StackIndexEmbedding.statement dimensionBudgetFinalSlots (dimensionBudgetFinalCode (.budget label))

/-- Compute the hub count and early coordinate count from the supplied
original dimensions, then evaluate the complete decoder budget. -/
abbrev steinerUnaryDimensionSeedBudgetMachine (h : ℕ) : FinTM2 where
  K := Fin 22
  k₀ := 0
  k₁ := 4
  Γ _ := DimensionBudgetSymbol
  Λ := DimensionBudgetLabel
  main := .vertices
  σ := DimensionBudgetRegister
  initialState := dimensionBudgetInitial
  m := dimensionBudgetProgram h

private def dimensionBudgetTallies (n : ℕ) : List DimensionBudgetSymbol := List.replicate n (some true)

private def dimensionBudgetTapes (word result n earlyN hubN m width earlyW hubs : List DimensionBudgetSymbol) : Fin 22 → List DimensionBudgetSymbol :=
  ![word,[],[],[],result,[],[],[],[],[],[],[],[],[],[],n,earlyN,hubN,m,width,earlyW,hubs]

private def dimensionBudgetCfg (h : ℕ) (label : Option DimensionBudgetLabel)
    (word result n earlyN hubN m width earlyW hubs : List DimensionBudgetSymbol) : (steinerUnaryDimensionSeedBudgetMachine h).Cfg :=
  ⟨label,dimensionBudgetInitial,dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs⟩

private abbrev DimensionBudgetRun {h : ℕ} (a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryDimensionSeedBudgetMachine h).step a (some b) time

private def dimensionBudgetOne {h : ℕ} {a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryDimensionSeedBudgetMachine h).step a = some b) : DimensionBudgetRun (h := h) a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def dimensionBudgetThen {h : ℕ} {a b c : (steinerUnaryDimensionSeedBudgetMachine h).Cfg} {x y : ℕ}
    (first : DimensionBudgetRun (h := h) a b x) (second : DimensionBudgetRun (h := h) b c y) : DimensionBudgetRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def dimensionBudgetRelax {h : ℕ} {a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg} {x y : ℕ}
    (run : DimensionBudgetRun (h := h) a b x) (bound : x ≤ y) : DimensionBudgetRun (h := h) a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

/-- Give the vertex count, arc count and proposed forest width in unary. -/
def encodeSteinerUnaryDimensionSeedBudget (request : ℕ × ℕ × ℕ) : List DimensionBudgetSymbol :=
  dimensionBudgetTallies request.1++none::(dimensionBudgetTallies request.2.1++none::dimensionBudgetTallies request.2.2)

/-- The five fields sent to the budget stage. -/
def steinerUnaryDimensionSeedBudgetCounts (h : ℕ) (request : ℕ × ℕ × ℕ) : SteinerUnarySeedBudgetCounts where
  vertexCount := request.1
  arcCount := request.2.1
  proposalWidth := request.2.2
  earlyCount := earlySeedCoordinateCountByWidth (Fin request.1) h request.2.2
  hubCount := steinerHubDraws request.1 (steinerThinThreshold request.1)

/-- The exact native budget at the supplied proposal width. -/
def steinerUnaryDimensionSeedBudgetAnswer (h : ℕ) (request : ℕ × ℕ × ℕ) : List DimensionBudgetSymbol :=
  (steinerUnaryCountSeedBudgetAnswer (steinerUnaryDimensionSeedBudgetCounts h request)).map some

private theorem dimensionBudgetUpdate0 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 0 new = dimensionBudgetTapes new result n earlyN hubN m width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate4 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 4 new = dimensionBudgetTapes word new n earlyN hubN m width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate15 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 15 new = dimensionBudgetTapes word result new earlyN hubN m width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate16 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 16 new = dimensionBudgetTapes word result n new hubN m width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate17 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 17 new = dimensionBudgetTapes word result n earlyN new m width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate18 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 18 new = dimensionBudgetTapes word result n earlyN hubN new width earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate19 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 19 new = dimensionBudgetTapes word result n earlyN hubN m new earlyW hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate20 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 20 new = dimensionBudgetTapes word result n earlyN hubN m width new hubs := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetUpdate21 (word result n earlyN hubN m width earlyW hubs new : List DimensionBudgetSymbol) :
    Function.update (dimensionBudgetTapes word result n earlyN hubN m width earlyW hubs) 21 new = dimensionBudgetTapes word result n earlyN hubN m width earlyW new := by
  funext i
  fin_cases i <;> simp [dimensionBudgetTapes,Function.update]

private theorem dimensionBudgetAppend_push (n : ℕ) (tail : List DimensionBudgetSymbol) :
    dimensionBudgetTallies n++some true::tail = dimensionBudgetTallies (n+1)++tail := by
  simp only [dimensionBudgetTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem dimensionBudgetVertices_push (h : ℕ) (word n earlyN hubN : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .vertices) (some true::word) [] n earlyN hubN [] [] [] []) =
      some (dimensionBudgetCfg h (some .vertices) word [] (some true::n) (some true::earlyN) (some true::hubN) [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate15,dimensionBudgetUpdate16,dimensionBudgetUpdate17]
  rfl

private theorem dimensionBudgetVertices_end (h : ℕ) (word n earlyN hubN : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .vertices) (none::word) [] n earlyN hubN [] [] [] []) =
      some (dimensionBudgetCfg h (some .arcs) word [] n earlyN hubN [] [] [] []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate15,dimensionBudgetUpdate16,dimensionBudgetUpdate17]
  rfl

private theorem dimensionBudgetArcs_push (h : ℕ) (word n earlyN hubN m : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .arcs) (some true::word) [] n earlyN hubN m [] [] []) =
      some (dimensionBudgetCfg h (some .arcs) word [] n earlyN hubN (some true::m) [] [] []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate18]
  rfl

private theorem dimensionBudgetArcs_end (h : ℕ) (word n earlyN hubN m : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .arcs) (none::word) [] n earlyN hubN m [] [] []) =
      some (dimensionBudgetCfg h (some .width) word [] n earlyN hubN m [] [] []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate18]
  rfl

private theorem dimensionBudgetWidth_push (h : ℕ) (word : List DimensionBudgetSymbol) (n earlyN hubN m w earlyW : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .width) (some true::word) [] n earlyN hubN m w earlyW []) =
      some (dimensionBudgetCfg h (some .width) word [] n earlyN hubN m (some true::w) (some true::earlyW) []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate19,dimensionBudgetUpdate20]
  rfl

private theorem dimensionBudgetWidth_end (h : ℕ) (n earlyN hubN m w earlyW : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .width) [] [] n earlyN hubN m w earlyW []) =
      some (dimensionBudgetCfg h (some .feedHub) [] [] n earlyN hubN m w earlyW []) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate19,dimensionBudgetUpdate20]
  rfl

private def dimensionBudgetReadVertices (h k : ℕ) (word n earlyN hubN : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .vertices) (dimensionBudgetTallies k++none::word) [] n earlyN hubN [] [] [] [])
      (dimensionBudgetCfg h (some .arcs) word [] (dimensionBudgetTallies k++n) (dimensionBudgetTallies k++earlyN)
        (dimensionBudgetTallies k++hubN) [] [] [] []) (k+1) := by
  induction k generalizing n earlyN hubN with
  | zero => exact dimensionBudgetOne (dimensionBudgetVertices_end h word n earlyN hubN)
  | succ k ih =>
    have run := dimensionBudgetThen (dimensionBudgetOne (dimensionBudgetVertices_push h _ n earlyN hubN))
      (ih (some true::n) (some true::earlyN) (some true::hubN))
    rw [dimensionBudgetAppend_push,dimensionBudgetAppend_push,dimensionBudgetAppend_push] at run
    exact dimensionBudgetRelax run (by omega)

private def dimensionBudgetReadArcs (h k : ℕ) (word n earlyN hubN m : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .arcs) (dimensionBudgetTallies k++none::word) [] n earlyN hubN m [] [] [])
      (dimensionBudgetCfg h (some .width) word [] n earlyN hubN (dimensionBudgetTallies k++m) [] [] []) (k+1) := by
  induction k generalizing m with
  | zero => exact dimensionBudgetOne (dimensionBudgetArcs_end h word n earlyN hubN m)
  | succ k ih =>
    have run := dimensionBudgetThen (dimensionBudgetOne (dimensionBudgetArcs_push h _ n earlyN hubN m)) (ih (some true::m))
    rw [dimensionBudgetAppend_push] at run
    exact dimensionBudgetRelax run (by omega)

private def dimensionBudgetReadWidth (h k : ℕ) (n earlyN hubN m w earlyW : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .width) (dimensionBudgetTallies k) [] n earlyN hubN m w earlyW [])
      (dimensionBudgetCfg h (some .feedHub) [] [] n earlyN hubN m (dimensionBudgetTallies k++w)
        (dimensionBudgetTallies k++earlyW) []) (k+1) := by
  induction k generalizing w earlyW with
  | zero => exact dimensionBudgetOne (dimensionBudgetWidth_end h n earlyN hubN m w earlyW)
  | succ k ih =>
    have run := dimensionBudgetThen (dimensionBudgetOne (dimensionBudgetWidth_push h _ n earlyN hubN m w earlyW))
      (ih (some true::w) (some true::earlyW))
    rw [dimensionBudgetAppend_push,dimensionBudgetAppend_push] at run
    exact dimensionBudgetRelax run (by omega)

private def dimensionBudgetMoveAll (h : ℕ)
    (phase : List DimensionBudgetSymbol → List DimensionBudgetSymbol → (steinerUnaryDimensionSeedBudgetMachine h).Cfg)
    (done : List DimensionBudgetSymbol → (steinerUnaryDimensionSeedBudgetMachine h).Cfg)
    (move : ∀ src dst, (steinerUnaryDimensionSeedBudgetMachine h).step (phase (some true::src) dst) = some (phase src (some true::dst)))
    (finish : ∀ dst, (steinerUnaryDimensionSeedBudgetMachine h).step (phase [] dst) = some (done dst))
    (n : ℕ) (dst : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (phase (dimensionBudgetTallies n) dst) (done (dimensionBudgetTallies n++dst)) (n+1) := by
  induction n generalizing dst with
  | zero => exact dimensionBudgetOne (finish dst)
  | succ n ih =>
    have run := dimensionBudgetThen (dimensionBudgetOne (move _ dst)) (ih (some true::dst))
    rw [dimensionBudgetAppend_push] at run
    exact dimensionBudgetRelax run (by omega)

private theorem dimensionBudgetBegin (h : ℕ) (result n m width hubs : List DimensionBudgetSymbol) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetCfg h (some .beginFields) [] result n [] [] m width [] hubs) =
      some (dimensionBudgetCfg h (some .stageHub) [some false] result n [] [] m width [] hubs) := by
  simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
    dimensionBudgetField,dimensionBudgetNext,dimensionBudgetUpdate0]
  rfl

private def dimensionBudgetFeedHub (h k : ℕ) (word n earlyN m width earlyW : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .feedHub) word [] n earlyN (dimensionBudgetTallies k) m width earlyW [])
      (dimensionBudgetCfg h (some dimensionBudgetHubStart) (dimensionBudgetTallies k++word) [] n earlyN [] m width earlyW []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .feedHub) dest [] n earlyN source m width earlyW [])
    (fun dest => dimensionBudgetCfg h (some dimensionBudgetHubStart) dest [] n earlyN [] m width earlyW []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate17,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate17,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetSaveHub (h k : ℕ) (word n earlyN m width earlyW : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .saveHub) (dimensionBudgetTallies k) [] n earlyN [] m width earlyW word)
      (dimensionBudgetCfg h (some .feedEarlyWidth) [] [] n earlyN [] m width earlyW (dimensionBudgetTallies k++word)) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .saveHub) source [] n earlyN [] m width earlyW dest)
    (fun dest => dimensionBudgetCfg h (some .feedEarlyWidth) [] [] n earlyN [] m width earlyW dest) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate21]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate0,dimensionBudgetUpdate21]
    rfl

private def dimensionBudgetFeedEarlyWidth (h k : ℕ) (word n earlyN m width hubs : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .feedEarlyWidth) word [] n earlyN [] m width (dimensionBudgetTallies k) hubs)
      (dimensionBudgetCfg h (some .feedEarlyVertex) (some false::(dimensionBudgetTallies k++word)) [] n earlyN [] m width [] hubs) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .feedEarlyWidth) dest [] n earlyN [] m width source hubs)
    (fun dest => dimensionBudgetCfg h (some .feedEarlyVertex) (some false::dest) [] n earlyN [] m width [] hubs) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate20,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate20,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetFeedEarlyVertex (h k : ℕ) (word n m width hubs : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .feedEarlyVertex) word [] n (dimensionBudgetTallies k) [] m width [] hubs)
      (dimensionBudgetCfg h (some dimensionBudgetEarlyStart) (dimensionBudgetTallies k++word) [] n [] [] m width [] hubs) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .feedEarlyVertex) dest [] n source [] m width [] hubs)
    (fun dest => dimensionBudgetCfg h (some dimensionBudgetEarlyStart) dest [] n [] [] m width [] hubs) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate16,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate16,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetStageHub (h k : ℕ) (word result n m width : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .stageHub) word result n [] [] m width [] (dimensionBudgetTallies k))
      (dimensionBudgetCfg h (some .stageWidth) (some false::(dimensionBudgetTallies k++word)) result n [] [] m width [] []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .stageHub) dest result n [] [] m width [] source)
    (fun dest => dimensionBudgetCfg h (some .stageWidth) (some false::dest) result n [] [] m width [] []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate21,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate21,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetStageWidth (h k : ℕ) (word result n m : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .stageWidth) word result n [] [] m (dimensionBudgetTallies k) [] [])
      (dimensionBudgetCfg h (some .stageEarly) (some false::(dimensionBudgetTallies k++word)) result n [] [] m [] [] []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .stageWidth) dest result n [] [] m source [] [])
    (fun dest => dimensionBudgetCfg h (some .stageEarly) (some false::dest) result n [] [] m [] [] []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate19,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate19,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetStageEarly (h k : ℕ) (word n m : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .stageEarly) word (dimensionBudgetTallies k) n [] [] m [] [] [])
      (dimensionBudgetCfg h (some .stageVertex) (some false::(dimensionBudgetTallies k++word)) [] n [] [] m [] [] []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .stageEarly) dest source n [] [] m [] [] [])
    (fun dest => dimensionBudgetCfg h (some .stageVertex) (some false::dest) [] n [] [] m [] [] []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate4,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate4,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetStageVertex (h k : ℕ) (word m : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .stageVertex) word [] (dimensionBudgetTallies k) [] [] m [] [] [])
      (dimensionBudgetCfg h (some .stageArc) (some false::(dimensionBudgetTallies k++word)) [] [] [] [] m [] [] []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .stageVertex) dest [] source [] [] m [] [] [])
    (fun dest => dimensionBudgetCfg h (some .stageArc) (some false::dest) [] [] [] [] m [] [] []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate15,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetField,dimensionBudgetUpdate15,dimensionBudgetUpdate0]
    rfl

private def dimensionBudgetStageArc (h k : ℕ) (word : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some .stageArc) word [] [] [] [] (dimensionBudgetTallies k) [] [] [])
      (dimensionBudgetCfg h (some dimensionBudgetFinalStart) (dimensionBudgetTallies k++word) [] [] [] [] [] [] [] []) (k+1) := by
  refine dimensionBudgetMoveAll h (fun source dest => dimensionBudgetCfg h (some .stageArc) dest [] [] [] [] source [] [] [])
    (fun dest => dimensionBudgetCfg h (some dimensionBudgetFinalStart) dest [] [] [] [] [] [] [] []) ?_ ?_ k word
  · intro source dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate18,dimensionBudgetUpdate0]
    rfl
  · intro dest
    simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
      dimensionBudgetTransfer,dimensionBudgetPop,dimensionBudgetPush,dimensionBudgetNext,dimensionBudgetUpdate18,dimensionBudgetUpdate0]
    rfl

private theorem dimensionBudgetMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 22)
    (active : Fin k → List DimensionBudgetSymbol) (extra expected : Fin 22 → List DimensionBudgetSymbol)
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

private def dimensionBudgetLift {h : ℕ} {C : Type} {base : C → Option C}
    (mounted : C → (steinerUnaryDimensionSeedBudgetMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryDimensionSeedBudgetMachine h).step (mounted a) = some (mounted b))
    {a b : C} {entry exit : (steinerUnaryDimensionSeedBudgetMachine h).Cfg} {time : ℕ}
    (initial : mounted a = entry) (terminal : mounted b = exit)
    (run : EvalsToInTime base a (some b) time) : DimensionBudgetRun (h := h) entry exit time := by
  have moved := iterate_map_some (base := base) mounted (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at moved
  exact ⟨⟨run.steps,moved⟩,run.steps_le_m⟩

private noncomputable def dimensionBudgetHubMounted (h : ℕ) (n earlyN m width earlyW : List DimensionBudgetSymbol) (c : DimensionHub.Cfg) :
    (steinerUnaryDimensionSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration dimensionBudgetHubSlots (dimensionBudgetTapes [] [] n earlyN [] m width earlyW []) (dimensionBudgetHubTag.returningConfiguration .saveHub c)

private theorem dimensionBudgetHubStep (h : ℕ) (n earlyN m width earlyW : List DimensionBudgetSymbol) {a b : DimensionHub.Cfg}
    (move : DimensionHub.step a = some b) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetHubMounted h n earlyN m width earlyW a) = some (dimensionBudgetHubMounted h n earlyN m width earlyW b) := by
  have tagged := dimensionBudgetHubTag.step_embedded_return .saveHub (base := DimensionHub.m)
    (host := dimensionBudgetHubCode) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on dimensionBudgetHubSlots (base := dimensionBudgetHubCode) (dimensionBudgetTapes [] [] n earlyN [] m width earlyW []) (dimensionBudgetHubTag.returningConfiguration .saveHub a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem dimensionBudgetHubTapes (h : ℕ) (word : List DimensionBudgetSymbol) (n earlyN m width earlyW : List DimensionBudgetSymbol) (c : DimensionHub.Cfg)
    (shape : c.stk = ![word,[],[],[],[],[],[],[],[],[],[],[],[],[],[]]) :
    (dimensionBudgetHubMounted h n earlyN m width earlyW c).stk = dimensionBudgetTapes word [] n earlyN [] m width earlyW [] := by
  change StackIndexEmbedding.tapesAt dimensionBudgetHubSlots (fun k => (c.stk k).map id) (dimensionBudgetTapes [] [] n earlyN [] m width earlyW []) = _
  apply dimensionBudgetMountedTapes
  · intro i
    rw [List.map_id,shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (dimensionBudgetUpdate0 [] [] n earlyN [] m width earlyW [] word) j
    rw [Function.update_of_ne outside0] at same0
    exact same0

private theorem dimensionBudgetHubInit (h : ℕ) (word : List DimensionBudgetSymbol) (n earlyN m width earlyW : List DimensionBudgetSymbol) :
    dimensionBudgetHubMounted h n earlyN m width earlyW (initList DimensionHub word) = dimensionBudgetCfg h (some dimensionBudgetHubStart) word [] n earlyN [] m width earlyW [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some dimensionBudgetHubStart,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetHubTapes h word n earlyN m width earlyW _ (by funext i; fin_cases i <;> rfl)

private theorem dimensionBudgetHubHalt (h : ℕ) (result : List DimensionBudgetSymbol) (n earlyN m width earlyW : List DimensionBudgetSymbol) :
    dimensionBudgetHubMounted h n earlyN m width earlyW (haltList DimensionHub result) = dimensionBudgetCfg h (some .saveHub) result [] n earlyN [] m width earlyW [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some .saveHub,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetHubTapes h result n earlyN m width earlyW _ (by funext i; fin_cases i <;> rfl)

private noncomputable def dimensionBudgetEarlyMounted (h : ℕ) (n m width hubs : List DimensionBudgetSymbol) (c : (DimensionEarly h).Cfg) :
    (steinerUnaryDimensionSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration dimensionBudgetEarlySlots (dimensionBudgetTapes [] [] n [] [] m width [] hubs) (dimensionBudgetEarlyTag.returningConfiguration .beginFields c)

private theorem dimensionBudgetEarlyStep (h : ℕ) (n m width hubs : List DimensionBudgetSymbol) {a b : (DimensionEarly h).Cfg}
    (move : (DimensionEarly h).step a = some b) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetEarlyMounted h n m width hubs a) = some (dimensionBudgetEarlyMounted h n m width hubs b) := by
  have tagged := dimensionBudgetEarlyTag.step_embedded_return .beginFields (base := (DimensionEarly h).m)
    (host := (dimensionBudgetEarlyCode h)) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on dimensionBudgetEarlySlots (base := (dimensionBudgetEarlyCode h)) (dimensionBudgetTapes [] [] n [] [] m width [] hubs) (dimensionBudgetEarlyTag.returningConfiguration .beginFields a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem dimensionBudgetEarlyTapes (h : ℕ) (word result : List Bool) (n m width hubs : List DimensionBudgetSymbol) (c : (DimensionEarly h).Cfg)
    (shape : c.stk = ![word,[],[],[],result,[],[],[],[],[],[],[],[]]) :
    (dimensionBudgetEarlyMounted h n m width hubs c).stk = dimensionBudgetTapes (word.map some) (result.map some) n [] [] m width [] hubs := by
  change StackIndexEmbedding.tapesAt dimensionBudgetEarlySlots (fun k => (c.stk k).map some) (dimensionBudgetTapes [] [] n [] [] m width [] hubs) = _
  apply dimensionBudgetMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (dimensionBudgetUpdate0 [] [] n [] [] m width [] hubs (word.map some)) j
    rw [Function.update_of_ne outside0] at same0
    have outside4 : j ≠ 4 := fun same => outside 4 same.symm
    have same4 := congrFun (dimensionBudgetUpdate4 (word.map some) [] n [] [] m width [] hubs (result.map some)) j
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem dimensionBudgetEarlyInit (h : ℕ) (word : List Bool) (n m width hubs : List DimensionBudgetSymbol) :
    dimensionBudgetEarlyMounted h n m width hubs (initList (DimensionEarly h) word) = dimensionBudgetCfg h (some dimensionBudgetEarlyStart) (word.map some) [] n [] [] m width [] hubs := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some dimensionBudgetEarlyStart,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetEarlyTapes h word [] n m width hubs _ (by funext i; fin_cases i <;> rfl)

private theorem dimensionBudgetEarlyHalt (h : ℕ) (result : List Bool) (n m width hubs : List DimensionBudgetSymbol) :
    dimensionBudgetEarlyMounted h n m width hubs (haltList (DimensionEarly h) result) = dimensionBudgetCfg h (some .beginFields) [] (result.map some) n [] [] m width [] hubs := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some .beginFields,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetEarlyTapes h [] result n m width hubs _ (by funext i; fin_cases i <;> rfl)

private noncomputable def dimensionBudgetFinalMounted (h : ℕ) (c : DimensionBudget.Cfg) :
    (steinerUnaryDimensionSeedBudgetMachine h).Cfg :=
  StackIndexEmbedding.configuration dimensionBudgetFinalSlots (dimensionBudgetTapes [] [] [] [] [] [] [] [] []) (dimensionBudgetFinalTag.configuration c)

private theorem dimensionBudgetFinalStep (h : ℕ) {a b : DimensionBudget.Cfg}
    (move : DimensionBudget.step a = some b) :
    (steinerUnaryDimensionSeedBudgetMachine h).step (dimensionBudgetFinalMounted h a) = some (dimensionBudgetFinalMounted h b) := by
  have tagged := dimensionBudgetFinalTag.step_embedded (base := DimensionBudget.m) (host := dimensionBudgetFinalCode) (fun _ => rfl) a
  change TM2.step DimensionBudget.m a = some b at move
  rw [move] at tagged
  have host := StackIndexEmbedding.step_on dimensionBudgetFinalSlots (base := dimensionBudgetFinalCode) (dimensionBudgetTapes [] [] [] [] [] [] [] [] []) (dimensionBudgetFinalTag.configuration a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private theorem dimensionBudgetFinalTapes (h : ℕ) (word result : List Bool) (c : DimensionBudget.Cfg)
    (shape : c.stk = ![word,[],[],[],result,[],[],[],[],[]]) :
    (dimensionBudgetFinalMounted h c).stk = dimensionBudgetTapes (word.map some) (result.map some) [] [] [] [] [] [] [] := by
  change StackIndexEmbedding.tapesAt dimensionBudgetFinalSlots (fun k => (c.stk k).map some) (dimensionBudgetTapes [] [] [] [] [] [] [] [] []) = _
  apply dimensionBudgetMountedTapes
  · intro i
    rw [shape]
    fin_cases i <;> rfl
  · intro j outside
    have outside0 : j ≠ 0 := fun same => outside 0 same.symm
    have same0 := congrFun (dimensionBudgetUpdate0 [] [] [] [] [] [] [] [] [] (word.map some)) j
    rw [Function.update_of_ne outside0] at same0
    have outside4 : j ≠ 4 := fun same => outside 4 same.symm
    have same4 := congrFun (dimensionBudgetUpdate4 (word.map some) [] [] [] [] [] [] [] [] (result.map some)) j
    rw [Function.update_of_ne outside4] at same4
    exact same0.trans same4

private theorem dimensionBudgetFinalInit (h : ℕ) (word : List Bool) :
    dimensionBudgetFinalMounted h (initList DimensionBudget word) = dimensionBudgetCfg h (some dimensionBudgetFinalStart) (word.map some) [] [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some dimensionBudgetFinalStart,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetFinalTapes h word [] _ (by funext i; fin_cases i <;> rfl)

private theorem dimensionBudgetFinalHalt (h : ℕ) (result : List Bool) :
    dimensionBudgetFinalMounted h (haltList DimensionBudget result) = dimensionBudgetCfg h (none) [] (result.map some) [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨none,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  exact dimensionBudgetFinalTapes h [] result _ (by funext i; fin_cases i <;> rfl)

private noncomputable def dimensionBudgetHubRun (h vertices : ℕ) (n earlyN m width earlyW : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some dimensionBudgetHubStart) (dimensionBudgetTallies vertices)
      [] n earlyN [] m width earlyW [])
      (dimensionBudgetCfg h (some .saveHub) (dimensionBudgetTallies (steinerHubDraws vertices (steinerThinThreshold vertices)))
        [] n earlyN [] m width earlyW []) (steinerUnaryVertexHubCountTime vertices) := by
  have size : (encodeSteinerUnaryVertexHubCount vertices).length = vertices := List.length_replicate
  have run := dimensionBudgetLift (h := h) (base := DimensionHub.step) (dimensionBudgetHubMounted h n earlyN m width earlyW)
    (fun move => dimensionBudgetHubStep h n earlyN m width earlyW move)
    (dimensionBudgetHubInit h (encodeSteinerUnaryVertexHubCount vertices) n earlyN m width earlyW)
    (dimensionBudgetHubHalt h (steinerUnaryVertexHubCountAnswer vertices) n earlyN m width earlyW)
    (steinerUnaryVertexHubCountMachine_run vertices)
  exact dimensionBudgetRelax run (congrArg steinerUnaryVertexHubCountTime size).le

private noncomputable def dimensionBudgetEarlyRun (h vertices proposal : ℕ) (n m width hubs : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some dimensionBudgetEarlyStart)
      (dimensionBudgetTallies vertices++some false::dimensionBudgetTallies proposal) [] n [] [] m width [] hubs)
      (dimensionBudgetCfg h (some .beginFields) [] (dimensionBudgetTallies (earlySeedCoordinateCountByWidth (Fin vertices) h proposal))
        n [] [] m width [] hubs) (steinerUnaryEarlyCoordinateTime h (vertices+proposal+1)) := by
  let word := encodeSteinerUnaryEarlyCoordinate (vertices,proposal)
  let answer := steinerUnaryEarlyCoordinateAnswer h (vertices,proposal)
  have size : word.length = vertices+proposal+1 := by
    change (List.replicate vertices true++false::List.replicate proposal true).length = _
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  have input : word.map some = dimensionBudgetTallies vertices++some false::dimensionBudgetTallies proposal := by
    change (List.replicate vertices true++false::List.replicate proposal true).map some = _
    simp only [dimensionBudgetTallies,List.map_append,List.map_cons,List.map_replicate]
  have exactAnswer := steinerUnaryEarlyCoordinateAnswer_source (Fin vertices) h proposal
  rw [Fintype.card_fin] at exactAnswer
  have output : answer.map some = dimensionBudgetTallies (earlySeedCoordinateCountByWidth (Fin vertices) h proposal) := by
    change (steinerUnaryEarlyCoordinateAnswer h (vertices,proposal)).map some = _
    rw [exactAnswer]
    exact List.map_replicate
  have run := dimensionBudgetLift (h := h) (base := (DimensionEarly h).step) (dimensionBudgetEarlyMounted h n m width hubs)
    (fun move => dimensionBudgetEarlyStep h n m width hubs move) (dimensionBudgetEarlyInit h word n m width hubs)
    (dimensionBudgetEarlyHalt h answer n m width hubs) (steinerUnaryEarlyCoordinateMachine_run h (vertices,proposal))
  have bounded := dimensionBudgetRelax run (congrArg (steinerUnaryEarlyCoordinateTime h) size).le
  simpa only [input,output] using bounded

private noncomputable def dimensionBudgetFinalRun (h : ℕ) (counts : SteinerUnarySeedBudgetCounts) :
    let word := encodeSteinerUnaryCountSeedBudget counts
    DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some dimensionBudgetFinalStart) (word.map some) [] [] [] [] [] [] [] [])
      (dimensionBudgetCfg h none [] ((steinerUnaryCountSeedBudgetAnswer counts).map some) [] [] [] [] [] [] [])
      (steinerUnaryCountSeedBudgetTime word.length) :=
  dimensionBudgetLift (h := h) (base := DimensionBudget.step) (dimensionBudgetFinalMounted h)
    (fun move => dimensionBudgetFinalStep h move) (dimensionBudgetFinalInit h _) (dimensionBudgetFinalHalt h _)
    (steinerUnaryCountSeedBudgetMachine_run counts)

private theorem dimensionBudgetPolynomial_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound i)

private def dimensionBudgetHubBound (X : ℕ) : ℕ := 4*X^2+1

private def dimensionBudgetEarlyBound (h X : ℕ) : ℕ := 16*(h+1)^2*X^3*(2*(X+1)^h+1)

private theorem dimensionBudgetHubCount_le (n : ℕ) : steinerHubDraws n (steinerThinThreshold n) ≤ dimensionBudgetHubBound n := by
  by_cases empty : n = 0
  · simp [empty,steinerHubDraws,dimensionBudgetHubBound]
  · have positive : 1 ≤ n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero empty)
    have log : n.size = n.log2+1 := by simpa only [max_eq_right positive] using max_size_eq_log2_add_one n
    have width : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
    unfold steinerHubDraws dimensionBudgetHubBound
    rw [ite_eq_right empty,← log]
    refine Nat.add_le_add_right ?_ 1
    calc
      _ ≤ 4*n.size*n := Nat.div_le_self _ _
      _ ≤ 4*n*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ width)
      _ = _ := by ring

private theorem dimensionBudgetEarlyCount_le (h n w : ℕ) :
    earlySeedCoordinateCountByWidth (Fin n) h w ≤ dimensionBudgetEarlyBound h (n+w+1) := by
  have run := steinerUnaryEarlyCoordinateAnswer_length_le h n w
  have answer := steinerUnaryEarlyCoordinateAnswer_source (Fin n) h w
  rw [Fintype.card_fin] at answer
  simp only [answer,List.length_replicate] at run
  exact run

/-- Size bound for the five-field native budget input at fixed height. -/
def steinerUnaryDimensionSeedBudgetFrameBound (h X : ℕ) : ℕ := X+dimensionBudgetEarlyBound h X+dimensionBudgetHubBound X+3

/-- The native transition bound includes all three calls and all framing stages. -/
def steinerUnaryDimensionSeedBudgetTime (h X : ℕ) : ℕ :=
  steinerUnaryVertexHubCountTime X+steinerUnaryEarlyCoordinateTime h X+
    steinerUnaryCountSeedBudgetTime (steinerUnaryDimensionSeedBudgetFrameBound h X)+
    4*X+2*dimensionBudgetHubBound X+dimensionBudgetEarlyBound h X+13

private theorem dimensionBudgetInit (h : ℕ) (word : List DimensionBudgetSymbol) :
    initList (steinerUnaryDimensionSeedBudgetMachine h) word = dimensionBudgetCfg h (some .vertices) word [] [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨some .vertices,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private theorem dimensionBudgetHalt (h : ℕ) (result : List DimensionBudgetSymbol) :
    haltList (steinerUnaryDimensionSeedBudgetMachine h) result = dimensionBudgetCfg h none [] result [] [] [] [] [] [] [] := by
  apply congrArg (fun tapes : Fin 22 → List DimensionBudgetSymbol =>
    (⟨none,dimensionBudgetInitial,tapes⟩ : (steinerUnaryDimensionSeedBudgetMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private theorem dimensionBudgetCountFrame (h n m w : ℕ) :
    let e := earlySeedCoordinateCountByWidth (Fin n) h w
    let u := steinerHubDraws n (steinerThinThreshold n)
    (encodeSteinerUnaryCountSeedBudget (steinerUnaryDimensionSeedBudgetCounts h (n,m,w))).map some =
      dimensionBudgetTallies m++some false::(dimensionBudgetTallies n++some false::
        (dimensionBudgetTallies e++some false::(dimensionBudgetTallies w++some false::(dimensionBudgetTallies u++[some false])))) := by
  let e := earlySeedCoordinateCountByWidth (Fin n) h w
  let u := steinerHubDraws n (steinerThinThreshold n)
  change (List.replicate m true++false::(List.replicate n true++false::
    (List.replicate e true++false::(List.replicate w true++false::(List.replicate u true++[false]))))).map some = _
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_replicate,dimensionBudgetTallies,e,u]

private theorem dimensionBudgetCountFrameLength (h n m w : ℕ) :
    (encodeSteinerUnaryCountSeedBudget (steinerUnaryDimensionSeedBudgetCounts h (n,m,w))).length =
      n+m+w+earlySeedCoordinateCountByWidth (Fin n) h w+steinerHubDraws n (steinerThinThreshold n)+5 := by
  let word := encodeSteinerUnaryCountSeedBudget (steinerUnaryDimensionSeedBudgetCounts h (n,m,w))
  change word.length = _
  rw [← List.length_map (f := some) (as := word)]
  dsimp only [word]
  rw [dimensionBudgetCountFrame]
  simp only [dimensionBudgetTallies,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  omega

/-- The supplied counts and proposal width determine the native fair-bit budget. -/
noncomputable def steinerUnaryDimensionSeedBudgetMachine_run (h : ℕ) (request : ℕ × ℕ × ℕ) :
    let word := encodeSteinerUnaryDimensionSeedBudget request
    TM2OutputsInTime (steinerUnaryDimensionSeedBudgetMachine h) word (some (steinerUnaryDimensionSeedBudgetAnswer h request))
      (steinerUnaryDimensionSeedBudgetTime h word.length) := by
  rcases request with ⟨n,m,w⟩
  let early := earlySeedCoordinateCountByWidth (Fin n) h w
  let hubs := steinerHubDraws n (steinerThinThreshold n)
  let input := encodeSteinerUnaryDimensionSeedBudget (n,m,w)
  let X := input.length
  have xlen : X = n+m+w+2 := by
    simp only [X,input,encodeSteinerUnaryDimensionSeedBudget,dimensionBudgetTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have readN := dimensionBudgetReadVertices h n (dimensionBudgetTallies m++none::dimensionBudgetTallies w) [] [] []
  simp only [List.append_nil] at readN
  have readM := dimensionBudgetReadArcs h m (dimensionBudgetTallies w) (dimensionBudgetTallies n)
    (dimensionBudgetTallies n) (dimensionBudgetTallies n) []
  rw [List.append_nil] at readM
  have readW := dimensionBudgetReadWidth h w (dimensionBudgetTallies n) (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) [] []
  simp only [List.append_nil] at readW
  have feedHub := dimensionBudgetFeedHub h n [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  rw [List.append_nil] at feedHub
  have hub := dimensionBudgetHubRun h n (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  have saveHub := dimensionBudgetSaveHub h hubs [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  rw [List.append_nil] at saveHub
  have feedW := dimensionBudgetFeedEarlyWidth h w [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  rw [List.append_nil] at feedW
  have feedN := dimensionBudgetFeedEarlyVertex h n (some false::dimensionBudgetTallies w) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  have coordinates := dimensionBudgetEarlyRun h n w (dimensionBudgetTallies n) (dimensionBudgetTallies m)
    (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  have begin := dimensionBudgetOne (dimensionBudgetBegin h (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs))
  let hubField := dimensionBudgetTallies hubs++[some false]
  let proposalField := dimensionBudgetTallies w++some false::hubField
  let earlyField := dimensionBudgetTallies early++some false::proposalField
  let vertexField := dimensionBudgetTallies n++some false::earlyField
  have stageHub := dimensionBudgetStageHub h hubs [some false] (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w)
  have stageW := dimensionBudgetStageWidth h w (some false::hubField) (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m)
  have stageE := dimensionBudgetStageEarly h early (some false::proposalField) (dimensionBudgetTallies n) (dimensionBudgetTallies m)
  have stageN := dimensionBudgetStageVertex h n (some false::earlyField) (dimensionBudgetTallies m)
  have stageM := dimensionBudgetStageArc h m (some false::vertexField)
  have read := dimensionBudgetThen (dimensionBudgetThen readN readM) readW
  have buildHub := dimensionBudgetThen (dimensionBudgetThen feedHub hub) saveHub
  have buildEarly := dimensionBudgetThen (dimensionBudgetThen feedW feedN) coordinates
  have fields := dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen begin stageHub)
    stageW) stageE) stageN) stageM
  let counts := steinerUnaryDimensionSeedBudgetCounts h (n,m,w)
  let frame := encodeSteinerUnaryCountSeedBudget counts
  let Y := frame.length
  have final := dimensionBudgetFinalRun h counts
  change DimensionBudgetRun (h := h) (dimensionBudgetCfg h (some dimensionBudgetFinalStart) (frame.map some) [] [] [] [] [] [] [] [])
    (dimensionBudgetCfg h none [] ((steinerUnaryCountSeedBudgetAnswer counts).map some) [] [] [] [] [] [] [])
    (steinerUnaryCountSeedBudgetTime Y) at final
  have into : frame.map some = dimensionBudgetTallies m++some false::vertexField := dimensionBudgetCountFrame h n m w
  rw [into] at final
  have run := dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen read buildHub) buildEarly) fields) final
  have ylen : Y = n+m+w+early+hubs+5 := dimensionBudgetCountFrameLength h n m w
  have nLe : n ≤ X := by omega
  have earlyInput : n+w+1 ≤ X := by omega
  have hubBound : hubs ≤ dimensionBudgetHubBound X := (dimensionBudgetHubCount_le n).trans (by unfold dimensionBudgetHubBound; gcongr)
  have earlyBound : early ≤ dimensionBudgetEarlyBound h X := (dimensionBudgetEarlyCount_le h n w).trans
    (by unfold dimensionBudgetEarlyBound; gcongr)
  have frameLe : Y ≤ steinerUnaryDimensionSeedBudgetFrameBound h X := by unfold steinerUnaryDimensionSeedBudgetFrameBound; omega
  have hubTime := dimensionBudgetPolynomial_mono steinerUnaryVertexHubCountMachine_polytime.time nLe
  change steinerUnaryVertexHubCountMachine_polytime.time.eval n ≤ steinerUnaryVertexHubCountMachine_polytime.time.eval X at hubTime
  rw [steinerUnaryVertexHubCountTime_eval,steinerUnaryVertexHubCountTime_eval] at hubTime
  have earlyTime := dimensionBudgetPolynomial_mono (steinerUnaryEarlyCoordinateMachine_polytime h).time earlyInput
  change (steinerUnaryEarlyCoordinateMachine_polytime h).time.eval (n+w+1) ≤
    (steinerUnaryEarlyCoordinateMachine_polytime h).time.eval X at earlyTime
  rw [steinerUnaryEarlyCoordinateTime_eval,steinerUnaryEarlyCoordinateTime_eval] at earlyTime
  have budgetTime := steinerUnaryCountSeedBudgetTime_mono frameLe
  change DimensionBudgetRun (h := h) (initList (steinerUnaryDimensionSeedBudgetMachine h) input)
    (haltList (steinerUnaryDimensionSeedBudgetMachine h) (steinerUnaryDimensionSeedBudgetAnswer h (n,m,w)))
    (steinerUnaryDimensionSeedBudgetTime h X)
  rw [dimensionBudgetInit,dimensionBudgetHalt]
  refine dimensionBudgetRelax run ?_
  unfold steinerUnaryDimensionSeedBudgetTime
  omega

/-- The compiled height, two input counts and supplied width have a native transition certificate. -/
noncomputable def steinerUnaryDimensionSeedBudgetMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime encodeSteinerUnaryDimensionSeedBudget id (steinerUnaryDimensionSeedBudgetAnswer h) where
  tm := steinerUnaryDimensionSeedBudgetMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let hub := Polynomial.C 4*X^2+Polynomial.C 1
    let early := Polynomial.C (16*(h+1)^2)*X^3*(Polynomial.C 2*(X+Polynomial.C 1)^h+Polynomial.C 1)
    let frame := X+early+hub+Polynomial.C 3
    steinerUnaryVertexHubCountMachine_polytime.time+(steinerUnaryEarlyCoordinateMachine_polytime h).time+
      steinerUnaryCountSeedBudgetMachine_polytime.time.comp frame+Polynomial.C 4*X+Polynomial.C 2*hub+early+Polynomial.C 13
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_comp,steinerUnaryVertexHubCountTime_eval,steinerUnaryEarlyCoordinateTime_eval,
      steinerUnaryCountSeedBudgetTime_eval,steinerUnaryDimensionSeedBudgetTime,steinerUnaryDimensionSeedBudgetFrameBound,
      dimensionBudgetHubBound,dimensionBudgetEarlyBound] using steinerUnaryDimensionSeedBudgetMachine_run h request

/-- The native count-based answer is the formalization's exact graph budget at its proposal width. -/
theorem steinerUnaryDimensionSeedBudgetAnswer_source {n : ℕ} (G : Arcs (Fin n)) (h w : ℕ)
    (width_eq : w = (forestScale G h).log2+1) :
    steinerUnaryDimensionSeedBudgetAnswer h (n,G.card,w) = List.replicate (steinerBitBudget G h) (some true) := by
  let sizes := (prepareSteinerSeedDecoderSizesWithWork G h w n G.card (Fintype.card_fin n).symm rfl).1
  have fields : steinerUnaryDimensionSeedBudgetCounts h (n,G.card,w) = SteinerUnarySeedBudgetCounts.ofDecoderSizes sizes := by
    simp only [steinerUnaryDimensionSeedBudgetCounts,SteinerUnarySeedBudgetCounts.ofDecoderSizes,sizes.vertexCount_eq,
      sizes.arcCount_eq,sizes.earlyCount_eq,sizes.hubCount_eq,completeSteinerHubCount,Fintype.card_fin]
  have budget := (steinerSeedBudgetProductRequest_eq sizes).trans (steinerBitBudgetFromDecoderSizes_eq width_eq sizes)
  unfold steinerUnaryDimensionSeedBudgetAnswer steinerUnaryCountSeedBudgetAnswer
  rw [fields,SteinerUnarySeedBudgetCounts.fields_ofDecoderSizes]
  change (encodeSteinerUnaryProductCount (steinerScaledProduct (steinerSeedBudgetProductRequest sizes))).map some = _
  rw [budget]
  exact List.map_replicate

/-- The native machine computes the exact fair-bit budget at correct graph dimensions and proposal width. -/
noncomputable def steinerUnaryDimensionSeedBudgetMachine_source {n : ℕ} (G : Arcs (Fin n)) (h w : ℕ)
    (width_eq : w = (forestScale G h).log2+1) :
    let word := encodeSteinerUnaryDimensionSeedBudget (n,G.card,w)
    TM2OutputsInTime (steinerUnaryDimensionSeedBudgetMachine h) word (some (List.replicate (steinerBitBudget G h) (some true)))
      (steinerUnaryDimensionSeedBudgetTime h word.length) := by
  rw [← steinerUnaryDimensionSeedBudgetAnswer_source G h w width_eq]
  exact steinerUnaryDimensionSeedBudgetMachine_run h (n,G.card,w)

/-- Evaluate the fixed-height transition polynomial. -/
theorem steinerUnaryDimensionSeedBudgetTime_eval (h X : ℕ) :
    (steinerUnaryDimensionSeedBudgetMachine_polytime h).time.eval X = steinerUnaryDimensionSeedBudgetTime h X := by
  simp only [steinerUnaryDimensionSeedBudgetMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,steinerUnaryVertexHubCountTime_eval,
    steinerUnaryEarlyCoordinateTime_eval,steinerUnaryCountSeedBudgetTime_eval,steinerUnaryDimensionSeedBudgetTime,
    steinerUnaryDimensionSeedBudgetFrameBound,dimensionBudgetHubBound,dimensionBudgetEarlyBound]

/-- A larger length cap preserves the budget for the same run. -/
theorem steinerUnaryDimensionSeedBudgetTime_mono (h : ℕ) : Monotone (steinerUnaryDimensionSeedBudgetTime h) := by
  intro a b bound
  change steinerUnaryDimensionSeedBudgetTime h a ≤ steinerUnaryDimensionSeedBudgetTime h b
  rw [← steinerUnaryDimensionSeedBudgetTime_eval,← steinerUnaryDimensionSeedBudgetTime_eval]
  exact dimensionBudgetPolynomial_mono (steinerUnaryDimensionSeedBudgetMachine_polytime h).time bound


private def dimensionDecoderCountsProgram (h : ℕ) : DimensionBudgetLabel → DimensionBudgetProgram
  | .stageArc => dimensionBudgetTransfer 18 0 .stageArc (load (fun _ => dimensionBudgetInitial) halt)
  | label => dimensionBudgetProgram h label

/-- Return the five exact decoder fields at the count-based budget input. -/
abbrev steinerUnaryDecoderCountsMachine (h : ℕ) : FinTM2 where
  K := Fin 22
  k₀ := 0
  k₁ := 0
  Γ _ := DimensionBudgetSymbol
  Λ := DimensionBudgetLabel
  main := .vertices
  σ := DimensionBudgetRegister
  initialState := dimensionBudgetInitial
  m := dimensionDecoderCountsProgram h

/-- The fields have the existing count-based budget framing. -/
def steinerUnaryDecoderCountsAnswer (h : ℕ) (request : ℕ × ℕ × ℕ) : List DimensionBudgetSymbol :=
  (encodeSteinerUnaryCountSeedBudget (steinerUnaryDimensionSeedBudgetCounts h request)).map some

private def dimensionBudgetPrepares : Option DimensionBudgetLabel → Prop
  | none => False
  | some (.budget _) => False
  | some _ => True

private theorem dimensionBudgetFinalLabels (code : StackMachineTag.Program (Fin 10) Bool DimensionBudget.Λ DimensionBudget.σ)
    (r : DimensionBudgetRegister) (tapes : Fin 22 → List DimensionBudgetSymbol) :
    ¬ dimensionBudgetPrepares
      (TM2.stepAux (StackIndexEmbedding.statement dimensionBudgetFinalSlots (dimensionBudgetFinalTag.statement code)) r tapes).l := by
  induction code generalizing r tapes with
  | push k f next ih => exact ih _ _
  | peek k f next ih => exact ih _ _
  | pop k f next ih => exact ih _ _
  | load f next ih => exact ih _ _
  | branch choose yes no left right =>
    simp only [StackMachineTag.statement,StackIndexEmbedding.statement,TM2.stepAux]
    cases choose (dimensionBudgetFinalTag.readRegister r) <;> first | exact right _ _ | exact left _ _
  | goto f => exact id
  | halt => exact id

private theorem dimensionBudgetPrepares_backward (h : ℕ) {a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryDimensionSeedBudgetMachine h).step a = some b) (last : dimensionBudgetPrepares b.l) :
    dimensionBudgetPrepares a.l := by
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some label =>
    cases label <;> try exact True.intro
    case budget l =>
      have same : TM2.stepAux (StackIndexEmbedding.statement dimensionBudgetFinalSlots
          (dimensionBudgetFinalTag.statement (DimensionBudget.m l))) r tapes = b :=
        Option.some.inj move
      rw [← same] at last
      exact False.elim (dimensionBudgetFinalLabels (DimensionBudget.m l) r tapes last)

private theorem dimensionDecoderCountsStep (h : ℕ) {a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg}
    (move : (steinerUnaryDimensionSeedBudgetMachine h).step a = some b) (last : dimensionBudgetPrepares b.l) :
    (steinerUnaryDecoderCountsMachine h).step a = some b := by
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => exact move
  | some label =>
    cases label <;> try exact move
    case stageArc =>
      cases pending : tapes 18 with
      | nil =>
        have next := congrArg TM2.Cfg.l (Option.some.inj move)
        change (TM2.stepAux (dimensionBudgetProgram h .stageArc) r tapes).l = b.l at next
        simp only [dimensionBudgetProgram,dimensionBudgetTransfer,dimensionBudgetPop,TM2.stepAux,pending,List.head?_nil,
          Option.isSome_none,Bool.cond_false,dimensionBudgetNext] at next
        rw [← next] at last
        exact False.elim last
      | cons mark rest =>
        change some (TM2.stepAux (dimensionBudgetProgram h .stageArc) r tapes) = some b at move
        change some (TM2.stepAux (dimensionDecoderCountsProgram h .stageArc) r tapes) = some b
        simpa only [dimensionBudgetProgram,dimensionDecoderCountsProgram,dimensionBudgetTransfer,dimensionBudgetPop,
          TM2.stepAux,pending,List.head?_cons,Option.isSome_some,Bool.cond_true] using move

private theorem dimensionDecoderCountsIterate (h steps : ℕ) {a b : (steinerUnaryDimensionSeedBudgetMachine h).Cfg}
    (trace : (flip bind (steinerUnaryDimensionSeedBudgetMachine h).step)^[steps] (some a) = some b)
    (last : dimensionBudgetPrepares b.l) :
    dimensionBudgetPrepares a.l ∧
      (flip bind (steinerUnaryDecoderCountsMachine h).step)^[steps] (some a) = some b := by
  induction steps generalizing a with
  | zero =>
    simp only [Function.iterate_zero,id_eq] at trace ⊢
    obtain rfl := Option.some.inj trace
    exact ⟨last,rfl⟩
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at trace ⊢
    change (flip bind (steinerUnaryDimensionSeedBudgetMachine h).step)^[steps]
      ((steinerUnaryDimensionSeedBudgetMachine h).step a) = some b at trace
    change dimensionBudgetPrepares a.l ∧ (flip bind (steinerUnaryDecoderCountsMachine h).step)^[steps]
      ((steinerUnaryDecoderCountsMachine h).step a) = some b
    cases step : (steinerUnaryDimensionSeedBudgetMachine h).step a with
    | none =>
      rw [step] at trace
      have fixed : (flip bind (steinerUnaryDimensionSeedBudgetMachine h).step)^[steps] none = none :=
        Function.iterate_fixed (f := flip bind (steinerUnaryDimensionSeedBudgetMachine h).step) rfl steps
      rw [fixed] at trace
      contradiction
    | some mid =>
      rw [step] at trace
      obtain ⟨middle,replay⟩ := ih trace
      rw [dimensionDecoderCountsStep h step middle]
      exact ⟨dimensionBudgetPrepares_backward h step middle,replay⟩

private def dimensionDecoderMoveArcs (h count : ℕ) (word : List DimensionBudgetSymbol) :
    DimensionBudgetRun (h := h)
      (dimensionBudgetCfg h (some .stageArc) word [] [] [] [] (dimensionBudgetTallies count) [] [] [])
      (dimensionBudgetCfg h (some .stageArc) (dimensionBudgetTallies count++word) [] [] [] [] [] [] [] []) count := by
  induction count generalizing word with
  | zero =>
    simp only [dimensionBudgetTallies,List.replicate_zero,List.nil_append]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ count ih =>
    have tick : (steinerUnaryDimensionSeedBudgetMachine h).step
          (dimensionBudgetCfg h (some .stageArc) word [] [] [] [] (dimensionBudgetTallies (count+1)) [] [] []) =
        some (dimensionBudgetCfg h (some .stageArc) (some true::word) [] [] [] [] (dimensionBudgetTallies count) [] [] []) := by
      simp only [FinTM2.step,steinerUnaryDimensionSeedBudgetMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionBudgetProgram,
        dimensionBudgetTransfer,dimensionBudgetPush,dimensionBudgetPop,dimensionBudgetNext,dimensionBudgetUpdate18,dimensionBudgetUpdate0]
      rfl
    simpa only [dimensionBudgetTallies,List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_comm] using
      dimensionBudgetThen (dimensionBudgetOne tick) (ih (some true::word))

private theorem dimensionDecoderCountsFinish (h : ℕ) (word : List DimensionBudgetSymbol) :
    (steinerUnaryDecoderCountsMachine h).step (dimensionBudgetCfg h (some .stageArc) word [] [] [] [] [] [] [] []) =
      some (haltList (steinerUnaryDecoderCountsMachine h) word) := by
  have done : (steinerUnaryDecoderCountsMachine h).step (dimensionBudgetCfg h (some .stageArc) word [] [] [] [] [] [] [] []) =
      some (dimensionBudgetCfg h none word [] [] [] [] [] [] [] []) := by
    simp only [FinTM2.step,steinerUnaryDecoderCountsMachine,dimensionBudgetCfg,TM2.step,TM2.stepAux,dimensionDecoderCountsProgram,
      dimensionBudgetTransfer,dimensionBudgetPush,dimensionBudgetPop,dimensionBudgetUpdate18]
    rfl
  rw [done]
  apply congrArg some
  apply congrArg (fun stk : Fin 22 → List DimensionBudgetSymbol =>
    (⟨none,dimensionBudgetInitial,stk⟩ : (steinerUnaryDecoderCountsMachine h).Cfg))
  funext i
  fin_cases i <;> rfl

private def dimensionDecoderCountsPrefixTime (h X : ℕ) : ℕ :=
  steinerUnaryVertexHubCountTime X+steinerUnaryEarlyCoordinateTime h X+
    4*X+2*dimensionBudgetHubBound X+dimensionBudgetEarlyBound h X+12

/-- Time to compute and frame the five decoder fields at a fixed height. -/
def steinerUnaryDecoderCountsTime (h X : ℕ) : ℕ := dimensionDecoderCountsPrefixTime h X+1

private noncomputable def dimensionDecoderCountsPrefix (h : ℕ) (request : ℕ × ℕ × ℕ) :
    let input := encodeSteinerUnaryDimensionSeedBudget request
    DimensionBudgetRun (h := h) (initList (steinerUnaryDimensionSeedBudgetMachine h) input)
      (dimensionBudgetCfg h (some .stageArc) (steinerUnaryDecoderCountsAnswer h request) [] [] [] [] [] [] [] [])
      (dimensionDecoderCountsPrefixTime h input.length) := by
  rcases request with ⟨n,m,w⟩
  let early := earlySeedCoordinateCountByWidth (Fin n) h w
  let hubs := steinerHubDraws n (steinerThinThreshold n)
  let input := encodeSteinerUnaryDimensionSeedBudget (n,m,w)
  let X := input.length
  have xlen : X = n+m+w+2 := by
    simp only [X,input,encodeSteinerUnaryDimensionSeedBudget,dimensionBudgetTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have readN := dimensionBudgetReadVertices h n (dimensionBudgetTallies m++none::dimensionBudgetTallies w) [] [] []
  simp only [List.append_nil] at readN
  have readM := dimensionBudgetReadArcs h m (dimensionBudgetTallies w) (dimensionBudgetTallies n)
    (dimensionBudgetTallies n) (dimensionBudgetTallies n) []
  rw [List.append_nil] at readM
  have readW := dimensionBudgetReadWidth h w (dimensionBudgetTallies n) (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) [] []
  simp only [List.append_nil] at readW
  have feedHub := dimensionBudgetFeedHub h n [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  rw [List.append_nil] at feedHub
  have hub := dimensionBudgetHubRun h n (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  have saveHub := dimensionBudgetSaveHub h hubs [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies w)
  rw [List.append_nil] at saveHub
  have feedW := dimensionBudgetFeedEarlyWidth h w [] (dimensionBudgetTallies n) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  rw [List.append_nil] at feedW
  have feedN := dimensionBudgetFeedEarlyVertex h n (some false::dimensionBudgetTallies w) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  have coordinates := dimensionBudgetEarlyRun h n w (dimensionBudgetTallies n) (dimensionBudgetTallies m)
    (dimensionBudgetTallies w) (dimensionBudgetTallies hubs)
  have begin := dimensionBudgetOne (dimensionBudgetBegin h (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w) (dimensionBudgetTallies hubs))
  let hubField := dimensionBudgetTallies hubs++[some false]
  let proposalField := dimensionBudgetTallies w++some false::hubField
  let earlyField := dimensionBudgetTallies early++some false::proposalField
  let vertexField := dimensionBudgetTallies n++some false::earlyField
  have stageHub := dimensionBudgetStageHub h hubs [some false] (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m) (dimensionBudgetTallies w)
  have stageW := dimensionBudgetStageWidth h w (some false::hubField) (dimensionBudgetTallies early) (dimensionBudgetTallies n)
    (dimensionBudgetTallies m)
  have stageE := dimensionBudgetStageEarly h early (some false::proposalField) (dimensionBudgetTallies n) (dimensionBudgetTallies m)
  have stageN := dimensionBudgetStageVertex h n (some false::earlyField) (dimensionBudgetTallies m)
  have stageM := dimensionDecoderMoveArcs h m (some false::vertexField)
  have read := dimensionBudgetThen (dimensionBudgetThen readN readM) readW
  have buildHub := dimensionBudgetThen (dimensionBudgetThen feedHub hub) saveHub
  have buildEarly := dimensionBudgetThen (dimensionBudgetThen feedW feedN) coordinates
  have fields := dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen begin stageHub)
    stageW) stageE) stageN) stageM
  have run := dimensionBudgetThen (dimensionBudgetThen (dimensionBudgetThen read buildHub) buildEarly) fields
  have nLe : n ≤ X := by omega
  have earlyInput : n+w+1 ≤ X := by omega
  have hubBound : hubs ≤ dimensionBudgetHubBound X := (dimensionBudgetHubCount_le n).trans (by unfold dimensionBudgetHubBound; gcongr)
  have earlyBound : early ≤ dimensionBudgetEarlyBound h X := (dimensionBudgetEarlyCount_le h n w).trans
    (by unfold dimensionBudgetEarlyBound; gcongr)
  have hubTime := dimensionBudgetPolynomial_mono steinerUnaryVertexHubCountMachine_polytime.time nLe
  change steinerUnaryVertexHubCountMachine_polytime.time.eval n ≤ steinerUnaryVertexHubCountMachine_polytime.time.eval X at hubTime
  rw [steinerUnaryVertexHubCountTime_eval,steinerUnaryVertexHubCountTime_eval] at hubTime
  have earlyTime := dimensionBudgetPolynomial_mono (steinerUnaryEarlyCoordinateMachine_polytime h).time earlyInput
  change (steinerUnaryEarlyCoordinateMachine_polytime h).time.eval (n+w+1) ≤
    (steinerUnaryEarlyCoordinateMachine_polytime h).time.eval X at earlyTime
  rw [steinerUnaryEarlyCoordinateTime_eval,steinerUnaryEarlyCoordinateTime_eval] at earlyTime
  change DimensionBudgetRun (h := h) (initList (steinerUnaryDimensionSeedBudgetMachine h) input)
    (dimensionBudgetCfg h (some .stageArc)
      ((encodeSteinerUnaryCountSeedBudget (steinerUnaryDimensionSeedBudgetCounts h (n,m,w))).map some) [] [] [] [] [] [] [] [])
    (dimensionDecoderCountsPrefixTime h X)
  rw [dimensionBudgetInit,dimensionBudgetCountFrame]
  refine dimensionBudgetRelax run ?_
  unfold dimensionDecoderCountsPrefixTime
  omega

/-- The original three-dimensional input determines the five exact
unary fields, including the newly computed early and hub counts. -/
noncomputable def steinerUnaryDecoderCountsMachine_run (h : ℕ) (request : ℕ × ℕ × ℕ) :
    let input := encodeSteinerUnaryDimensionSeedBudget request
    TM2OutputsInTime (steinerUnaryDecoderCountsMachine h) input (some (steinerUnaryDecoderCountsAnswer h request))
      (steinerUnaryDecoderCountsTime h input.length) := by
  dsimp only
  let input := encodeSteinerUnaryDimensionSeedBudget request
  let answer := steinerUnaryDecoderCountsAnswer h request
  let ready := dimensionBudgetCfg h (some .stageArc) answer [] [] [] [] [] [] [] []
  have certificate : DimensionBudgetRun (h := h) (initList (steinerUnaryDimensionSeedBudgetMachine h) input) ready
      (dimensionDecoderCountsPrefixTime h input.length) := dimensionDecoderCountsPrefix h request
  have replay := (dimensionDecoderCountsIterate h certificate.steps certificate.evals_in_steps
    (show dimensionBudgetPrepares ready.l from True.intro)).2
  have start : initList (steinerUnaryDecoderCountsMachine h) input = initList (steinerUnaryDimensionSeedBudgetMachine h) input := rfl
  have prepare : EvalsToInTime (steinerUnaryDecoderCountsMachine h).step (initList (steinerUnaryDecoderCountsMachine h) input)
      (some ready) (dimensionDecoderCountsPrefixTime h input.length) := by
    rw [start]
    exact ⟨⟨certificate.steps,replay⟩,certificate.steps_le_m⟩
  have last : EvalsToInTime (steinerUnaryDecoderCountsMachine h).step ready
      (some (haltList (steinerUnaryDecoderCountsMachine h) answer)) 1 :=
    ⟨⟨1,dimensionDecoderCountsFinish h answer⟩,le_rfl⟩
  change EvalsToInTime (steinerUnaryDecoderCountsMachine h).step (initList (steinerUnaryDecoderCountsMachine h) input)
    (some (haltList (steinerUnaryDecoderCountsMachine h) answer)) (steinerUnaryDecoderCountsTime h input.length)
  simpa only [steinerUnaryDecoderCountsTime,Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ prepare last

/-- The output frame has the size already used for the final budget call. -/
theorem steinerUnaryDecoderCountsAnswer_length_le (h : ℕ) (request : ℕ × ℕ × ℕ) :
    (steinerUnaryDecoderCountsAnswer h request).length ≤ steinerUnaryDimensionSeedBudgetFrameBound h
      (encodeSteinerUnaryDimensionSeedBudget request).length := by
  rcases request with ⟨n,m,w⟩
  let X := (encodeSteinerUnaryDimensionSeedBudget (n,m,w)).length
  have xlen : X = n+m+w+2 := by
    simp only [X,encodeSteinerUnaryDimensionSeedBudget,dimensionBudgetTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  have hubBound : steinerHubDraws n (steinerThinThreshold n) ≤ dimensionBudgetHubBound X :=
    (dimensionBudgetHubCount_le n).trans (by unfold dimensionBudgetHubBound; gcongr; omega)
  have earlyInput : n+w+1 ≤ X := by omega
  have earlyBound : earlySeedCoordinateCountByWidth (Fin n) h w ≤ dimensionBudgetEarlyBound h X :=
    (dimensionBudgetEarlyCount_le h n w).trans (by unfold dimensionBudgetEarlyBound; gcongr)
  rw [steinerUnaryDecoderCountsAnswer,List.length_map,dimensionBudgetCountFrameLength]
  change _ ≤ steinerUnaryDimensionSeedBudgetFrameBound h X
  unfold steinerUnaryDimensionSeedBudgetFrameBound
  omega

/-- The five fields are computed in native polynomial time at fixed height. -/
noncomputable def steinerUnaryDecoderCountsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime encodeSteinerUnaryDimensionSeedBudget id (steinerUnaryDecoderCountsAnswer h) where
  tm := steinerUnaryDecoderCountsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let hub := Polynomial.C 4*X^2+Polynomial.C 1
    let early := Polynomial.C (16*(h+1)^2)*X^3*(Polynomial.C 2*(X+Polynomial.C 1)^h+Polynomial.C 1)
    steinerUnaryVertexHubCountMachine_polytime.time+(steinerUnaryEarlyCoordinateMachine_polytime h).time+
      Polynomial.C 4*X+Polynomial.C 2*hub+early+Polynomial.C 12+Polynomial.C 1
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,steinerUnaryVertexHubCountTime_eval,steinerUnaryEarlyCoordinateTime_eval,
      steinerUnaryDecoderCountsTime,dimensionDecoderCountsPrefixTime,dimensionBudgetHubBound,dimensionBudgetEarlyBound] using
      steinerUnaryDecoderCountsMachine_run h request

/-- Evaluation of the transition polynomial gives the explicit bound. -/
theorem steinerUnaryDecoderCountsTime_eval (h X : ℕ) :
    (steinerUnaryDecoderCountsMachine_polytime h).time.eval X = steinerUnaryDecoderCountsTime h X := by
  simp only [steinerUnaryDecoderCountsMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C,steinerUnaryVertexHubCountTime_eval,steinerUnaryEarlyCoordinateTime_eval,
    steinerUnaryDecoderCountsTime,dimensionDecoderCountsPrefixTime,dimensionBudgetHubBound,dimensionBudgetEarlyBound]

/-- Monotonicity lets a larger input size charge the same preparation. -/
theorem steinerUnaryDecoderCountsTime_mono (h : ℕ) : Monotone (steinerUnaryDecoderCountsTime h) := by
  intro a b le
  change steinerUnaryDecoderCountsTime h a ≤ steinerUnaryDecoderCountsTime h b
  rw [← steinerUnaryDecoderCountsTime_eval,← steinerUnaryDecoderCountsTime_eval]
  exact dimensionBudgetPolynomial_mono _ le
end OnlineReachabilityPreservers
