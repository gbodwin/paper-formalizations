import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryGraphReachFlagMachine
import OnlineReachabilityPreservers.SteinerUnarySccConnectorFrameMachine

/-! Read one directed reachability check from a queue while keeping the graph available. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphReachRowSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphReachRowWord := List GraphReachRowSymbol
private abbrev GraphReachRowFrame := steinerUnarySccConnectorFrameMachine
private abbrev GraphReachRowChild := steinerUnaryGraphReachFlagMachine

private instance : Fintype GraphReachRowSymbol := GraphReachRowFrame.Γk₀Fin
private instance : Fintype GraphReachRowFrame.Λ := GraphReachRowFrame.ΛFin
private instance : Fintype GraphReachRowFrame.σ := GraphReachRowFrame.σFin
private instance : Fintype GraphReachRowChild.Λ := GraphReachRowChild.ΛFin
private instance : Fintype GraphReachRowChild.σ := GraphReachRowChild.σFin

private inductive GraphReachRowLabel where
  | frame (state : GraphReachRowFrame.Λ)
  | check (state : GraphReachRowChild.Λ)
  | finish
  deriving Fintype

private abbrev GraphReachRowRegister := GraphReachRowFrame.σ × GraphReachRowChild.σ
private abbrev GraphReachRowCode := StackMachineTag.Program (Fin 36) GraphReachRowSymbol
  GraphReachRowLabel GraphReachRowRegister
private def graphReachRowInitial : GraphReachRowRegister := (GraphReachRowFrame.initialState,GraphReachRowChild.initialState)

private def graphReachRowFramePorts (p : Fin 7) : Fin 36 :=
  if p=6 then 9 else ⟨p.val,p.isLt.trans (by decide)⟩
private def graphReachRowFrameSlots : Fin 7 ↪ Fin 36 where
  toFun := graphReachRowFramePorts
  inj' := by
    change ∀ i j : Fin 7, graphReachRowFramePorts i = graphReachRowFramePorts j → i = j
    decide

private def graphReachRowCheckSlots : Fin 32 ↪ Fin 36 where
  toFun p := ⟨p.val+4,by have fit := p.isLt; omega⟩
  inj' := by
    intro a b equal
    exact Fin.ext (Nat.add_right_cancel (congrArg (Fin.val : Fin 36 → ℕ) equal))

private def graphReachRowFrameTag : StackMachineTag GraphReachRowSymbol GraphReachRowSymbol
    GraphReachRowFrame.Λ GraphReachRowLabel GraphReachRowFrame.σ GraphReachRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,GraphReachRowChild.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphReachRowCheckTag : StackMachineTag GraphReachRowSymbol GraphReachRowSymbol
    GraphReachRowChild.Λ GraphReachRowLabel GraphReachRowChild.σ GraphReachRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (GraphReachRowFrame.initialState,r)
  readRegister := Prod.snd
  writeLabel := .check
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphReachRowProgram : GraphReachRowLabel → GraphReachRowCode
  | .frame state => StackIndexEmbedding.statement graphReachRowFrameSlots <|
      graphReachRowFrameTag.returningStatement (.check GraphReachRowChild.main) (GraphReachRowFrame.m state)
  | .check state => StackIndexEmbedding.statement graphReachRowCheckSlots <|
      graphReachRowCheckTag.returningStatement .finish (GraphReachRowChild.m state)
  | .finish => halt

/-- Consume one directed query row and return the reachability bit alongside the graph and queue. -/
abbrev steinerUnaryGraphReachRowMachine : FinTM2 where
  K := Fin 36
  k₀ := 0
  k₁ := 5
  Γ _ := GraphReachRowSymbol
  Λ := GraphReachRowLabel
  σ := GraphReachRowRegister
  m := graphReachRowProgram
  main := .frame GraphReachRowFrame.main
  initialState := graphReachRowInitial

private abbrev GraphReachRowHost := steinerUnaryGraphReachRowMachine
private abbrev GraphReachRowTapes := Fin 36 → GraphReachRowWord
private def graphReachRowTapes (queue graph work answer : GraphReachRowWord) : GraphReachRowTapes :=
  fun port => if port=0 then queue else if port=3 then graph else if port=9 then work else if port=5 then answer else []
private def graphReachRowCfg (label : Option GraphReachRowLabel) (queue graph work answer : GraphReachRowWord) :
    GraphReachRowHost.Cfg := ⟨label,graphReachRowInitial,graphReachRowTapes queue graph work answer⟩
private abbrev GraphReachRowRun (first last : GraphReachRowHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphReachRowHost.step first (some last) ticks

/-- The live query queue is on tape zero and the original graph is on tape three. -/
def steinerUnaryGraphReachRowStart (queue graph : GraphReachRowWord) : GraphReachRowHost.Cfg :=
  graphReachRowCfg (some (.frame GraphReachRowFrame.main)) queue graph [] []

/-- Keep the unused query suffix and original graph, with the answer on tape five. -/
def steinerUnaryGraphReachRowHalted (queue graph answer : GraphReachRowWord) : GraphReachRowHost.Cfg :=
  graphReachRowCfg none queue graph [] answer

private def graphReachRowThen {first middle last : GraphReachRowHost.Cfg} {x y : ℕ}
    (before : GraphReachRowRun first middle x) (after : GraphReachRowRun middle last y) :
    GraphReachRowRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem graphReachRowFrameTapes (queue graph work : GraphReachRowWord)
    (t : Fin 7 → GraphReachRowWord)
    (active : ∀ i, t i = graphReachRowTapes queue graph work [] (graphReachRowFrameSlots i)) :
    StackIndexEmbedding.tapesAt graphReachRowFrameSlots (fun i => (t i).map id) (fun _ => []) =
      graphReachRowTapes queue graph work [] := by
  funext port
  by_cases used : ∃ i, graphReachRowFrameSlots i = port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 7) : graphReachRowFrameSlots i ≠ port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [graphReachRowTapes,show port ≠ 0 from (outside 0).symm,
      show port ≠ 3 from (outside 3).symm,show port ≠ 9 from (outside 6).symm,ite_false,ite_self]

private noncomputable def graphReachRowFrameRun {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n)
    (suffix : GraphReachRowWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let row := encodeSteinerUnaryCutRowStream [(source,target)]
    let input := encodeSteinerUnaryGraphShortestPath graph source target
    GraphReachRowRun (steinerUnaryGraphReachRowStart (row++suffix) word)
      (graphReachRowCfg (some (.check GraphReachRowChild.main)) suffix word input [])
      (steinerUnarySccConnectorFrameClock.eval (word.length+row.length)) := by
  intro word row input
  let first := steinerUnarySccConnectorFrameStart (row++suffix) word
  let last := steinerUnarySccConnectorFrameHalted suffix word input
  let next := GraphReachRowLabel.check GraphReachRowChild.main
  let mount := StackIndexEmbedding.mountedReturn graphReachRowFrameSlots graphReachRowFrameTag next (fun _ => [])
  have native := StackIndexEmbedding.mountedReturn_run graphReachRowFrameSlots graphReachRowFrameTag next (fun _ => [])
    (base := GraphReachRowFrame.m) (host := graphReachRowProgram) (fun _ => rfl)
    (steinerUnarySccConnectorFrameMachine_run graph source target suffix)
  have entered : mount first = steinerUnaryGraphReachRowStart (row++suffix) word := by
    apply congrArg (fun t : GraphReachRowTapes =>
      (⟨some (.frame GraphReachRowFrame.main),graphReachRowInitial,t⟩ : GraphReachRowHost.Cfg))
    apply graphReachRowFrameTapes (row++suffix) word [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = graphReachRowCfg (some next) suffix word input [] := by
    apply congrArg (fun t : GraphReachRowTapes => (⟨some next,graphReachRowInitial,t⟩ : GraphReachRowHost.Cfg))
    apply graphReachRowFrameTapes suffix word input last.stk
    intro i
    fin_cases i <;> rfl
  change GraphReachRowRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem graphReachRowCheckTapes (queue graph work answer : GraphReachRowWord)
    (t : Fin 32 → GraphReachRowWord)
    (active : ∀ i, t i = graphReachRowTapes queue graph work answer (graphReachRowCheckSlots i)) :
    StackIndexEmbedding.tapesAt graphReachRowCheckSlots (fun i => (t i).map id) (graphReachRowTapes queue graph [] []) =
      graphReachRowTapes queue graph work answer := by
  funext port
  by_cases used : ∃ i, graphReachRowCheckSlots i = port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 32) : graphReachRowCheckSlots i ≠ port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [graphReachRowTapes,show port ≠ 9 from (outside 5).symm,
      show port ≠ 5 from (outside 1).symm,ite_false]

private noncomputable def graphReachRowCheckRun {input output : GraphReachRowWord} {ticks : ℕ}
    (run : TM2OutputsInTime GraphReachRowChild input (some output) ticks) (queue graph : GraphReachRowWord) :
    GraphReachRowRun (graphReachRowCfg (some (.check GraphReachRowChild.main)) queue graph input [])
      (graphReachRowCfg (some .finish) queue graph [] output) ticks := by
  let first := initList GraphReachRowChild input
  let last := haltList GraphReachRowChild output
  let extra := graphReachRowTapes queue graph [] []
  let mount := StackIndexEmbedding.mountedReturn graphReachRowCheckSlots graphReachRowCheckTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run graphReachRowCheckSlots graphReachRowCheckTag .finish extra
    (base := GraphReachRowChild.m) (host := graphReachRowProgram) (fun _ => rfl) run
  have entered : mount first = graphReachRowCfg (some (.check GraphReachRowChild.main)) queue graph input [] := by
    apply congrArg (fun t : GraphReachRowTapes =>
      (⟨some (.check GraphReachRowChild.main),graphReachRowInitial,t⟩ : GraphReachRowHost.Cfg))
    apply graphReachRowCheckTapes queue graph input [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = graphReachRowCfg (some .finish) queue graph [] output := by
    apply congrArg (fun t : GraphReachRowTapes => (⟨some .finish,graphReachRowInitial,t⟩ : GraphReachRowHost.Cfg))
    apply graphReachRowCheckTapes queue graph [] output last.stk
    intro i
    fin_cases i <;> rfl
  change GraphReachRowRun (mount first) (mount last) ticks at native
  rw [entered,returned] at native
  exact native

/-- The original graph word and the single query row pay for framing and reachability. -/
noncomputable def steinerUnaryGraphReachRowClock : Polynomial ℕ :=
  steinerUnarySccConnectorFrameClock+steinerUnaryGraphReachFlagClock+Polynomial.C 1

/-- The native machine reads exactly one ordered pair and preserves the remaining queue and graph. -/
noncomputable def steinerUnaryGraphReachRowMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (source target : Fin n) (suffix : GraphReachRowWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let row := encodeSteinerUnaryCutRowStream [(source,target)]
    let answer := encodeSteinerUnaryGraphReachFlag (decide (source ∈ reaches graph.toFinset target))
    GraphReachRowRun (steinerUnaryGraphReachRowStart (row++suffix) word)
      (steinerUnaryGraphReachRowHalted suffix word answer) (steinerUnaryGraphReachRowClock.eval (word.length+row.length)) := by
  intro word row answer
  have before := graphReachRowFrameRun graph source target suffix
  have check := graphReachRowCheckRun (steinerUnaryGraphReachFlagMachine_run graph source target) suffix word
  have stop : GraphReachRowRun (graphReachRowCfg (some .finish) suffix word [] answer)
      (steinerUnaryGraphReachRowHalted suffix word answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := graphReachRowThen (graphReachRowThen before check) stop
  have width : (encodeSteinerUnaryGraphShortestPath graph source target).length=word.length+row.length := by
    simp only [word,row,encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,steinerUnarySccConnectorGraphWord,
      List.length_map,List.length_append,encodeSteinerUnaryRoundPriorVector_length,encodeSteinerUnaryCutRowStream,List.map_cons,
      steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] from rfl,List.map_nil,
      List.length_replicate,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    omega
  change GraphReachRowRun (steinerUnaryGraphReachRowStart (row++suffix) word)
    (steinerUnaryGraphReachRowHalted suffix word answer) (steinerUnarySccConnectorFrameClock.eval (word.length+row.length)+
      steinerUnaryGraphReachFlagClock.eval (encodeSteinerUnaryGraphShortestPath graph source target).length+1) at all
  rw [width] at all
  simpa only [steinerUnaryGraphReachRowClock,Polynomial.eval_add,Polynomial.eval_C] using all

end OnlineReachabilityPreservers
