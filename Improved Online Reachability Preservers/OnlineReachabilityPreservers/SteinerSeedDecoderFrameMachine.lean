import OnlineReachabilityPreservers.SteinerPreparedSeedDecoderMachine
import OnlineReachabilityPreservers.SteinerUnaryDimensionSeedBudgetMachine

/-! Move the five checked counts into the three decoder frames. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedFrameSymbol := SteinerPreparedSeedSymbol

private def seedFrameBit (b : Bool) : SeedFrameSymbol := Sum.inr (Sum.inr (some b))
private def seedFrameSourceTallies (n : ℕ) : List SeedFrameSymbol := List.replicate n (seedFrameBit true)
private def seedFrameIndexTally : SeedFrameSymbol := Sum.inr (Sum.inl true)
private def seedFrameIndexTerminator : SeedFrameSymbol := Sum.inr (Sum.inr none)
private def seedFrameDivider : SeedFrameSymbol := Sum.inl false
private def seedFrameIndexTallies (n : ℕ) : List SeedFrameSymbol := List.replicate n seedFrameIndexTally
private def seedFrameEarlyTallies (n : ℕ) : List SeedFrameSymbol := List.replicate n seedFrameIndexTerminator

private inductive SeedFrameLabel where
  | readArcs | readVertices | readEarly | readWidth | readHubs
  | writeWidth | writeEarly | writeArcPopulation | writeArcCount | writeVertices | writeHubs
  deriving DecidableEq

private instance : Fintype SeedFrameLabel where
  elems := {.readArcs,.readVertices,.readEarly,.readWidth,.readHubs,.writeWidth,.writeEarly,
    .writeArcPopulation,.writeArcCount,.writeVertices,.writeHubs}
  complete state := by cases state <;> decide

private abbrev SeedFrameRegister := Option SeedFrameSymbol
private abbrev SeedFrameCode := StackMachineTag.Program (Fin 7) SeedFrameSymbol SeedFrameLabel SeedFrameRegister

private def seedFrameNext (label : SeedFrameLabel) : SeedFrameCode :=
  load (fun _ => none) (goto fun _ => label)
private def seedFrameStop : SeedFrameCode := load (fun _ => none) halt
private def seedFramePop (slot : Fin 7) (next : SeedFrameCode) : SeedFrameCode := pop slot (fun _ symbol => symbol) next
private def seedFramePush (slot : Fin 7) (symbol : SeedFrameSymbol) (next : SeedFrameCode) : SeedFrameCode :=
  push slot (fun _ => symbol) next
private def seedFrameScan (slot : Fin 7) (again : SeedFrameLabel) (finish : SeedFrameCode) : SeedFrameCode :=
  seedFramePop 0 <| branch (· == some (seedFrameBit true))
    (seedFramePush slot (seedFrameBit true) (seedFrameNext again)) finish
private def seedFrameWrite (slot : Fin 7) (symbol : SeedFrameSymbol) (again : SeedFrameLabel) (finish : SeedFrameCode) : SeedFrameCode :=
  seedFramePop slot <| branch Option.isSome (seedFramePush 0 symbol (seedFrameNext again)) finish

private def seedFrameProgram : SeedFrameLabel → SeedFrameCode
  | .readArcs => seedFramePop 0 <| branch (· == some (seedFrameBit true))
      (seedFramePush 1 (seedFrameBit true) (seedFramePush 2 (seedFrameBit true) (seedFrameNext .readArcs)))
      (seedFrameNext .readVertices)
  | .readVertices => seedFrameScan 3 .readVertices (seedFrameNext .readEarly)
  | .readEarly => seedFrameScan 4 .readEarly (seedFrameNext .readWidth)
  | .readWidth => seedFrameScan 5 .readWidth (seedFrameNext .readHubs)
  | .readHubs => seedFrameScan 6 .readHubs (seedFramePush 0 seedFrameIndexTally (seedFrameNext .writeWidth))
  | .writeWidth => seedFrameWrite 5 seedFrameIndexTerminator .writeWidth
      (seedFramePush 0 seedFrameIndexTally (seedFrameNext .writeEarly))
  | .writeEarly => seedFrameWrite 4 seedFrameIndexTerminator .writeEarly
      (seedFramePush 0 seedFrameDivider (seedFramePush 0 seedFrameIndexTerminator (seedFrameNext .writeArcPopulation)))
  | .writeArcPopulation => seedFrameWrite 2 seedFrameIndexTally .writeArcPopulation
      (seedFramePush 0 seedFrameIndexTerminator (seedFrameNext .writeArcCount))
  | .writeArcCount => seedFrameWrite 1 seedFrameIndexTally .writeArcCount
      (seedFramePush 0 seedFrameDivider (seedFramePush 0 seedFrameIndexTerminator (seedFrameNext .writeVertices)))
  | .writeVertices => seedFrameWrite 3 seedFrameIndexTally .writeVertices
      (seedFramePush 0 seedFrameIndexTerminator (seedFrameNext .writeHubs))
  | .writeHubs => seedFrameWrite 6 seedFrameIndexTally .writeHubs seedFrameStop

/-- Read the five counts in their original order, retain two arc-count
copies, and prepend the three decoder headers to the unchanged tape. -/
abbrev steinerSeedDecoderFrameMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := SeedFrameSymbol
  Λ := SeedFrameLabel
  main := .readArcs
  σ := SeedFrameRegister
  initialState := none
  m := seedFrameProgram

/-- Tag and join the existing count frame and the finite tape. -/
def encodeSteinerSeedDecoderFrame (request : SteinerUnarySeedBudgetCounts × List Bool) : List SeedFrameSymbol :=
  (encodeSteinerUnaryCountSeedBudget request.1).map seedFrameBit ++ request.2.map seedFrameBit

/-- Interpret the copied counts as the three native decoder requests. -/
def steinerSeedDecoderInputOfCounts (counts : SteinerUnarySeedBudgetCounts) (bits : List Bool) : SteinerPreparedSeedInput :=
  ⟨counts.earlyCount,counts.proposalWidth,counts.hubCount,counts.vertexCount,counts.arcCount,bits⟩

private def seedFrameTapes (word m₁ m₂ n early width hubs : List SeedFrameSymbol) : Fin 7 → List SeedFrameSymbol :=
  ![word,m₁,m₂,n,early,width,hubs]
private def seedFrameCfg (state : Option SeedFrameLabel)
    (word m₁ m₂ n early width hubs : List SeedFrameSymbol) : steinerSeedDecoderFrameMachine.Cfg :=
  ⟨state,none,seedFrameTapes word m₁ m₂ n early width hubs⟩

private abbrev SeedFrameRun (a b : steinerSeedDecoderFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedDecoderFrameMachine.step a (some b) time

private def seedFrameOne {a b : steinerSeedDecoderFrameMachine.Cfg}
    (move : steinerSeedDecoderFrameMachine.step a = some b) : SeedFrameRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def seedFrameThen {a b c : steinerSeedDecoderFrameMachine.Cfg} {x y : ℕ}
    (first : SeedFrameRun a b x) (second : SeedFrameRun b c y) : SeedFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def seedFrameRelax {a b : steinerSeedDecoderFrameMachine.Cfg} {x y : ℕ}
    (run : SeedFrameRun a b x) (bound : x ≤ y) : SeedFrameRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem seedFrameUpdate0 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 0 new = seedFrameTapes new m₁ m₂ n early width hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate1 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 1 new = seedFrameTapes word new m₂ n early width hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate2 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 2 new = seedFrameTapes word m₁ new n early width hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate3 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 3 new = seedFrameTapes word m₁ m₂ new early width hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate4 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 4 new = seedFrameTapes word m₁ m₂ n new width hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate5 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 5 new = seedFrameTapes word m₁ m₂ n early new hubs := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private theorem seedFrameUpdate6 (word m₁ m₂ n early width hubs new : List SeedFrameSymbol) :
    Function.update (seedFrameTapes word m₁ m₂ n early width hubs) 6 new = seedFrameTapes word m₁ m₂ n early width new := by
  funext i
  fin_cases i <;> simp [seedFrameTapes,Function.update]

private def seedFrameLoad
    (entry exit : ℕ → List SeedFrameSymbol → steinerSeedDecoderFrameMachine.Cfg)
    (step : ∀ saved tail, steinerSeedDecoderFrameMachine.step (entry saved (seedFrameBit true::tail)) =
      some (entry (saved+1) tail))
    (last : ∀ saved tail, steinerSeedDecoderFrameMachine.step (entry saved (seedFrameBit false::tail)) =
      some (exit saved tail))
    (n saved : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (entry saved (seedFrameSourceTallies n++seedFrameBit false::tail))
      (exit (n+saved) tail) (n+1) := by
  induction n generalizing saved with
  | zero =>
    simpa only [seedFrameSourceTallies,List.replicate_zero,List.nil_append,Nat.zero_add] using seedFrameOne (last saved tail)
  | succ n ih =>
    have trace := seedFrameThen (seedFrameOne (step saved (seedFrameSourceTallies n++seedFrameBit false::tail))) (ih (saved+1))
    simpa only [seedFrameSourceTallies,List.replicate_succ,List.cons_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using trace

private def seedFrameEmit
    (symbol : SeedFrameSymbol)
    (entry : ℕ → List SeedFrameSymbol → steinerSeedDecoderFrameMachine.Cfg)
    (exit : List SeedFrameSymbol → steinerSeedDecoderFrameMachine.Cfg)
    (step : ∀ n word, steinerSeedDecoderFrameMachine.step (entry (n+1) word) = some (entry n (symbol::word)))
    (last : ∀ word, steinerSeedDecoderFrameMachine.step (entry 0 word) = some (exit word))
    (n : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (entry n word) (exit (List.replicate n symbol++word)) (n+1) := by
  induction n generalizing word with
  | zero => exact seedFrameOne (last word)
  | succ n ih =>
    simpa only [List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_comm] using
      seedFrameThen (seedFrameOne (step n word)) (ih (symbol::word))

private def seedFrameReadArcs (count : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .readArcs) (seedFrameSourceTallies count++seedFrameBit false::tail) [] [] [] [] [] [])
      (seedFrameCfg (some .readVertices) tail (seedFrameSourceTallies count) (seedFrameSourceTallies count) [] [] [] []) (count+1) := by
  have trace := seedFrameLoad (fun saved live => seedFrameCfg (some .readArcs) live (seedFrameSourceTallies saved) (seedFrameSourceTallies saved) [] [] [] [])
    (fun saved live => seedFrameCfg (some .readVertices) live (seedFrameSourceTallies saved) (seedFrameSourceTallies saved) [] [] [] []) ?_ ?_ count 0 tail
  · simpa only [seedFrameSourceTallies,List.replicate_zero,Nat.add_zero] using trace
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0,seedFrameUpdate1,seedFrameUpdate2]
    rfl
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0]
    rfl

private def seedFrameReadVertices (m count : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .readVertices) (seedFrameSourceTallies count++seedFrameBit false::tail) (seedFrameSourceTallies m) (seedFrameSourceTallies m) [] [] [] [])
      (seedFrameCfg (some .readEarly) tail (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies count) [] [] []) (count+1) := by
  have trace := seedFrameLoad (fun saved live => seedFrameCfg (some .readVertices) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies saved) [] [] [])
    (fun saved live => seedFrameCfg (some .readEarly) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies saved) [] [] []) ?_ ?_ count 0 tail
  · simpa only [seedFrameSourceTallies,List.replicate_zero,Nat.add_zero] using trace
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0,seedFrameUpdate3]
    rfl
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0]
    rfl

private def seedFrameReadEarly (m n count : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .readEarly) (seedFrameSourceTallies count++seedFrameBit false::tail) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) [] [] [])
      (seedFrameCfg (some .readWidth) tail (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies count) [] []) (count+1) := by
  have trace := seedFrameLoad (fun saved live => seedFrameCfg (some .readEarly) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies saved) [] [])
    (fun saved live => seedFrameCfg (some .readWidth) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies saved) [] []) ?_ ?_ count 0 tail
  · simpa only [seedFrameSourceTallies,List.replicate_zero,Nat.add_zero] using trace
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0,seedFrameUpdate4]
    rfl
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0]
    rfl

private def seedFrameReadWidth (m n e count : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .readWidth) (seedFrameSourceTallies count++seedFrameBit false::tail) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) [] [])
      (seedFrameCfg (some .readHubs) tail (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies count) []) (count+1) := by
  have trace := seedFrameLoad (fun saved live => seedFrameCfg (some .readWidth) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies saved) [])
    (fun saved live => seedFrameCfg (some .readHubs) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies saved) []) ?_ ?_ count 0 tail
  · simpa only [seedFrameSourceTallies,List.replicate_zero,Nat.add_zero] using trace
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0,seedFrameUpdate5]
    rfl
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0]
    rfl

private def seedFrameReadHubs (m n e w count : ℕ) (tail : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .readHubs) (seedFrameSourceTallies count++seedFrameBit false::tail) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies w) [])
      (seedFrameCfg (some .writeWidth) (seedFrameIndexTally::tail) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies w) (seedFrameSourceTallies count)) (count+1) := by
  have trace := seedFrameLoad (fun saved live => seedFrameCfg (some .readHubs) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies w) (seedFrameSourceTallies saved))
    (fun saved live => seedFrameCfg (some .writeWidth) (seedFrameIndexTally::live) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies w) (seedFrameSourceTallies saved)) ?_ ?_ count 0 tail
  · simpa only [seedFrameSourceTallies,List.replicate_zero,Nat.add_zero] using trace
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0,seedFrameUpdate6]
    rfl
  · intro saved live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameScan,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate0]
    rfl

private def seedFrameWriteWidth (m n e u count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeWidth) word (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies count) (seedFrameSourceTallies u))
      (seedFrameCfg (some .writeEarly) (seedFrameIndexTally::(seedFrameEarlyTallies count++word)) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) [] (seedFrameSourceTallies u)) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTerminator (fun k live => seedFrameCfg (some .writeWidth) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) (seedFrameSourceTallies k) (seedFrameSourceTallies u))
    (fun live => seedFrameCfg (some .writeEarly) (seedFrameIndexTally::live) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies e) [] (seedFrameSourceTallies u)) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate5,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate5,seedFrameUpdate0]
    rfl

private def seedFrameWriteEarly (m n u count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeEarly) word (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies count) [] (seedFrameSourceTallies u))
      (seedFrameCfg (some .writeArcPopulation) (seedFrameIndexTerminator::seedFrameDivider::(seedFrameEarlyTallies count++word)) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTerminator (fun k live => seedFrameCfg (some .writeEarly) live (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) (seedFrameSourceTallies k) [] (seedFrameSourceTallies u))
    (fun live => seedFrameCfg (some .writeArcPopulation) (seedFrameIndexTerminator::seedFrameDivider::live) (seedFrameSourceTallies m) (seedFrameSourceTallies m) (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate4,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate4,seedFrameUpdate0]
    rfl

private def seedFrameWriteArcPopulation (m n u count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeArcPopulation) word (seedFrameSourceTallies m) (seedFrameSourceTallies count) (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u))
      (seedFrameCfg (some .writeArcCount) (seedFrameIndexTerminator::(seedFrameIndexTallies count++word)) (seedFrameSourceTallies m) [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTally (fun k live => seedFrameCfg (some .writeArcPopulation) live (seedFrameSourceTallies m) (seedFrameSourceTallies k) (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u))
    (fun live => seedFrameCfg (some .writeArcCount) (seedFrameIndexTerminator::live) (seedFrameSourceTallies m) [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate2,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate2,seedFrameUpdate0]
    rfl

private def seedFrameWriteArcCount (n u count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeArcCount) word (seedFrameSourceTallies count) [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u))
      (seedFrameCfg (some .writeVertices) (seedFrameIndexTerminator::seedFrameDivider::(seedFrameIndexTallies count++word)) [] [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTally (fun k live => seedFrameCfg (some .writeArcCount) live (seedFrameSourceTallies k) [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u))
    (fun live => seedFrameCfg (some .writeVertices) (seedFrameIndexTerminator::seedFrameDivider::live) [] [] (seedFrameSourceTallies n) [] [] (seedFrameSourceTallies u)) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate1,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate1,seedFrameUpdate0]
    rfl

private def seedFrameWriteVertices (u count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeVertices) word [] [] (seedFrameSourceTallies count) [] [] (seedFrameSourceTallies u))
      (seedFrameCfg (some .writeHubs) (seedFrameIndexTerminator::(seedFrameIndexTallies count++word)) [] [] [] [] [] (seedFrameSourceTallies u)) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTally (fun k live => seedFrameCfg (some .writeVertices) live [] [] (seedFrameSourceTallies k) [] [] (seedFrameSourceTallies u))
    (fun live => seedFrameCfg (some .writeHubs) (seedFrameIndexTerminator::live) [] [] [] [] [] (seedFrameSourceTallies u)) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate3,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate3,seedFrameUpdate0]
    rfl

private def seedFrameWriteHubs (count : ℕ) (word : List SeedFrameSymbol) :
    SeedFrameRun (seedFrameCfg (some .writeHubs) word [] [] [] [] [] (seedFrameSourceTallies count))
      (seedFrameCfg (none) ((seedFrameIndexTallies count++word)) [] [] [] [] [] []) (count+1) := by
  have trace := seedFrameEmit seedFrameIndexTally (fun k live => seedFrameCfg (some .writeHubs) live [] [] [] [] [] (seedFrameSourceTallies k))
    (fun live => seedFrameCfg (none) (live) [] [] [] [] [] []) ?_ ?_ count word
  · exact trace
  · intro k live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameUpdate6,seedFrameUpdate0]
    rfl
  · intro live
    simp only [FinTM2.step,steinerSeedDecoderFrameMachine,seedFrameCfg,TM2.step,TM2.stepAux,seedFrameProgram,
      seedFrameWrite,seedFramePop,seedFramePush,seedFrameNext,seedFrameStop,seedFrameUpdate6,seedFrameUpdate0]
    rfl

private theorem seedFrameInputForm (counts : SteinerUnarySeedBudgetCounts) (bits : List Bool) :
    encodeSteinerSeedDecoderFrame (counts,bits) =
      seedFrameSourceTallies counts.arcCount++seedFrameBit false::
        (seedFrameSourceTallies counts.vertexCount++seedFrameBit false::
          (seedFrameSourceTallies counts.earlyCount++seedFrameBit false::
            (seedFrameSourceTallies counts.proposalWidth++seedFrameBit false::
              (seedFrameSourceTallies counts.hubCount++seedFrameBit false::bits.map seedFrameBit)))) := by
  change (List.replicate counts.arcCount true++false::
      (List.replicate counts.vertexCount true++false::
        (List.replicate counts.earlyCount true++false::
          (List.replicate counts.proposalWidth true++false::(List.replicate counts.hubCount true++[false]))))).map seedFrameBit
      ++ bits.map seedFrameBit = _
  simp only [seedFrameSourceTallies,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]

private theorem seedFrameOutputForm (counts : SteinerUnarySeedBudgetCounts) (bits : List Bool) :
    encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts counts bits) =
      seedFrameIndexTallies counts.hubCount++seedFrameIndexTerminator::
        (seedFrameIndexTallies counts.vertexCount++seedFrameIndexTerminator::seedFrameDivider::
          (seedFrameIndexTallies counts.arcCount++seedFrameIndexTerminator::
            (seedFrameIndexTallies counts.arcCount++seedFrameIndexTerminator::seedFrameDivider::
              (seedFrameEarlyTallies counts.earlyCount++seedFrameIndexTally::
                (seedFrameEarlyTallies counts.proposalWidth++seedFrameIndexTally::bits.map seedFrameBit))))) := by
  let pack : List SteinerSeedWordsSymbol → List SeedFrameSymbol := List.map Sum.inr
  let bitWord : Bool → SteinerSeedWordsSymbol := fun b => Sum.inr (some b)
  change pack (List.replicate counts.hubCount (Sum.inl true)++Sum.inr none::
      (List.replicate counts.vertexCount (Sum.inl true)++[Sum.inr none]))++seedFrameDivider::
      (pack (List.replicate counts.arcCount (Sum.inl true)++Sum.inr none::
        (List.replicate counts.arcCount (Sum.inl true)++[Sum.inr none]))++seedFrameDivider::
        pack (List.replicate counts.earlyCount (Sum.inr none)++Sum.inl true::
          (List.replicate counts.proposalWidth (Sum.inr none)++Sum.inl true::bits.map bitWord))) = _
  simp only [pack,bitWord,seedFrameIndexTallies,seedFrameEarlyTallies,seedFrameIndexTally,seedFrameIndexTerminator,
    List.map_append,List.map_cons,List.map_nil,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append,
    List.map_map,Function.comp_def]
  rfl

/-- An output from the five-count computation is already the exact
count prefix for the seed decoder framing machine. -/
theorem encodeSteinerSeedDecoderFrame_fromCounts (h : ℕ) (dimensions : ℕ × ℕ × ℕ) (bits : List Bool) :
    encodeSteinerSeedDecoderFrame (steinerUnaryDimensionSeedBudgetCounts h dimensions,bits) =
      (steinerUnaryDecoderCountsAnswer h dimensions).map (fun b => Sum.inr (Sum.inr b)) ++ bits.map seedFrameBit := by
  simp only [encodeSteinerSeedDecoderFrame,steinerUnaryDecoderCountsAnswer,List.map_map,Function.comp_def]
  rfl

private theorem seedFrameLength (counts : SteinerUnarySeedBudgetCounts) (bits : List Bool) :
    (encodeSteinerSeedDecoderFrame (counts,bits)).length =
      counts.arcCount+counts.vertexCount+counts.earlyCount+counts.proposalWidth+counts.hubCount+bits.length+5 := by
  rw [seedFrameInputForm]
  simp only [seedFrameSourceTallies,List.length_append,List.length_cons,List.length_replicate,List.length_map]
  omega

/-- The native decoder frame adds one arc-count copy and three delimiters,
so its length is at most twice the framed count-and-tape input length. -/
theorem steinerSeedDecoderFrame_length_le (counts : SteinerUnarySeedBudgetCounts) (bits : List Bool) :
    (encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts counts bits)).length ≤
      2*(encodeSteinerSeedDecoderFrame (counts,bits)).length := by
  rw [seedFrameOutputForm,seedFrameLength]
  simp only [seedFrameIndexTallies,seedFrameEarlyTallies,List.length_append,List.length_cons,
    List.length_map,List.length_replicate]
  omega

private theorem seedFrameInit (word : List SeedFrameSymbol) :
    initList steinerSeedDecoderFrameMachine word = seedFrameCfg (some .readArcs) word [] [] [] [] [] [] := by
  apply congrArg (fun stk : Fin 7 → List SeedFrameSymbol =>
    (⟨some .readArcs,none,stk⟩ : steinerSeedDecoderFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedFrameHalt (word : List SeedFrameSymbol) :
    haltList steinerSeedDecoderFrameMachine word = seedFrameCfg none word [] [] [] [] [] [] := by
  apply congrArg (fun stk : Fin 7 → List SeedFrameSymbol =>
    (⟨none,none,stk⟩ : steinerSeedDecoderFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Copy the five counts into decoder order and retain the tape suffix in place. -/
def steinerSeedDecoderFrameMachine_run (request : SteinerUnarySeedBudgetCounts × List Bool) :
    let word := encodeSteinerSeedDecoderFrame request
    TM2OutputsInTime steinerSeedDecoderFrameMachine word
      (some (encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts request.1 request.2))) (3*word.length) := by
  rcases request with ⟨counts,bits⟩
  let m := counts.arcCount
  let n := counts.vertexCount
  let e := counts.earlyCount
  let w := counts.proposalWidth
  let u := counts.hubCount
  let tape := bits.map seedFrameBit
  let afterW := seedFrameSourceTallies u++seedFrameBit false::tape
  let afterE := seedFrameSourceTallies w++seedFrameBit false::afterW
  let afterN := seedFrameSourceTallies e++seedFrameBit false::afterE
  let afterM := seedFrameSourceTallies n++seedFrameBit false::afterN
  have readM := seedFrameReadArcs m afterM
  have readN := seedFrameReadVertices m n afterN
  have readE := seedFrameReadEarly m n e afterE
  have readW := seedFrameReadWidth m n e w afterW
  have readU := seedFrameReadHubs m n e w u tape
  have read := seedFrameThen (seedFrameThen (seedFrameThen (seedFrameThen readM readN) readE) readW) readU
  let widthFrame := seedFrameEarlyTallies w++seedFrameIndexTally::tape
  let earlyFrame := seedFrameEarlyTallies e++seedFrameIndexTally::widthFrame
  let arcPopulation := seedFrameIndexTallies m++seedFrameIndexTerminator::seedFrameDivider::earlyFrame
  let arcFrame := seedFrameIndexTallies m++seedFrameIndexTerminator::arcPopulation
  let vertexFrame := seedFrameIndexTallies n++seedFrameIndexTerminator::seedFrameDivider::arcFrame
  have writeW := seedFrameWriteWidth m n e u w (seedFrameIndexTally::tape)
  have writeE := seedFrameWriteEarly m n u e (seedFrameIndexTally::widthFrame)
  have writeA := seedFrameWriteArcPopulation m n u m (seedFrameIndexTerminator::seedFrameDivider::earlyFrame)
  have writeM := seedFrameWriteArcCount n u m (seedFrameIndexTerminator::arcPopulation)
  have writeN := seedFrameWriteVertices u n (seedFrameIndexTerminator::seedFrameDivider::arcFrame)
  have writeU := seedFrameWriteHubs u (seedFrameIndexTerminator::vertexFrame)
  have wrote := seedFrameThen (seedFrameThen (seedFrameThen (seedFrameThen (seedFrameThen writeW writeE) writeA) writeM) writeN) writeU
  have run := seedFrameThen read wrote
  change SeedFrameRun (initList steinerSeedDecoderFrameMachine (encodeSteinerSeedDecoderFrame (counts,bits)))
    (haltList steinerSeedDecoderFrameMachine (encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts counts bits))) _
  rw [seedFrameInit,seedFrameHalt]
  have len : (encodeSteinerSeedDecoderFrame (counts,bits)).length = m+n+e+w+u+bits.length+5 := seedFrameLength counts bits
  rw [len,seedFrameInputForm,seedFrameOutputForm]
  exact seedFrameRelax run (by omega)

/-- The complete frame conversion is linear in the supplied input size. -/
noncomputable def steinerSeedDecoderFrameMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerSeedDecoderFrame id
      (fun request => encodeSteinerPreparedSeedDecoder (steinerSeedDecoderInputOfCounts request.1 request.2)) where
  tm := steinerSeedDecoderFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerSeedDecoderFrameMachine_run request

end OnlineReachabilityPreservers
