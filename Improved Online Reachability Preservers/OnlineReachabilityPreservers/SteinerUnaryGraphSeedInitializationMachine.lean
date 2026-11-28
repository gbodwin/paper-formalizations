import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerUnaryCanonicalArcMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedChoicesMachine

/-! Keep the fixed graph and its canonical arc table with the native seed result. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedInitSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedInitSeed (h : ℕ) := steinerUnaryGraphSeedChoicesMachine h
private abbrev SeedInitArcs := steinerUnaryCanonicalArcMachine
private abbrev SeedInitSeedLabel := (SeedInitSeed 0).Λ
private abbrev SeedInitSeedRegister := (SeedInitSeed 0).σ

private instance : Fintype SeedInitSeedLabel := (SeedInitSeed 0).ΛFin
private instance : Fintype SeedInitSeedRegister := (SeedInitSeed 0).σFin
private instance : Fintype SeedInitArcs.Λ := SeedInitArcs.ΛFin
private instance : Fintype SeedInitArcs.σ := SeedInitArcs.σFin

private inductive SeedInitLabel where
  | graph | restoreInput | seed (label : SeedInitSeedLabel)
  | archiveSeed | feedArcs | arcs (label : SeedInitArcs.Λ)
  | archiveArcs | restoreSeed | restoreArcs | restoreGraph
  deriving Fintype

private abbrev SeedInitRegister := Option SeedInitSymbol × SeedInitSeedRegister × SeedInitArcs.σ
private abbrev SeedInitCode := StackMachineTag.Program (Fin 34) SeedInitSymbol SeedInitLabel SeedInitRegister

private def seedInitGraphDivider : SeedInitSymbol := Sum.inr (Sum.inl false)
private def seedInitSeedDivider : SeedInitSymbol := Sum.inl ()
private def seedInitInitial : SeedInitRegister := (none,(SeedInitSeed 0).initialState,SeedInitArcs.initialState)

private def seedInitNext (label : SeedInitLabel) : SeedInitCode :=
  load (fun _ => seedInitInitial) (goto fun _ => label)
private def seedInitStop : SeedInitCode := load (fun _ => seedInitInitial) halt
private def seedInitPop (slot : Fin 34) (rest : SeedInitCode) : SeedInitCode :=
  pop slot (fun _ symbol => (symbol,(SeedInitSeed 0).initialState,SeedInitArcs.initialState)) rest
private def seedInitKeep (slot : Fin 34) (rest : SeedInitCode) : SeedInitCode :=
  push slot (fun r => r.1.getD seedInitSeedDivider) rest
private def seedInitCopy (src dst : Fin 34) (again : SeedInitLabel) (finish : SeedInitCode) : SeedInitCode :=
  seedInitPop src <| branch (fun r => r.1.isSome) (seedInitKeep dst (seedInitNext again)) finish

private def seedInitArcSymbol (s : SteinerArcMaskSymbol) : SeedInitSymbol := Sum.inr (Sum.inr s)
private def seedInitReadArc : SeedInitSymbol → Option SteinerArcMaskSymbol
  | Sum.inr (Sum.inr s) => some s
  | _ => none

private def seedInitSeedTag :
    StackMachineTag SeedInitSymbol SeedInitSymbol SeedInitSeedLabel SeedInitLabel SeedInitSeedRegister SeedInitRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SeedInitArcs.initialState)
  readRegister r := r.2.1
  writeLabel := .seed
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedInitArcsTag :
    StackMachineTag SteinerArcMaskSymbol SeedInitSymbol SeedInitArcs.Λ SeedInitLabel SeedInitArcs.σ SeedInitRegister where
  writeSymbol := seedInitArcSymbol
  readSymbol := seedInitReadArc
  writeRegister r := (none,(SeedInitSeed 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .arcs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedInitSlots (k : ℕ) (fits : k ≤ 31) : Fin k ↪ Fin 34 where
  toFun i := ⟨i.val,i.isLt.trans_le (fits.trans (by decide))⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 34 → ℕ) same)

private abbrev seedInitSeedSlots := seedInitSlots 31 (by decide)
private abbrev seedInitArcsSlots := seedInitSlots 10 (by decide)

private def seedInitSeedStart : SeedInitLabel := .seed (SeedInitSeed 0).main
private def seedInitArcsStart : SeedInitLabel := .arcs SeedInitArcs.main

private def seedInitSeedCode (h : ℕ) :
    SeedInitLabel → StackMachineTag.Program (Fin 31) SeedInitSymbol SeedInitLabel SeedInitRegister
  | .seed label => seedInitSeedTag.returningStatement .archiveSeed ((SeedInitSeed h).m label)
  | _ => halt
private def seedInitArcsCode : SeedInitLabel → StackMachineTag.Program (Fin 10) SeedInitSymbol SeedInitLabel SeedInitRegister
  | .arcs label => seedInitArcsTag.returningStatement .archiveArcs (SeedInitArcs.m label)
  | _ => halt

private def seedInitProgram (h : ℕ) : SeedInitLabel → SeedInitCode
  | .graph => seedInitPop 5 <| branch (fun r => r.1.isSome && decide (r.1 ≠ some seedInitGraphDivider))
      (seedInitKeep 31 (seedInitKeep 32 (seedInitKeep 33 (seedInitNext .graph))))
      (push 5 (fun _ => seedInitGraphDivider) (seedInitNext .restoreInput))
  | .restoreInput => seedInitCopy 32 5 .restoreInput (seedInitNext seedInitSeedStart)
  | .seed label => StackIndexEmbedding.statement seedInitSeedSlots (seedInitSeedCode h (.seed label))
  | .archiveSeed => seedInitCopy 0 32 .archiveSeed (seedInitNext .feedArcs)
  | .feedArcs => seedInitCopy 31 5 .feedArcs (seedInitNext seedInitArcsStart)
  | .arcs label => StackIndexEmbedding.statement seedInitArcsSlots (seedInitArcsCode (.arcs label))
  | .archiveArcs => seedInitCopy 0 31 .archiveArcs (seedInitNext .restoreSeed)
  | .restoreSeed => seedInitCopy 32 0 .restoreSeed (push 0 (fun _ => seedInitSeedDivider) (seedInitNext .restoreArcs))
  | .restoreArcs => seedInitCopy 31 0 .restoreArcs (push 0 (fun _ => seedInitGraphDivider) (seedInitNext .restoreGraph))
  | .restoreGraph => seedInitCopy 33 0 .restoreGraph seedInitStop

/-- The native initializer returns the original graph, the canonical arc
table, and the complete seed result in separate consecutive fields. -/
abbrev steinerUnaryGraphSeedInitializationMachine (h : ℕ) : FinTM2 where
  K := Fin 34
  k₀ := 5
  k₁ := 0
  Γ _ := SeedInitSymbol
  Λ := SeedInitLabel
  main := .graph
  σ := SeedInitRegister
  initialState := seedInitInitial
  m := seedInitProgram h

private def seedInitGraph {n : ℕ} (rows : List (Fin n × Fin n)) : List SeedInitSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map seedInitArcSymbol

/-- The graph and arc table stay available for either source seed outcome. -/
def steinerUnaryGraphSeedInitializationAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    List SeedInitSymbol :=
  seedInitGraph rows++seedInitGraphDivider::
    ((steinerUnaryCanonicalArcAnswer rows).map seedInitArcSymbol++seedInitSeedDivider::
      steinerUnaryGraphSeedChoicesAnswer h rows tape)

private def seedInitTapes (word live arcs scratch graph : List SeedInitSymbol) (i : Fin 34) : List SeedInitSymbol :=
  if i = 0 then word else if i = 5 then live else if i = 31 then arcs
  else if i = 32 then scratch else if i = 33 then graph else []

private def seedInitCfg (h : ℕ) (label : Option SeedInitLabel)
    (word live arcs scratch graph : List SeedInitSymbol) : (steinerUnaryGraphSeedInitializationMachine h).Cfg :=
  ⟨label,seedInitInitial,seedInitTapes word live arcs scratch graph⟩

private abbrev SeedInitRun {h : ℕ} (a b : (steinerUnaryGraphSeedInitializationMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedInitializationMachine h).step a (some b) time

private def seedInitOne {h : ℕ} {a b : (steinerUnaryGraphSeedInitializationMachine h).Cfg}
    (move : (steinerUnaryGraphSeedInitializationMachine h).step a = some b) : SeedInitRun (h := h) a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def seedInitThen {h : ℕ} {a b c : (steinerUnaryGraphSeedInitializationMachine h).Cfg} {x y : ℕ}
    (first : SeedInitRun (h := h) a b x) (second : SeedInitRun (h := h) b c y) :
    SeedInitRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem seedInitUpdate0 (word live arcs scratch graph new : List SeedInitSymbol) :
    Function.update (seedInitTapes word live arcs scratch graph) 0 new =
      seedInitTapes new live arcs scratch graph := by
  funext i
  by_cases same : i = 0
  · subst i; simp [seedInitTapes]
  · simp [seedInitTapes,same]

private theorem seedInitUpdate5 (word live arcs scratch graph new : List SeedInitSymbol) :
    Function.update (seedInitTapes word live arcs scratch graph) 5 new =
      seedInitTapes word new arcs scratch graph := by
  funext i
  by_cases same : i = 5
  · subst i; simp [seedInitTapes]
  · simp [seedInitTapes,same]

private theorem seedInitUpdate31 (word live arcs scratch graph new : List SeedInitSymbol) :
    Function.update (seedInitTapes word live arcs scratch graph) 31 new =
      seedInitTapes word live new scratch graph := by
  funext i
  by_cases same : i = 31
  · subst i; simp [seedInitTapes]
  · simp [seedInitTapes,same]

private theorem seedInitUpdate32 (word live arcs scratch graph new : List SeedInitSymbol) :
    Function.update (seedInitTapes word live arcs scratch graph) 32 new =
      seedInitTapes word live arcs new graph := by
  funext i
  by_cases same : i = 32
  · subst i; simp [seedInitTapes]
  · simp [seedInitTapes,same]

private theorem seedInitUpdate33 (word live arcs scratch graph new : List SeedInitSymbol) :
    Function.update (seedInitTapes word live arcs scratch graph) 33 new =
      seedInitTapes word live arcs scratch new := by
  funext i
  by_cases same : i = 33
  · subst i; simp [seedInitTapes]
  · simp [seedInitTapes,same]

private theorem seedInitGraphStep (h : ℕ) (symbol : SeedInitSymbol)
    (live arcs scratch graph : List SeedInitSymbol) (different : symbol ≠ seedInitGraphDivider) :
    (steinerUnaryGraphSeedInitializationMachine h).step (seedInitCfg h (some .graph) [] (symbol::live) arcs scratch graph) =
      some (seedInitCfg h (some .graph) [] live (symbol::arcs) (symbol::scratch) (symbol::graph)) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
    seedInitPop,seedInitKeep,seedInitNext]
  change some (TM2.stepAux
    (branch (fun r : SeedInitRegister => r.1.isSome && decide (r.1 ≠ some seedInitGraphDivider))
      (seedInitKeep 31 (seedInitKeep 32 (seedInitKeep 33 (seedInitNext .graph))))
      (push 5 (fun _ => seedInitGraphDivider) (seedInitNext .restoreInput)))
    (some symbol,(SeedInitSeed 0).initialState,SeedInitArcs.initialState)
    (Function.update (seedInitTapes [] (symbol::live) arcs scratch graph) 5 live)) = _
  have apart : decide (some symbol ≠ some seedInitGraphDivider) = true :=
    decide_eq_true_eq.mpr (fun equal => different (Option.some.inj equal))
  simp only [TM2.stepAux,Option.isSome_some,Bool.true_and,apart,Bool.cond_true,seedInitKeep,seedInitNext,
    Option.getD_some,seedInitUpdate5,seedInitUpdate31,seedInitUpdate32,seedInitUpdate33]
  rfl

private theorem seedInitGraphEnd (h : ℕ) (live arcs scratch graph : List SeedInitSymbol) :
    (steinerUnaryGraphSeedInitializationMachine h).step
      (seedInitCfg h (some .graph) [] (seedInitGraphDivider::live) arcs scratch graph) =
      some (seedInitCfg h (some .restoreInput) [] (seedInitGraphDivider::live) arcs scratch graph) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
    seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate5]
  rfl

private def seedInitReadGraph (h : ℕ) (source live arcs scratch graph : List SeedInitSymbol)
    (valid : seedInitGraphDivider ∉ source) :
    SeedInitRun (h := h)
      (seedInitCfg h (some .graph) [] (source++seedInitGraphDivider::live) arcs scratch graph)
      (seedInitCfg h (some .restoreInput) [] (seedInitGraphDivider::live)
        (source.reverse++arcs) (source.reverse++scratch) (source.reverse++graph)) (source.length+1) := by
  induction source generalizing arcs scratch graph with
  | nil => exact seedInitOne (seedInitGraphEnd h live arcs scratch graph)
  | cons symbol source ih =>
    have props : symbol ≠ seedInitGraphDivider ∧ seedInitGraphDivider ∉ source := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using valid
    have step := seedInitOne (seedInitGraphStep h symbol (source++seedInitGraphDivider::live) arcs scratch graph props.1)
    have all := seedInitThen step (ih (symbol::arcs) (symbol::scratch) (symbol::graph) props.2)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using all

private def seedInitMove {h : ℕ}
    (entry : List SeedInitSymbol → List SeedInitSymbol → (steinerUnaryGraphSeedInitializationMachine h).Cfg)
    (exit : List SeedInitSymbol → (steinerUnaryGraphSeedInitializationMachine h).Cfg)
    (step : ∀ symbol src dst, (steinerUnaryGraphSeedInitializationMachine h).step (entry (symbol::src) dst) =
      some (entry src (symbol::dst)))
    (last : ∀ dst, (steinerUnaryGraphSeedInitializationMachine h).step (entry [] dst) = some (exit dst))
    (src dst : List SeedInitSymbol) :
    SeedInitRun (h := h) (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact seedInitOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      seedInitThen (seedInitOne (step symbol src dst)) (ih (symbol::dst))

private def seedInitRestoreInput (h : ℕ) (saved start arcs graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .restoreInput) [] start arcs saved graph)
      (seedInitCfg h (some seedInitSeedStart) [] (saved.reverse++start) arcs [] graph) (saved.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .restoreInput) [] dst arcs src graph)
    (fun dst => seedInitCfg h (some seedInitSeedStart) [] dst arcs [] graph) ?_ ?_ saved start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate32,seedInitUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate32]
    rfl

private def seedInitArchiveSeed (h : ℕ) (word start arcs graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .archiveSeed) word [] arcs start graph)
      (seedInitCfg h (some .feedArcs) [] [] arcs (word.reverse++start) graph) (word.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .archiveSeed) src [] arcs dst graph)
    (fun dst => seedInitCfg h (some .feedArcs) [] [] arcs dst graph) ?_ ?_ word start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate0,seedInitUpdate32]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate0]
    rfl

private def seedInitFeedArcs (h : ℕ) (saved start seed graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .feedArcs) [] start saved seed graph)
      (seedInitCfg h (some seedInitArcsStart) [] (saved.reverse++start) [] seed graph) (saved.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .feedArcs) [] dst src seed graph)
    (fun dst => seedInitCfg h (some seedInitArcsStart) [] dst [] seed graph) ?_ ?_ saved start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate31,seedInitUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate31]
    rfl

private def seedInitArchiveArcs (h : ℕ) (word start seed graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .archiveArcs) word [] start seed graph)
      (seedInitCfg h (some .restoreSeed) [] [] (word.reverse++start) seed graph) (word.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .archiveArcs) src [] dst seed graph)
    (fun dst => seedInitCfg h (some .restoreSeed) [] [] dst seed graph) ?_ ?_ word start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate0,seedInitUpdate31]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate0]
    rfl

private def seedInitRestoreSeed (h : ℕ) (seed start arcs graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .restoreSeed) start [] arcs seed graph)
      (seedInitCfg h (some .restoreArcs) (seedInitSeedDivider::(seed.reverse++start)) [] arcs [] graph) (seed.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .restoreSeed) dst [] arcs src graph)
    (fun dst => seedInitCfg h (some .restoreArcs) (seedInitSeedDivider::dst) [] arcs [] graph) ?_ ?_ seed start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate32,seedInitUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate32,seedInitUpdate0]
    rfl

private def seedInitRestoreArcs (h : ℕ) (arcs start graph : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .restoreArcs) start [] arcs [] graph)
      (seedInitCfg h (some .restoreGraph) (seedInitGraphDivider::(arcs.reverse++start)) [] [] [] graph) (arcs.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .restoreArcs) dst [] src [] graph)
    (fun dst => seedInitCfg h (some .restoreGraph) (seedInitGraphDivider::dst) [] [] [] graph) ?_ ?_ arcs start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate31,seedInitUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate31,seedInitUpdate0]
    rfl

private def seedInitRestoreGraph (h : ℕ) (graph start : List SeedInitSymbol) :
    SeedInitRun (h := h) (seedInitCfg h (some .restoreGraph) start [] [] [] graph)
      (seedInitCfg h none (graph.reverse++start) [] [] [] []) (graph.length+1) := by
  refine seedInitMove (fun src dst => seedInitCfg h (some .restoreGraph) dst [] [] [] src)
    (fun dst => seedInitCfg h none dst [] [] [] []) ?_ ?_ graph start
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitUpdate33,seedInitUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedInitializationMachine,seedInitCfg,TM2.step,TM2.stepAux,seedInitProgram,
      seedInitCopy,seedInitPop,seedInitKeep,seedInitNext,seedInitStop,seedInitUpdate33]
    rfl

private theorem seedInitMountedTapes {k : ℕ} (fits : k ≤ 31) (first : Fin k)
    (word arcs scratch graph : List SeedInitSymbol) (active : Fin k → List SeedInitSymbol)
    (shape : ∀ i, active i = if i = first then word else []) :
    let slots := seedInitSlots k fits
    let passive := seedInitTapes [] [] arcs scratch graph
    StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word := by
  dsimp only
  let slots := seedInitSlots k fits
  let passive := seedInitTapes [] [] arcs scratch graph
  change StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word
  funext j
  by_cases mounted : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = first
    · subst i
      simp
    · have before31 : slots i ≠ 31 := by
        intro sameSlot
        have number : i.val = 31 := congrArg Fin.val sameSlot
        omega
      have before32 : slots i ≠ 32 := by
        intro sameSlot
        have number : i.val = 32 := congrArg Fin.val sameSlot
        omega
      have before33 : slots i ≠ 33 := by
        intro sameSlot
        have number : i.val = 33 := congrArg Fin.val sameSlot
        omega
      rw [ite_eq_right same,Function.update_of_ne (slots.injective.ne same)]
      simp [passive,seedInitTapes,before31,before32,before33]
  · have outside : ∀ i, slots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside first).symm)]

private noncomputable def seedInitLift {h : ℕ} {C : Type} {base : C → Option C}
    (mount : C → (steinerUnaryGraphSeedInitializationMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryGraphSeedInitializationMachine h).step (mount a) = some (mount b))
    {a b : C} {entry exit : (steinerUnaryGraphSeedInitializationMachine h).Cfg} {time : ℕ}
    (initial : mount a = entry) (terminal : mount b = exit)
    (run : EvalsToInTime base a (some b) time) : SeedInitRun (h := h) entry exit time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def seedInitSeedMounted (h : ℕ) (arc graph : List SeedInitSymbol) (c : (SeedInitSeed h).Cfg) :
    (steinerUnaryGraphSeedInitializationMachine h).Cfg :=
  StackIndexEmbedding.configuration seedInitSeedSlots (seedInitTapes [] [] arc [] graph)
    (seedInitSeedTag.returningConfiguration .archiveSeed c)

private theorem seedInitSeedStep (h : ℕ) (arc graph : List SeedInitSymbol) {a b : (SeedInitSeed h).Cfg}
    (move : (SeedInitSeed h).step a = some b) :
    (steinerUnaryGraphSeedInitializationMachine h).step (seedInitSeedMounted h arc graph a) =
      some (seedInitSeedMounted h arc graph b) := by
  have tagged := seedInitSeedTag.step_embedded_return .archiveSeed (base := (SeedInitSeed h).m)
    (host := seedInitSeedCode h) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on seedInitSeedSlots (base := seedInitSeedCode h)
    (seedInitTapes [] [] arc [] graph) (seedInitSeedTag.returningConfiguration .archiveSeed a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem seedInitSeedInit (h : ℕ) (arc graph word : List SeedInitSymbol) :
    seedInitSeedMounted h arc graph (initList (SeedInitSeed h) word) =
      seedInitCfg h (some seedInitSeedStart) [] word arc [] graph := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨some seedInitSeedStart,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  refine (seedInitMountedTapes (by decide : 31 ≤ 31) 5 word arc [] graph _ ?_).trans
    (seedInitUpdate5 [] [] arc [] graph word)
  intro i
  change ((initList (SeedInitSeed h) word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem seedInitSeedHalt (h : ℕ) (arc graph word : List SeedInitSymbol) :
    seedInitSeedMounted h arc graph (haltList (SeedInitSeed h) word) =
      seedInitCfg h (some .archiveSeed) word [] arc [] graph := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨some .archiveSeed,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  refine (seedInitMountedTapes (by decide : 31 ≤ 31) 0 word arc [] graph _ ?_).trans
    (seedInitUpdate0 [] [] arc [] graph word)
  intro i
  change ((haltList (SeedInitSeed h) word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def seedInitArcsMounted (h : ℕ) (seed graph : List SeedInitSymbol) (c : SeedInitArcs.Cfg) :
    (steinerUnaryGraphSeedInitializationMachine h).Cfg :=
  StackIndexEmbedding.configuration seedInitArcsSlots (seedInitTapes [] [] [] seed graph)
    (seedInitArcsTag.returningConfiguration .archiveArcs c)

private theorem seedInitArcsStep (h : ℕ) (seed graph : List SeedInitSymbol) {a b : SeedInitArcs.Cfg}
    (move : SeedInitArcs.step a = some b) :
    (steinerUnaryGraphSeedInitializationMachine h).step (seedInitArcsMounted h seed graph a) =
      some (seedInitArcsMounted h seed graph b) := by
  have tagged := seedInitArcsTag.step_embedded_return .archiveArcs (base := SeedInitArcs.m)
    (host := seedInitArcsCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on seedInitArcsSlots (base := seedInitArcsCode)
    (seedInitTapes [] [] [] seed graph) (seedInitArcsTag.returningConfiguration .archiveArcs a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem seedInitArcsInit (h : ℕ) (seed graph : List SeedInitSymbol) (word : List SteinerArcMaskSymbol) :
    seedInitArcsMounted h seed graph (initList SeedInitArcs word) =
      seedInitCfg h (some seedInitArcsStart) [] (word.map seedInitArcSymbol) [] seed graph := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨some seedInitArcsStart,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  refine (seedInitMountedTapes (by decide : 10 ≤ 31) 5 (word.map seedInitArcSymbol) [] seed graph _ ?_).trans
    (seedInitUpdate5 [] [] [] seed graph (word.map seedInitArcSymbol))
  intro i
  change ((initList SeedInitArcs word).stk i).map seedInitArcSymbol = _
  simp [initList,SeedInitArcs,steinerUnaryCanonicalArcMachine]
  split <;> rfl

private theorem seedInitArcsHalt (h : ℕ) (seed graph : List SeedInitSymbol) (word : List SteinerArcMaskSymbol) :
    seedInitArcsMounted h seed graph (haltList SeedInitArcs word) =
      seedInitCfg h (some .archiveArcs) (word.map seedInitArcSymbol) [] [] seed graph := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨some .archiveArcs,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  refine (seedInitMountedTapes (by decide : 10 ≤ 31) 0 (word.map seedInitArcSymbol) [] seed graph _ ?_).trans
    (seedInitUpdate0 [] [] [] seed graph (word.map seedInitArcSymbol))
  intro i
  change ((haltList SeedInitArcs word).stk i).map seedInitArcSymbol = _
  simp [haltList,SeedInitArcs,steinerUnaryCanonicalArcMachine]
  split <;> rfl

private theorem seedInitInit (h : ℕ) (word : List SeedInitSymbol) :
    initList (steinerUnaryGraphSeedInitializationMachine h) word = seedInitCfg h (some .graph) [] word [] [] [] := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨some .graph,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryGraphSeedInitializationMachine,seedInitTapes,same]

private theorem seedInitHalt (h : ℕ) (word : List SeedInitSymbol) :
    haltList (steinerUnaryGraphSeedInitializationMachine h) word = seedInitCfg h none word [] [] [] [] := by
  apply congrArg (fun stk : Fin 34 → List SeedInitSymbol =>
    (⟨none,seedInitInitial,stk⟩ : (steinerUnaryGraphSeedInitializationMachine h).Cfg))
  funext i
  by_cases same : i = 0
  · subst i; rfl
  · simp [steinerUnaryGraphSeedInitializationMachine,seedInitTapes,same]

private def seedInitBit (b : Bool) : SeedInitSymbol := steinerGraphSeedWordSymbol (some b)

private theorem seedInitInputShape {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerUnaryGraphSeedStart rows tape = seedInitGraph rows++seedInitGraphDivider::tape.map seedInitBit := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.map_append,List.map_cons,
    List.map_map,Function.comp_def,seedInitGraph]
  rfl

private theorem seedInitGraphSeparate {n : ℕ} (rows : List (Fin n × Fin n)) :
    seedInitGraphDivider ∉ seedInitGraph rows := by
  simp [seedInitGraph,seedInitGraphDivider,seedInitArcSymbol]

private theorem seedInitArcTime_mono : Monotone steinerUnaryCanonicalArcTime := by
  intro a b le
  rw [← steinerUnaryCanonicalArcPolynomial_eval,← steinerUnaryCanonicalArcPolynomial_eval]
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le i)

private def seedInitPushBound (h : ℕ) : ℕ := steinerFinTM2PushBound (SeedInitSeed h)

/-- Include both native computations and all copies of the original
graph, canonical arc frames, and actual saved seed output. -/
noncomputable def steinerUnaryGraphSeedInitializationTime (h X : ℕ) : ℕ :=
  (1+2*seedInitPushBound h)*steinerUnaryGraphSeedChoicesTime h X+
    steinerUnaryCanonicalArcTime X+6*X+4*X^3+8

/-- The original graph and finite tape yield a native initializer
packet with the exact canonical arc order and original seed result. -/
noncomputable def steinerUnaryGraphSeedInitializationMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    TM2OutputsInTime (steinerUnaryGraphSeedInitializationMachine h) input
      (some (steinerUnaryGraphSeedInitializationAnswer h rows tape))
      (steinerUnaryGraphSeedInitializationTime h input.length) := by
  let graph := seedInitGraph rows
  let rawGraph := encodeSteinerUnaryGraphHopCodes rows
  let X := (encodeSteinerUnaryGraphSeedStart rows tape).length
  let bits := tape.map seedInitBit
  let frame := encodeSteinerUnaryGraphSeedStart rows tape
  let seed := steinerUnaryGraphSeedChoicesAnswer h rows tape
  let arcRows := steinerUnaryCanonicalArcAnswer rows
  let arcs := arcRows.map seedInitArcSymbol
  let T := steinerUnaryGraphSeedChoicesTime h X
  let F := steinerUnaryCanonicalArcTime rawGraph.length
  have read := seedInitReadGraph h graph bits [] [] [] (seedInitGraphSeparate rows)
  rw [List.append_nil] at read
  have reload := seedInitRestoreInput h graph.reverse (seedInitGraphDivider::bits) graph.reverse graph.reverse
  rw [List.reverse_reverse,List.length_reverse,← seedInitInputShape rows tape] at reload
  have seedChild : TM2OutputsInTime (SeedInitSeed h) frame (some seed) T := steinerUnaryGraphSeedChoicesMachine_run h rows tape
  have sample := seedInitLift (h := h) (base := (SeedInitSeed h).step)
    (seedInitSeedMounted h graph.reverse graph.reverse) (fun move => seedInitSeedStep h graph.reverse graph.reverse move)
    (seedInitSeedInit h graph.reverse graph.reverse frame) (seedInitSeedHalt h graph.reverse graph.reverse seed) seedChild
  have ready := seedInitThen (seedInitThen read reload) sample
  have keep := seedInitArchiveSeed h seed [] graph.reverse graph.reverse
  rw [List.append_nil] at keep
  have feed := seedInitFeedArcs h graph.reverse [] seed.reverse graph.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feed
  have arcChild : EvalsToInTime SeedInitArcs.step (initList SeedInitArcs rawGraph)
      (some (haltList SeedInitArcs arcRows)) F := steinerUnaryCanonicalArcMachine_run rows
  have table := seedInitLift (h := h) (base := SeedInitArcs.step)
    (seedInitArcsMounted h seed.reverse graph.reverse) (fun move => seedInitArcsStep h seed.reverse graph.reverse move)
    (seedInitArcsInit h seed.reverse graph.reverse rawGraph) (seedInitArcsHalt h seed.reverse graph.reverse arcRows) arcChild
  have computed := seedInitThen (seedInitThen (seedInitThen ready keep) feed) table
  have keepArcs := seedInitArchiveArcs h arcs [] seed.reverse graph.reverse
  rw [List.append_nil] at keepArcs
  have returnSeed := seedInitRestoreSeed h seed.reverse [] arcs.reverse graph.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at returnSeed
  have returnArcs := seedInitRestoreArcs h arcs.reverse (seedInitSeedDivider::seed) graph.reverse
  rw [List.reverse_reverse,List.length_reverse] at returnArcs
  have finish := seedInitRestoreGraph h graph.reverse (seedInitGraphDivider::(arcs++seedInitSeedDivider::seed))
  rw [List.reverse_reverse,List.length_reverse] at finish
  have complete := seedInitThen (seedInitThen (seedInitThen (seedInitThen computed keepArcs) returnSeed) returnArcs) finish
  change EvalsToInTime (steinerUnaryGraphSeedInitializationMachine h).step
    (initList (steinerUnaryGraphSeedInitializationMachine h) (encodeSteinerUnaryGraphSeedStart rows tape))
    (some (haltList (steinerUnaryGraphSeedInitializationMachine h) (steinerUnaryGraphSeedInitializationAnswer h rows tape)))
    (steinerUnaryGraphSeedInitializationTime h X)
  rw [seedInitInit,seedInitHalt,seedInitInputShape]
  refine ⟨complete.toEvalsTo,complete.steps_le_m.trans ?_⟩
  have seedSize := steinerFinTM2OutputLength_le (SeedInitSeed h) seedChild
  change seed.length ≤ X+seedInitPushBound h*T at seedSize
  have arcSize := steinerUnaryCanonicalArcAnswer_length_le rows
  have arcLength : arcs.length = arcRows.length := List.length_map seedInitArcSymbol
  have inputSize : X = graph.length+tape.length+1 := by
    change (encodeSteinerUnaryGraphSeedStart rows tape).length = _
    rw [seedInitInputShape]
    simp only [List.length_append,List.length_cons,List.length_map]
    change graph.length+(tape.length+1) = _
    omega
  have graphSize : rawGraph.length = graph.length := by simp [rawGraph,graph,seedInitGraph]
  have vertexBound : n ≤ rawGraph.length := by
    simp only [rawGraph,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame_length]
    omega
  have timeBound : F ≤ steinerUnaryCanonicalArcTime X := seedInitArcTime_mono (by omega)
  have cube := Nat.pow_le_pow_left (show n ≤ X by omega) 3
  change _ ≤ (1+2*seedInitPushBound h)*T+steinerUnaryCanonicalArcTime X+6*X+4*X^3+8
  calc
    _ ≤ T+steinerUnaryCanonicalArcTime X+4*X+2*(X+seedInitPushBound h*T)+4*X^3+8 := by
      change graph.length+1+(graph.length+1)+T+(seed.length+1)+(graph.length+1)+F+
        (arcs.length+1)+(seed.length+1)+(arcs.length+1)+(graph.length+1) ≤ _
      change arcRows.length ≤ 2*n^3 at arcSize
      omega
    _ = _ := by ring

/-- At fixed height, one constant bounds output growth per seed-machine
transition. The composed time remains polynomial in the original frame. -/
noncomputable def steinerUnaryGraphSeedInitializationPolynomial (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  Polynomial.C (1+2*seedInitPushBound h)*steinerUnaryGraphSeedChoicesPolynomial h+
    steinerUnaryCanonicalArcPolynomial+Polynomial.C 6*X+Polynomial.C 4*X^3+Polynomial.C 8

theorem steinerUnaryGraphSeedInitializationPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedInitializationPolynomial h).eval X = steinerUnaryGraphSeedInitializationTime h X := by
  simp only [steinerUnaryGraphSeedInitializationPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,steinerUnaryGraphSeedChoicesPolynomial_eval,steinerUnaryCanonicalArcPolynomial_eval,
    steinerUnaryGraphSeedInitializationTime]

/-- The joint initializer is a native polynomial-time computation from
the complete original graph and finite tape at each fixed height. -/
noncomputable def steinerUnaryGraphSeedInitializationMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedStart input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedInitializationAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedInitializationMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphSeedInitializationPolynomial h
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphSeedInitializationPolynomial_eval] using
      steinerUnaryGraphSeedInitializationMachine_run h input.2.1 input.2.2

end OnlineReachabilityPreservers
