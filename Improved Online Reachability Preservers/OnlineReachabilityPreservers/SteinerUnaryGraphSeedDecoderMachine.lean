import OnlineReachabilityPreservers.SteinerSeedCountsDecoderMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedBudgetMachine

/-! Compute the graph's decoder dimensions and decode a supplied finite tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphDecoderGraph (h : ℕ) := steinerUnaryGraphDimensionsMachine h
private abbrev GraphDecoderCounts (h : ℕ) := steinerUnaryDecoderCountsMachine h
private abbrev GraphDecoderSeed := steinerSeedCountsDecoderMachine
private abbrev GraphDecoderGraphLabel := (GraphDecoderGraph 0).Λ
private abbrev GraphDecoderGraphRegister := (GraphDecoderGraph 0).σ
private abbrev GraphDecoderCountLabel := (GraphDecoderCounts 0).Λ
private abbrev GraphDecoderCountRegister := (GraphDecoderCounts 0).σ
private abbrev GraphDecoderSymbol := SteinerPreparedSeedSymbol

private instance : Fintype GraphDecoderGraphLabel := (GraphDecoderGraph 0).ΛFin
private instance : Fintype GraphDecoderGraphRegister := (GraphDecoderGraph 0).σFin
private instance : Fintype GraphDecoderCountLabel := (GraphDecoderCounts 0).ΛFin
private instance : Fintype GraphDecoderCountRegister := (GraphDecoderCounts 0).σFin
private instance : Fintype GraphDecoderSeed.Λ := GraphDecoderSeed.ΛFin
private instance : Fintype GraphDecoderSeed.σ := GraphDecoderSeed.σFin

private inductive GraphDecoderLabel where
  | archiveGraph | archiveTape | restoreGraph | graph (label : GraphDecoderGraphLabel)
  | counts (label : GraphDecoderCountLabel) | archiveCounts | restoreTape | restoreCounts
  | decode (label : GraphDecoderSeed.Λ)
  deriving Fintype

private abbrev GraphDecoderRegister :=
  Option GraphDecoderSymbol × GraphDecoderGraphRegister × GraphDecoderCountRegister × GraphDecoderSeed.σ
private abbrev GraphDecoderCode := StackMachineTag.Program (Fin 28) GraphDecoderSymbol GraphDecoderLabel GraphDecoderRegister

private def graphDecoderDivider : GraphDecoderSymbol := Sum.inl false
private def graphDecoderBit (b : Bool) : GraphDecoderSymbol := Sum.inr (Sum.inr (some b))
private def graphDecoderInitial : GraphDecoderRegister :=
  (none,(GraphDecoderGraph 0).initialState,(GraphDecoderCounts 0).initialState,GraphDecoderSeed.initialState)
private def graphDecoderNext (label : GraphDecoderLabel) : GraphDecoderCode :=
  load (fun _ => graphDecoderInitial) (goto fun _ => label)
private def graphDecoderPop (slot : Fin 28) (rest : GraphDecoderCode) : GraphDecoderCode :=
  pop slot (fun _ seen => (seen,(GraphDecoderGraph 0).initialState,(GraphDecoderCounts 0).initialState,GraphDecoderSeed.initialState)) rest
private def graphDecoderKeep (slot : Fin 28) (rest : GraphDecoderCode) : GraphDecoderCode :=
  push slot (fun r => r.1.getD graphDecoderDivider) rest
private def graphDecoderCopy (src dst : Fin 28) (again done : GraphDecoderLabel) : GraphDecoderCode :=
  graphDecoderPop src <| branch (fun r => r.1.isSome) (graphDecoderKeep dst (graphDecoderNext again)) (graphDecoderNext done)

private def graphDecoderSlots (k : ℕ) (fits : k ≤ 28) : Fin k ↪ Fin 28 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 28 → ℕ) eq)
private abbrev graphDecoderGraphSlots := graphDecoderSlots 26 (by decide)
private abbrev graphDecoderCountSlots := graphDecoderSlots 22 (by decide)
private abbrev graphDecoderSeedSlots := graphDecoderSlots 12 (by decide)

private def graphDecoderRead : GraphDecoderSymbol → Option SteinerSeedWordsSymbol
  | Sum.inr s => some s
  | Sum.inl _ => none

private def graphDecoderReadCount : GraphDecoderSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr b) => some b
  | _ => none

private def graphDecoderGraphTag :
    StackMachineTag SteinerSeedWordsSymbol GraphDecoderSymbol GraphDecoderGraphLabel GraphDecoderLabel GraphDecoderGraphRegister GraphDecoderRegister where
  writeSymbol := Sum.inr
  readSymbol := graphDecoderRead
  writeRegister r := (none,r,(GraphDecoderCounts 0).initialState,GraphDecoderSeed.initialState)
  readRegister r := r.2.1
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphDecoderCountTag :
    StackMachineTag (Option Bool) GraphDecoderSymbol GraphDecoderCountLabel GraphDecoderLabel GraphDecoderCountRegister GraphDecoderRegister where
  writeSymbol b := Sum.inr (Sum.inr b)
  readSymbol := graphDecoderReadCount
  writeRegister r := (none,(GraphDecoderGraph 0).initialState,r,GraphDecoderSeed.initialState)
  readRegister r := r.2.2.1
  writeLabel := .counts
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphDecoderSeedTag :
    StackMachineTag GraphDecoderSymbol GraphDecoderSymbol GraphDecoderSeed.Λ GraphDecoderLabel GraphDecoderSeed.σ GraphDecoderRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(GraphDecoderGraph 0).initialState,(GraphDecoderCounts 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphDecoderGraphStart : GraphDecoderLabel := .graph (GraphDecoderGraph 0).main
private def graphDecoderCountStart : GraphDecoderLabel := .counts (GraphDecoderCounts 0).main
private def graphDecoderSeedStart : GraphDecoderLabel := .decode GraphDecoderSeed.main

private def graphDecoderGraphCode (h : ℕ) : GraphDecoderLabel →
    StackMachineTag.Program (Fin 26) GraphDecoderSymbol GraphDecoderLabel GraphDecoderRegister
  | .graph label => graphDecoderGraphTag.returningStatement graphDecoderCountStart ((GraphDecoderGraph h).m label)
  | _ => halt

private def graphDecoderCountCode (h : ℕ) : GraphDecoderLabel →
    StackMachineTag.Program (Fin 22) GraphDecoderSymbol GraphDecoderLabel GraphDecoderRegister
  | .counts label => graphDecoderCountTag.returningStatement .archiveCounts ((GraphDecoderCounts h).m label)
  | _ => halt

private def graphDecoderSeedCode : GraphDecoderLabel →
    StackMachineTag.Program (Fin 12) GraphDecoderSymbol GraphDecoderLabel GraphDecoderRegister
  | .decode label => graphDecoderSeedTag.statement (GraphDecoderSeed.m label)
  | _ => halt

private def graphDecoderProgram (h : ℕ) : GraphDecoderLabel → GraphDecoderCode
  | .archiveGraph => graphDecoderPop 5 <| branch (fun r => r.1.isSome && decide (r.1 ≠ some graphDecoderDivider))
      (graphDecoderKeep 26 (graphDecoderNext .archiveGraph)) (graphDecoderNext .archiveTape)
  | .archiveTape => graphDecoderCopy 5 27 .archiveTape .restoreGraph
  | .restoreGraph => graphDecoderCopy 26 5 .restoreGraph graphDecoderGraphStart
  | .graph label => StackIndexEmbedding.statement graphDecoderGraphSlots (graphDecoderGraphCode h (.graph label))
  | .counts label => StackIndexEmbedding.statement graphDecoderCountSlots (graphDecoderCountCode h (.counts label))
  | .archiveCounts => graphDecoderCopy 0 26 .archiveCounts .restoreTape
  | .restoreTape => graphDecoderCopy 27 0 .restoreTape .restoreCounts
  | .restoreCounts => graphDecoderCopy 26 0 .restoreCounts graphDecoderSeedStart
  | .decode label => StackIndexEmbedding.statement graphDecoderSeedSlots (graphDecoderSeedCode (.decode label))

/-- From framed unary graph rows and a tape, compute every decoder field
and run the exact early, hub and arc seed reads. -/
abbrev steinerUnaryGraphSeedDecoderMachine (h : ℕ) : FinTM2 where
  K := Fin 28
  k₀ := 5
  k₁ := 0
  Γ _ := GraphDecoderSymbol
  Λ := GraphDecoderLabel
  main := .archiveGraph
  σ := GraphDecoderRegister
  initialState := graphDecoderInitial
  m := graphDecoderProgram h

/-- An outer separator joins the graph payload and the finite bit tape. -/
def encodeSteinerUnaryGraphSeedDecoder {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) : List GraphDecoderSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map Sum.inr++graphDecoderDivider::bits.map graphDecoderBit

/-- The exact vertex count, distinct arc count and proposal width. -/
def steinerUnaryGraphDecoderDimensions (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) : ℕ × ℕ × ℕ :=
  (n,rows.toFinset.card,(forestScale rows.toFinset h).log2+1)

/-- The graph-dependent source output on the supplied finite tape. -/
def steinerUnaryGraphSeedDecoderAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    List GraphDecoderSymbol :=
  steinerSeedCountsDecoderAnswer (steinerUnaryDimensionSeedBudgetCounts h (steinerUnaryGraphDecoderDimensions h rows),bits)

private def graphDecoderTapes (word live graph bits : List GraphDecoderSymbol) (i : Fin 28) : List GraphDecoderSymbol :=
  if i = 0 then word else if i = 5 then live else if i = 26 then graph else if i = 27 then bits else []

private def graphDecoderCfg (h : ℕ) (label : Option GraphDecoderLabel) (word live graph bits : List GraphDecoderSymbol) :
    (steinerUnaryGraphSeedDecoderMachine h).Cfg :=
  ⟨label,graphDecoderInitial,graphDecoderTapes word live graph bits⟩

private abbrev GraphDecoderRun {h : ℕ} (a b : (steinerUnaryGraphSeedDecoderMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedDecoderMachine h).step a (some b) time

private def graphDecoderOne {h : ℕ} {a b : (steinerUnaryGraphSeedDecoderMachine h).Cfg}
    (move : (steinerUnaryGraphSeedDecoderMachine h).step a = some b) : GraphDecoderRun (h := h) a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def graphDecoderThen {h : ℕ} {a b c : (steinerUnaryGraphSeedDecoderMachine h).Cfg} {x y : ℕ}
    (first : GraphDecoderRun (h := h) a b x) (second : GraphDecoderRun (h := h) b c y) :
    GraphDecoderRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem graphDecoderUpdate0 (word live graph bits new : List GraphDecoderSymbol) :
    Function.update (graphDecoderTapes word live graph bits) 0 new = graphDecoderTapes new live graph bits := by
  funext j
  by_cases same : j = 0
  · subst j; simp [graphDecoderTapes]
  · simp [graphDecoderTapes,same]

private theorem graphDecoderUpdate5 (word live graph bits new : List GraphDecoderSymbol) :
    Function.update (graphDecoderTapes word live graph bits) 5 new = graphDecoderTapes word new graph bits := by
  funext j
  by_cases same : j = 5
  · subst j; simp [graphDecoderTapes]
  · simp [graphDecoderTapes,same]

private theorem graphDecoderUpdate26 (word live graph bits new : List GraphDecoderSymbol) :
    Function.update (graphDecoderTapes word live graph bits) 26 new = graphDecoderTapes word live new bits := by
  funext j
  by_cases same : j = 26
  · subst j; simp [graphDecoderTapes]
  · simp [graphDecoderTapes,same]

private theorem graphDecoderUpdate27 (word live graph bits new : List GraphDecoderSymbol) :
    Function.update (graphDecoderTapes word live graph bits) 27 new = graphDecoderTapes word live graph new := by
  funext j
  by_cases same : j = 27
  · subst j; simp [graphDecoderTapes]
  · simp [graphDecoderTapes,same]

private theorem graphDecoderGraphStep (h : ℕ) (symbol : GraphDecoderSymbol) (rest saved : List GraphDecoderSymbol)
    (different : symbol ≠ graphDecoderDivider) :
    (steinerUnaryGraphSeedDecoderMachine h).step (graphDecoderCfg h (some .archiveGraph) [] (symbol::rest) saved []) =
      some (graphDecoderCfg h (some .archiveGraph) [] rest (symbol::saved) []) := by
  have apart : decide (some symbol ≠ some graphDecoderDivider) = true :=
    decide_eq_true_eq.mpr (fun eq => different (Option.some.inj eq))
  simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
    graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate5,graphDecoderUpdate26]
  change some (bif decide (some symbol ≠ some graphDecoderDivider) then _ else _) = _
  rw [apart]
  rfl

private theorem graphDecoderGraphEnd (h : ℕ) (tape saved : List GraphDecoderSymbol) :
    (steinerUnaryGraphSeedDecoderMachine h).step (graphDecoderCfg h (some .archiveGraph) [] (graphDecoderDivider::tape) saved []) =
      some (graphDecoderCfg h (some .archiveTape) [] tape saved []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
    graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate5]
  rfl

private def graphDecoderArchiveGraph (h : ℕ) (graph tape saved : List GraphDecoderSymbol) (proper : graphDecoderDivider ∉ graph) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .archiveGraph) [] (graph++graphDecoderDivider::tape) saved [])
      (graphDecoderCfg h (some .archiveTape) [] tape (graph.reverse++saved) []) (graph.length+1) := by
  induction graph generalizing saved with
  | nil => exact graphDecoderOne (graphDecoderGraphEnd h tape saved)
  | cons symbol rest ih =>
    have props : symbol ≠ graphDecoderDivider ∧ graphDecoderDivider ∉ rest := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using proper
    have first := graphDecoderOne (graphDecoderGraphStep h symbol (rest++graphDecoderDivider::tape) saved props.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_assoc,Nat.add_left_comm] using graphDecoderThen first (ih (symbol::saved) props.2)

private def graphDecoderMove {h : ℕ}
    (entry : List GraphDecoderSymbol → List GraphDecoderSymbol → (steinerUnaryGraphSeedDecoderMachine h).Cfg)
    (exit : List GraphDecoderSymbol → (steinerUnaryGraphSeedDecoderMachine h).Cfg)
    (step : ∀ symbol src dst, (steinerUnaryGraphSeedDecoderMachine h).step (entry (symbol::src) dst) = some (entry src (symbol::dst)))
    (last : ∀ dst, (steinerUnaryGraphSeedDecoderMachine h).step (entry [] dst) = some (exit dst))
    (src dst : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact graphDecoderOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      graphDecoderThen (graphDecoderOne (step symbol src dst)) (ih (symbol::dst))

private def graphDecoderArchiveTape (h : ℕ) (tape graph saved : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .archiveTape) [] tape graph saved)
      (graphDecoderCfg h (some .restoreGraph) [] [] graph (tape.reverse++saved)) (tape.length+1) := by
  refine graphDecoderMove (fun src dst => graphDecoderCfg h (some .archiveTape) [] src graph dst)
    (fun dst => graphDecoderCfg h (some .restoreGraph) [] [] graph dst) ?_ ?_ tape saved
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate5,graphDecoderUpdate27]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate5]
    rfl

private def graphDecoderRestoreGraph (h : ℕ) (graph word tape : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .restoreGraph) [] word graph tape)
      (graphDecoderCfg h (some graphDecoderGraphStart) [] (graph.reverse++word) [] tape) (graph.length+1) := by
  refine graphDecoderMove (fun src dst => graphDecoderCfg h (some .restoreGraph) [] dst src tape)
    (fun dst => graphDecoderCfg h (some graphDecoderGraphStart) [] dst [] tape) ?_ ?_ graph word
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate26,graphDecoderUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate26]
    rfl

private def graphDecoderArchiveCounts (h : ℕ) (word saved tape : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .archiveCounts) word [] saved tape)
      (graphDecoderCfg h (some .restoreTape) [] [] (word.reverse++saved) tape) (word.length+1) := by
  refine graphDecoderMove (fun src dst => graphDecoderCfg h (some .archiveCounts) src [] dst tape)
    (fun dst => graphDecoderCfg h (some .restoreTape) [] [] dst tape) ?_ ?_ word saved
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate0,graphDecoderUpdate26]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate0]
    rfl

private def graphDecoderRestoreTape (h : ℕ) (tape word saved : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .restoreTape) word [] saved tape)
      (graphDecoderCfg h (some .restoreCounts) (tape.reverse++word) [] saved []) (tape.length+1) := by
  refine graphDecoderMove (fun src dst => graphDecoderCfg h (some .restoreTape) dst [] saved src)
    (fun dst => graphDecoderCfg h (some .restoreCounts) dst [] saved []) ?_ ?_ tape word
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate27,graphDecoderUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate27]
    rfl

private def graphDecoderRestoreCounts (h : ℕ) (saved tape : List GraphDecoderSymbol) :
    GraphDecoderRun (h := h) (graphDecoderCfg h (some .restoreCounts) tape [] saved [])
      (graphDecoderCfg h (some graphDecoderSeedStart) (saved.reverse++tape) [] [] []) (saved.length+1) := by
  refine graphDecoderMove (fun src dst => graphDecoderCfg h (some .restoreCounts) dst [] src [])
    (fun dst => graphDecoderCfg h (some graphDecoderSeedStart) dst [] [] []) ?_ ?_ saved tape
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate26,graphDecoderUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedDecoderMachine,graphDecoderCfg,TM2.step,TM2.stepAux,graphDecoderProgram,
      graphDecoderCopy,graphDecoderPop,graphDecoderKeep,graphDecoderNext,graphDecoderUpdate26]
    rfl

private theorem graphDecoderGraphSeparated (graph : List SteinerSeedWordsSymbol) :
    graphDecoderDivider ∉ graph.map Sum.inr := by simp [graphDecoderDivider]

private theorem graphDecoderMountedTapes {k : ℕ} (fit : k ≤ 27) (first : Fin k)
    (word tape : List GraphDecoderSymbol) (active : Fin k → List GraphDecoderSymbol)
    (shape : ∀ i, active i = if i = first then word else []) :
    let slots := graphDecoderSlots k (fit.trans (by decide))
    let passive := graphDecoderTapes [] [] [] tape
    StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word := by
  dsimp only
  let slots := graphDecoderSlots k (fit.trans (by decide))
  let passive := graphDecoderTapes [] [] [] tape
  change StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word
  funext j
  by_cases mounted : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = first
    · subst i; simp
    · have inside : slots i ≠ 27 := by
        intro sameSlot
        have number : i.val = 27 := congrArg Fin.val sameSlot
        omega
      rw [ite_eq_right same,Function.update_of_ne (slots.injective.ne same)]
      simp [passive,graphDecoderTapes,inside]
  · have outside : ∀ i, slots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside first).symm)]

private noncomputable def graphDecoderLift {h : ℕ} {C : Type} {base : C → Option C}
    (mount : C → (steinerUnaryGraphSeedDecoderMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryGraphSeedDecoderMachine h).step (mount a) = some (mount b))
    {a b : C} {entry exit : (steinerUnaryGraphSeedDecoderMachine h).Cfg} {time : ℕ}
    (initial : mount a = entry) (terminal : mount b = exit)
    (run : EvalsToInTime base a (some b) time) : GraphDecoderRun (h := h) entry exit time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def graphDecoderMountGraph (h : ℕ) (tape : List GraphDecoderSymbol) (c : (GraphDecoderGraph h).Cfg) :
    (steinerUnaryGraphSeedDecoderMachine h).Cfg :=
  StackIndexEmbedding.configuration graphDecoderGraphSlots (graphDecoderTapes [] [] [] tape)
    (graphDecoderGraphTag.returningConfiguration graphDecoderCountStart c)

private theorem graphDecoderGraphMove (h : ℕ) (tape : List GraphDecoderSymbol) {a b : (GraphDecoderGraph h).Cfg}
    (move : (GraphDecoderGraph h).step a = some b) :
    (steinerUnaryGraphSeedDecoderMachine h).step (graphDecoderMountGraph h tape a) = some (graphDecoderMountGraph h tape b) := by
  have tagged := graphDecoderGraphTag.step_embedded_return graphDecoderCountStart (base := (GraphDecoderGraph h).m)
    (host := graphDecoderGraphCode h) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on graphDecoderGraphSlots (base := graphDecoderGraphCode h)
    (graphDecoderTapes [] [] [] tape) (graphDecoderGraphTag.returningConfiguration graphDecoderCountStart a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem graphDecoderGraphInit (h : ℕ) (word : List SteinerSeedWordsSymbol) (tape : List GraphDecoderSymbol) :
    graphDecoderMountGraph h tape (initList (GraphDecoderGraph h) word) =
      graphDecoderCfg h (some graphDecoderGraphStart) [] (word.map Sum.inr) [] tape := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some graphDecoderGraphStart,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 26 ≤ 27) 5 (word.map Sum.inr) tape _ ?_).trans
    (graphDecoderUpdate5 [] [] [] tape (word.map Sum.inr))
  intro i
  change ((initList (GraphDecoderGraph h) word).stk i).map Sum.inr = _
  simp [initList,GraphDecoderGraph,steinerUnaryGraphDimensionsMachine]
  split <;> rfl

private theorem graphDecoderGraphHalt (h : ℕ) (word : List SteinerSeedWordsSymbol) (tape : List GraphDecoderSymbol) :
    graphDecoderMountGraph h tape (haltList (GraphDecoderGraph h) word) =
      graphDecoderCfg h (some graphDecoderCountStart) (word.map Sum.inr) [] [] tape := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some graphDecoderCountStart,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 26 ≤ 27) 0 (word.map Sum.inr) tape _ ?_).trans
    (graphDecoderUpdate0 [] [] [] tape (word.map Sum.inr))
  intro i
  change ((haltList (GraphDecoderGraph h) word).stk i).map Sum.inr = _
  simp [haltList,GraphDecoderGraph,steinerUnaryGraphDimensionsMachine]
  split <;> rfl

private def graphDecoderCountSymbol (word : Option Bool) : GraphDecoderSymbol := Sum.inr (Sum.inr word)

private noncomputable def graphDecoderMountCounts (h : ℕ) (tape : List GraphDecoderSymbol) (c : (GraphDecoderCounts h).Cfg) :
    (steinerUnaryGraphSeedDecoderMachine h).Cfg :=
  StackIndexEmbedding.configuration graphDecoderCountSlots (graphDecoderTapes [] [] [] tape)
    (graphDecoderCountTag.returningConfiguration .archiveCounts c)

private theorem graphDecoderCountMove (h : ℕ) (tape : List GraphDecoderSymbol) {a b : (GraphDecoderCounts h).Cfg}
    (move : (GraphDecoderCounts h).step a = some b) :
    (steinerUnaryGraphSeedDecoderMachine h).step (graphDecoderMountCounts h tape a) = some (graphDecoderMountCounts h tape b) := by
  have tagged := graphDecoderCountTag.step_embedded_return .archiveCounts (base := (GraphDecoderCounts h).m)
    (host := graphDecoderCountCode h) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on graphDecoderCountSlots (base := graphDecoderCountCode h)
    (graphDecoderTapes [] [] [] tape) (graphDecoderCountTag.returningConfiguration .archiveCounts a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem graphDecoderCountInit (h : ℕ) (word : List (Option Bool)) (tape : List GraphDecoderSymbol) :
    graphDecoderMountCounts h tape (initList (GraphDecoderCounts h) word) =
      graphDecoderCfg h (some graphDecoderCountStart) (word.map graphDecoderCountSymbol) [] [] tape := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some graphDecoderCountStart,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 22 ≤ 27) 0 (word.map graphDecoderCountSymbol) tape _ ?_).trans
    (graphDecoderUpdate0 [] [] [] tape (word.map graphDecoderCountSymbol))
  intro i
  change ((initList (GraphDecoderCounts h) word).stk i).map graphDecoderCountSymbol = _
  simp [initList,GraphDecoderCounts,steinerUnaryDecoderCountsMachine]
  split <;> rfl

private theorem graphDecoderCountHalt (h : ℕ) (word : List (Option Bool)) (tape : List GraphDecoderSymbol) :
    graphDecoderMountCounts h tape (haltList (GraphDecoderCounts h) word) =
      graphDecoderCfg h (some .archiveCounts) (word.map graphDecoderCountSymbol) [] [] tape := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some .archiveCounts,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 22 ≤ 27) 0 (word.map graphDecoderCountSymbol) tape _ ?_).trans
    (graphDecoderUpdate0 [] [] [] tape (word.map graphDecoderCountSymbol))
  intro i
  change ((haltList (GraphDecoderCounts h) word).stk i).map graphDecoderCountSymbol = _
  simp [haltList,GraphDecoderCounts,steinerUnaryDecoderCountsMachine]
  split <;> rfl

private noncomputable def graphDecoderMountSeed (h : ℕ) (c : GraphDecoderSeed.Cfg) : (steinerUnaryGraphSeedDecoderMachine h).Cfg :=
  StackIndexEmbedding.configuration graphDecoderSeedSlots (graphDecoderTapes [] [] [] []) (graphDecoderSeedTag.configuration c)

private theorem graphDecoderSeedMove (h : ℕ) {a b : GraphDecoderSeed.Cfg}
    (move : GraphDecoderSeed.step a = some b) :
    (steinerUnaryGraphSeedDecoderMachine h).step (graphDecoderMountSeed h a) = some (graphDecoderMountSeed h b) := by
  have tagged := graphDecoderSeedTag.step_embedded (base := GraphDecoderSeed.m) (host := graphDecoderSeedCode) (fun _ => rfl) a
  rw [show TM2.step GraphDecoderSeed.m a = some b from move] at tagged
  change _ = some (graphDecoderSeedTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on graphDecoderSeedSlots (base := graphDecoderSeedCode)
    (graphDecoderTapes [] [] [] []) (graphDecoderSeedTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem graphDecoderSeedInit (h : ℕ) (word : List GraphDecoderSymbol) :
    graphDecoderMountSeed h (initList GraphDecoderSeed word) =
      graphDecoderCfg h (some graphDecoderSeedStart) word [] [] [] := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some graphDecoderSeedStart,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 12 ≤ 27) 0 word [] _ ?_).trans (graphDecoderUpdate0 [] [] [] [] word)
  intro i
  change ((initList GraphDecoderSeed word).stk i).map id = _
  simp [initList,GraphDecoderSeed,steinerSeedCountsDecoderMachine]

private theorem graphDecoderSeedHalt (h : ℕ) (word : List GraphDecoderSymbol) :
    graphDecoderMountSeed h (haltList GraphDecoderSeed word) = graphDecoderCfg h none word [] [] [] := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨none,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  refine (graphDecoderMountedTapes (by decide : 12 ≤ 27) 0 word [] _ ?_).trans (graphDecoderUpdate0 [] [] [] [] word)
  intro i
  change ((haltList GraphDecoderSeed word).stk i).map id = _
  simp [haltList,GraphDecoderSeed,steinerSeedCountsDecoderMachine]

private theorem graphDecoderDimensionsFrame (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryGraphDimensionsAnswer h rows).map (Sum.inr : SteinerSeedWordsSymbol → GraphDecoderSymbol) =
      (encodeSteinerUnaryDimensionSeedBudget (steinerUnaryGraphDecoderDimensions h rows)).map graphDecoderCountSymbol := by
  simp only [steinerUnaryGraphDimensionsAnswer,steinerUnaryGraphDecoderDimensions,List.map_map,Function.comp_def]
  rfl

private theorem graphDecoderCountFrame (h : ℕ) (dimensions : ℕ × ℕ × ℕ) (bits : List Bool) :
    (steinerUnaryDecoderCountsAnswer h dimensions).map graphDecoderCountSymbol ++ bits.map graphDecoderBit =
      encodeSteinerSeedDecoderFrame (steinerUnaryDimensionSeedBudgetCounts h dimensions,bits) := by
  rw [encodeSteinerSeedDecoderFrame_fromCounts]
  rfl

private theorem graphDecoderInit (h : ℕ) (word : List GraphDecoderSymbol) :
    initList (steinerUnaryGraphSeedDecoderMachine h) word = graphDecoderCfg h (some .archiveGraph) [] word [] [] := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨some .archiveGraph,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryGraphSeedDecoderMachine,graphDecoderTapes,same]

private theorem graphDecoderHalt (h : ℕ) (word : List GraphDecoderSymbol) :
    haltList (steinerUnaryGraphSeedDecoderMachine h) word = graphDecoderCfg h none word [] [] [] := by
  apply congrArg (fun stk : Fin 28 → List GraphDecoderSymbol =>
    (⟨none,graphDecoderInitial,stk⟩ : (steinerUnaryGraphSeedDecoderMachine h).Cfg))
  funext i
  by_cases same : i = 0
  · subst i; rfl
  · simp [steinerUnaryGraphSeedDecoderMachine,graphDecoderTapes,same]

private theorem graphDecoderDimensionsBound_mono (h : ℕ) : Monotone (steinerUnaryGraphSeedBudgetFrameBound h) := by
  intro a b le
  change a+a^2+(1+2*a*(a+1)^(h+1))+2 ≤ b+b^2+(1+2*b*(b+1)^(h+1))+2
  gcongr

private theorem graphDecoderFieldsBound_mono (h : ℕ) : Monotone (steinerUnaryDimensionSeedBudgetFrameBound h) := by
  intro a b le
  change a+(16*(h+1)^2*a^3*(2*(a+1)^h+1))+(4*a^2+1)+3 ≤
    b+(16*(h+1)^2*b^3*(2*(b+1)^h+1))+(4*b^2+1)+3
  gcongr

/-- Bound the five-field frame by composing the two graph preparation bounds. -/
def steinerUnaryGraphSeedDecoderCountBound (h X : ℕ) : ℕ :=
  steinerUnaryDimensionSeedBudgetFrameBound h (steinerUnaryGraphSeedBudgetFrameBound h X)

/-- Bound every startup transition in the combined framed graph and tape length. -/
noncomputable def steinerUnaryGraphSeedDecoderTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphDimensionsTime h X+steinerUnaryDecoderCountsTime h (steinerUnaryGraphSeedBudgetFrameBound h X)+
    steinerSeedCountsDecoderTime (steinerUnaryGraphSeedDecoderCountBound h X+X)+
    2*X+2*steinerUnaryGraphSeedDecoderCountBound h X+4

/-- The original graph rows and supplied tape determine all three
seed fields and the exact exhaustion behavior in native polynomial time. -/
noncomputable def steinerUnaryGraphSeedDecoderMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (bits : List Bool) :
    let input := encodeSteinerUnaryGraphSeedDecoder rows bits
    TM2OutputsInTime (steinerUnaryGraphSeedDecoderMachine h) input (some (steinerUnaryGraphSeedDecoderAnswer h rows bits))
      (steinerUnaryGraphSeedDecoderTime h input.length) := by
  let graph := encodeSteinerUnaryGraphHopCodes rows
  let rawGraph := graph.map (Sum.inr : SteinerSeedWordsSymbol → GraphDecoderSymbol)
  let rawBits := bits.map graphDecoderBit
  let X := (encodeSteinerUnaryGraphSeedDecoder rows bits).length
  let dimensions := steinerUnaryGraphDecoderDimensions h rows
  let dimWord := encodeSteinerUnaryDimensionSeedBudget dimensions
  let graphOut := steinerUnaryGraphDimensionsAnswer h rows
  let counts := steinerUnaryDecoderCountsAnswer h dimensions
  let rawCounts := counts.map graphDecoderCountSymbol
  let request := (steinerUnaryDimensionSeedBudgetCounts h dimensions,bits)
  let countInput := encodeSteinerSeedDecoderFrame request
  have archive := graphDecoderArchiveGraph h rawGraph rawBits [] (graphDecoderGraphSeparated graph)
  rw [List.append_nil] at archive
  have save := graphDecoderArchiveTape h rawBits rawGraph.reverse []
  rw [List.append_nil] at save
  have restore := graphDecoderRestoreGraph h rawGraph.reverse [] rawBits.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  have graphChild : EvalsToInTime (GraphDecoderGraph h).step (initList (GraphDecoderGraph h) graph)
      (some (haltList (GraphDecoderGraph h) graphOut)) (steinerUnaryGraphDimensionsTime h graph.length) :=
    steinerUnaryGraphDimensionsMachine_run h rows
  have measure := graphDecoderLift (h := h) (base := (GraphDecoderGraph h).step) (graphDecoderMountGraph h rawBits.reverse)
    (fun move => graphDecoderGraphMove h rawBits.reverse move) (graphDecoderGraphInit h graph rawBits.reverse)
    (graphDecoderGraphHalt h graphOut rawBits.reverse) graphChild
  rw [show graphOut.map (Sum.inr : SteinerSeedWordsSymbol → GraphDecoderSymbol) = dimWord.map graphDecoderCountSymbol from
    graphDecoderDimensionsFrame h rows] at measure
  have countChild : EvalsToInTime (GraphDecoderCounts h).step (initList (GraphDecoderCounts h) dimWord)
      (some (haltList (GraphDecoderCounts h) counts)) (steinerUnaryDecoderCountsTime h dimWord.length) :=
    steinerUnaryDecoderCountsMachine_run h dimensions
  have compute := graphDecoderLift (h := h) (base := (GraphDecoderCounts h).step) (graphDecoderMountCounts h rawBits.reverse)
    (fun move => graphDecoderCountMove h rawBits.reverse move) (graphDecoderCountInit h dimWord rawBits.reverse)
    (graphDecoderCountHalt h counts rawBits.reverse) countChild
  have saveCounts := graphDecoderArchiveCounts h rawCounts [] rawBits.reverse
  rw [List.append_nil] at saveCounts
  have feedTape := graphDecoderRestoreTape h rawBits.reverse [] rawCounts.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedTape
  have feedCounts := graphDecoderRestoreCounts h rawCounts.reverse rawBits
  rw [List.reverse_reverse,List.length_reverse,show rawCounts++rawBits = countInput from graphDecoderCountFrame h dimensions bits] at feedCounts
  have seedChild : EvalsToInTime GraphDecoderSeed.step (initList GraphDecoderSeed countInput)
      (some (haltList GraphDecoderSeed (steinerSeedCountsDecoderAnswer request))) (steinerSeedCountsDecoderTime countInput.length) :=
    steinerSeedCountsDecoderMachine_run request
  have decode := graphDecoderLift (h := h) (base := GraphDecoderSeed.step) (graphDecoderMountSeed h) (fun move => graphDecoderSeedMove h move)
    (graphDecoderSeedInit h countInput) (graphDecoderSeedHalt h (steinerSeedCountsDecoderAnswer request)) seedChild
  have setup := graphDecoderThen (graphDecoderThen archive save) restore
  have sizes := graphDecoderThen measure compute
  have prep := graphDecoderThen (graphDecoderThen saveCounts feedTape) feedCounts
  have run := graphDecoderThen (graphDecoderThen (graphDecoderThen setup sizes) prep) decode
  have graphLen : rawGraph.length = graph.length := List.length_map Sum.inr
  have tapeLen : rawBits.length = bits.length := List.length_map graphDecoderBit
  have countLen : rawCounts.length = counts.length := List.length_map graphDecoderCountSymbol
  have inputLen : X = graph.length+bits.length+1 := by
    simp only [X,encodeSteinerUnaryGraphSeedDecoder,graph,List.length_append,List.length_cons,List.length_map]
    omega
  have graphFits : graph.length ≤ X := by omega
  have dimFits : dimWord.length ≤ steinerUnaryGraphSeedBudgetFrameBound h X := by
    have length : graphOut.length = dimWord.length := by
      have same := congrArg List.length (graphDecoderDimensionsFrame h rows)
      simpa only [graphOut,dimWord,dimensions,List.length_map] using same
    rw [← length]
    exact (steinerUnaryGraphDimensionsAnswer_length_le h rows).trans (graphDecoderDimensionsBound_mono h graphFits)
  have countFits : counts.length ≤ steinerUnaryGraphSeedDecoderCountBound h X :=
    (steinerUnaryDecoderCountsAnswer_length_le h dimensions).trans (graphDecoderFieldsBound_mono h dimFits)
  have seedFits : countInput.length ≤ steinerUnaryGraphSeedDecoderCountBound h X+X := by
    have actualSize : countInput.length = counts.length+bits.length := by
      change (encodeSteinerSeedDecoderFrame (steinerUnaryDimensionSeedBudgetCounts h dimensions,bits)).length = _
      rw [← graphDecoderCountFrame]
      simp only [counts,List.length_append,List.length_map]
    omega
  have graphTime := steinerUnaryGraphDimensionsTime_mono h graphFits
  have countTime := steinerUnaryDecoderCountsTime_mono h dimFits
  have seedTime := steinerSeedCountsDecoderTime_mono seedFits
  change GraphDecoderRun (h := h) (initList (steinerUnaryGraphSeedDecoderMachine h) (rawGraph++graphDecoderDivider::rawBits))
    (haltList (steinerUnaryGraphSeedDecoderMachine h) (steinerSeedCountsDecoderAnswer request)) (steinerUnaryGraphSeedDecoderTime h X)
  rw [graphDecoderInit,graphDecoderHalt]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change rawGraph.length+1+(rawBits.length+1)+(rawGraph.length+1)+
    (steinerUnaryGraphDimensionsTime h graph.length+steinerUnaryDecoderCountsTime h dimWord.length)+
    (rawCounts.length+1+(rawBits.length+1)+(rawCounts.length+1))+steinerSeedCountsDecoderTime countInput.length ≤ _
  rw [graphLen,tapeLen,countLen]
  unfold steinerUnaryGraphSeedDecoderTime
  omega

private noncomputable def graphDecoderDimensionPolynomial (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let width := Polynomial.C 1+Polynomial.C 2*X*(X+Polynomial.C 1)^(h+1)
  X+X^2+width+Polynomial.C 2

private noncomputable def graphDecoderCountPolynomial (h : ℕ) : Polynomial ℕ :=
  let X := graphDecoderDimensionPolynomial h
  let early := Polynomial.C (16*(h+1)^2)*X^3*(Polynomial.C 2*(X+Polynomial.C 1)^h+Polynomial.C 1)
  let hub := Polynomial.C 4*X^2+Polynomial.C 1
  X+early+hub+Polynomial.C 3

private theorem graphDecoderDimensionPolynomial_eval (h X : ℕ) :
    (graphDecoderDimensionPolynomial h).eval X = steinerUnaryGraphSeedBudgetFrameBound h X := by
  simp only [graphDecoderDimensionPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  rfl

private theorem graphDecoderCountPolynomial_eval (h X : ℕ) :
    (graphDecoderCountPolynomial h).eval X = steinerUnaryGraphSeedDecoderCountBound h X := by
  simp only [graphDecoderCountPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,graphDecoderDimensionPolynomial_eval,steinerUnaryGraphSeedDecoderCountBound]
  rfl

/-- At fixed height, parsing graph rows, computing the exact dimensions,
and decoding all three fields have a native transition polynomial. -/
noncomputable def steinerUnaryGraphSeedDecoderMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedDecoder input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedDecoderAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedDecoderMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let D := graphDecoderDimensionPolynomial h
    let C := graphDecoderCountPolynomial h
    (steinerUnaryGraphDimensionsMachine_polytime h).time+(steinerUnaryDecoderCountsMachine_polytime h).time.comp D+
      steinerSeedCountsDecoderMachine_polytime.time.comp (C+X)+Polynomial.C 2*X+Polynomial.C 2*C+Polynomial.C 4
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_comp,steinerUnaryGraphDimensionsTime_eval,steinerUnaryDecoderCountsTime_eval,steinerSeedCountsDecoderTime_eval,
      graphDecoderDimensionPolynomial_eval,graphDecoderCountPolynomial_eval,steinerUnaryGraphSeedDecoderTime] using
      steinerUnaryGraphSeedDecoderMachine_run h request.2.1 request.2.2

/-- The graph machine returns the exact original decoder's fields on
the arc set specified by the rows and the same tape. -/
theorem steinerUnaryGraphSeedDecoderAnswer_source (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate rows.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate rows.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : rows.toFinset ≃ Fin rows.toFinset.card) (bits : List Bool) :
    steinerUnaryGraphSeedDecoderAnswer h rows bits =
      ((decodeCompleteSteinerSeed rows.toFinset h coordinates vertices arcs bits).map
        (fun value => encodeSteinerPreparedSeedFields (completeSteinerSeedFieldLists rows.toFinset h coordinates vertices arcs value))).getD [] :=
  steinerSeedCountsDecoderAnswer_source rows.toFinset h coordinates vertices arcs bits

/-- Evaluate the graph decoder's native polynomial. -/
theorem steinerUnaryGraphSeedDecoderTime_eval (h X : ℕ) :
    (steinerUnaryGraphSeedDecoderMachine_polytime h).time.eval X = steinerUnaryGraphSeedDecoderTime h X := by
  simp only [steinerUnaryGraphSeedDecoderMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_comp,steinerUnaryGraphDimensionsTime_eval,steinerUnaryDecoderCountsTime_eval,steinerSeedCountsDecoderTime_eval,
    graphDecoderDimensionPolynomial_eval,graphDecoderCountPolynomial_eval,steinerUnaryGraphSeedDecoderTime]

/-- A larger input length bounds the same graph and tape computation. -/
theorem steinerUnaryGraphSeedDecoderTime_mono (h : ℕ) : Monotone (steinerUnaryGraphSeedDecoderTime h) := by
  intro a b le
  change steinerUnaryGraphSeedDecoderTime h a ≤ steinerUnaryGraphSeedDecoderTime h b
  rw [← steinerUnaryGraphSeedDecoderTime_eval,← steinerUnaryGraphSeedDecoderTime_eval]
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le i)


/-- The graph-dependent decoder output is polynomially bounded by its
five-field preparation and the supplied finite tape. -/
theorem steinerUnaryGraphSeedDecoderAnswer_length_le (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (bits : List Bool) :
    (steinerUnaryGraphSeedDecoderAnswer h rows bits).length ≤
      4*(steinerUnaryGraphSeedDecoderCountBound h (encodeSteinerUnaryGraphHopCodes rows).length+bits.length) := by
  let dimensions := steinerUnaryGraphDecoderDimensions h rows
  let counts := steinerUnaryDimensionSeedBudgetCounts h dimensions
  let X := (encodeSteinerUnaryGraphHopCodes rows).length
  have dimLength : (encodeSteinerUnaryDimensionSeedBudget dimensions).length ≤ steinerUnaryGraphSeedBudgetFrameBound h X := by
    have same := congrArg List.length (graphDecoderDimensionsFrame h rows)
    simp only [List.length_map] at same
    change (steinerUnaryGraphDimensionsAnswer h rows).length = (encodeSteinerUnaryDimensionSeedBudget dimensions).length at same
    rw [← same]
    exact steinerUnaryGraphDimensionsAnswer_length_le h rows
  have countLength : (steinerUnaryDecoderCountsAnswer h dimensions).length ≤ steinerUnaryGraphSeedDecoderCountBound h X :=
    (steinerUnaryDecoderCountsAnswer_length_le h dimensions).trans (graphDecoderFieldsBound_mono h dimLength)
  have inputLength : (encodeSteinerSeedDecoderFrame (counts,bits)).length ≤
      steinerUnaryGraphSeedDecoderCountBound h X+bits.length := by
    change (encodeSteinerSeedDecoderFrame (steinerUnaryDimensionSeedBudgetCounts h dimensions,bits)).length ≤ _
    rw [encodeSteinerSeedDecoderFrame_fromCounts]
    simp only [List.length_append,List.length_map]
    omega
  let frame := steinerSeedDecoderInputOfCounts counts bits
  have output := (steinerPreparedSeedDecoderAnswer_length_le frame).trans
    (Nat.mul_le_mul_left 2 ((steinerSeedDecoderFrame_length_le counts bits).trans (Nat.mul_le_mul_left 2 inputLength)))
  change (steinerPreparedSeedDecoderAnswer frame).length ≤ 4*(steinerUnaryGraphSeedDecoderCountBound h X+bits.length)
  simpa only [← Nat.mul_assoc] using output

/-- Charge the decoder on one exactly budgeted fair word to the original
graph size, including all the symbols in the saved seed. -/
noncomputable def steinerUnaryGraphFixedSeedDecoderTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphSeedDecoderTime h (X+1+steinerUnaryGraphSeedBudgetValueBound h X)

/-- On a tape of exactly the graph's fair-bit budget, success and exhaustion
both take a fixed-height polynomial in the original graph length. -/
noncomputable def steinerUnaryGraphSeedDecoderMachine_fixedBudget (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool) :
    let tape := List.ofFn bits
    TM2OutputsInTime (steinerUnaryGraphSeedDecoderMachine h) (encodeSteinerUnaryGraphSeedDecoder rows tape)
      (some (steinerUnaryGraphSeedDecoderAnswer h rows tape))
      (steinerUnaryGraphFixedSeedDecoderTime h (encodeSteinerUnaryGraphHopCodes rows).length) := by
  let tape := List.ofFn bits
  let X := (encodeSteinerUnaryGraphHopCodes rows).length
  have budget := steinerUnaryGraphSeedBudgetValue_le h rows
  have length : (encodeSteinerUnaryGraphSeedDecoder rows tape).length ≤ X+1+steinerUnaryGraphSeedBudgetValueBound h X := by
    simp only [encodeSteinerUnaryGraphSeedDecoder,List.length_append,List.length_map,List.length_cons,tape,List.length_ofFn]
    change steinerBitBudget rows.toFinset h ≤ steinerUnaryGraphSeedBudgetValueBound h X at budget
    change X+(steinerBitBudget rows.toFinset h+1) ≤ _
    omega
  have run := steinerUnaryGraphSeedDecoderMachine_run h rows tape
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (steinerUnaryGraphSeedDecoderTime_mono h length)⟩

/-- The graph-length polynomial for the exact-budget word decoder. -/
noncomputable def steinerUnaryGraphFixedSeedDecoderPolynomial (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryGraphSeedDecoderMachine_polytime h).time.comp
    (Polynomial.X+Polynomial.C 1+steinerUnaryGraphSeedBudgetValuePolynomial h)

/-- Evaluation gives the explicit bound including the exact-budget frame. -/
theorem steinerUnaryGraphFixedSeedDecoderPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphFixedSeedDecoderPolynomial h).eval X = steinerUnaryGraphFixedSeedDecoderTime h X := by
  simp only [steinerUnaryGraphFixedSeedDecoderPolynomial,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,steinerUnaryGraphSeedBudgetValuePolynomial_eval,steinerUnaryGraphSeedDecoderTime_eval,
    steinerUnaryGraphFixedSeedDecoderTime]

/-- On the saved fair word, the machine's output agrees with the exact
metered decoder from cursor zero, preserving the success suffix. -/
theorem steinerUnaryGraphSeedDecoderAnswer_fixedBudget_cursor (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (coordinates : EarlySeedCoordinate rows.toFinset h ≃ Fin (Fintype.card (EarlySeedCoordinate rows.toFinset h)))
    (vertices : Fin n ≃ Fin (Fintype.card (Fin n))) (arcs : rows.toFinset ≃ Fin rows.toFinset.card)
    (bits : Fin (steinerBitBudget rows.toFinset h) → Bool)
    (sizes : SteinerSeedDecoderSizes rows.toFinset h ((forestScale rows.toFinset h).log2+1)) :
    let width := (forestScale rows.toFinset h).log2+1
    let cursor : BitCursor (steinerBitBudget rows.toFinset h) := ⟨0,Nat.zero_le _⟩
    let out := decodeCompleteSteinerSeedCursorWithWork rows.toFinset h width rfl sizes coordinates vertices arcs bits cursor
    steinerUnaryGraphSeedDecoderAnswer h rows (List.ofFn bits) =
      (out.1.1.map (fun (seed,rejections) => encodeSteinerPreparedSeedFields
        (completeSteinerSeedFieldLists rows.toFinset h coordinates vertices arcs (seed,rejections,cursorSuffix bits out.1.2)))).getD [] := by
  dsimp only
  let width := (forestScale rows.toFinset h).log2+1
  let cursor : BitCursor (steinerBitBudget rows.toFinset h) := ⟨0,Nat.zero_le _⟩
  have fields := decodeCompleteSteinerSeedCursorWithWork_fieldLists rows.toFinset h width rfl sizes coordinates vertices arcs bits cursor
  have tape : cursorSuffix bits cursor = List.ofFn bits := by simp [cursorSuffix,cursor]
  rw [tape] at fields
  rw [steinerUnaryGraphSeedDecoderAnswer_source h rows coordinates vertices arcs (List.ofFn bits)]
  have original := decodeCompleteSteinerSeed_fieldLists rows.toFinset h coordinates vertices arcs (List.ofFn bits)
  have same := original.trans fields.symm
  have encoded := congrArg (fun values : Option (SteinerSeedFieldLists width (Fintype.card (Fin n)) rows.toFinset.card) =>
    (values.map encodeSteinerPreparedSeedFields).getD []) same
  simpa only [Option.map_map,Function.comp_def] using encoded

/-- The five-count preparation bound is monotone in the original frame length. -/
theorem steinerUnaryGraphSeedDecoderCountBound_mono (h : ℕ) :
    Monotone (steinerUnaryGraphSeedDecoderCountBound h) :=
  (graphDecoderFieldsBound_mono h).comp (graphDecoderDimensionsBound_mono h)

/-- Polynomial for the length of the combined graph count preparation. -/
noncomputable def steinerUnaryGraphSeedDecoderCountPolynomial (h : ℕ) : Polynomial ℕ :=
  graphDecoderCountPolynomial h

/-- Evaluation gives the bound on the unary five-count frame. -/
theorem steinerUnaryGraphSeedDecoderCountPolynomial_eval (h X : ℕ) :
    (steinerUnaryGraphSeedDecoderCountPolynomial h).eval X = steinerUnaryGraphSeedDecoderCountBound h X :=
  graphDecoderCountPolynomial_eval h X

end OnlineReachabilityPreservers
