import OnlineReachabilityPreservers.SteinerUnaryGraphSeedBudgetMachine
import OnlineReachabilityPreservers.SteinerSeedTapeMachine

/-! A finite seed reader whose requested size is computed from the original graph rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphTapeBudget (h : ℕ) := steinerUnaryGraphSeedBudgetMachine h
private abbrev GraphTapeSample := steinerSeedTapeMachine
private abbrev GraphTapeBudgetLabel := (GraphTapeBudget 0).Λ
private abbrev GraphTapeBudgetRegister := (GraphTapeBudget 0).σ
private abbrev GraphTapeSymbol := SteinerUnaryCappedRowsSymbol

private instance : Fintype GraphTapeBudgetLabel := (GraphTapeBudget 0).ΛFin
private instance : Fintype GraphTapeBudgetRegister := (GraphTapeBudget 0).σFin

private inductive GraphTapeLabel where
  | graph | tape | feedGraph | budget (label : GraphTapeBudgetLabel)
  | feedBits | marks | sample (label : Fin 4)
  deriving Fintype

private abbrev GraphTapeRegister := Option GraphTapeSymbol × GraphTapeBudgetRegister × Option (Option Bool)
private abbrev GraphTapeCode := StackMachineTag.Program (Fin 28) GraphTapeSymbol GraphTapeLabel GraphTapeRegister

private def graphTapeSeparator : GraphTapeSymbol := Sum.inl false
private def graphTapeMarker : GraphTapeSymbol := Sum.inr none
private def graphTapeBit (bit : Bool) : GraphTapeSymbol := Sum.inr (some bit)
private def graphTapeInitial : GraphTapeRegister := (none,(GraphTapeBudget 0).initialState,none)

private def graphTapeNext (label : GraphTapeLabel) : GraphTapeCode :=
  load (fun _ => graphTapeInitial) (goto fun _ => label)

private def graphTapePop (slot : Fin 28) (rest : GraphTapeCode) : GraphTapeCode :=
  pop slot (fun _ symbol => (symbol,(GraphTapeBudget 0).initialState,none)) rest

private def graphTapePush (slot : Fin 28) (rest : GraphTapeCode) : GraphTapeCode :=
  push slot (fun r => r.1.getD graphTapeMarker) rest

private def graphTapeCopy (src dst : Fin 28) (again : GraphTapeLabel) (finish : GraphTapeCode) : GraphTapeCode :=
  graphTapePop src <| branch (fun r => r.1.isSome) (graphTapePush dst (graphTapeNext again)) finish

private def graphTapeSlots (k : ℕ) (fits : k ≤ 28) : Fin k ↪ Fin 28 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 28 → ℕ) h)

private abbrev graphTapeBudgetSlots := graphTapeSlots 26 (by decide)
private abbrev graphTapeSampleSlots := graphTapeSlots 3 (by decide)

private def graphTapeBudgetTag :
    StackMachineTag GraphTapeSymbol GraphTapeSymbol GraphTapeBudgetLabel GraphTapeLabel GraphTapeBudgetRegister GraphTapeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,none)
  readRegister r := r.2.1
  writeLabel := .budget
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphTapeRead : GraphTapeSymbol → Option (Option Bool)
  | Sum.inr bit => some bit
  | Sum.inl _ => none

private def graphTapeSampleTag :
    StackMachineTag (Option Bool) GraphTapeSymbol (Fin 4) GraphTapeLabel (Option (Option Bool)) GraphTapeRegister where
  writeSymbol := Sum.inr
  readSymbol := graphTapeRead
  writeRegister r := (none,(GraphTapeBudget 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphTapeBudgetCode (h : ℕ) : GraphTapeLabel →
    StackMachineTag.Program (Fin 26) GraphTapeSymbol GraphTapeLabel GraphTapeRegister
  | .budget label => graphTapeBudgetTag.returningStatement .feedBits ((GraphTapeBudget h).m label)
  | _ => halt

private def graphTapeSampleCode : GraphTapeLabel →
    StackMachineTag.Program (Fin 3) GraphTapeSymbol GraphTapeLabel GraphTapeRegister
  | .sample label => graphTapeSampleTag.statement (GraphTapeSample.m label)
  | _ => halt

private def graphTapeBudgetStart : GraphTapeLabel := .budget (GraphTapeBudget 0).main
private def graphTapeSampleStart : GraphTapeLabel := .sample GraphTapeSample.main

private def graphTapeProgram (h : ℕ) : GraphTapeLabel → GraphTapeCode
  | .graph => graphTapePop 5 <| branch (fun r => r.1.isSome && decide (r.1 ≠ some graphTapeSeparator))
      (graphTapePush 26 (graphTapeNext .graph)) (graphTapeNext .tape)
  | .tape => graphTapeCopy 5 27 .tape (graphTapeNext .feedGraph)
  | .feedGraph => graphTapeCopy 26 5 .feedGraph (graphTapeNext graphTapeBudgetStart)
  | .budget label => StackIndexEmbedding.statement graphTapeBudgetSlots (graphTapeBudgetCode h (.budget label))
  | .feedBits => graphTapeCopy 27 0 .feedBits (graphTapeNext .marks)
  | .marks => graphTapePop 4 <| branch (fun r => r.1.isSome)
      (push 0 (fun _ => graphTapeMarker) (graphTapeNext .marks)) (graphTapeNext graphTapeSampleStart)
  | .sample label => StackIndexEmbedding.statement graphTapeSampleSlots (graphTapeSampleCode (.sample label))

/-- Read an original graph frame and finite fair-bit tape, compute the exact
graph-dependent number of bits, and split off that prefix or report exhaustion. -/
abbrev steinerUnaryGraphSeedTapeMachine (h : ℕ) : FinTM2 where
  K := Fin 28
  k₀ := 5
  k₁ := 0
  Γ _ := GraphTapeSymbol
  Λ := GraphTapeLabel
  main := .graph
  σ := GraphTapeRegister
  initialState := graphTapeInitial
  m := graphTapeProgram h

/-- Separate the original unary graph and the finite tape with a fresh symbol. -/
def encodeSteinerUnaryGraphSeedTape {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) : List GraphTapeSymbol :=
  encodeSteinerUnaryGraphHopCodes rows ++ graphTapeSeparator :: bits.map graphTapeBit

/-- Exact source sampler output, with an empty word on exhaustion. -/
def steinerUnaryGraphSeedTapeAnswer (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (bits : List Bool) : List GraphTapeSymbol :=
  ((((readSteinerSeedWithWork (size := steinerBitBudget rows.toFinset h) ⟨_,rfl⟩ steinerBitTapeSource).run bits).map
    encodeSavedSteinerSeed).getD []).map Sum.inr

/-- A full seed is followed by one separator and the original trailing bits. -/
theorem steinerUnaryGraphSeedTapeAnswer_prefix (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget rows.toFinset h) → Bool) (tail : List Bool) :
    steinerUnaryGraphSeedTapeAnswer h rows (List.ofFn seed++tail) =
      (List.ofFn seed).map (fun b => Sum.inr (some b)) ++ Sum.inr none :: tail.map (fun b => Sum.inr (some b)) := by
  rw [steinerUnaryGraphSeedTapeAnswer,readSteinerSeedWithWork_tape_prefix]
  simp only [Option.map_some,Option.getD_some,encodeSavedSteinerSeed,Vector.toList_ofFn,
    List.map_append,List.map_cons,List.map_map,Function.comp_def]

/-- An insufficient bit tape produces the exhaustion word. -/
theorem steinerUnaryGraphSeedTapeAnswer_short (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool)
    (short : bits.length < steinerBitBudget rows.toFinset h) :
    steinerUnaryGraphSeedTapeAnswer h rows bits = [] := by
  rw [steinerUnaryGraphSeedTapeAnswer,readSteinerSeedWithWork_tape_none _ _ short]
  rfl

private def graphTapeTapes (word count live archive bits : List GraphTapeSymbol) (i : Fin 28) : List GraphTapeSymbol :=
  if i = 0 then word else if i = 4 then count else if i = 5 then live
  else if i = 26 then archive else if i = 27 then bits else []

private def graphTapeCfg (h : ℕ) (label : Option GraphTapeLabel)
    (word count live archive bits : List GraphTapeSymbol) : (steinerUnaryGraphSeedTapeMachine h).Cfg :=
  ⟨label,graphTapeInitial,graphTapeTapes word count live archive bits⟩

private abbrev GraphTapeRun {h : ℕ} (a b : (steinerUnaryGraphSeedTapeMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryGraphSeedTapeMachine h).step a (some b) time

private def graphTapeOne {h : ℕ} {a b : (steinerUnaryGraphSeedTapeMachine h).Cfg}
    (move : (steinerUnaryGraphSeedTapeMachine h).step a = some b) : GraphTapeRun (h := h) a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def graphTapeThen {h : ℕ} {a b c : (steinerUnaryGraphSeedTapeMachine h).Cfg} {x y : ℕ}
    (first : GraphTapeRun (h := h) a b x) (second : GraphTapeRun (h := h) b c y) :
    GraphTapeRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem graphTapeUpdate0 (word count live archive bits new : List GraphTapeSymbol) :
    Function.update (graphTapeTapes word count live archive bits) 0 new = graphTapeTapes new count live archive bits := by
  funext i
  by_cases same : i = 0
  · subst i; simp [graphTapeTapes]
  · simp [graphTapeTapes,same]

private theorem graphTapeUpdate4 (word count live archive bits new : List GraphTapeSymbol) :
    Function.update (graphTapeTapes word count live archive bits) 4 new = graphTapeTapes word new live archive bits := by
  funext i
  by_cases same : i = 4
  · subst i; simp [graphTapeTapes]
  · simp [graphTapeTapes,same]

private theorem graphTapeUpdate5 (word count live archive bits new : List GraphTapeSymbol) :
    Function.update (graphTapeTapes word count live archive bits) 5 new = graphTapeTapes word count new archive bits := by
  funext i
  by_cases same : i = 5
  · subst i; simp [graphTapeTapes]
  · simp [graphTapeTapes,same]

private theorem graphTapeUpdate26 (word count live archive bits new : List GraphTapeSymbol) :
    Function.update (graphTapeTapes word count live archive bits) 26 new = graphTapeTapes word count live new bits := by
  funext i
  by_cases same : i = 26
  · subst i; simp [graphTapeTapes]
  · simp [graphTapeTapes,same]

private theorem graphTapeUpdate27 (word count live archive bits new : List GraphTapeSymbol) :
    Function.update (graphTapeTapes word count live archive bits) 27 new = graphTapeTapes word count live archive new := by
  funext i
  by_cases same : i = 27
  · subst i; simp [graphTapeTapes]
  · simp [graphTapeTapes,same]

private theorem graphTapeGraphStep (h : ℕ) (symbol : GraphTapeSymbol) (remaining saved : List GraphTapeSymbol)
    (different : symbol ≠ graphTapeSeparator) :
    (steinerUnaryGraphSeedTapeMachine h).step (graphTapeCfg h (some .graph) [] [] (symbol::remaining) saved [])
      = some (graphTapeCfg h (some .graph) [] [] remaining (symbol::saved) []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
    graphTapePop,graphTapePush,graphTapeNext]
  change some (TM2.stepAux
    (branch (fun r : GraphTapeRegister => r.1.isSome && decide (r.1 ≠ some graphTapeSeparator))
      (graphTapePush 26 (graphTapeNext .graph)) (graphTapeNext .tape))
    (some symbol,(GraphTapeBudget 0).initialState,none) (Function.update (graphTapeTapes [] [] (symbol::remaining) saved []) 5 remaining)) = _
  have apart : decide (some symbol ≠ some graphTapeSeparator) = true :=
    decide_eq_true_eq.mpr (fun same => different (Option.some.inj same))
  simp only [TM2.stepAux,Option.isSome_some,Bool.true_and,apart,Bool.cond_true,
    graphTapePush,graphTapeNext,Option.getD_some,graphTapeUpdate5,graphTapeUpdate26]
  rfl

private theorem graphTapeGraphEnd (h : ℕ) (bits saved : List GraphTapeSymbol) :
    (steinerUnaryGraphSeedTapeMachine h).step (graphTapeCfg h (some .graph) [] [] (graphTapeSeparator::bits) saved [])
      = some (graphTapeCfg h (some .tape) [] [] bits saved []) := by
  simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
    graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate5]
  rfl

private def graphTapeReadGraph (h : ℕ) (graph bits saved : List GraphTapeSymbol)
    (proper : graphTapeSeparator ∉ graph) :
    GraphTapeRun (h := h) (graphTapeCfg h (some .graph) [] [] (graph++graphTapeSeparator::bits) saved [])
      (graphTapeCfg h (some .tape) [] [] bits (graph.reverse++saved) []) (graph.length+1) := by
  induction graph generalizing saved with
  | nil => exact graphTapeOne (graphTapeGraphEnd h bits saved)
  | cons symbol rest ih =>
    have props : symbol ≠ graphTapeSeparator ∧ graphTapeSeparator ∉ rest := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using proper
    have first := graphTapeOne (graphTapeGraphStep h symbol (rest++graphTapeSeparator::bits) saved props.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,List.nil_append,
      Nat.add_assoc,Nat.add_left_comm] using graphTapeThen first (ih (symbol::saved) props.2)

private def graphTapeMove {h : ℕ}
    (start : List GraphTapeSymbol → List GraphTapeSymbol → (steinerUnaryGraphSeedTapeMachine h).Cfg)
    (finish : List GraphTapeSymbol → (steinerUnaryGraphSeedTapeMachine h).Cfg)
    (step : ∀ symbol src dst, (steinerUnaryGraphSeedTapeMachine h).step (start (symbol::src) dst) = some (start src (symbol::dst)))
    (last : ∀ dst, (steinerUnaryGraphSeedTapeMachine h).step (start [] dst) = some (finish dst))
    (src dst : List GraphTapeSymbol) :
    GraphTapeRun (h := h) (start src dst) (finish (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact graphTapeOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using
      graphTapeThen (graphTapeOne (step symbol src dst)) (ih (symbol::dst))

private def graphTapeReadBits (h : ℕ) (bits graph saved : List GraphTapeSymbol) :
    GraphTapeRun (h := h) (graphTapeCfg h (some .tape) [] [] bits graph saved)
      (graphTapeCfg h (some .feedGraph) [] [] [] graph (bits.reverse++saved)) (bits.length+1) := by
  refine graphTapeMove (fun src dst => graphTapeCfg h (some .tape) [] [] src graph dst)
    (fun dst => graphTapeCfg h (some .feedGraph) [] [] [] graph dst) ?_ ?_ bits saved
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate5,graphTapeUpdate27]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate5]
    rfl

private def graphTapeFeedGraph (h : ℕ) (graph live bits : List GraphTapeSymbol) :
    GraphTapeRun (h := h) (graphTapeCfg h (some .feedGraph) [] [] live graph bits)
      (graphTapeCfg h (some graphTapeBudgetStart) [] [] (graph.reverse++live) [] bits) (graph.length+1) := by
  refine graphTapeMove (fun src dst => graphTapeCfg h (some .feedGraph) [] [] dst src bits)
    (fun dst => graphTapeCfg h (some graphTapeBudgetStart) [] [] dst [] bits) ?_ ?_ graph live
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate26,graphTapeUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate26]
    rfl

private def graphTapeFeedBits (h : ℕ) (bits word count : List GraphTapeSymbol) :
    GraphTapeRun (h := h) (graphTapeCfg h (some .feedBits) word count [] [] bits)
      (graphTapeCfg h (some .marks) (bits.reverse++word) count [] [] []) (bits.length+1) := by
  refine graphTapeMove (fun src dst => graphTapeCfg h (some .feedBits) dst count [] [] src)
    (fun dst => graphTapeCfg h (some .marks) dst count [] [] []) ?_ ?_ bits word
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate27,graphTapeUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapeCopy,graphTapePop,graphTapePush,graphTapeNext,graphTapeUpdate27]
    rfl

private def graphTapeLoadMarks (h : ℕ) (count word : List GraphTapeSymbol) :
    GraphTapeRun (h := h) (graphTapeCfg h (some .marks) word count [] [] [])
      (graphTapeCfg h (some graphTapeSampleStart) (List.replicate count.length graphTapeMarker++word) [] [] [] []) (count.length+1) := by
  induction count generalizing word with
  | nil =>
    apply graphTapeOne
    simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
      graphTapePop,graphTapeNext,graphTapeUpdate4,List.length_nil,List.replicate_zero,List.nil_append]
    rfl
  | cons symbol count ih =>
    have step : (steinerUnaryGraphSeedTapeMachine h).step (graphTapeCfg h (some .marks) word (symbol::count) [] [] []) =
        some (graphTapeCfg h (some .marks) (graphTapeMarker::word) count [] [] []) := by
      simp only [FinTM2.step,steinerUnaryGraphSeedTapeMachine,graphTapeCfg,TM2.step,TM2.stepAux,graphTapeProgram,
        graphTapePop,graphTapeNext,graphTapeUpdate4,graphTapeUpdate0]
      rfl
    simpa only [List.length_cons,Nat.add_left_comm,List.replicate_succ',List.append_assoc,List.singleton_append] using
      graphTapeThen (graphTapeOne step) (ih (graphTapeMarker::word))

private theorem graphTapeSeparated {n : ℕ} (rows : List (Fin n × Fin n)) :
    graphTapeSeparator ∉ encodeSteinerUnaryGraphHopCodes rows := by
  simp [encodeSteinerUnaryGraphHopCodes,graphTapeSeparator]

private theorem graphTapeEmbedTapes {k : ℕ} (small : k ≤ 27) (slot : Fin k)
    (word bits : List GraphTapeSymbol) (active : Fin k → List GraphTapeSymbol)
    (shape : ∀ i, active i = if i = slot then word else []) :
    let slots := graphTapeSlots k (small.trans (by decide))
    let extra := graphTapeTapes [] [] [] [] bits
    StackIndexEmbedding.tapesAt slots active extra = Function.update extra (slots slot) word := by
  dsimp only
  let slots := graphTapeSlots k (small.trans (by decide))
  let extra := graphTapeTapes [] [] [] [] bits
  change StackIndexEmbedding.tapesAt slots active extra = Function.update extra (slots slot) word
  funext i
  by_cases used : ∃ j, slots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : j = slot
    · subst j; simp
    · have inside : slots j ≠ 27 := by
        intro endEq
        have idx : j.val = 27 := congrArg Fin.val endEq
        omega
      rw [ite_eq_right same,Function.update_of_ne (slots.injective.ne same)]
      simp [extra,graphTapeTapes,inside]
  · have outside : ∀ j, slots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside slot).symm)]

private noncomputable def graphTapeBudgetMounted (h : ℕ) (bits : List GraphTapeSymbol) (c : (GraphTapeBudget h).Cfg) :
    (steinerUnaryGraphSeedTapeMachine h).Cfg :=
  StackIndexEmbedding.configuration graphTapeBudgetSlots (graphTapeTapes [] [] [] [] bits)
    (graphTapeBudgetTag.returningConfiguration .feedBits c)

private theorem graphTapeBudgetInit (h : ℕ) (word bits : List GraphTapeSymbol) :
    graphTapeBudgetMounted h bits (initList (GraphTapeBudget h) word) =
      graphTapeCfg h (some graphTapeBudgetStart) [] [] word [] bits := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨some graphTapeBudgetStart,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  refine (graphTapeEmbedTapes (by decide : 26 ≤ 27) 5 word bits _ ?_).trans (graphTapeUpdate5 [] [] [] [] bits word)
  intro i
  change ((initList (GraphTapeBudget h) word).stk i).map id = _
  simp [initList,GraphTapeBudget,steinerUnaryGraphSeedBudgetMachine]

private theorem graphTapeBudgetHalt (h : ℕ) (word bits : List GraphTapeSymbol) :
    graphTapeBudgetMounted h bits (haltList (GraphTapeBudget h) word) =
      graphTapeCfg h (some .feedBits) [] word [] [] bits := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨some .feedBits,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  refine (graphTapeEmbedTapes (by decide : 26 ≤ 27) 4 word bits _ ?_).trans (graphTapeUpdate4 [] [] [] [] bits word)
  intro i
  change ((haltList (GraphTapeBudget h) word).stk i).map id = _
  simp [haltList,GraphTapeBudget,steinerUnaryGraphSeedBudgetMachine]

private theorem graphTapeBudgetStep (h : ℕ) (bits : List GraphTapeSymbol) {a b : (GraphTapeBudget h).Cfg}
    (move : (GraphTapeBudget h).step a = some b) :
    (steinerUnaryGraphSeedTapeMachine h).step (graphTapeBudgetMounted h bits a) =
      some (graphTapeBudgetMounted h bits b) := by
  have tagged := graphTapeBudgetTag.step_embedded_return .feedBits (base := (GraphTapeBudget h).m)
    (host := graphTapeBudgetCode h) (fun _ => rfl) move
  have host := StackIndexEmbedding.step_on graphTapeBudgetSlots (base := graphTapeBudgetCode h)
    (graphTapeTapes [] [] [] [] bits) (graphTapeBudgetTag.returningConfiguration .feedBits a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private noncomputable def graphTapeSampleMounted (h : ℕ) (c : GraphTapeSample.Cfg) : (steinerUnaryGraphSeedTapeMachine h).Cfg :=
  StackIndexEmbedding.configuration graphTapeSampleSlots (graphTapeTapes [] [] [] [] []) (graphTapeSampleTag.configuration c)

private theorem graphTapeSampleInit (h : ℕ) (word : List (Option Bool)) :
    graphTapeSampleMounted h (initList GraphTapeSample word) =
      graphTapeCfg h (some graphTapeSampleStart) (word.map Sum.inr) [] [] [] [] := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨some graphTapeSampleStart,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  refine (graphTapeEmbedTapes (by decide : 3 ≤ 27) 0 (word.map Sum.inr) [] _ ?_).trans
    (graphTapeUpdate0 [] [] [] [] [] (word.map Sum.inr))
  intro i
  change ((initList GraphTapeSample word).stk i).map Sum.inr = _
  by_cases atInput : i = 0
  · subst i; rfl
  · simp [initList,GraphTapeSample,steinerSeedTapeMachine,atInput]

private theorem graphTapeSampleHalt (h : ℕ) (word : List (Option Bool)) :
    graphTapeSampleMounted h (haltList GraphTapeSample word) =
      graphTapeCfg h none (word.map Sum.inr) [] [] [] [] := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨none,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  refine (graphTapeEmbedTapes (by decide : 3 ≤ 27) 0 (word.map Sum.inr) [] _ ?_).trans
    (graphTapeUpdate0 [] [] [] [] [] (word.map Sum.inr))
  intro i
  change ((haltList GraphTapeSample word).stk i).map Sum.inr = _
  by_cases atOutput : i = 0
  · subst i; rfl
  · simp [haltList,GraphTapeSample,steinerSeedTapeMachine,atOutput]

private theorem graphTapeSampleStep (h : ℕ) {a b : GraphTapeSample.Cfg}
    (move : GraphTapeSample.step a = some b) :
    (steinerUnaryGraphSeedTapeMachine h).step (graphTapeSampleMounted h a) = some (graphTapeSampleMounted h b) := by
  have tagged := graphTapeSampleTag.step_embedded (base := GraphTapeSample.m)
    (host := graphTapeSampleCode) (fun _ => rfl) a
  rw [show TM2.step GraphTapeSample.m a = some b from move] at tagged
  change _ = some (graphTapeSampleTag.configuration b) at tagged
  have host := StackIndexEmbedding.step_on graphTapeSampleSlots (base := graphTapeSampleCode)
    (graphTapeTapes [] [] [] [] []) (graphTapeSampleTag.configuration a)
  rw [tagged] at host
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact host

private noncomputable def graphTapeLift {h : ℕ} {C : Type} {base : C → Option C}
    (mount : C → (steinerUnaryGraphSeedTapeMachine h).Cfg)
    (simulate : ∀ {a b : C}, base a = some b → (steinerUnaryGraphSeedTapeMachine h).step (mount a) = some (mount b))
    {a b : C} {start finish : (steinerUnaryGraphSeedTapeMachine h).Cfg} {time : ℕ}
    (entry : mount a = start) (exit : mount b = finish)
    (run : EvalsToInTime base a (some b) time) : GraphTapeRun (h := h) start finish time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [entry,exit] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem graphTapeBudgetLength (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryGraphSeedBudgetAnswer h rows).length = steinerBitBudget rows.toFinset h := by
  unfold steinerUnaryGraphSeedBudgetAnswer
  exact List.length_replicate

private theorem graphTapeSampleRequest (count : ℕ) (bits : List Bool) :
    (encodeSteinerSeedTapeRequest (count,bits)).map (Sum.inr : Option Bool → GraphTapeSymbol) =
      List.replicate count graphTapeMarker ++ bits.map graphTapeBit := by
  simp only [encodeSteinerSeedTapeRequest,List.map_append,List.map_replicate,List.map_map,graphTapeMarker,
    Function.comp_def]
  rfl

private theorem graphTapeInit (h : ℕ) (word : List GraphTapeSymbol) :
    initList (steinerUnaryGraphSeedTapeMachine h) word = graphTapeCfg h (some .graph) [] [] word [] [] := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨some .graph,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryGraphSeedTapeMachine,graphTapeTapes,same]

private theorem graphTapeHalt (h : ℕ) (word : List GraphTapeSymbol) :
    haltList (steinerUnaryGraphSeedTapeMachine h) word = graphTapeCfg h none word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 28 → List GraphTapeSymbol =>
    (⟨none,graphTapeInitial,tapes⟩ : (steinerUnaryGraphSeedTapeMachine h).Cfg))
  funext i
  by_cases same : i = 0
  · subst i; rfl
  · simp [steinerUnaryGraphSeedTapeMachine,graphTapeTapes,same]

/-- The machine reads exactly the source sampler's requested prefix and leaves the suffix in order. -/
noncomputable def steinerUnaryGraphSeedTapeMachine_run (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (bits : List Bool) :
    let graph := encodeSteinerUnaryGraphHopCodes rows
    let count := steinerBitBudget rows.toFinset h
    TM2OutputsInTime (steinerUnaryGraphSeedTapeMachine h) (encodeSteinerUnaryGraphSeedTape rows bits)
      (some (steinerUnaryGraphSeedTapeAnswer h rows bits))
      (steinerUnaryGraphSeedBudgetTime h graph.length+2*graph.length+2*bits.length+4*count+8) := by
  let graph := encodeSteinerUnaryGraphHopCodes rows
  let rawBits := bits.map graphTapeBit
  let count := steinerBitBudget rows.toFinset h
  let tallies := steinerUnaryGraphSeedBudgetAnswer h rows
  let request := encodeSteinerSeedTapeRequest (count,bits)
  let answer := ((((readSteinerSeedWithWork (size := count) ⟨_,rfl⟩ steinerBitTapeSource).run bits).map encodeSavedSteinerSeed).getD [])
  have readGraph := graphTapeReadGraph h graph rawBits [] (graphTapeSeparated rows)
  rw [List.append_nil] at readGraph
  have readBits := graphTapeReadBits h rawBits graph.reverse []
  rw [List.append_nil] at readBits
  have feedGraph := graphTapeFeedGraph h graph.reverse [] rawBits.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedGraph
  have child : EvalsToInTime (GraphTapeBudget h).step (initList (GraphTapeBudget h) graph)
      (some (haltList (GraphTapeBudget h) tallies)) (steinerUnaryGraphSeedBudgetTime h graph.length) :=
    steinerUnaryGraphSeedBudgetMachine_run h rows
  have budget := graphTapeLift (h := h) (base := (GraphTapeBudget h).step) (graphTapeBudgetMounted h rawBits.reverse)
    (fun move => graphTapeBudgetStep h rawBits.reverse move) (graphTapeBudgetInit h graph rawBits.reverse)
    (graphTapeBudgetHalt h tallies rawBits.reverse) child
  have feedBits := graphTapeFeedBits h rawBits.reverse [] tallies
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feedBits
  have loadCount := graphTapeLoadMarks h tallies rawBits
  rw [show tallies.length = count from graphTapeBudgetLength h rows,← graphTapeSampleRequest count bits] at loadCount
  have sampleChild : EvalsToInTime GraphTapeSample.step (initList GraphTapeSample request)
      (some (haltList GraphTapeSample answer)) (3*count+3) :=
    steinerSeedTapeMachine_refinesFiniteSampler (size := count) ⟨_,rfl⟩ bits
  have sample := graphTapeLift (h := h) (base := GraphTapeSample.step) (graphTapeSampleMounted h)
    (fun move => graphTapeSampleStep h move) (graphTapeSampleInit h request)
    (graphTapeSampleHalt h answer) sampleChild
  have ingest := graphTapeThen (graphTapeThen readGraph readBits) feedGraph
  have prepare := graphTapeThen (graphTapeThen budget feedBits) loadCount
  have all := graphTapeThen (graphTapeThen ingest prepare) sample
  change GraphTapeRun (h := h) (initList (steinerUnaryGraphSeedTapeMachine h) (graph++graphTapeSeparator::rawBits))
    (haltList (steinerUnaryGraphSeedTapeMachine h) (answer.map Sum.inr)) _
  rw [graphTapeInit,graphTapeHalt]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change graph.length+1+(rawBits.length+1)+(graph.length+1)+
    (steinerUnaryGraphSeedBudgetTime h graph.length+(rawBits.length+1)+(count+1))+(3*count+3) ≤
    steinerUnaryGraphSeedBudgetTime h graph.length+2*graph.length+2*bits.length+4*count+8
  rw [show rawBits.length = bits.length from List.length_map graphTapeBit]
  omega

/-- A transition bound in the total framed length at a fixed height. -/
noncomputable def steinerUnaryGraphSeedTapeTime (h X : ℕ) : ℕ :=
  steinerUnaryGraphSeedBudgetTime h X+2*X+4*steinerUnaryGraphSeedBudgetValueBound h X+6

/-- Exact finite sampling from the graph and tape is polynomial in their combined framed length. -/
noncomputable def steinerUnaryGraphSeedTapeMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool => encodeSteinerUnaryGraphSeedTape input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphSeedTapeAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryGraphSeedTapeMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (steinerUnaryGraphSeedBudgetMachine_polytime h).time+Polynomial.C 2*Polynomial.X+
    Polynomial.C 4*steinerUnaryGraphSeedBudgetValuePolynomial h+Polynomial.C 6
  outputsFun input := by
    let X := (encodeSteinerUnaryGraphSeedTape input.2.1 input.2.2).length
    let G := (encodeSteinerUnaryGraphHopCodes input.2.1).length
    let B := steinerBitBudget input.2.1.toFinset h
    have framed : X = G+input.2.2.length+1 := by
      simp only [X,G,encodeSteinerUnaryGraphSeedTape,List.length_append,List.length_cons,List.length_map]
      omega
    have fits : G ≤ X := by omega
    have budgetTime := steinerUnaryGraphSeedBudgetTime_mono h fits
    have budgetValue := (steinerUnaryGraphSeedBudgetValue_le h input.2.1).trans
      (steinerUnaryGraphSeedBudgetValueBound_mono h fits)
    have run := steinerUnaryGraphSeedTapeMachine_run h input.2.1 input.2.2
    have bound : steinerUnaryGraphSeedBudgetTime h G+2*G+2*input.2.2.length+4*B+8 ≤ steinerUnaryGraphSeedTapeTime h X := by
      unfold steinerUnaryGraphSeedTapeTime
      change B ≤ steinerUnaryGraphSeedBudgetValueBound h X at budgetValue
      omega
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryGraphSeedBudgetTime_eval,steinerUnaryGraphSeedBudgetValuePolynomial_eval,steinerUnaryGraphSeedTapeTime] using
      (show TM2OutputsInTime (steinerUnaryGraphSeedTapeMachine h) (encodeSteinerUnaryGraphSeedTape input.2.1 input.2.2)
        (some (steinerUnaryGraphSeedTapeAnswer h input.2.1 input.2.2)) (steinerUnaryGraphSeedTapeTime h X) from
        ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩)

/-- Evaluation of the polynomial recovers the explicit transition bound. -/
theorem steinerUnaryGraphSeedTapeTime_eval (h X : ℕ) :
    (steinerUnaryGraphSeedTapeMachine_polytime h).time.eval X = steinerUnaryGraphSeedTapeTime h X := by
  simp only [steinerUnaryGraphSeedTapeMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryGraphSeedBudgetTime_eval,steinerUnaryGraphSeedBudgetValuePolynomial_eval,steinerUnaryGraphSeedTapeTime]

end OnlineReachabilityPreservers
