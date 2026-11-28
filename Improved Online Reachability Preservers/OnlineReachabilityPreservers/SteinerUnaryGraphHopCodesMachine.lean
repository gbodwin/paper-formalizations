import OnlineReachabilityPreservers.SteinerUnaryGraphArcFlagsMachine
import OnlineReachabilityPreservers.SteinerUnaryHopCodeMatrixMachine

/-! Run all-pairs adjacency and put its exact transfer matrix on a live stack. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphCodesArc := steinerUnaryGraphArcFlagsMachine
private abbrev GraphCodesMatrix := steinerUnaryHopCodeMatrixMachine
private abbrev GraphCodesSymbol := SteinerUnaryCappedRowsSymbol
private instance : Fintype GraphCodesArc.Λ := GraphCodesArc.ΛFin
private instance : Fintype GraphCodesMatrix.Λ := GraphCodesMatrix.ΛFin

private inductive GraphCodesLabel where
  | read | reload | flags (label : GraphCodesArc.Λ) | bound | prefix | codes (label : GraphCodesMatrix.Λ)
  deriving Fintype

private abbrev GraphCodesRegister := Option GraphCodesSymbol × GraphCodesArc.σ × GraphCodesMatrix.σ
private abbrev GraphCodesProgram := StackMachineTag.Program (Fin 9) GraphCodesSymbol GraphCodesLabel GraphCodesRegister

private def graphCodesTally : GraphCodesSymbol := Sum.inr (some true)
private def graphCodesDelimiter : GraphCodesSymbol := Sum.inr none
private def graphCodesBound : GraphCodesSymbol := Sum.inl false
private def graphCodesRegister (seen : Option GraphCodesSymbol) : GraphCodesRegister :=
  (seen,GraphCodesArc.initialState,GraphCodesMatrix.initialState)
private def graphCodesNext (label : GraphCodesLabel) : GraphCodesProgram :=
  load (fun _ => graphCodesRegister none) (goto fun _ => label)
private def graphCodesPop (slot : Fin 9) (code : GraphCodesProgram) : GraphCodesProgram :=
  pop slot (fun _ seen => graphCodesRegister seen) code

private def graphCodesReadSymbol : GraphCodesSymbol → Option (Option Bool)
  | Sum.inr value => some value
  | Sum.inl _ => none

private def graphCodesArcTag :
    StackMachineTag (Option Bool) GraphCodesSymbol GraphCodesArc.Λ GraphCodesLabel GraphCodesArc.σ GraphCodesRegister where
  writeSymbol := Sum.inr
  readSymbol := graphCodesReadSymbol
  writeRegister r := (none,r,GraphCodesMatrix.initialState)
  readRegister r := r.2.1
  writeLabel := .flags
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphCodesMatrixTag :
    StackMachineTag GraphCodesSymbol GraphCodesSymbol GraphCodesMatrix.Λ GraphCodesLabel GraphCodesMatrix.σ GraphCodesRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,GraphCodesArc.initialState,r)
  readRegister r := r.2.2
  writeLabel := .codes
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphCodesArcStart : GraphCodesLabel := .flags GraphCodesArc.main
private def graphCodesMatrixStart : GraphCodesLabel := .codes GraphCodesMatrix.main

private def graphCodesArcSlots : Fin 8 ↪ Fin 9 :=
  ⟨Fin.castSucc,Fin.castSucc_injective 8⟩

private def graphCodesMatrixSlots : Fin 4 ↪ Fin 9 where
  toFun := ![4,0,1,2]
  inj' := by intro a b eq; fin_cases a <;> fin_cases b <;> simp_all

private def graphCodesArcInner : GraphCodesLabel → StackMachineTag.Program (Fin 8) GraphCodesSymbol GraphCodesLabel GraphCodesRegister
  | .flags label => graphCodesArcTag.returningStatement .bound (GraphCodesArc.m label)
  | _ => halt

private def graphCodesMatrixInner : GraphCodesLabel → StackMachineTag.Program (Fin 4) GraphCodesSymbol GraphCodesLabel GraphCodesRegister
  | .codes label => graphCodesMatrixTag.statement (GraphCodesMatrix.m label)
  | _ => halt

private def graphCodesProgram : GraphCodesLabel → GraphCodesProgram
  | .read => graphCodesPop 5 <| branch (fun r => r.1 == some graphCodesTally)
      (push 0 (fun _ => graphCodesTally) <| push 8 (fun _ => graphCodesTally) (graphCodesNext .read))
      (push 5 (fun _ => graphCodesDelimiter) (graphCodesNext .reload))
  | .reload => graphCodesPop 0 <| branch (fun r => r.1.isSome)
      (push 5 (fun _ => graphCodesTally) (graphCodesNext .reload)) (graphCodesNext graphCodesArcStart)
  | .flags label => StackIndexEmbedding.statement graphCodesArcSlots (graphCodesArcInner (.flags label))
  | .bound => push 4 (fun _ => graphCodesBound) (graphCodesNext .prefix)
  | .prefix => graphCodesPop 8 <| branch (fun r => r.1.isSome)
      (push 4 (fun _ => graphCodesTally) (graphCodesNext .prefix)) (graphCodesNext graphCodesMatrixStart)
  | .codes label => StackIndexEmbedding.statement graphCodesMatrixSlots (graphCodesMatrixInner (.codes label))

/-- Preserve the vertex count while the flag machine runs. Then use the
live flag output as the input of the transfer-code matrix machine. -/
abbrev steinerUnaryGraphHopCodesMachine : FinTM2 where
  K := Fin 9
  k₀ := 5
  k₁ := 4
  Γ _ := GraphCodesSymbol
  Λ := GraphCodesLabel
  main := .read
  σ := GraphCodesRegister
  initialState := graphCodesRegister none
  m := graphCodesProgram

private def graphCodesTapes (work flags input count : List GraphCodesSymbol) : Fin 9 → List GraphCodesSymbol :=
  ![work,[],[],[],flags,input,[],[],count]

private def graphCodesCfg (label : Option GraphCodesLabel) (work flags input count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.Cfg := ⟨label,graphCodesRegister none,graphCodesTapes work flags input count⟩

private theorem graphCodesUpdate0 (w f i n v : List GraphCodesSymbol) :
    Function.update (graphCodesTapes w f i n) 0 v = graphCodesTapes v f i n := by
  funext s
  fin_cases s <;> simp [graphCodesTapes,Function.update]

private theorem graphCodesUpdate4 (w f i n v : List GraphCodesSymbol) :
    Function.update (graphCodesTapes w f i n) 4 v = graphCodesTapes w v i n := by
  funext s
  fin_cases s <;> simp [graphCodesTapes,Function.update]

private theorem graphCodesUpdate5 (w f i n v : List GraphCodesSymbol) :
    Function.update (graphCodesTapes w f i n) 5 v = graphCodesTapes w f v n := by
  funext s
  fin_cases s <;> simp [graphCodesTapes,Function.update]

private theorem graphCodesUpdate8 (w f i n v : List GraphCodesSymbol) :
    Function.update (graphCodesTapes w f i n) 8 v = graphCodesTapes w f i v := by
  funext s
  fin_cases s <;> simp [graphCodesTapes,Function.update]

private abbrev GraphCodesRun (a b : steinerUnaryGraphHopCodesMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryGraphHopCodesMachine.step a (some b) time

private def graphCodesOne {a b : steinerUnaryGraphHopCodesMachine.Cfg}
    (move : steinerUnaryGraphHopCodesMachine.step a = some b) : GraphCodesRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def graphCodesThen {a b c : steinerUnaryGraphHopCodesMachine.Cfg} {x y : ℕ}
    (first : GraphCodesRun a b x) (second : GraphCodesRun b c y) : GraphCodesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def graphCodesRelax {a b : steinerUnaryGraphHopCodesMachine.Cfg} {x y : ℕ}
    (run : GraphCodesRun a b x) (bound : x ≤ y) : GraphCodesRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem graphCodesRead_push (i w count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .read) w [] (graphCodesTally::i) count) =
      some (graphCodesCfg (some .read) (graphCodesTally::w) [] i (graphCodesTally::count)) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate0,graphCodesUpdate5,graphCodesUpdate8]
  rfl

private theorem graphCodesRead_end (i w count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .read) w [] (graphCodesDelimiter::i) count) =
      some (graphCodesCfg (some .reload) w [] (graphCodesDelimiter::i) count) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate5]
  rfl

private theorem graphCodesReplicate_push (n : ℕ) (word : List GraphCodesSymbol) :
    List.replicate n graphCodesTally++graphCodesTally::word = List.replicate (n+1) graphCodesTally++word := by
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

private def graphCodesRead (n : ℕ) (i w count : List GraphCodesSymbol) :
    GraphCodesRun (graphCodesCfg (some .read) w [] (List.replicate n graphCodesTally++graphCodesDelimiter::i) count)
      (graphCodesCfg (some .reload) (List.replicate n graphCodesTally++w) [] (graphCodesDelimiter::i)
        (List.replicate n graphCodesTally++count)) (n+1) := by
  induction n generalizing w count with
  | zero => exact graphCodesOne (graphCodesRead_end i w count)
  | succ n ih =>
    have run := graphCodesThen (graphCodesOne (graphCodesRead_push _ w count)) (ih (graphCodesTally::w) (graphCodesTally::count))
    rw [graphCodesReplicate_push,graphCodesReplicate_push] at run
    exact graphCodesRelax run (by omega)

private theorem graphCodesReload_push (i w count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .reload) (graphCodesTally::w) [] i count) =
      some (graphCodesCfg (some .reload) w [] (graphCodesTally::i) count) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate0,graphCodesUpdate5]
  rfl

private theorem graphCodesReload_end (i count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .reload) [] [] i count) =
      some (graphCodesCfg (some graphCodesArcStart) [] [] i count) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate0]
  rfl

private def graphCodesReload (n : ℕ) (i count : List GraphCodesSymbol) :
    GraphCodesRun (graphCodesCfg (some .reload) (List.replicate n graphCodesTally) [] i count)
      (graphCodesCfg (some graphCodesArcStart) [] [] (List.replicate n graphCodesTally++i) count) (n+1) := by
  induction n generalizing i with
  | zero => exact graphCodesOne (graphCodesReload_end i count)
  | succ n ih =>
    have run := graphCodesThen (graphCodesOne (graphCodesReload_push i _ count)) (ih (graphCodesTally::i))
    rw [graphCodesReplicate_push] at run
    exact graphCodesRelax run (by omega)

private theorem graphCodesBound_step (flags count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .bound) [] flags [] count) =
      some (graphCodesCfg (some .prefix) [] (graphCodesBound::flags) [] count) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesNext,graphCodesUpdate4]
  rfl

private theorem graphCodesPrefix_push (flags count : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .prefix) [] flags [] (graphCodesTally::count)) =
      some (graphCodesCfg (some .prefix) [] (graphCodesTally::flags) [] count) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate4,graphCodesUpdate8]
  rfl

private theorem graphCodesPrefix_end (flags : List GraphCodesSymbol) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesCfg (some .prefix) [] flags [] []) =
      some (graphCodesCfg (some graphCodesMatrixStart) [] flags [] []) := by
  simp only [FinTM2.step,steinerUnaryGraphHopCodesMachine,graphCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    graphCodesProgram,graphCodesPop,graphCodesNext,graphCodesUpdate8]
  rfl

private def graphCodesPrefix (n : ℕ) (flags : List GraphCodesSymbol) :
    GraphCodesRun (graphCodesCfg (some .prefix) [] flags [] (List.replicate n graphCodesTally))
      (graphCodesCfg (some graphCodesMatrixStart) [] (List.replicate n graphCodesTally++flags) [] []) (n+1) := by
  induction n generalizing flags with
  | zero => exact graphCodesOne (graphCodesPrefix_end flags)
  | succ n ih =>
    have run := graphCodesThen (graphCodesOne (graphCodesPrefix_push flags _)) (ih (graphCodesTally::flags))
    rw [graphCodesReplicate_push] at run
    exact graphCodesRelax run (by omega)

private noncomputable def graphCodesArcMounted (count : List GraphCodesSymbol) (c : GraphCodesArc.Cfg) :
    steinerUnaryGraphHopCodesMachine.Cfg :=
  StackIndexEmbedding.configuration graphCodesArcSlots (graphCodesTapes [] [] [] count)
    (graphCodesArcTag.returningConfiguration .bound c)

private theorem graphCodesArc_step (count : List GraphCodesSymbol) {a b : GraphCodesArc.Cfg}
    (move : GraphCodesArc.step a = some b) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesArcMounted count a) = some (graphCodesArcMounted count b) := by
  have tagged := graphCodesArcTag.step_embedded_return GraphCodesLabel.bound
    (base := GraphCodesArc.m) (host := graphCodesArcInner) (fun _ => rfl) move
  have mounted := StackIndexEmbedding.step_on graphCodesArcSlots (base := graphCodesArcInner)
    (graphCodesTapes [] [] [] count) (graphCodesArcTag.returningConfiguration .bound a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem graphCodesArc_tapes (count : List GraphCodesSymbol) (input flags : List (Option Bool))
    (c : GraphCodesArc.Cfg) (shape : c.stk = ![[],[],[],[],flags,input,[],[]]) :
    (graphCodesArcMounted count c).stk = graphCodesTapes [] (flags.map Sum.inr) (input.map Sum.inr) count := by
  have image (i : Fin 8) : (graphCodesArcMounted count c).stk (graphCodesArcSlots i) =
      ((![[],[],[],[],flags,input,[],[]] : Fin 8 → List (Option Bool)) i).map Sum.inr := by
    change StackIndexEmbedding.tapesAt graphCodesArcSlots (fun k => (c.stk k).map Sum.inr)
      (graphCodesTapes [] [] [] count) (graphCodesArcSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image,shape]
  have outside (i : Fin 8) : graphCodesArcSlots i ≠ 8 := by fin_cases i <;> decide
  funext i
  fin_cases i
  · exact image 0
  · exact image 1
  · exact image 2
  · exact image 3
  · exact image 4
  · exact image 5
  · exact image 6
  · exact image 7
  · exact StackIndexEmbedding.tapesAt_extra graphCodesArcSlots _ _ outside

private theorem graphCodesArc_init (count : List GraphCodesSymbol) (word : List (Option Bool)) :
    graphCodesArcMounted count (initList GraphCodesArc word) =
      graphCodesCfg (some graphCodesArcStart) [] [] (word.map Sum.inr) count := by
  apply congrArg (fun tapes : Fin 9 → List GraphCodesSymbol =>
    (⟨some graphCodesArcStart,graphCodesRegister none,tapes⟩ : steinerUnaryGraphHopCodesMachine.Cfg))
  exact graphCodesArc_tapes count word [] _ (by funext i; fin_cases i <;> rfl)

private theorem graphCodesArc_halt (count : List GraphCodesSymbol) (word : List (Option Bool)) :
    graphCodesArcMounted count (haltList GraphCodesArc word) =
      graphCodesCfg (some .bound) [] (word.map Sum.inr) [] count := by
  apply congrArg (fun tapes : Fin 9 → List GraphCodesSymbol =>
    (⟨some .bound,graphCodesRegister none,tapes⟩ : steinerUnaryGraphHopCodesMachine.Cfg))
  exact graphCodesArc_tapes count [] word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def graphCodesMatrixMounted (c : GraphCodesMatrix.Cfg) : steinerUnaryGraphHopCodesMachine.Cfg :=
  StackIndexEmbedding.configuration graphCodesMatrixSlots (fun _ => []) (graphCodesMatrixTag.configuration c)

private theorem graphCodesMatrix_step {a b : GraphCodesMatrix.Cfg} (move : GraphCodesMatrix.step a = some b) :
    steinerUnaryGraphHopCodesMachine.step (graphCodesMatrixMounted a) = some (graphCodesMatrixMounted b) := by
  have tagged := graphCodesMatrixTag.step_embedded (base := GraphCodesMatrix.m) (host := graphCodesMatrixInner) (fun _ => rfl) a
  change Turing.TM2.step GraphCodesMatrix.m a = some b at move
  rw [move] at tagged
  have mounted := StackIndexEmbedding.step_on graphCodesMatrixSlots (base := graphCodesMatrixInner)
    (fun _ => []) (graphCodesMatrixTag.configuration a)
  rw [tagged] at mounted
  rcases a with ⟨label,register,tapes⟩
  cases label with
  | none => contradiction
  | some label => exact mounted

private theorem graphCodesMatrix_tapes (c : GraphCodesMatrix.Cfg) (word : List GraphCodesSymbol)
    (shape : c.stk = ![word,[],[],[]]) : (graphCodesMatrixMounted c).stk = graphCodesTapes [] word [] [] := by
  have image (i : Fin 4) : (graphCodesMatrixMounted c).stk (graphCodesMatrixSlots i) =
      (![word,[],[],[]] : Fin 4 → List GraphCodesSymbol) i := by
    change StackIndexEmbedding.tapesAt graphCodesMatrixSlots (fun k => (c.stk k).map id)
      (fun _ => []) (graphCodesMatrixSlots i) = _
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  have other (i : Fin 9) (absent : ∀ j, graphCodesMatrixSlots j ≠ i) : (graphCodesMatrixMounted c).stk i = [] := by
    change StackIndexEmbedding.tapesAt graphCodesMatrixSlots (fun k => (c.stk k).map id) (fun _ => []) i = []
    exact StackIndexEmbedding.tapesAt_extra graphCodesMatrixSlots _ _ absent
  funext i
  fin_cases i
  · exact image 1
  · exact image 2
  · exact image 3
  · exact other 3 (by intro j; fin_cases j <;> decide)
  · exact image 0
  · exact other 5 (by intro j; fin_cases j <;> decide)
  · exact other 6 (by intro j; fin_cases j <;> decide)
  · exact other 7 (by intro j; fin_cases j <;> decide)
  · exact other 8 (by intro j; fin_cases j <;> decide)

private theorem graphCodesMatrix_init (word : List GraphCodesSymbol) :
    graphCodesMatrixMounted (initList GraphCodesMatrix word) = graphCodesCfg (some graphCodesMatrixStart) [] word [] [] := by
  apply congrArg (fun tapes : Fin 9 → List GraphCodesSymbol =>
    (⟨some graphCodesMatrixStart,graphCodesRegister none,tapes⟩ : steinerUnaryGraphHopCodesMachine.Cfg))
  apply graphCodesMatrix_tapes
  funext i
  fin_cases i <;> rfl

private theorem graphCodesMatrix_halt (word : List GraphCodesSymbol) :
    graphCodesMatrixMounted (haltList GraphCodesMatrix word) = haltList steinerUnaryGraphHopCodesMachine word := by
  apply congrArg (fun tapes : Fin 9 → List GraphCodesSymbol =>
    (⟨none,graphCodesRegister none,tapes⟩ : steinerUnaryGraphHopCodesMachine.Cfg))
  refine (graphCodesMatrix_tapes _ word (by funext i; fin_cases i <;> rfl)).trans ?_
  funext i
  fin_cases i <;> rfl

/-- The original unary graph and its vertex count use the sum alphabet. -/
def encodeSteinerUnaryGraphHopCodes {n : ℕ} (rows : List (Fin n × Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  (encodeSteinerUnaryGraphQueryFrame (n,rows.map steinerUnaryArcValues)).map Sum.inr

/-- The retained vertex count and the exact code rows in source order. -/
def steinerUnaryGraphHopCodesAnswer {n : ℕ} (rows : List (Fin n × Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances (List.ofFn fun source => List.ofFn fun next =>
    steinerHopTransferCode rows.toFinset (source,next))

private theorem graphCodesInput_components {n : ℕ} (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes rows =
      List.replicate n graphCodesTally++graphCodesDelimiter::(encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map Sum.inr := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,graphCodesTally,graphCodesDelimiter]

private theorem graphCodesMatrixInput {n : ℕ} (flags : Fin n × Fin n → Bool) :
    encodeSteinerUnaryHopFlagMatrix flags =
      List.replicate n graphCodesTally++graphCodesBound::((steinerAllArcQueries n).map fun query => Sum.inr (some (flags query))) := by
  change encodeSteinerUnaryRoundCap n++(List.ofFn fun source => List.ofFn fun next => flags (source,next)).flatMap
    (List.map fun bit => Sum.inr (some bit)) = _
  simp only [encodeSteinerUnaryRoundCap,graphCodesTally,graphCodesBound,steinerAllArcQueries,List.product,
    List.ofFn_eq_map,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,List.append_assoc,List.singleton_append]

private theorem graphCodes_init (word : List GraphCodesSymbol) :
    initList steinerUnaryGraphHopCodesMachine word = graphCodesCfg (some .read) [] [] word [] := by
  apply congrArg (fun tapes : Fin 9 → List GraphCodesSymbol =>
    (⟨some .read,graphCodesRegister none,tapes⟩ : steinerUnaryGraphHopCodesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Compute the directed transfer-code matrix directly from the native
unary arc representation, including duplicate rows and loops. -/
noncomputable def steinerUnaryGraphHopCodesMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    let X := input.length
    let C := X^3+X^2+X
    TM2OutputsInTime steinerUnaryGraphHopCodesMachine input (some (steinerUnaryGraphHopCodesAnswer rows))
      (5*C^2+14*C+2*X^3+12*X^2+19*X+22) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let flags := fun query : Fin n × Fin n => decide (query ∈ rows.toFinset)
  let tagged : List GraphCodesSymbol := (steinerAllArcQueries n).map fun query => Sum.inr (some (flags query))
  let X := input.length
  let C := X^3+X^2+X
  let cap := List.replicate n graphCodesTally
  let tail := (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map (Sum.inr : Option Bool → GraphCodesSymbol)
  have save := graphCodesRead n tail [] []
  simp only [List.append_nil] at save
  have reload := graphCodesReload n (graphCodesDelimiter::tail) cap
  have first := graphCodesThen save reload
  rw [← graphCodesInput_components rows] at first
  let base := steinerUnaryGraphArcFlagsMachine_finset rows
  have evaluation := iterate_map_some (graphCodesArcMounted cap) (fun move => graphCodesArc_step cap move)
    base.steps base.evals_in_steps
  rw [graphCodesArc_init,graphCodesArc_halt,List.map_map] at evaluation
  have evaluated : GraphCodesRun (graphCodesCfg (some graphCodesArcStart) [] [] input cap)
      (graphCodesCfg (some .bound) [] tagged [] cap) (5*C^2+14*C+2*X^3+5*X^2+9*X+11) := by
    refine ⟨⟨base.steps,evaluation⟩,?_⟩
    have size : X = (encodeSteinerUnaryGraphQueryFrame (n,rows.map steinerUnaryArcValues)).length := by
      simp only [X,input,encodeSteinerUnaryGraphHopCodes,List.length_map]
    dsimp only [C]
    rw [size]
    exact base.steps_le_m
  have prefixRun := graphCodesThen (graphCodesOne (graphCodesBound_step tagged cap)) (graphCodesPrefix n (graphCodesBound::tagged))
  have frame : List.replicate n graphCodesTally++graphCodesBound::tagged = encodeSteinerUnaryHopFlagMatrix flags :=
    (graphCodesMatrixInput flags).symm
  rw [frame] at prefixRun
  let codes := steinerUnaryHopCodeMatrixMachine_run flags
  have decoded := iterate_map_some graphCodesMatrixMounted (fun move => graphCodesMatrix_step move) codes.steps codes.evals_in_steps
  rw [graphCodesMatrix_init,graphCodesMatrix_halt] at decoded
  have answer : steinerUnaryHopCodeMatrixAnswer flags = steinerUnaryGraphHopCodesAnswer rows :=
    steinerUnaryHopCodeMatrixAnswer_graph rows.toFinset
  have last : GraphCodesRun (graphCodesCfg (some graphCodesMatrixStart) [] (encodeSteinerUnaryHopFlagMatrix flags) [] [])
      (haltList steinerUnaryGraphHopCodesMachine (steinerUnaryHopCodeMatrixAnswer flags))
      (7*(encodeSteinerUnaryHopFlagMatrix flags).length) := ⟨⟨codes.steps,decoded⟩,codes.steps_le_m⟩
  rw [answer] at last
  change GraphCodesRun (initList steinerUnaryGraphHopCodesMachine input) (haltList steinerUnaryGraphHopCodesMachine _) _
  rw [graphCodes_init]
  refine graphCodesRelax (graphCodesThen (graphCodesThen (graphCodesThen first evaluated) prefixRun) last) ?_
  have dims : n ≤ X := by
    dsimp only [X,input]
    rw [graphCodesInput_components]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  have square := Nat.pow_le_pow_left dims 2
  have flagSize : (encodeSteinerUnaryHopFlagMatrix flags).length = n+n^2+1 := by
    rw [graphCodesMatrixInput]
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_map,steinerAllArcQueries_length,pow_two]
    omega
  rw [flagSize]
  change (n+1+(n+1))+(5*C^2+14*C+2*X^3+5*X^2+9*X+11)+(1+(n+1))+7*(n+n^2+1) ≤
    5*C^2+14*C+2*X^3+12*X^2+19*X+22
  omega

/-- The complete raw unary graph to transfer-code computation is native polynomial time. -/
noncomputable def steinerUnaryGraphHopCodesMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes request.2)
      id (fun request => steinerUnaryGraphHopCodesAnswer request.2) where
  tm := steinerUnaryGraphHopCodesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let C := X^3+X^2+X
    Polynomial.C 5*C^2+Polynomial.C 14*C+Polynomial.C 2*X^3+Polynomial.C 12*X^2+
      Polynomial.C 19*X+Polynomial.C 22
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_C_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C] using steinerUnaryGraphHopCodesMachine_run request.2

end OnlineReachabilityPreservers
