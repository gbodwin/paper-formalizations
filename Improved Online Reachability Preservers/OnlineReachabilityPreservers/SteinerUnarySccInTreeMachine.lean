import OnlineReachabilityPreservers.SteinerUnarySccConnectorRowMachine
import OnlineReachabilityPreservers.SteinerUnarySccLiftQueryStepMachine

/-! Read the component table and construct one directed family of connector trees. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccInTreeArc (n : ℕ) := Fin n × Fin n
private abbrev SccInTreeSymbol := SteinerGraphSeedStartSymbol
private abbrev SccInTreeWord := List SccInTreeSymbol
private abbrev SccInTreeStep := steinerUnarySccConnectorRowMachine
private def sccInTreeDivider : SccInTreeSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq SccInTreeSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccInTreeSymbol := SccInTreeStep.Γk₀Fin
private instance : Fintype SccInTreeStep.Λ := SccInTreeStep.ΛFin
private instance : Fintype SccInTreeStep.σ := SccInTreeStep.σFin

/-- Emit canonical component rows for the listed vertices, followed by one outer delimiter. -/
def encodeSteinerUnarySccInTreeQueue {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) (suffix : SccInTreeWord) :
    SccInTreeWord :=
  encodeSteinerUnaryCutRowStream (vertices.map (fun v => (v,componentLabel G v)))++sccInTreeDivider::suffix

private theorem sccInTreeRows_append {n : ℕ} (left right : List (SccInTreeArc n)) :
    encodeSteinerUnaryCutRowStream (left++right) = encodeSteinerUnaryCutRowStream left++encodeSteinerUnaryCutRowStream right := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem sccInTreeQueue_cons {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) (vs : List (Fin n)) (suffix : SccInTreeWord) :
    encodeSteinerUnarySccInTreeQueue G (v::vs) suffix =
      encodeSteinerUnaryCutRowStream [(v,componentLabel G v)]++encodeSteinerUnarySccInTreeQueue G vs suffix := by
  simp only [encodeSteinerUnarySccInTreeQueue,List.map_cons,
    show (v,componentLabel G v)::vs.map (fun u => (u,componentLabel G u)) = [(v,componentLabel G v)]++
      vs.map (fun u => (u,componentLabel G u)) from rfl,sccInTreeRows_append,List.append_assoc]

private inductive SccInTreeLabel where
  | next
  | step (state : SccInTreeStep.Λ)
  | transfer (emit : Bool)
  deriving Fintype
private abbrev SccInTreeRegister := Option SccInTreeSymbol × SccInTreeStep.σ
private abbrev SccInTreeCode := StackMachineTag.Program (Fin 39) SccInTreeSymbol SccInTreeLabel SccInTreeRegister
private def sccInTreeInitial : SccInTreeRegister := (none,SccInTreeStep.initialState)
private def sccInTreeRecord (seen : Option SccInTreeSymbol) : SccInTreeRegister := (seen,SccInTreeStep.initialState)

private def sccInTreeSlots : Fin 38 ↪ Fin 39 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 39 → ℕ) same)
private def sccInTreeTag : StackMachineTag SccInTreeSymbol SccInTreeSymbol
    SccInTreeStep.Λ SccInTreeLabel SccInTreeStep.σ SccInTreeRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccInTreeTransfer (emit : Bool) : StackPrefixMove (Fin 39) SccInTreeSymbol SccInTreeLabel SccInTreeRegister where
  source := if emit then 38 else 37
  destination := if emit then 37 else 38
  apart := by cases emit <;> decide
  delimiter := none
  insert := []
  again := .transfer emit
  after := if emit then none else some .next
  initial := sccInTreeInitial
  record := sccInTreeRecord
  read := Prod.fst
  read_record _ := rfl

private def sccInTreeProgram : SccInTreeLabel → SccInTreeCode
  | .next => peek 0 (fun _ seen => sccInTreeRecord seen) <|
      branch (fun r => decide (r.1=some sccInTreeDivider))
        (pop 0 (fun _ _ => sccInTreeInitial) (goto fun _ => .transfer true))
        (load (fun _ => sccInTreeInitial) (goto fun _ => .step SccInTreeStep.main))
  | .step state => StackIndexEmbedding.statement sccInTreeSlots <|
      sccInTreeTag.returningStatement (.transfer false) (SccInTreeStep.m state)
  | .transfer emit => (sccInTreeTransfer emit).code

/-- Iterate the genuine connector-row worker in the incoming table order. -/
abbrev steinerUnarySccInTreeMachine : FinTM2 where
  K := Fin 39
  k₀ := 0
  k₁ := 37
  Γ _ := SccInTreeSymbol
  Λ := SccInTreeLabel
  σ := SccInTreeRegister
  m := sccInTreeProgram
  main := .next
  initialState := sccInTreeInitial

private abbrev SccInTreeHost := steinerUnarySccInTreeMachine
private abbrev SccInTreeTapes := Fin 39 → SccInTreeWord
private def sccInTreeTapes (queue graph picked stored : SccInTreeWord) : SccInTreeTapes :=
  fun i => if i=0 then queue else if i=3 then graph else if i=37 then picked else if i=38 then stored else []
private def sccInTreeCfg (label : Option SccInTreeLabel) (queue graph picked stored : SccInTreeWord) : SccInTreeHost.Cfg :=
  ⟨label,sccInTreeInitial,sccInTreeTapes queue graph picked stored⟩
private abbrev SccInTreeRun (first last : SccInTreeHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccInTreeHost.step first (some last) ticks

/-- Begin with a component stream and the corresponding canonical graph. -/
def steinerUnarySccInTreeStart (table graph : SccInTreeWord) : steinerUnarySccInTreeMachine.Cfg :=
  sccInTreeCfg (some .next) table graph [] []

/-- Keep the graph and following data, and return all selected arcs in table order. -/
def steinerUnarySccInTreeHalted (suffix graph rows : SccInTreeWord) : steinerUnarySccInTreeMachine.Cfg :=
  sccInTreeCfg none suffix graph rows []

private def sccInTreeOne {first last : SccInTreeHost.Cfg} (step : SccInTreeHost.step first=some last) :
    SccInTreeRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccInTreeThen {first middle last : SccInTreeHost.Cfg} {x y : ℕ}
    (before : SccInTreeRun first middle x) (after : SccInTreeRun middle last y) : SccInTreeRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccInTreeSetQueue (queue graph picked stored word : SccInTreeWord) :
    Function.update (sccInTreeTapes queue graph picked stored) 0 word = sccInTreeTapes word graph picked stored := by
  funext i
  by_cases same : i=0
  · subst i
    rfl
  · simp [sccInTreeTapes,same]
private theorem sccInTreeSetPicked (queue graph picked stored word : SccInTreeWord) :
    Function.update (sccInTreeTapes queue graph picked stored) 37 word = sccInTreeTapes queue graph word stored := by
  funext i
  by_cases same : i=37
  · subst i
    rfl
  · simp [sccInTreeTapes,same]
private theorem sccInTreeSetStored (queue graph picked stored word : SccInTreeWord) :
    Function.update (sccInTreeTapes queue graph picked stored) 38 word = sccInTreeTapes queue graph picked word := by
  funext i
  by_cases same : i=38
  · subst i
    rfl
  · simp [sccInTreeTapes,same]

private def sccInTreeNextRun {n : ℕ} (key : SccInTreeArc n) (suffix graph stored : SccInTreeWord) :
    let queue := encodeSteinerUnaryCutRowStream [key]++suffix
    SccInTreeRun (sccInTreeCfg (some .next) queue graph [] stored)
      (sccInTreeCfg (some (.step SccInTreeStep.main)) queue graph [] stored) 1 := by
  intro queue
  apply sccInTreeOne
  change some (TM2.stepAux (sccInTreeProgram .next) sccInTreeInitial (sccInTreeTapes queue graph [] stored)) = _
  have active : sccInTreeTapes queue graph [] stored 0=queue := rfl
  have next : decide (queue.head?=some sccInTreeDivider)=false := steinerUnarySccLiftQueryStep_head key suffix
  simp only [sccInTreeProgram,TM2.stepAux,active,sccInTreeRecord,next,Bool.cond_false]
  rfl

private def sccInTreeDividerRun (suffix graph stored : SccInTreeWord) :
    SccInTreeRun (sccInTreeCfg (some .next) (sccInTreeDivider::suffix) graph [] stored)
      (sccInTreeCfg (some (.transfer true)) suffix graph [] stored) 1 := by
  apply sccInTreeOne
  change some (⟨some (.transfer true),sccInTreeInitial,
    Function.update (sccInTreeTapes (sccInTreeDivider::suffix) graph [] stored) 0 suffix⟩ : SccInTreeHost.Cfg) = _
  rw [sccInTreeSetQueue]
  rfl

private theorem sccInTreeStepTapes (queue graph picked stored : SccInTreeWord) (t : Fin 38 → SccInTreeWord)
    (active : ∀ i, t i = sccInTreeTapes queue graph picked stored (sccInTreeSlots i)) :
    StackIndexEmbedding.tapesAt sccInTreeSlots (fun i => (t i).map id) (sccInTreeTapes [] [] [] stored) =
      sccInTreeTapes queue graph picked stored := by
  funext port
  by_cases low : port.val<38
  · let i : Fin 38 := ⟨port.val,low⟩
    have same : sccInTreeSlots i=port := Fin.ext rfl
    rw [← same,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 38) : sccInTreeSlots i≠port := by
      intro same
      apply low
      rw [← same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have noQueue : port≠0 := (outside 0).symm
    have noGraph : port≠3 := (outside 3).symm
    have noPick : port≠37 := (outside 37).symm
    simp only [sccInTreeTapes,noQueue,noGraph,noPick,ite_false]

private noncomputable def sccInTreeStepRun {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) (suffix stored : SccInTreeWord) :
    let graph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let row := encodeSteinerUnaryCutRowStream [(v,componentLabel G v)]
    let reply := encodeSteinerUnaryCutRowStream (steinerSccInTreeArc G v).toList
    SccInTreeRun (sccInTreeCfg (some (.step SccInTreeStep.main)) (row++suffix) graph [] stored)
      (sccInTreeCfg (some (.transfer false)) suffix graph reply stored) (steinerUnarySccConnectorRowClock.eval (graph.length+row.length)) := by
  intro graph row reply
  let first := steinerUnarySccConnectorRowStart (row++suffix) graph
  let last := steinerUnarySccConnectorRowHalted suffix graph reply
  let extra := sccInTreeTapes [] [] [] stored
  let mount := StackIndexEmbedding.mountedReturn sccInTreeSlots sccInTreeTag (.transfer false) extra
  have native := StackIndexEmbedding.mountedReturn_run sccInTreeSlots sccInTreeTag (.transfer false) extra
    (base := SccInTreeStep.m) (host := sccInTreeProgram) (fun _ => rfl) (steinerUnarySccConnectorRowMachine_run_component G v suffix)
  have entered : mount first=sccInTreeCfg (some (.step SccInTreeStep.main)) (row++suffix) graph [] stored := by
    apply congrArg (fun tapes : SccInTreeTapes => (⟨some (.step SccInTreeStep.main),sccInTreeInitial,tapes⟩ : SccInTreeHost.Cfg))
    apply sccInTreeStepTapes (row++suffix) graph [] stored first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccInTreeCfg (some (.transfer false)) suffix graph reply stored := by
    apply congrArg (fun tapes : SccInTreeTapes => (⟨some (.transfer false),sccInTreeInitial,tapes⟩ : SccInTreeHost.Cfg))
    apply sccInTreeStepTapes suffix graph reply stored last.stk
    intro i
    fin_cases i <;> rfl
  change SccInTreeRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def sccInTreeStoreRun (queue graph picked stored : SccInTreeWord) :
    SccInTreeRun (sccInTreeCfg (some (.transfer false)) queue graph picked stored)
      (sccInTreeCfg (some .next) queue graph [] (picked.reverse++stored)) (picked.length+1) := by
  let tapes := sccInTreeTapes queue graph picked stored
  have run := (sccInTreeTransfer false).runAll (host := sccInTreeProgram) rfl picked tapes rfl rfl
  change SccInTreeRun (sccInTreeCfg (some (.transfer false)) queue graph picked stored)
    ⟨some .next,sccInTreeInitial,Function.update (Function.update tapes 38 (picked.reverse++stored)) 37 []⟩ (picked.length+1) at run
  simpa only [tapes,sccInTreeSetStored,sccInTreeSetPicked,sccInTreeCfg] using run

private def sccInTreeEmitRun (queue graph stored : SccInTreeWord) :
    SccInTreeRun (sccInTreeCfg (some (.transfer true)) queue graph [] stored)
      (steinerUnarySccInTreeHalted queue graph stored.reverse) (stored.length+1) := by
  let tapes := sccInTreeTapes queue graph [] stored
  have run := (sccInTreeTransfer true).runAll (host := sccInTreeProgram) rfl stored tapes rfl rfl
  change SccInTreeRun (sccInTreeCfg (some (.transfer true)) queue graph [] stored)
    ⟨none,sccInTreeInitial,Function.update (Function.update tapes 37 (stored.reverse++[])) 38 []⟩ (stored.length+1) at run
  simpa only [tapes,List.append_nil,sccInTreeSetPicked,sccInTreeSetStored,steinerUnarySccInTreeHalted,sccInTreeCfg] using run

private def sccInTreeLabelWords {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) : SccInTreeWord :=
  encodeSteinerUnaryCutRowStream (vertices.map fun v => (v,componentLabel G v))

private theorem sccInTreeLabelWords_cons {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) (vs : List (Fin n)) :
    sccInTreeLabelWords G (v::vs) = encodeSteinerUnaryCutRowStream [(v,componentLabel G v)]++sccInTreeLabelWords G vs := by
  exact sccInTreeRows_append [(v,componentLabel G v)] (vs.map fun u => (u,componentLabel G u))

private theorem sccInTreeRowLength {n : ℕ} (edge : SccInTreeArc n) :
    (encodeSteinerUnaryCutRowStream [edge]).length = edge.1.val+edge.2.val+2 := by
  rcases edge with ⟨a,b⟩
  simp only [encodeSteinerUnaryCutRowStream,List.length_map,List.map_cons,List.map_nil,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] from rfl,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

private theorem sccInTreeCountFits {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) :
    vertices.length ≤ (sccInTreeLabelWords G vertices).length := by
  induction vertices with
  | nil => exact Nat.zero_le _
  | cons v vs known =>
    rw [sccInTreeLabelWords_cons,List.length_append,sccInTreeRowLength,List.length_cons]
    omega

private theorem sccInTreePickFits {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) :
    (encodeSteinerUnaryCutRowStream (steinerSccInTreeArc G v).toList).length ≤ 2*n := by
  cases pick : steinerSccInTreeArc G v with
  | none => exact Nat.zero_le _
  | some edge =>
    change (encodeSteinerUnaryCutRowStream [edge]).length ≤ _
    rw [sccInTreeRowLength]
    have s := edge.1.isLt
    have t := edge.2.isLt
    omega

private theorem sccInTreeOutput_cons {n : ℕ} (G : Arcs (Fin n)) (v : Fin n) (vs : List (Fin n)) :
    encodeSteinerUnaryCutRowStream ((v::vs).filterMap (steinerSccInTreeArc G)) =
      encodeSteinerUnaryCutRowStream (steinerSccInTreeArc G v).toList++
        encodeSteinerUnaryCutRowStream (vs.filterMap (steinerSccInTreeArc G)) := by
  rw [← sccInTreeRows_append]
  cases picked : steinerSccInTreeArc G v <;> simp [picked]

private theorem sccInTreeOutputFits {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) :
    (encodeSteinerUnaryCutRowStream (vertices.filterMap (steinerSccInTreeArc G))).length ≤ (2*n)*vertices.length := by
  induction vertices with
  | nil => exact Nat.zero_le _
  | cons v vs known =>
    rw [sccInTreeOutput_cons,List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (sccInTreePickFits G v) known).trans_eq (Nat.add_comm _ _)

private theorem sccInTreeGraphFits {n : ℕ} (rows : List (Fin n × Fin n)) : n ≤ (steinerUnarySccConnectorGraphWord rows).length := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,List.length_map,
    encodeSteinerUnaryGraphQueryFrame_length]
  omega

private theorem sccInTreeClockMono {x y : ℕ} (fits : x≤y) :
    steinerUnarySccConnectorRowClock.eval x ≤ steinerUnarySccConnectorRowClock.eval y := by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def sccInTreeLoop {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) (suffix stored : SccInTreeWord) :
    let graph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let queue := encodeSteinerUnarySccInTreeQueue G vertices suffix
    let answer := (encodeSteinerUnaryCutRowStream (vertices.filterMap (steinerSccInTreeArc G))).reverse++stored
    let size := graph.length+(sccInTreeLabelWords G vertices).length
    SccInTreeRun (sccInTreeCfg (some .next) queue graph [] stored)
      (sccInTreeCfg (some (.transfer true)) suffix graph [] answer)
      ((steinerUnarySccConnectorRowClock.eval size+2*size+2)*vertices.length+1) := by
  induction vertices generalizing stored with
  | nil => exact sccInTreeDividerRun suffix _ stored
  | cons v vs ih =>
    intro graph queue answer size
    let remaining := encodeSteinerUnarySccInTreeQueue G vs suffix
    let row := encodeSteinerUnaryCutRowStream [(v,componentLabel G v)]
    let picked := encodeSteinerUnaryCutRowStream (steinerSccInTreeArc G v).toList
    let newer := picked.reverse++stored
    have gate := sccInTreeNextRun (v,componentLabel G v) remaining graph stored
    have step := sccInTreeStepRun G v remaining stored
    have save := sccInTreeStoreRun remaining graph picked stored
    have later := ih newer
    have run := sccInTreeThen (sccInTreeThen (sccInTreeThen gate step) save) later
    have framed : queue=row++remaining := sccInTreeQueue_cons G v vs suffix
    have collected : (encodeSteinerUnaryCutRowStream (vs.filterMap (steinerSccInTreeArc G))).reverse++newer=answer := by
      simp only [answer,sccInTreeOutput_cons,List.reverse_append,List.append_assoc,newer,picked]
    change SccInTreeRun (sccInTreeCfg (some .next) (row++remaining) graph [] stored)
      (sccInTreeCfg (some (.transfer true)) suffix graph []
        ((encodeSteinerUnaryCutRowStream (vs.filterMap (steinerSccInTreeArc G))).reverse++newer)) _ at run
    rw [← framed,collected] at run
    let current := graph.length+row.length
    let future := graph.length+(sccInTreeLabelWords G vs).length
    let per := steinerUnarySccConnectorRowClock.eval size+2*size+2
    have currentFits : current≤size := by
      dsimp only [current,size,row]
      rw [sccInTreeLabelWords_cons,List.length_append]
      omega
    have futureFits : future≤size := by
      dsimp only [future,size]
      rw [sccInTreeLabelWords_cons,List.length_append]
      omega
    have graphFits : n≤size := (sccInTreeGraphFits (steinerPresentArcQueries G)).trans (Nat.le_add_right _ _)
    have pickedFits : picked.length≤2*size := (sccInTreePickFits G v).trans (Nat.mul_le_mul_left 2 graphFits)
    have now : 1+steinerUnarySccConnectorRowClock.eval current+(picked.length+1)≤per := by
      have tick := sccInTreeClockMono currentFits
      dsimp only [per]
      omega
    have rest : (steinerUnarySccConnectorRowClock.eval future+2*future+2)*vs.length+1≤per*vs.length+1 := by
      apply Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_)
      have tick := sccInTreeClockMono futureFits
      dsimp only [per]
      omega
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change (1+steinerUnarySccConnectorRowClock.eval current+(picked.length+1))+
      ((steinerUnarySccConnectorRowClock.eval future+2*future+2)*vs.length+1)≤per*(v::vs).length+1
    calc
      _ ≤ per+(per*vs.length+1) := Nat.add_le_add now rest
      _ = _ := by simp only [List.length_cons,Nat.mul_succ]; omega

/-- Each vertex contributes at most one row of at most twice the vertex count in symbols. -/
theorem steinerUnarySccInTreeAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) :
    (encodeSteinerUnaryCutRowStream (vertices.filterMap (steinerSccInTreeArc G))).length ≤ (2*n)*vertices.length :=
  sccInTreeOutputFits G vertices

/-- Bound one connector call and transfer per vertex, followed by a single output reversal. -/
noncomputable def steinerUnarySccInTreeClock : Polynomial ℕ :=
  Polynomial.X*(steinerUnarySccConnectorRowClock+Polynomial.C 2*Polynomial.X+Polynomial.C 2)+Polynomial.C 2*Polynomial.X^2+Polynomial.C 2

/-- Return exactly the canonical inward connector rows in the supplied vertex order. -/
noncomputable def steinerUnarySccInTreeMachine_run {n : ℕ} (G : Arcs (Fin n)) (vertices : List (Fin n)) (suffix : SccInTreeWord) :
    let graph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let queue := encodeSteinerUnarySccInTreeQueue G vertices suffix
    let answer := encodeSteinerUnaryCutRowStream (vertices.filterMap (steinerSccInTreeArc G))
    let size := graph.length+(encodeSteinerUnaryCutRowStream (vertices.map (fun v => (v,componentLabel G v)))).length
    SccInTreeRun (steinerUnarySccInTreeStart queue graph) (steinerUnarySccInTreeHalted suffix graph answer)
      (steinerUnarySccInTreeClock.eval size) := by
  intro graph queue answer size
  have collect := sccInTreeLoop G vertices suffix []
  simp only [List.append_nil] at collect
  have emit := sccInTreeEmitRun suffix graph answer.reverse
  rw [List.reverse_reverse,List.length_reverse] at emit
  have run := sccInTreeThen collect emit
  have count : vertices.length≤size := (sccInTreeCountFits G vertices).trans (Nat.le_add_left _ _)
  have graphFits : n≤size := (sccInTreeGraphFits (steinerPresentArcQueries G)).trans (Nat.le_add_right _ _)
  have outputFits : answer.length≤2*size^2 := by
    rw [pow_two,← Nat.mul_assoc]
    exact (sccInTreeOutputFits G vertices).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 graphFits) count)
  let cost := steinerUnarySccConnectorRowClock.eval size+2*size+2
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change cost*vertices.length+1+(answer.length+1) ≤ _
  calc
    _ ≤ cost*size+1+(2*size^2+1) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ count) _) (Nat.add_le_add_right outputFits _)
    _ = _ := by
      simp only [cost,steinerUnarySccInTreeClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X]
      ring

end OnlineReachabilityPreservers
