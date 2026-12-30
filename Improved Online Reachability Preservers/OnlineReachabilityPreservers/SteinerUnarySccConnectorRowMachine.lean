import OnlineReachabilityPreservers.SteinerUnaryGraphFirstArcMachine
import OnlineReachabilityPreservers.SteinerUnarySccConnectorFrameMachine

/-! Compute the first arc for one component table row and retain the graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccConnectorRowSymbol := SteinerGraphSeedStartSymbol
private abbrev SccConnectorRowWord := List SccConnectorRowSymbol
private abbrev SccConnectorRowFrame := steinerUnarySccConnectorFrameMachine
private abbrev SccConnectorRowRoute := steinerUnaryGraphFirstArcMachine

private instance : Fintype SccConnectorRowSymbol := SccConnectorRowFrame.Γk₀Fin
private instance : Fintype SccConnectorRowFrame.Λ := SccConnectorRowFrame.ΛFin
private instance : Fintype SccConnectorRowFrame.σ := SccConnectorRowFrame.σFin
private instance : Fintype SccConnectorRowRoute.Λ := SccConnectorRowRoute.ΛFin
private instance : Fintype SccConnectorRowRoute.σ := SccConnectorRowRoute.σFin

private inductive SccConnectorRowLabel where
  | frame (state : SccConnectorRowFrame.Λ)
  | route (state : SccConnectorRowRoute.Λ)
  | clearTail
  deriving Fintype

private abbrev SccConnectorRowRegister := SccConnectorRowFrame.σ × SccConnectorRowRoute.σ
private abbrev SccConnectorRowCode := StackMachineTag.Program (Fin 38) SccConnectorRowSymbol
  SccConnectorRowLabel SccConnectorRowRegister
private def sccConnectorRowInitial : SccConnectorRowRegister := (SccConnectorRowFrame.initialState,SccConnectorRowRoute.initialState)

private def sccConnectorRowFramePorts : Fin 7 → Fin 38 := ![0,1,2,3,4,5,9]
private def sccConnectorRowFrameSlots : Fin 7 ↪ Fin 38 where
  toFun := sccConnectorRowFramePorts
  inj' := by
    change ∀ a b : Fin 7, sccConnectorRowFramePorts a=sccConnectorRowFramePorts b → a=b
    decide

private def sccConnectorRowRouteSlots : Fin 34 ↪ Fin 38 where
  toFun i := ⟨i.val+4,by have fit := i.isLt; omega⟩
  inj' := by
    intro a b equal
    exact Fin.ext (Nat.add_right_cancel (congrArg (Fin.val : Fin 38 → ℕ) equal))

private def sccConnectorRowFrameTag : StackMachineTag SccConnectorRowSymbol SccConnectorRowSymbol
    SccConnectorRowFrame.Λ SccConnectorRowLabel SccConnectorRowFrame.σ SccConnectorRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,SccConnectorRowRoute.initialState)
  readRegister := Prod.fst
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccConnectorRowRouteTag : StackMachineTag SccConnectorRowSymbol SccConnectorRowSymbol
    SccConnectorRowRoute.Λ SccConnectorRowLabel SccConnectorRowRoute.σ SccConnectorRowRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (SccConnectorRowFrame.initialState,r)
  readRegister := Prod.snd
  writeLabel := .route
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccConnectorRowProgram : SccConnectorRowLabel → SccConnectorRowCode
  | .frame state => StackIndexEmbedding.statement sccConnectorRowFrameSlots <|
      sccConnectorRowFrameTag.returningStatement (.route SccConnectorRowRoute.main) (SccConnectorRowFrame.m state)
  | .route state => StackIndexEmbedding.statement sccConnectorRowRouteSlots <|
      sccConnectorRowRouteTag.returningStatement .clearTail (SccConnectorRowRoute.m state)
  | .clearTail => pop 4 (fun _ seen => (seen,SccConnectorRowRoute.initialState)) <|
      branch (fun r => r.1.isSome) (load (fun _ => sccConnectorRowInitial) (goto fun _ => .clearTail)) halt

/-- Frame a connector route, compute its first arc, and discard the unused later rows. -/
abbrev steinerUnarySccConnectorRowMachine : FinTM2 where
  K := Fin 38
  k₀ := 0
  k₁ := 37
  Γ _ := SccConnectorRowSymbol
  Λ := SccConnectorRowLabel
  σ := SccConnectorRowRegister
  main := .frame SccConnectorRowFrame.main
  initialState := sccConnectorRowInitial
  m := sccConnectorRowProgram

private abbrev SccConnectorRowHost := steinerUnarySccConnectorRowMachine
private abbrev SccConnectorRowTapes := Fin 38 → SccConnectorRowWord
private structure SccConnectorRowFields where
  queue : SccConnectorRowWord := []
  graph : SccConnectorRowWord := []
  tail : SccConnectorRowWord := []
  input : SccConnectorRowWord := []
  answer : SccConnectorRowWord := []
private def sccConnectorRowTapes (f : SccConnectorRowFields) : SccConnectorRowTapes :=
  fun port => if port=0 then f.queue else if port=3 then f.graph else if port=4 then f.tail
    else if port=9 then f.input else if port=37 then f.answer else []
private def sccConnectorRowCfg (label : Option SccConnectorRowLabel) (f : SccConnectorRowFields) : SccConnectorRowHost.Cfg :=
  ⟨label,sccConnectorRowInitial,sccConnectorRowTapes f⟩
private abbrev SccConnectorRowRun (first last : SccConnectorRowHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccConnectorRowHost.step first (some last) ticks

/-- The next component row is on tape zero and the directed graph is on tape three. -/
def steinerUnarySccConnectorRowStart (queue graph : SccConnectorRowWord) : steinerUnarySccConnectorRowMachine.Cfg :=
  sccConnectorRowCfg (some (.frame SccConnectorRowFrame.main)) {queue,graph}

/-- The optional first edge and both reusable input words are kept on separate tapes. -/
def steinerUnarySccConnectorRowHalted (queue graph answer : SccConnectorRowWord) : steinerUnarySccConnectorRowMachine.Cfg :=
  sccConnectorRowCfg none {queue,graph,answer}

private def sccConnectorRowThen {first middle last : SccConnectorRowHost.Cfg} {x y : ℕ}
    (before : SccConnectorRowRun first middle x) (after : SccConnectorRowRun middle last y) :
    SccConnectorRowRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccConnectorRowFrameTapes (q g entered : SccConnectorRowWord) (t : Fin 7 → SccConnectorRowWord)
    (active : ∀ i, t i = sccConnectorRowTapes {queue := q,graph := g,input := entered} (sccConnectorRowFrameSlots i)) :
    StackIndexEmbedding.tapesAt sccConnectorRowFrameSlots (fun i => (t i).map id) (fun _ => []) =
      sccConnectorRowTapes {queue := q,graph := g,input := entered} := by
  funext port
  by_cases used : ∃ i, sccConnectorRowFrameSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 7) : sccConnectorRowFrameSlots i≠port := fun same => used ⟨i,same⟩
    have noQueue : port≠0 := (outside 0).symm
    have noGraph : port≠3 := (outside 3).symm
    have noInput : port≠9 := (outside 6).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccConnectorRowTapes,noQueue,noGraph,noInput,ite_false,ite_self]

private noncomputable def sccConnectorRowRunFrame {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n)
    (suffix : SccConnectorRowWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let fields := encodeSteinerUnaryCutRowStream [(source,target)]
    let input := encodeSteinerUnaryGraphShortestPath graph source target
    SccConnectorRowRun (steinerUnarySccConnectorRowStart (fields++suffix) word)
      (sccConnectorRowCfg (some (.route SccConnectorRowRoute.main)) {queue := suffix,graph := word,input})
      (steinerUnarySccConnectorFrameClock.eval (word.length+fields.length)) := by
  intro word fields input
  let first := steinerUnarySccConnectorFrameStart (fields++suffix) word
  let last := steinerUnarySccConnectorFrameHalted suffix word input
  let next := SccConnectorRowLabel.route SccConnectorRowRoute.main
  let mount := StackIndexEmbedding.mountedReturn sccConnectorRowFrameSlots sccConnectorRowFrameTag next (fun _ => [])
  have native := StackIndexEmbedding.mountedReturn_run sccConnectorRowFrameSlots sccConnectorRowFrameTag next (fun _ => [])
    (base := SccConnectorRowFrame.m) (host := sccConnectorRowProgram) (fun _ => rfl)
    (steinerUnarySccConnectorFrameMachine_run graph source target suffix)
  have entered : mount first=steinerUnarySccConnectorRowStart (fields++suffix) word := by
    apply congrArg (fun t : SccConnectorRowTapes => (⟨some (.frame SccConnectorRowFrame.main),sccConnectorRowInitial,t⟩ :
      SccConnectorRowHost.Cfg))
    apply sccConnectorRowFrameTapes (fields++suffix) word [] first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccConnectorRowCfg (some next) {queue := suffix,graph := word,input} := by
    apply congrArg (fun t : SccConnectorRowTapes => (⟨some next,sccConnectorRowInitial,t⟩ : SccConnectorRowHost.Cfg))
    apply sccConnectorRowFrameTapes suffix word input last.stk
    intro i
    fin_cases i <;> rfl
  change SccConnectorRowRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private theorem sccConnectorRowRouteTapes (f : SccConnectorRowFields) (t : Fin 34 → SccConnectorRowWord)
    (active : ∀ i, t i = sccConnectorRowTapes f (sccConnectorRowRouteSlots i)) :
    StackIndexEmbedding.tapesAt sccConnectorRowRouteSlots (fun i => (t i).map id)
      (sccConnectorRowTapes {queue := f.queue,graph := f.graph}) = sccConnectorRowTapes f := by
  funext port
  by_cases high : 4 ≤ port.val
  · let i : Fin 34 := ⟨port.val-4,by have hi := port.isLt; omega⟩
    have mapped : sccConnectorRowRouteSlots i=port := by
      apply Fin.ext
      change port.val-4+4=port.val
      omega
    rw [← mapped,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 34) : sccConnectorRowRouteSlots i≠port := by
      intro same
      apply high
      rw [← same]
      change 4 ≤ i.val+4
      omega
    have noTail : port≠4 := (outside 0).symm
    have noInput : port≠9 := (outside 5).symm
    have noAnswer : port≠37 := (outside 33).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccConnectorRowTapes,noTail,noInput,noAnswer,ite_false]

private noncomputable def sccConnectorRowRunRoute {input tail answer : SccConnectorRowWord} {bound : ℕ}
    (route : EvalsToInTime SccConnectorRowRoute.step (initList SccConnectorRowRoute input)
      (some (steinerUnaryGraphFirstArcHalted tail answer)) bound) (q g : SccConnectorRowWord) :
    SccConnectorRowRun (sccConnectorRowCfg (some (.route SccConnectorRowRoute.main)) {queue := q,graph := g,input})
      (sccConnectorRowCfg (some .clearTail) {queue := q,graph := g,tail,answer}) bound := by
  let first := initList SccConnectorRowRoute input
  let last := steinerUnaryGraphFirstArcHalted tail answer
  let extra := sccConnectorRowTapes {queue := q,graph := g}
  let mount := StackIndexEmbedding.mountedReturn sccConnectorRowRouteSlots sccConnectorRowRouteTag .clearTail extra
  have native := StackIndexEmbedding.mountedReturn_run sccConnectorRowRouteSlots sccConnectorRowRouteTag .clearTail extra
    (base := SccConnectorRowRoute.m) (host := sccConnectorRowProgram) (fun _ => rfl) route
  have entered : mount first=sccConnectorRowCfg (some (.route SccConnectorRowRoute.main)) {queue := q,graph := g,input} := by
    apply congrArg (fun t : SccConnectorRowTapes => (⟨some (.route SccConnectorRowRoute.main),sccConnectorRowInitial,t⟩ :
      SccConnectorRowHost.Cfg))
    apply sccConnectorRowRouteTapes {queue := q,graph := g,input} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccConnectorRowCfg (some .clearTail) {queue := q,graph := g,tail,answer} := by
    apply congrArg (fun t : SccConnectorRowTapes => (⟨some .clearTail,sccConnectorRowInitial,t⟩ : SccConnectorRowHost.Cfg))
    apply sccConnectorRowRouteTapes {queue := q,graph := g,tail,answer} last.stk
    intro i
    fin_cases i <;> rfl
  change SccConnectorRowRun (mount first) (mount last) bound at native
  rw [entered,returned] at native
  exact native

private theorem sccConnectorRowReplaceTail (f : SccConnectorRowFields) (tail : SccConnectorRowWord) :
    Function.update (sccConnectorRowTapes f) 4 tail = sccConnectorRowTapes {f with tail} := by
  funext i
  by_cases atTail : i=4
  · subst i
    rfl
  · simp [sccConnectorRowTapes,atTail]

private def sccConnectorRowClear (q g tail answer : SccConnectorRowWord) :
    SccConnectorRowRun (sccConnectorRowCfg (some .clearTail) {queue := q,graph := g,tail,answer})
      (steinerUnarySccConnectorRowHalted q g answer) (tail.length+1) := by
  induction tail with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,sccConnectorRowInitial,
      Function.update (sccConnectorRowTapes {queue := q,graph := g,answer}) 4 []⟩ : SccConnectorRowHost.Cfg) = _
    rw [sccConnectorRowReplaceTail]
    rfl
  | cons symbol tail known =>
    have drop : SccConnectorRowRun (sccConnectorRowCfg (some .clearTail) {queue := q,graph := g,tail := symbol::tail,answer})
        (sccConnectorRowCfg (some .clearTail) {queue := q,graph := g,tail,answer}) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change some (⟨some .clearTail,sccConnectorRowInitial,
        Function.update (sccConnectorRowTapes {queue := q,graph := g,tail := symbol::tail,answer}) 4 tail⟩ : SccConnectorRowHost.Cfg) = _
      rw [sccConnectorRowReplaceTail]
      rfl
    simpa only [List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using sccConnectorRowThen drop known

private theorem sccConnectorRowInputLength {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    (encodeSteinerUnaryGraphShortestPath graph source target).length =
      (steinerUnarySccConnectorGraphWord graph).length+(encodeSteinerUnaryCutRowStream [(source,target)]).length := by
  simp only [encodeSteinerUnaryGraphShortestPath,encodeSteinerUnaryGraphHopLookup,steinerUnarySccConnectorGraphWord,
    List.length_map,List.length_append,encodeSteinerUnaryRoundPriorVector_length,encodeSteinerUnaryCutRowStream,List.map_cons,
    steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,show encodeSteinerUnaryArcRows [] = [] from rfl,List.map_nil,
    List.length_replicate,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  omega

private theorem sccConnectorRowCodeLength {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryPathHeadRows (rows.map steinerUnaryArcValues)).length ≤ (2*n)*rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest known =>
    have source := row.1.isLt
    have target := row.2.isLt
    simp only [encodeSteinerUnaryPathHeadRows,List.length_map] at known ⊢
    rw [List.map_cons,show steinerUnaryArcValues row = (row.1.val,row.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
    omega

private theorem sccConnectorRowTailBound {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n) :
    let path := (steinerShortestPathFromHopColumn graph (fun v => hops graph.toFinset v target) source target).map
      (List.map steinerUnaryArcValues)
    let size := (encodeSteinerUnaryGraphShortestPath graph source target).length
    (encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)).length ≤ 2*size^2 := by
  intro path size
  have header : n ≤ (steinerUnarySccConnectorGraphWord graph).length := by
    simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,List.length_map,
      encodeSteinerUnaryGraphQueryFrame_length]
    omega
  have fits : n ≤ size := by
    dsimp only [size]
    rw [sccConnectorRowInputLength]
    exact header.trans (Nat.le_add_right _ _)
  rcases steinerShortestPathFromHopColumn_spec graph (fun v => hops graph.toFinset v target) source target
      (fun _ => rfl) with ⟨missing,_⟩ | ⟨rows,found,walk,hopsEq,_⟩
  · simp only [path,missing,Option.map_none,Option.getD_none,List.drop_nil]
    exact Nat.zero_le _
  · have rowsFit : rows.length ≤ n := by
      rw [hopsEq]
      simpa only [Fintype.card_fin] using (hops_spec walk.1.reachable).1
    have tailFits : (rows.drop 1).length ≤ n := by
      rw [List.length_drop]
      exact (Nat.sub_le _ _).trans rowsFit
    dsimp only [path]
    rw [found,Option.map_some,Option.getD_some,← List.map_drop]
    rw [pow_two,← Nat.mul_assoc]
    exact (sccConnectorRowCodeLength _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 fits) (tailFits.trans fits))

/-- Bound framing, native route computation and clearing its unused tail. -/
noncomputable def steinerUnarySccConnectorRowClock : Polynomial ℕ :=
  steinerUnarySccConnectorFrameClock+steinerUnaryGraphFirstArcClock+Polynomial.C 2*Polynomial.X^2+Polynomial.C 1

/-- Read one complete row and return the exact optional first arc, with all scratch cleared. -/
noncomputable def steinerUnarySccConnectorRowMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) (source target : Fin n)
    (suffix : SccConnectorRowWord) :
    let word := steinerUnarySccConnectorGraphWord graph
    let row := encodeSteinerUnaryCutRowStream [(source,target)]
    let path := (steinerShortestPathFromHopColumn graph (fun v => hops graph.toFinset v target) source target).map
      (List.map steinerUnaryArcValues)
    let answer := encodeSteinerUnaryPathHeadRows (path.bind List.head?).toList
    SccConnectorRowRun (steinerUnarySccConnectorRowStart (row++suffix) word)
      (steinerUnarySccConnectorRowHalted suffix word answer) (steinerUnarySccConnectorRowClock.eval (word.length+row.length)) := by
  intro word row path answer
  let tail := encodeSteinerUnaryPathHeadRows ((path.getD []).drop 1)
  have frame := sccConnectorRowRunFrame graph source target suffix
  have native := sccConnectorRowRunRoute (steinerUnaryGraphFirstArcMachine_run graph source target) suffix word
  have clear := sccConnectorRowClear suffix word tail answer
  have bounds := sccConnectorRowTailBound graph source target
  have both := sccConnectorRowThen (sccConnectorRowThen frame native) clear
  change tail.length ≤ 2*(encodeSteinerUnaryGraphShortestPath graph source target).length^2 at bounds
  change SccConnectorRowRun (steinerUnarySccConnectorRowStart (row++suffix) word)
    (steinerUnarySccConnectorRowHalted suffix word answer) (steinerUnarySccConnectorFrameClock.eval (word.length+row.length)+
      steinerUnaryGraphFirstArcClock.eval (encodeSteinerUnaryGraphShortestPath graph source target).length+(tail.length+1)) at both
  have width : (encodeSteinerUnaryGraphShortestPath graph source target).length = word.length+row.length :=
    sccConnectorRowInputLength graph source target
  rw [width] at both bounds
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccConnectorRowClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- On the canonical graph, a true component table row yields the exact deterministic connector. -/
noncomputable def steinerUnarySccConnectorRowMachine_run_component {n : ℕ} (G : Arcs (Fin n)) (source : Fin n)
    (suffix : SccConnectorRowWord) :
    let target := componentLabel G source
    let graph := steinerPresentArcQueries G
    let word := steinerUnarySccConnectorGraphWord graph
    let row := encodeSteinerUnaryCutRowStream [(source,target)]
    let answer := encodeSteinerUnaryCutRowStream (steinerSccInTreeArc G source).toList
    SccConnectorRowRun (steinerUnarySccConnectorRowStart (row++suffix) word)
      (steinerUnarySccConnectorRowHalted suffix word answer) (steinerUnarySccConnectorRowClock.eval (word.length+row.length)) := by
  intro target graph word row answer
  have edges : graph.toFinset=G := by
    ext e
    exact List.mem_toFinset.trans (steinerPresentArcQueries_mem G e)
  have route : steinerShortestPathFromHopColumn graph (fun v => hops graph.toFinset v target) source target =
      routePath G source target := by
    rw [edges]
    exact steinerShortestPathFromHopColumn_canonical G source target
  have native := steinerUnarySccConnectorRowMachine_run graph source target suffix
  dsimp only at native
  rw [route] at native
  have head : (((routePath G source target).map (List.map steinerUnaryArcValues)).bind List.head?).toList =
      (steinerSccInTreeArc G source).toList.map steinerUnaryArcValues := by
    change _ = ((routePath G source target).bind List.head?).toList.map steinerUnaryArcValues
    cases routePath G source target with
    | none => rfl
    | some rows => cases rows <;> rfl
  rw [head] at native
  exact native

end OnlineReachabilityPreservers
