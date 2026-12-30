import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryPriorityPathLoopMachine
import OnlineReachabilityPreservers.SteinerUnaryTargetReachFlagsMachine

/-! Compute the target flags from the full graph before following the priority path. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphPathArc (n : ℕ) := Fin n × Fin n
private abbrev GraphPathSymbol := SteinerGraphSeedStartSymbol
private abbrev GraphPathWord := List GraphPathSymbol
private abbrev GraphPathReach := steinerUnaryTargetReachFlagsMachine
private abbrev GraphPathWalk := steinerUnaryPriorityPathLoopMachine

private instance : DecidableEq GraphPathSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype GraphPathSymbol := GraphPathWalk.Γk₀Fin
private instance : Fintype GraphPathReach.Λ := GraphPathReach.ΛFin
private instance : Fintype GraphPathReach.σ := GraphPathReach.σFin
private instance : Fintype GraphPathWalk.Λ := GraphPathWalk.ΛFin
private instance : Fintype GraphPathWalk.σ := GraphPathWalk.σFin

private inductive GraphPathLabel where
  | copy | restore | putRanks
  | reach (state : GraphPathReach.Λ)
  | walk (state : GraphPathWalk.Λ)
  | finish
  deriving Fintype

private abbrev GraphPathRegister := Option GraphPathSymbol × GraphPathReach.σ × GraphPathWalk.σ
private abbrev GraphPathProgram := StackMachineTag.Program (Fin 81) GraphPathSymbol GraphPathLabel GraphPathRegister
private def graphPathInitial : GraphPathRegister := (none,GraphPathReach.initialState,GraphPathWalk.initialState)
private def graphPathRecord (seen : Option GraphPathSymbol) : GraphPathRegister := (seen,graphPathInitial.2)

private def graphPathReachPorts (p : Fin 41) : Fin 81 :=
  if p=0 then 37 else if p=37 then 16 else if p=38 then 36 else if p=40 then 29
  else ⟨p.val+40,Nat.add_lt_add_right p.isLt 40⟩

private def graphPathReachSlots : Fin 41 ↪ Fin 81 where
  toFun := graphPathReachPorts
  inj' := by
    change ∀ a b : Fin 41, graphPathReachPorts a=graphPathReachPorts b → a=b
    decide

private def graphPathWalkSlots : Fin 36 ↪ Fin 81 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 81 → ℕ) eq)

private def graphPathReachTag : StackMachineTag GraphPathSymbol GraphPathSymbol
    GraphPathReach.Λ GraphPathLabel GraphPathReach.σ GraphPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,GraphPathWalk.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .reach
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphPathWalkTag : StackMachineTag GraphPathSymbol GraphPathSymbol
    GraphPathWalk.Λ GraphPathLabel GraphPathWalk.σ GraphPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,GraphPathReach.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .walk
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphPathCopy : StackWordCopy (Fin 81) GraphPathSymbol GraphPathLabel GraphPathRegister where
  source := 15
  scratch := 39
  destination := 38
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .putRanks
  initial := graphPathInitial
  record := graphPathRecord
  read := Prod.fst
  read_record _ := rfl

private def graphPathPutRanks : StackPrefixMove (Fin 81) GraphPathSymbol GraphPathLabel GraphPathRegister where
  source := 38
  destination := 37
  apart := by decide
  delimiter := none
  insert := []
  again := .putRanks
  after := some (.reach GraphPathReach.main)
  initial := graphPathInitial
  record := graphPathRecord
  read := Prod.fst
  read_record _ := rfl

private def graphPathProgram : GraphPathLabel → GraphPathProgram
  | .copy => graphPathCopy.scanCode
  | .restore => graphPathCopy.restorePart.code
  | .putRanks => graphPathPutRanks.code
  | .reach state => StackIndexEmbedding.statement graphPathReachSlots <|
      graphPathReachTag.returningStatement (.walk GraphPathWalk.main) (GraphPathReach.m state)
  | .walk state => StackIndexEmbedding.statement graphPathWalkSlots <|
      graphPathWalkTag.returningStatement .finish (GraphPathWalk.m state)
  | .finish => halt

/-- Compute reachability from the full graph and run the old-edge-first path loop. -/
abbrev steinerUnaryPriorityGraphPathMachine : FinTM2 where
  K := Fin 81
  k₀ := 11
  k₁ := 35
  Γ _ := GraphPathSymbol
  Λ := GraphPathLabel
  σ := GraphPathRegister
  m := graphPathProgram
  main := .copy
  initialState := graphPathInitial

private abbrev GraphPathHost := steinerUnaryPriorityGraphPathMachine
private abbrev GraphPathTapes := Fin 81 → GraphPathWord
private structure GraphPathFields where
  old : GraphPathWord := []
  current : GraphPathWord := []
  full : GraphPathWord := []
  ranks : GraphPathWord := []
  reach : GraphPathWord := []
  target : GraphPathWord := []
  fuel : GraphPathWord := []
  output : GraphPathWord := []
  raw : GraphPathWord := []
  queue : GraphPathWord := []
  reversed : GraphPathWord := []

private def graphPathTapes (f : GraphPathFields) : GraphPathTapes := fun p =>
  if p=8 then f.old else if p=11 then f.current else if p=14 then f.full else if p=15 then f.ranks
  else if p=16 then f.reach else if p=29 then f.target else if p=30 then f.fuel else if p=35 then f.output
  else if p=36 then f.raw else if p=37 then f.queue else if p=38 then f.reversed else []
private def graphPathCfg (label : Option GraphPathLabel) (f : GraphPathFields) : GraphPathHost.Cfg :=
  ⟨label,graphPathInitial,graphPathTapes f⟩
private abbrev GraphPathRun (first last : GraphPathHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphPathHost.step first (some last) ticks

/-- Start from the full graph in header-bearing and bare form and a complete rank schedule. -/
def steinerUnaryPriorityGraphPathStart (old full raw current target ranks fuel : GraphPathWord) : GraphPathHost.Cfg :=
  graphPathCfg (some .copy) {old,current,full,ranks,target,fuel,raw}

/-- Return the encoded path and retain both graph representations, the target flags and ranks. -/
def steinerUnaryPriorityGraphPathHalted (old full raw target ranks reach output : GraphPathWord) : GraphPathHost.Cfg :=
  graphPathCfg none {old,full,raw,target,ranks,reach,output}

private def graphPathThen {first middle last : GraphPathHost.Cfg} {x y : ℕ}
    (before : GraphPathRun first middle x) (after : GraphPathRun middle last y) :
    GraphPathRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem graphPathSetReversed (f : GraphPathFields) (word : GraphPathWord) :
    Function.update (graphPathTapes f) 38 word=graphPathTapes {f with reversed := word} := by
  funext p
  by_cases same : p=38
  · subst p
    rfl
  · simp [graphPathTapes,same]

private theorem graphPathSetQueue (f : GraphPathFields) (word : GraphPathWord) :
    Function.update (graphPathTapes f) 37 word=graphPathTapes {f with queue := word} := by
  funext p
  by_cases same : p=37
  · subst p
    rfl
  · simp [graphPathTapes,same]

private def graphPathCopyRun (f : GraphPathFields) (emptyQueue : f.queue=[]) (emptyReversed : f.reversed=[]) :
    GraphPathRun (graphPathCfg (some .copy) f)
      (graphPathCfg (some (.reach GraphPathReach.main)) {f with queue := f.ranks}) (3*f.ranks.length+3) := by
  let copied := {f with reversed := f.ranks.reverse}
  have first := graphPathCopy.run (host := graphPathProgram) rfl rfl f.ranks (graphPathTapes f) rfl rfl
  change GraphPathRun (graphPathCfg (some .copy) f)
    ⟨some .putRanks,graphPathInitial,Function.update (graphPathTapes f) 38 (f.ranks.reverse++f.reversed)⟩
    (2*f.ranks.length+2) at first
  rw [emptyReversed,List.append_nil,graphPathSetReversed] at first
  have put := graphPathPutRanks.runAll (host := graphPathProgram) rfl f.ranks.reverse (graphPathTapes copied) rfl rfl
  change GraphPathRun (graphPathCfg (some .putRanks) copied)
    ⟨some (.reach GraphPathReach.main),graphPathInitial,Function.update
      (Function.update (graphPathTapes copied) 37 ([]++f.ranks.reverse.reverse++f.queue)) 38 []⟩
    (f.ranks.reverse.length+1) at put
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,emptyQueue,List.append_nil,
    graphPathSetQueue,graphPathSetReversed] at put
  have same : {{copied with queue := f.ranks} with reversed := []} = {f with queue := f.ranks} := by
    simp [copied,emptyReversed]
  rw [same] at put
  have all := graphPathThen first put
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem graphPathReachTapes (f : GraphPathFields) (t : Fin 41 → GraphPathWord)
    (atSlots : ∀ i, t i=graphPathTapes f (graphPathReachSlots i)) :
    StackIndexEmbedding.tapesAt graphPathReachSlots (fun i => (t i).map id)
      (graphPathTapes {f with reach := [],target := [],raw := [],queue := []})=graphPathTapes f := by
  funext p
  by_cases used : ∃ i, graphPathReachSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 41) : graphPathReachSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [graphPathTapes,show p≠16 from (outside 37).symm,show p≠29 from (outside 40).symm,
      show p≠36 from (outside 38).symm,show p≠37 from (outside 0).symm,ite_false]

private theorem graphPathWalkTapes (f : GraphPathFields) (t : Fin 36 → GraphPathWord)
    (atSlots : ∀ i, t i=graphPathTapes f (graphPathWalkSlots i)) :
    StackIndexEmbedding.tapesAt graphPathWalkSlots (fun i => (t i).map id)
      (graphPathTapes {raw := f.raw,queue := f.queue,reversed := f.reversed})=graphPathTapes f := by
  funext p
  by_cases low : p.val<36
  · let i : Fin 36 := ⟨p.val,low⟩
    have eq : graphPathWalkSlots i=p := Fin.ext rfl
    rw [←eq,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 36) : graphPathWalkSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [graphPathTapes,show p≠8 from (outside 8).symm,show p≠11 from (outside 11).symm,
      show p≠14 from (outside 14).symm,show p≠15 from (outside 15).symm,
      show p≠16 from (outside 16).symm,show p≠29 from (outside 29).symm,show p≠30 from (outside 30).symm,
      show p≠35 from (outside 35).symm,ite_false]

private noncomputable def graphPathReachRun {n : ℕ} (graph : List (GraphPathArc n)) (target : Fin n)
    (old full source fuel : GraphPathWord) :
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let raw := steinerUnarySccConnectorGraphWord graph
    let key := encodeSteinerUnaryPriorityQueryKey target.val
    let answer := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    GraphPathRun (graphPathCfg (some (.reach GraphPathReach.main))
        {old,full,raw,current := source,target := key,ranks,queue := ranks,fuel})
      (graphPathCfg (some (.walk GraphPathWalk.main)) {old,full,raw,current := source,target := key,ranks,reach := answer,fuel})
      (steinerUnaryTargetReachFlagsClock.eval (raw.length+ranks.length+key.length)) := by
  intro ranks raw key answer
  let first := steinerUnaryTargetReachFlagsStart ranks raw key
  let last := steinerUnaryTargetReachFlagsHalted raw key answer
  let extra := graphPathTapes {old,full,current := source,ranks,fuel}
  let next := GraphPathLabel.walk GraphPathWalk.main
  let mount := StackIndexEmbedding.mountedReturn graphPathReachSlots graphPathReachTag next extra
  have child := StackIndexEmbedding.mountedReturn_run graphPathReachSlots graphPathReachTag next extra
    (base := GraphPathReach.m) (host := graphPathProgram) (fun _ => rfl)
    (steinerUnaryTargetReachFlagsMachine_run graph target)
  have entered : mount first = graphPathCfg (some (.reach GraphPathReach.main))
      {old,full,raw,current := source,target := key,ranks,queue := ranks,fuel} := by
    apply congrArg (fun t : GraphPathTapes => (⟨some (.reach GraphPathReach.main),graphPathInitial,t⟩ : GraphPathHost.Cfg))
    apply graphPathReachTapes {old,full,raw,current := source,target := key,ranks,queue := ranks,fuel} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = graphPathCfg (some next)
      {old,full,raw,current := source,target := key,ranks,reach := answer,fuel} := by
    apply congrArg (fun t : GraphPathTapes => (⟨some next,graphPathInitial,t⟩ : GraphPathHost.Cfg))
    apply graphPathReachTapes {old,full,raw,current := source,target := key,ranks,reach := answer,fuel} last.stk
    intro i
    fin_cases i <;> rfl
  change GraphPathRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def graphPathWalkRun {n : ℕ} (graph old : List (GraphPathArc n))
    (source target : Fin n) (fuel : ℕ) (raw : GraphPathWord) :
    let H := encodeSteinerUnaryCutRowStream old
    let G := encodeSteinerUnaryCutRowStream graph
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let budget := encodeSteinerUnaryPriorityPathFuel fuel
    let route := growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target fuel source
    let answer := encodeSteinerUnaryPriorityPathAnswer [] route
    GraphPathRun (graphPathCfg (some (.walk GraphPathWalk.main))
        {old := H,full := G,raw,current := u,target := t,ranks,reach,fuel := budget})
      (graphPathCfg (some .finish) {old := H,full := G,raw,target := t,ranks,reach,output := answer})
      (steinerUnaryPriorityPathLoopClock.eval (H.length+G.length+ranks.length+reach.length+t.length+u.length+budget.length)) := by
  intro H G u t ranks reach budget route answer
  let first := steinerUnaryPriorityPathLoopStart H G u ranks reach t budget []
  let last := steinerUnaryPriorityPathLoopHalted H G ranks reach t answer
  let extra := graphPathTapes {raw}
  let mount := StackIndexEmbedding.mountedReturn graphPathWalkSlots graphPathWalkTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run graphPathWalkSlots graphPathWalkTag .finish extra
    (base := GraphPathWalk.m) (host := graphPathProgram) (fun _ => rfl)
    (steinerUnaryPriorityPathLoopMachine_run graph old source target fuel)
  have entered : mount first = graphPathCfg (some (.walk GraphPathWalk.main))
      {old := H,full := G,raw,current := u,target := t,ranks,reach,fuel := budget} := by
    apply congrArg (fun t : GraphPathTapes => (⟨some (.walk GraphPathWalk.main),graphPathInitial,t⟩ : GraphPathHost.Cfg))
    apply graphPathWalkTapes {old := H,full := G,raw,current := u,target := t,ranks,reach,fuel := budget} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = graphPathCfg (some .finish) {old := H,full := G,raw,target := t,ranks,reach,output := answer} := by
    apply congrArg (fun t : GraphPathTapes => (⟨some .finish,graphPathInitial,t⟩ : GraphPathHost.Cfg))
    apply graphPathWalkTapes {old := H,full := G,raw,target := t,ranks,reach,output := answer} last.stk
    intro i
    fin_cases i <;> rfl
  change GraphPathRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem graphPathClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

/-- Pay for preparing one target's flags and for the full length-bounded priority walk. -/
noncomputable def steinerUnaryPriorityGraphPathClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryTargetReachFlagsClock+steinerUnaryPriorityPathLoopClock.comp (Polynomial.C 2*X)+
    Polynomial.C 3*X+Polynomial.C 4

/-- Compute flags on the graph and return its exact priority path using the frozen purchased adjacency. -/
noncomputable def steinerUnaryPriorityGraphPathMachine_run {n : ℕ} (graph old : List (GraphPathArc n))
    (source target : Fin n) (fuel : ℕ) :
    let H := encodeSteinerUnaryCutRowStream old
    let G := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let budget := encodeSteinerUnaryPriorityPathFuel fuel
    let answer := encodeSteinerUnaryPriorityPathAnswer []
      (growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target fuel source)
    let size := H.length+G.length+raw.length+u.length+t.length+ranks.length+budget.length
    GraphPathRun (steinerUnaryPriorityGraphPathStart H G raw u t ranks budget)
      (steinerUnaryPriorityGraphPathHalted H G raw t ranks reach answer)
      (steinerUnaryPriorityGraphPathClock.eval size) := by
  intro H G raw u t ranks reach budget answer size
  let start : GraphPathFields := {old := H,full := G,raw,current := u,target := t,ranks,fuel := budget}
  have copy := graphPathCopyRun start rfl rfl
  have flags := graphPathReachRun graph target H G u budget
  have walk := graphPathWalkRun graph old source target fuel raw
  have stop : GraphPathRun (graphPathCfg (some .finish) {old := H,full := G,raw,target := t,ranks,reach,output := answer})
      (steinerUnaryPriorityGraphPathHalted H G raw t ranks reach answer) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := graphPathThen (graphPathThen (graphPathThen copy flags) walk) stop
  have length : reach.length=n := by
    simp [reach,steinerUnaryGraphReachBatchAnswer,steinerUnaryPriorityReachQueries]
  have rankCount : n≤ranks.length := by
    simpa only [ranks,List.length_finRange] using steinerUnaryPriorityQueryCandidateCount_le (List.finRange n)
  have reachSize : raw.length+ranks.length+t.length≤size := by dsimp only [size]; omega
  have walkSize : H.length+G.length+ranks.length+reach.length+t.length+u.length+budget.length≤2*size := by
    dsimp only [size]
    omega
  have flagsCost := graphPathClockMono steinerUnaryTargetReachFlagsClock reachSize
  have walkCost := graphPathClockMono steinerUnaryPriorityPathLoopClock walkSize
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 3*ranks.length+3+steinerUnaryTargetReachFlagsClock.eval (raw.length+ranks.length+t.length)+
    steinerUnaryPriorityPathLoopClock.eval (H.length+G.length+ranks.length+reach.length+t.length+u.length+budget.length)+1≤_
  simp only [steinerUnaryPriorityGraphPathClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  dsimp only [size] at *
  omega

end OnlineReachabilityPreservers
