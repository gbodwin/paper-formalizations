import OnlineReachabilityPreservers.SteinerUnaryPriorityRawGraphPathMachine
import OnlineReachabilityPreservers.SteinerUnarySccAdjacencyRowsMachine

/-! Run the priority search, then insert the chosen path into the purchased adjacency. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityForwardArc (n : ℕ) := Fin n × Fin n
private abbrev PriorityForwardSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityForwardWord := List PriorityForwardSymbol
private abbrev PriorityForwardPath := steinerUnaryPriorityRawGraphPathMachine
private abbrev PriorityForwardInsert := steinerUnarySccAdjacencyRowsMachine
private def priorityForwardSuccess : PriorityForwardSymbol := .inl ()
private def priorityForwardDivider : PriorityForwardSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq PriorityForwardSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityForwardSymbol := PriorityForwardPath.Γk₀Fin
private instance : Fintype PriorityForwardPath.Λ := PriorityForwardPath.ΛFin
private instance : Fintype PriorityForwardPath.σ := PriorityForwardPath.σFin
private instance : Fintype PriorityForwardInsert.Λ := PriorityForwardInsert.ΛFin
private instance : Fintype PriorityForwardInsert.σ := PriorityForwardInsert.σFin

private inductive PriorityForwardLabel where
  | path (state : PriorityForwardPath.Λ)
  | inspect | copy | restore | frame | unreverse | remark
  | insert (state : PriorityForwardInsert.Λ)
  | finish
  deriving Fintype

private abbrev PriorityForwardRegister := Option PriorityForwardSymbol × PriorityForwardPath.σ × PriorityForwardInsert.σ
private abbrev PriorityForwardCode := StackMachineTag.Program (Fin 94) PriorityForwardSymbol PriorityForwardLabel PriorityForwardRegister
private def priorityForwardInitial : PriorityForwardRegister := (none,PriorityForwardPath.initialState,PriorityForwardInsert.initialState)
private def priorityForwardRecord (seen : Option PriorityForwardSymbol) : PriorityForwardRegister := (seen,priorityForwardInitial.2)
private def priorityForwardGoto (state : PriorityForwardLabel) : PriorityForwardCode :=
  load (fun _ => priorityForwardInitial) (goto fun _ => state)

private def priorityForwardPathSlots : Fin 84 ↪ Fin 94 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 94 → ℕ) eq)

private def priorityForwardInsertPorts (p : Fin 11) : Fin 94 := ![85,86,87,88,89,90,91,8,84,92,93] p
private def priorityForwardInsertSlots : Fin 11 ↪ Fin 94 where
  toFun := priorityForwardInsertPorts
  inj' := by
    change ∀ a b : Fin 11, priorityForwardInsertPorts a=priorityForwardInsertPorts b → a=b
    decide

private def priorityForwardPathTag : StackMachineTag PriorityForwardSymbol PriorityForwardSymbol
    PriorityForwardPath.Λ PriorityForwardLabel PriorityForwardPath.σ PriorityForwardRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,PriorityForwardInsert.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityForwardInsertTag : StackMachineTag PriorityForwardSymbol PriorityForwardSymbol
    PriorityForwardInsert.Λ PriorityForwardLabel PriorityForwardInsert.σ PriorityForwardRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,PriorityForwardPath.initialState,s)
  readRegister := fun s => s.2.2
  writeLabel := .insert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityForwardCopy : StackWordCopy (Fin 94) PriorityForwardSymbol PriorityForwardLabel PriorityForwardRegister where
  source := 35
  scratch := 85
  destination := 86
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .frame
  initial := priorityForwardInitial
  record := priorityForwardRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityForwardUnreverse : StackPrefixMove (Fin 94) PriorityForwardSymbol PriorityForwardLabel PriorityForwardRegister where
  source := 86
  destination := 84
  apart := by decide
  delimiter := none
  insert := []
  again := .unreverse
  after := some .remark
  initial := priorityForwardInitial
  record := priorityForwardRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityForwardProgram : PriorityForwardLabel → PriorityForwardCode
  | .path state => StackIndexEmbedding.statement priorityForwardPathSlots <|
      priorityForwardPathTag.returningStatement .inspect (PriorityForwardPath.m state)
  | .inspect => pop 35 (fun _ seen => priorityForwardRecord seen) <|
      branch (fun r => r.1.isSome) (priorityForwardGoto .copy) (load (fun _ => priorityForwardInitial) halt)
  | .copy => priorityForwardCopy.scanCode
  | .restore => priorityForwardCopy.restorePart.code
  | .frame => push 84 (fun _ => priorityForwardDivider) (goto fun _ => .unreverse)
  | .unreverse => priorityForwardUnreverse.code
  | .remark => push 35 (fun _ => priorityForwardSuccess) (goto fun _ => .insert PriorityForwardInsert.main)
  | .insert state => StackIndexEmbedding.statement priorityForwardInsertSlots <|
      priorityForwardInsertTag.returningStatement .finish (PriorityForwardInsert.m state)
  | .finish => pop 84 (fun _ _ => priorityForwardInitial) halt

/-- Update the purchased arc word only after the entire priority path is known. -/
abbrev steinerUnaryPriorityForwardStepMachine : FinTM2 where
  K := Fin 94
  k₀ := 36
  k₁ := 8
  Γ _ := PriorityForwardSymbol
  Λ := PriorityForwardLabel
  σ := PriorityForwardRegister
  m := priorityForwardProgram
  main := .path PriorityForwardPath.main
  initialState := priorityForwardInitial

private abbrev PriorityForwardHost := steinerUnaryPriorityForwardStepMachine
private abbrev PriorityForwardTapes := Fin 94 → PriorityForwardWord
private structure PriorityForwardFields where
  old : PriorityForwardWord := []
  source : PriorityForwardWord := []
  bare : PriorityForwardWord := []
  ranks : PriorityForwardWord := []
  reach : PriorityForwardWord := []
  target : PriorityForwardWord := []
  path : PriorityForwardWord := []
  raw : PriorityForwardWord := []
  queue : PriorityForwardWord := []
  reversed : PriorityForwardWord := []

private def priorityForwardTapes (f : PriorityForwardFields) : PriorityForwardTapes := fun p =>
  if p=8 then f.old else if p=11 then f.source else if p=14 then f.bare else if p=15 then f.ranks
  else if p=16 then f.reach else if p=29 then f.target else if p=35 then f.path else if p=36 then f.raw
  else if p=84 then f.queue else if p=86 then f.reversed else []
private def priorityForwardCfg (label : Option PriorityForwardLabel) (f : PriorityForwardFields) : PriorityForwardHost.Cfg :=
  ⟨label,priorityForwardInitial,priorityForwardTapes f⟩
private abbrev PriorityForwardRun (first last : PriorityForwardHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityForwardHost.step first (some last) ticks

/-- The graph, purchased arcs, and request endpoints enter separately. -/
def steinerUnaryPriorityForwardStepStart (raw old source target : PriorityForwardWord) : PriorityForwardHost.Cfg :=
  priorityForwardCfg (some (.path PriorityForwardPath.main)) {old,source,target,raw}

/-- Return the purchased adjacency and keep the exact path and graph preparation. -/
def steinerUnaryPriorityForwardStepHalted (raw updated bare ranks reach target path : PriorityForwardWord) : PriorityForwardHost.Cfg :=
  priorityForwardCfg none {old := updated,bare,ranks,reach,target,path,raw}

/-- The list update follows the order of the selected path. -/
noncomputable def steinerUnaryPriorityForwardUpdated {n : ℕ} (graph old : List (PriorityForwardArc n)) (source target : Fin n) :
    List (PriorityForwardArc n) :=
  (insertListWithChecks ((forwardPath graph.toFinset old.toFinset source target).getD []) old).1

/-- With duplicate-free history the returned list represents Algorithm 1's edge update exactly. -/
theorem steinerUnaryPriorityForwardUpdated_spec {n : ℕ} (graph old : List (PriorityForwardArc n))
    (source target : Fin n) (unique : old.Nodup) :
    (steinerUnaryPriorityForwardUpdated graph old source target).Nodup ∧
      (steinerUnaryPriorityForwardUpdated graph old source target).toFinset=forwardStep graph.toFinset old.toFinset (source,target) := by
  have result := insertListWithChecks_spec ((forwardPath graph.toFinset old.toFinset source target).getD []) old unique
  exact ⟨result.1,result.2.1⟩

private def priorityForwardThen {first middle last : PriorityForwardHost.Cfg} {x y : ℕ}
    (before : PriorityForwardRun first middle x) (after : PriorityForwardRun middle last y) :
    PriorityForwardRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def priorityForwardOne {first last : PriorityForwardHost.Cfg} (step : PriorityForwardHost.step first=some last) :
    PriorityForwardRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem priorityForwardSetPath (f : PriorityForwardFields) (word : PriorityForwardWord) :
    Function.update (priorityForwardTapes f) 35 word=priorityForwardTapes {f with path := word} := by
  funext p
  by_cases same : p=35
  · subst p
    rfl
  · simp [priorityForwardTapes,same]

private theorem priorityForwardSetQueue (f : PriorityForwardFields) (word : PriorityForwardWord) :
    Function.update (priorityForwardTapes f) 84 word=priorityForwardTapes {f with queue := word} := by
  funext p
  by_cases same : p=84
  · subst p
    rfl
  · simp [priorityForwardTapes,same]

private theorem priorityForwardSetReversed (f : PriorityForwardFields) (word : PriorityForwardWord) :
    Function.update (priorityForwardTapes f) 86 word=priorityForwardTapes {f with reversed := word} := by
  funext p
  by_cases same : p=86
  · subst p
    rfl
  · simp [priorityForwardTapes,same]

private theorem priorityForwardPathTapes (f : PriorityForwardFields) (t : Fin 84 → PriorityForwardWord)
    (atSlots : ∀ i, t i=priorityForwardTapes f (priorityForwardPathSlots i)) :
    StackIndexEmbedding.tapesAt priorityForwardPathSlots (fun i => (t i).map id)
      (priorityForwardTapes {queue := f.queue,reversed := f.reversed})=priorityForwardTapes f := by
  funext p
  by_cases low : p.val<84
  · let i : Fin 84 := ⟨p.val,low⟩
    have eq : priorityForwardPathSlots i=p := Fin.ext rfl
    rw [←eq,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 84) : priorityForwardPathSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityForwardTapes,show p≠8 from (outside 8).symm,show p≠11 from (outside 11).symm,
      show p≠14 from (outside 14).symm,show p≠15 from (outside 15).symm,show p≠16 from (outside 16).symm,
      show p≠29 from (outside 29).symm,show p≠35 from (outside 35).symm,show p≠36 from (outside 36).symm,ite_false]

private theorem priorityForwardInsertTapes (f : PriorityForwardFields) (t : Fin 11 → PriorityForwardWord)
    (atSlots : ∀ i, t i=priorityForwardTapes f (priorityForwardInsertSlots i)) :
    StackIndexEmbedding.tapesAt priorityForwardInsertSlots (fun i => (t i).map id)
      (priorityForwardTapes {f with old := [],queue := [],reversed := []})=priorityForwardTapes f := by
  funext p
  by_cases used : ∃ i, priorityForwardInsertSlots i=p
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 11) : priorityForwardInsertSlots i≠p := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityForwardTapes,show p≠8 from (outside 7).symm,show p≠84 from (outside 8).symm,
      show p≠86 from (outside 1).symm,ite_false]

private noncomputable def priorityForwardPathRun {n : ℕ} (graph old : List (PriorityForwardArc n)) (source target : Fin n) :
    let H := encodeSteinerUnaryCutRowStream old
    let bare := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let s := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset source target)
    PriorityForwardRun (steinerUnaryPriorityForwardStepStart raw H s t)
      (priorityForwardCfg (some .inspect) {old := H,bare,ranks,reach,target := t,path := answer,raw})
      (steinerUnaryPriorityRawGraphPathClock.eval (raw.length+H.length+s.length+t.length)) := by
  intro H bare raw s t ranks reach answer
  let first := steinerUnaryPriorityRawGraphPathStart raw H s t
  let last := steinerUnaryPriorityRawGraphPathHalted raw H bare t ranks reach answer
  let extra := priorityForwardTapes {}
  let mount := StackIndexEmbedding.mountedReturn priorityForwardPathSlots priorityForwardPathTag .inspect extra
  have child := StackIndexEmbedding.mountedReturn_run priorityForwardPathSlots priorityForwardPathTag .inspect extra
    (base := PriorityForwardPath.m) (host := priorityForwardProgram) (fun _ => rfl)
    (steinerUnaryPriorityRawGraphPathMachine_run graph old source target)
  have entered : mount first = steinerUnaryPriorityForwardStepStart raw H s t := by
    apply congrArg (fun tapes : PriorityForwardTapes =>
      (⟨some (.path PriorityForwardPath.main),priorityForwardInitial,tapes⟩ : PriorityForwardHost.Cfg))
    apply priorityForwardPathTapes {old := H,source := s,target := t,raw} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityForwardCfg (some .inspect) {old := H,bare,ranks,reach,target := t,path := answer,raw} := by
    apply congrArg (fun tapes : PriorityForwardTapes => (⟨some .inspect,priorityForwardInitial,tapes⟩ : PriorityForwardHost.Cfg))
    apply priorityForwardPathTapes {old := H,bare,ranks,reach,target := t,path := answer,raw} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityForwardRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private def priorityForwardFrameRun (f : PriorityForwardFields) (word : PriorityForwardWord)
    (emptyQueue : f.queue=[]) (emptyReversed : f.reversed=[]) :
    PriorityForwardRun (priorityForwardCfg (some .inspect) {f with path := priorityForwardSuccess::word})
      (priorityForwardCfg (some (.insert PriorityForwardInsert.main))
        {f with path := priorityForwardSuccess::word,queue := word++[priorityForwardDivider]}) (3*word.length+6) := by
  let read := {f with path := word}
  let copied := {read with reversed := word.reverse}
  let marked := {copied with queue := [priorityForwardDivider]}
  let framed := {read with queue := word++[priorityForwardDivider]}
  have inspect : PriorityForwardRun (priorityForwardCfg (some .inspect) {f with path := priorityForwardSuccess::word})
      (priorityForwardCfg (some .copy) read) 1 := by
    apply priorityForwardOne
    change some (⟨some .copy,priorityForwardInitial,
      Function.update (priorityForwardTapes {f with path := priorityForwardSuccess::word}) 35 word⟩ : PriorityForwardHost.Cfg)=_
    rw [priorityForwardSetPath]
    rfl
  have copy := priorityForwardCopy.run (host := priorityForwardProgram) rfl rfl word (priorityForwardTapes read) rfl rfl
  change PriorityForwardRun (priorityForwardCfg (some .copy) read)
    ⟨some .frame,priorityForwardInitial,Function.update (priorityForwardTapes read) 86 (word.reverse++f.reversed)⟩
    (2*word.length+2) at copy
  simp only [emptyReversed,List.append_nil,priorityForwardSetReversed] at copy
  have mark : PriorityForwardRun (priorityForwardCfg (some .frame) copied) (priorityForwardCfg (some .unreverse) marked) 1 := by
    apply priorityForwardOne
    change some (⟨some .unreverse,priorityForwardInitial,
      Function.update (priorityForwardTapes copied) 84 (priorityForwardDivider::f.queue)⟩ : PriorityForwardHost.Cfg)=_
    rw [emptyQueue,priorityForwardSetQueue]
    rfl
  have put := priorityForwardUnreverse.runAll (host := priorityForwardProgram) rfl word.reverse (priorityForwardTapes marked) rfl rfl
  change PriorityForwardRun (priorityForwardCfg (some .unreverse) marked)
    ⟨some .remark,priorityForwardInitial,Function.update
      (Function.update (priorityForwardTapes marked) 84 ([]++word.reverse.reverse++[priorityForwardDivider])) 86 []⟩
    (word.reverse.length+1) at put
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,priorityForwardSetQueue,priorityForwardSetReversed] at put
  have shape : {{marked with queue := word++[priorityForwardDivider]} with reversed := []}=framed := by
    simp [marked,copied,framed,read,emptyReversed]
  rw [shape] at put
  have restore : PriorityForwardRun (priorityForwardCfg (some .remark) framed)
      (priorityForwardCfg (some (.insert PriorityForwardInsert.main))
        {f with path := priorityForwardSuccess::word,queue := word++[priorityForwardDivider]}) 1 := by
    apply priorityForwardOne
    change some (⟨some (.insert PriorityForwardInsert.main),priorityForwardInitial,Function.update
      (priorityForwardTapes framed) 35 (priorityForwardSuccess::word)⟩ : PriorityForwardHost.Cfg)=_
    rw [priorityForwardSetPath]
    rfl
  have all := priorityForwardThen (priorityForwardThen (priorityForwardThen (priorityForwardThen inspect copy) mark) put) restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private noncomputable def priorityForwardInsertRun {n : ℕ} (old path : List (PriorityForwardArc n)) (f : PriorityForwardFields) :
    let H := encodeSteinerUnaryCutRowStream old
    let rows := encodeSteinerUnaryCutRowStream path
    let queue := encodeSteinerUnarySccAdjacencyRows path []
    let answer := encodeSteinerUnaryCutRowStream (insertListWithChecks path old).1
    PriorityForwardRun (priorityForwardCfg (some (.insert PriorityForwardInsert.main)) {f with old := H,queue,reversed := []})
      (priorityForwardCfg (some .finish) {f with old := answer,queue := [priorityForwardDivider],reversed := []})
      (steinerUnarySccAdjacencyRowsClock.eval (rows.length+H.length)) := by
  intro H rows queue answer
  let first := steinerUnarySccAdjacencyRowsStartFrom queue H
  let last := steinerUnarySccAdjacencyRowsHalted [priorityForwardDivider] answer
  let extra := priorityForwardTapes {f with old := [],queue := [],reversed := []}
  let mount := StackIndexEmbedding.mountedReturn priorityForwardInsertSlots priorityForwardInsertTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run priorityForwardInsertSlots priorityForwardInsertTag .finish extra
    (base := PriorityForwardInsert.m) (host := priorityForwardProgram) (fun _ => rfl)
    (steinerUnarySccAdjacencyRowsMachine_run_from path old [])
  have entered : mount first = priorityForwardCfg (some (.insert PriorityForwardInsert.main)) {f with old := H,queue,reversed := []} := by
    apply congrArg (fun tapes : PriorityForwardTapes =>
      (⟨some (.insert PriorityForwardInsert.main),priorityForwardInitial,tapes⟩ : PriorityForwardHost.Cfg))
    apply priorityForwardInsertTapes {f with old := H,queue,reversed := []} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityForwardCfg (some .finish) {f with old := answer,queue := [priorityForwardDivider],reversed := []} := by
    apply congrArg (fun tapes : PriorityForwardTapes => (⟨some .finish,priorityForwardInitial,tapes⟩ : PriorityForwardHost.Cfg))
    apply priorityForwardInsertTapes {f with old := answer,queue := [priorityForwardDivider],reversed := []} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityForwardRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def priorityForwardBuy {n : ℕ} (old : List (PriorityForwardArc n)) (route : Option (List (PriorityForwardArc n)))
    (f : PriorityForwardFields) :
    let H := encodeSteinerUnaryCutRowStream old
    let rows := encodeSteinerUnaryCutRowStream (route.getD [])
    let answer := encodeSteinerUnaryCutRowStream (insertListWithChecks (route.getD []) old).1
    let purchased := encodeSteinerUnaryPriorityPathAnswer [] route
    PriorityForwardRun (priorityForwardCfg (some .inspect) {f with old := H,path := purchased,queue := [],reversed := []})
      (priorityForwardCfg none {f with old := answer,path := purchased,queue := [],reversed := []})
      (3*rows.length+steinerUnarySccAdjacencyRowsClock.eval (rows.length+H.length)+7) := by
  intro H rows answer purchased
  cases route with
  | none =>
    let before := {f with old := H,path := [],queue := [],reversed := []}
    have stop : PriorityForwardRun (priorityForwardCfg (some .inspect) before) (priorityForwardCfg none before) 1 := by
      apply priorityForwardOne
      change some (⟨none,priorityForwardInitial,Function.update (priorityForwardTapes before) 35 []⟩ : PriorityForwardHost.Cfg)=_
      rw [priorityForwardSetPath]
      rfl
    exact ⟨stop.toEvalsTo,stop.steps_le_m.trans (by omega)⟩
  | some path =>
    let before := {f with old := H,path := purchased,queue := [],reversed := []}
    let after := {before with old := answer,queue := [priorityForwardDivider]}
    have frame := priorityForwardFrameRun before rows rfl rfl
    have install := priorityForwardInsertRun old path before
    have cleanup : PriorityForwardRun (priorityForwardCfg (some .finish) after)
        (priorityForwardCfg none {before with old := answer}) 1 := by
      apply priorityForwardOne
      change some (⟨none,priorityForwardInitial,Function.update (priorityForwardTapes after) 84 []⟩ : PriorityForwardHost.Cfg)=_
      rw [priorityForwardSetQueue]
      rfl
    have all := priorityForwardThen (priorityForwardThen frame install) cleanup
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    change 3*rows.length+6+steinerUnarySccAdjacencyRowsClock.eval (rows.length+H.length)+1≤_
    omega

private theorem priorityForwardRowsLen {n : ℕ} (arcs : List (PriorityForwardArc n)) :
    (encodeSteinerUnaryCutRowStream arcs).length ≤ 2*n*arcs.length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction arcs with
  | nil => exact Nat.le_refl 0
  | cons edge rest smaller =>
    rw [List.map_cons,show steinerUnaryArcValues edge=(edge.1.val,edge.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate,Nat.mul_succ]
    have left := edge.1.isLt
    have right := edge.2.isLt
    omega

/-- The selected path takes at most twice the square of the vertex count in unary arc bytes. -/
theorem steinerUnaryPriorityForwardPath_length_le {n : ℕ} (graph old : List (PriorityForwardArc n)) (source target : Fin n) :
    (encodeSteinerUnaryCutRowStream ((forwardPath graph.toFinset old.toFinset source target).getD [])).length≤2*n^2 := by
  let route := forwardPath graph.toFinset old.toFinset source target
  have pathCount : (route.getD []).length≤n := by
    cases chosen : route with
    | none => simp
    | some path => exact forwardPath_length chosen |>.trans_eq (Fintype.card_fin n)
  calc
    _ ≤ 2*n*(route.getD []).length := priorityForwardRowsLen _
    _ ≤ 2*n*n := Nat.mul_le_mul_left _ pathCount
    _ = _ := by ring

/-- A complete forward step increases the purchased word by at most the selected path length in bytes. -/
theorem steinerUnaryPriorityForwardUpdated_length_le {n : ℕ} (graph old : List (PriorityForwardArc n)) (source target : Fin n) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardUpdated graph old source target)).length≤
      (encodeSteinerUnaryCutRowStream old).length+2*n^2 := by
  have update := steinerUnarySccAdjacencyRowsFrom_length_le ((forwardPath graph.toFinset old.toFinset source target).getD []) old
  have width := steinerUnaryPriorityForwardPath_length_le graph old source target
  unfold steinerUnaryPriorityForwardUpdated
  omega

private theorem priorityForwardDimension {n : ℕ} (graph : List (PriorityForwardArc n)) :
    n≤(steinerUnarySccConnectorGraphWord graph).length := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.length_map,List.length_append,List.length_replicate]
  omega

private theorem priorityForwardClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

/-- Bound the entire native forward step including the adjacency update. -/
noncomputable def steinerUnaryPriorityForwardStepClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityRawGraphPathClock+steinerUnarySccAdjacencyRowsClock.comp (Polynomial.C 2*X^2+X)+
    Polynomial.C 6*X^2+Polynomial.C 7

/-- Run the checked least-rank forward search and insert its selected arcs afterwards. -/
noncomputable def steinerUnaryPriorityForwardStepMachine_run {n : ℕ} (graph old : List (PriorityForwardArc n)) (source target : Fin n) :
    let H := encodeSteinerUnaryCutRowStream old
    let bare := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let s := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let route := forwardPath graph.toFinset old.toFinset source target
    let answer := encodeSteinerUnaryPriorityPathAnswer [] route
    let updated := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardUpdated graph old source target)
    let size := raw.length+H.length+s.length+t.length
    PriorityForwardRun (steinerUnaryPriorityForwardStepStart raw H s t)
      (steinerUnaryPriorityForwardStepHalted raw updated bare ranks reach t answer)
      (steinerUnaryPriorityForwardStepClock.eval size) := by
  intro H bare raw s t ranks reach route answer updated size
  let base : PriorityForwardFields := {bare,raw,ranks,reach,target := t}
  let rows := encodeSteinerUnaryCutRowStream (route.getD [])
  have search := priorityForwardPathRun graph old source target
  have buy := priorityForwardBuy old route base
  have all := priorityForwardThen search buy
  have rawFit : raw.length≤size := by dsimp only [size]; omega
  have nFit : n≤size := (show n≤raw.length from priorityForwardDimension graph).trans rawFit
  have oldFit : H.length≤size := by dsimp only [size]; omega
  have width : rows.length≤2*n^2 := steinerUnaryPriorityForwardPath_length_le graph old source target
  have rowSize : rows.length≤2*size^2 := width.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nFit _))
  have insertCost : steinerUnarySccAdjacencyRowsClock.eval (rows.length+H.length)≤
      steinerUnarySccAdjacencyRowsClock.eval (2*size^2+size) := priorityForwardClockMono _ (by omega)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnaryPriorityRawGraphPathClock.eval size+
    (3*rows.length+steinerUnarySccAdjacencyRowsClock.eval (rows.length+H.length)+7)≤_
  simp only [steinerUnaryPriorityForwardStepClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
