import OnlineReachabilityPreservers.SteinerUnaryForestRoundingCopyEnumerationMachine
import OnlineReachabilityPreservers.SteinerUnaryPriorityGraphPathMachine

/-! Derive all path preparation from the dimension in a single native graph word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawGraphPathArc (n : ℕ) := Fin n × Fin n
private abbrev RawGraphPathSymbol := SteinerGraphSeedStartSymbol
private abbrev RawGraphPathWord := List RawGraphPathSymbol
private abbrev RawGraphPathOrdinal := steinerUnaryRoundingOrdinalMachine
private abbrev RawGraphPathChild := steinerUnaryPriorityGraphPathMachine
private def rawGraphPathTally : RawGraphPathSymbol := steinerGraphSeedWordSymbol (some true)
private def rawGraphPathEnd : RawGraphPathSymbol := steinerGraphSeedWordSymbol none

private instance : DecidableEq RawGraphPathSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RawGraphPathSymbol := RawGraphPathChild.Γk₀Fin
private instance : Fintype RawGraphPathOrdinal.Λ := RawGraphPathOrdinal.ΛFin
private instance : Fintype RawGraphPathChild.Λ := RawGraphPathChild.ΛFin
private instance : Fintype RawGraphPathChild.σ := RawGraphPathChild.σFin

private inductive RawGraphPathLabel where
  | copy | restore | unreverse | header
  | ordinals (state : RawGraphPathOrdinal.Λ)
  | path (state : RawGraphPathChild.Λ)
  | finish
  deriving Fintype

private abbrev RawGraphPathRegister := Option RawGraphPathSymbol × Option (Option Bool) × RawGraphPathChild.σ
private abbrev RawGraphPathCode := StackMachineTag.Program (Fin 84) RawGraphPathSymbol RawGraphPathLabel RawGraphPathRegister
private def rawGraphPathInitial : RawGraphPathRegister := (none,none,RawGraphPathChild.initialState)
private def rawGraphPathRecord (seen : Option RawGraphPathSymbol) : RawGraphPathRegister := (seen,rawGraphPathInitial.2)
private def rawGraphPathGoto (state : RawGraphPathLabel) : RawGraphPathCode :=
  load (fun _ => rawGraphPathInitial) (goto fun _ => state)

private def rawGraphPathCopy : StackWordCopy (Fin 84) RawGraphPathSymbol RawGraphPathLabel RawGraphPathRegister where
  source := 36
  scratch := 83
  destination := 82
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .unreverse
  initial := rawGraphPathInitial
  record := rawGraphPathRecord
  read := Prod.fst
  read_record _ := rfl

private def rawGraphPathUnreverse : StackPrefixMove (Fin 84) RawGraphPathSymbol RawGraphPathLabel RawGraphPathRegister where
  source := 82
  destination := 14
  apart := by decide
  delimiter := none
  insert := []
  again := .unreverse
  after := some .header
  initial := rawGraphPathInitial
  record := rawGraphPathRecord
  read := Prod.fst
  read_record _ := rfl

private def rawGraphPathOrdinalPorts (p : Fin 3) : Fin 84 := ![81,15,82] p
private def rawGraphPathOrdinalSlots : Fin 3 ↪ Fin 84 where
  toFun := rawGraphPathOrdinalPorts
  inj' := by
    change ∀ a b : Fin 3, rawGraphPathOrdinalPorts a=rawGraphPathOrdinalPorts b → a=b
    decide

private def rawGraphPathSlots : Fin 81 ↪ Fin 84 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 84 → ℕ) eq)

private def rawGraphPathOrdinalTag : StackMachineTag (Option Bool) RawGraphPathSymbol
    RawGraphPathOrdinal.Λ RawGraphPathLabel (Option (Option Bool)) RawGraphPathRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr token)) => some token
    | _ => none
  writeRegister s := (none,s,RawGraphPathChild.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .ordinals
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawGraphPathTag : StackMachineTag RawGraphPathSymbol RawGraphPathSymbol
    RawGraphPathChild.Λ RawGraphPathLabel RawGraphPathChild.σ RawGraphPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,none,s)
  readRegister := fun s => s.2.2
  writeLabel := .path
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawGraphPathProgram : RawGraphPathLabel → RawGraphPathCode
  | .copy => rawGraphPathCopy.scanCode
  | .restore => rawGraphPathCopy.restorePart.code
  | .unreverse => rawGraphPathUnreverse.code
  | .header =>
      pop 14 (fun _ seen => rawGraphPathRecord seen) <|
        branch (fun r => decide (r.1=some rawGraphPathTally))
          (push 30 (fun _ => rawGraphPathTally) (push 81 (fun _ => rawGraphPathTally) (rawGraphPathGoto .header)))
          (rawGraphPathGoto (.ordinals RawGraphPathOrdinal.main))
  | .ordinals state => StackIndexEmbedding.statement rawGraphPathOrdinalSlots <|
      rawGraphPathOrdinalTag.returningStatement (.path RawGraphPathChild.main) (RawGraphPathOrdinal.m state)
  | .path state => StackIndexEmbedding.statement rawGraphPathSlots <|
      rawGraphPathTag.returningStatement .finish (RawGraphPathChild.m state)
  | .finish => halt

/-- Use the input graph's dimension both for the vertex ranks and for the complete path budget. -/
abbrev steinerUnaryPriorityRawGraphPathMachine : FinTM2 where
  K := Fin 84
  k₀ := 36
  k₁ := 35
  Γ _ := RawGraphPathSymbol
  Λ := RawGraphPathLabel
  σ := RawGraphPathRegister
  m := rawGraphPathProgram
  main := .copy
  initialState := rawGraphPathInitial

private abbrev RawGraphPathHost := steinerUnaryPriorityRawGraphPathMachine
private abbrev RawGraphPathTapes := Fin 84 → RawGraphPathWord
private structure RawGraphPathFields where
  old : RawGraphPathWord := []
  source : RawGraphPathWord := []
  bare : RawGraphPathWord := []
  ranks : RawGraphPathWord := []
  reach : RawGraphPathWord := []
  target : RawGraphPathWord := []
  fuel : RawGraphPathWord := []
  output : RawGraphPathWord := []
  raw : RawGraphPathWord := []
  count : RawGraphPathWord := []
  reversed : RawGraphPathWord := []

private def rawGraphPathTapes (f : RawGraphPathFields) : RawGraphPathTapes := fun p =>
  if p=8 then f.old else if p=11 then f.source else if p=14 then f.bare else if p=15 then f.ranks
  else if p=16 then f.reach else if p=29 then f.target else if p=30 then f.fuel else if p=35 then f.output
  else if p=36 then f.raw else if p=81 then f.count else if p=82 then f.reversed else []
private def rawGraphPathCfg (label : Option RawGraphPathLabel) (f : RawGraphPathFields) : RawGraphPathHost.Cfg :=
  ⟨label,rawGraphPathInitial,rawGraphPathTapes f⟩
private abbrev RawGraphPathRun (first last : RawGraphPathHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime RawGraphPathHost.step first (some last) ticks

/-- Start with one full graph word, the purchased arcs, and the two endpoints. -/
def steinerUnaryPriorityRawGraphPathStart (raw old source target : RawGraphPathWord) : RawGraphPathHost.Cfg :=
  rawGraphPathCfg (some .copy) {old,source,target,raw}

/-- Return the path and save the complete prepared graph and target data. -/
def steinerUnaryPriorityRawGraphPathHalted (raw old bare target ranks reach output : RawGraphPathWord) : RawGraphPathHost.Cfg :=
  rawGraphPathCfg none {old,bare,ranks,reach,target,output,raw}

private def rawGraphPathThen {first middle last : RawGraphPathHost.Cfg} {x y : ℕ}
    (before : RawGraphPathRun first middle x) (after : RawGraphPathRun middle last y) :
    RawGraphPathRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def rawGraphPathOne {first last : RawGraphPathHost.Cfg} (step : RawGraphPathHost.step first=some last) :
    RawGraphPathRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private theorem rawGraphPathSetReversed (f : RawGraphPathFields) (word : RawGraphPathWord) :
    Function.update (rawGraphPathTapes f) 82 word=rawGraphPathTapes {f with reversed := word} := by
  funext p
  by_cases same : p=82
  · subst p
    rfl
  · simp [rawGraphPathTapes,same]

private theorem rawGraphPathSetBare (f : RawGraphPathFields) (word : RawGraphPathWord) :
    Function.update (rawGraphPathTapes f) 14 word=rawGraphPathTapes {f with bare := word} := by
  funext p
  by_cases same : p=14
  · subst p
    rfl
  · simp [rawGraphPathTapes,same]

private theorem rawGraphPathSetFuel (f : RawGraphPathFields) (word : RawGraphPathWord) :
    Function.update (rawGraphPathTapes f) 30 word=rawGraphPathTapes {f with fuel := word} := by
  funext p
  by_cases same : p=30
  · subst p
    rfl
  · simp [rawGraphPathTapes,same]

private theorem rawGraphPathSetCount (f : RawGraphPathFields) (word : RawGraphPathWord) :
    Function.update (rawGraphPathTapes f) 81 word=rawGraphPathTapes {f with count := word} := by
  funext p
  by_cases same : p=81
  · subst p
    rfl
  · simp [rawGraphPathTapes,same]

private def rawGraphPathCopyRun (raw old source target : RawGraphPathWord) :
    RawGraphPathRun (steinerUnaryPriorityRawGraphPathStart raw old source target)
      (rawGraphPathCfg (some .header) {old,source,bare := raw,target,raw}) (3*raw.length+3) := by
  let f : RawGraphPathFields := {old,source,target,raw}
  let copied : RawGraphPathFields := {f with reversed := raw.reverse}
  have first := rawGraphPathCopy.run (host := rawGraphPathProgram) rfl rfl raw (rawGraphPathTapes f) rfl rfl
  change RawGraphPathRun (steinerUnaryPriorityRawGraphPathStart raw old source target)
    ⟨some .unreverse,rawGraphPathInitial,Function.update (rawGraphPathTapes f) 82 (raw.reverse++[])⟩ (2*raw.length+2) at first
  simp only [List.append_nil,rawGraphPathSetReversed] at first
  have restore := rawGraphPathUnreverse.runAll (host := rawGraphPathProgram) rfl raw.reverse (rawGraphPathTapes copied) rfl rfl
  change RawGraphPathRun (rawGraphPathCfg (some .unreverse) copied)
    ⟨some .header,rawGraphPathInitial,Function.update
      (Function.update (rawGraphPathTapes copied) 14 ([]++raw.reverse.reverse++[])) 82 []⟩ (raw.reverse.length+1) at restore
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,rawGraphPathSetBare,rawGraphPathSetReversed] at restore
  have all := rawGraphPathThen first restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def rawGraphPathHeaderRun (f : RawGraphPathFields) (n : ℕ) :
    let tokens := List.replicate n rawGraphPathTally
    RawGraphPathRun (rawGraphPathCfg (some .header) {f with bare := tokens++rawGraphPathEnd::f.bare})
      (rawGraphPathCfg (some (.ordinals RawGraphPathOrdinal.main))
        {f with fuel := tokens++f.fuel,count := tokens++f.count}) (n+1) := by
  induction n generalizing f with
  | zero =>
    exact rawGraphPathOne (by
      change some (⟨some (.ordinals RawGraphPathOrdinal.main),rawGraphPathInitial,
        Function.update (rawGraphPathTapes {f with bare := rawGraphPathEnd::f.bare}) 14 f.bare⟩ : RawGraphPathHost.Cfg)=_
      rw [rawGraphPathSetBare]
      rfl)
  | succ n ih =>
    intro tokens
    let rest := List.replicate n rawGraphPathTally++rawGraphPathEnd::f.bare
    let updated := {f with fuel := rawGraphPathTally::f.fuel,count := rawGraphPathTally::f.count}
    have one : RawGraphPathRun (rawGraphPathCfg (some .header) {f with bare := tokens++rawGraphPathEnd::f.bare})
        (rawGraphPathCfg (some .header) {updated with bare := rest}) 1 := by
      apply rawGraphPathOne
      change some (⟨some .header,rawGraphPathInitial,Function.update (Function.update
        (Function.update (rawGraphPathTapes {f with bare := tokens++rawGraphPathEnd::f.bare}) 14 rest) 30
        (rawGraphPathTally::f.fuel)) 81 (rawGraphPathTally::f.count)⟩ : RawGraphPathHost.Cfg)=_
      rw [rawGraphPathSetBare,rawGraphPathSetFuel,rawGraphPathSetCount]
      rfl
    have onward := ih updated
    have all := rawGraphPathThen one onward
    simpa only [tokens,updated,List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_comm 1] using all

private theorem rawGraphPathShape {n : ℕ} (graph : List (RawGraphPathArc n)) :
    steinerUnarySccConnectorGraphWord graph =
      List.replicate n rawGraphPathTally++rawGraphPathEnd::encodeSteinerUnaryCutRowStream graph := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,encodeSteinerUnaryCutRowStream,List.map_map,List.map_append,
    List.map_replicate,List.map_cons,rawGraphPathTally,rawGraphPathEnd]
  rfl

private theorem rawGraphPathOrdinalWord (ranks : List ℕ) :
    (ranks.flatMap encodeSteinerUnaryRoundingOrdinal).map steinerGraphSeedWordSymbol = encodeSteinerUnaryVertexRanks ranks := by
  induction ranks with
  | nil => rfl
  | cons rank rest ih =>
    simp only [List.flatMap_cons,List.map_append,ih,encodeSteinerUnaryVertexRanks,encodeSteinerUnaryRoundingOrdinal,
      List.map_replicate,List.map_cons,List.map_nil]
    rfl

private theorem rawGraphPathRanksRange (n : ℕ) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro index inside _
    simp [List.getElem_range]

private noncomputable def rawGraphPathOrdinalRun (n : ℕ) (old source target bare raw : RawGraphPathWord) :
    let budget := encodeSteinerUnaryPriorityPathFuel n
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    RawGraphPathRun (rawGraphPathCfg (some (.ordinals RawGraphPathOrdinal.main)) {old,source,bare,raw,target,fuel := budget,count := budget})
      (rawGraphPathCfg (some (.path RawGraphPathChild.main)) {old,source,bare,raw,target,fuel := budget,ranks}) (n^2+2*n+1) := by
  intro budget ranks
  let f : RawGraphPathFields := {old,source,bare,raw,target,fuel := budget}
  let extra := rawGraphPathTapes f
  let input := encodeSteinerUnaryRoundingOrdinalCount n
  let answer := steinerUnaryRoundingOrdinals n
  let next := RawGraphPathLabel.path RawGraphPathChild.main
  have setup := StackIndexEmbedding.mountedReturn_mappedSingleton rawGraphPathOrdinalSlots rawGraphPathOrdinalTag next extra
    (fun i => by fin_cases i <;> rfl) (initList RawGraphPathOrdinal input) RawGraphPathOrdinal.k₀ input
    (.ordinals RawGraphPathOrdinal.main) rawGraphPathInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton rawGraphPathOrdinalSlots rawGraphPathOrdinalTag next extra
    (fun i => by fin_cases i <;> rfl) (haltList RawGraphPathOrdinal answer) RawGraphPathOrdinal.k₁ answer next
    rawGraphPathInitial rfl rfl (fun _ => rfl)
  have child := StackIndexEmbedding.mountedReturn_run rawGraphPathOrdinalSlots rawGraphPathOrdinalTag next extra
    (base := RawGraphPathOrdinal.m) (host := rawGraphPathProgram) (fun _ => rfl) (steinerUnaryRoundingOrdinalMachine_run n)
  rw [setup,stop] at child
  have inputShape : input.map steinerGraphSeedWordSymbol=budget := by
    simp only [input,encodeSteinerUnaryRoundingOrdinalCount,List.map_replicate,budget,encodeSteinerUnaryPriorityPathFuel]
    rfl
  have answerShape : answer.map steinerGraphSeedWordSymbol=ranks := by
    change answer.map steinerGraphSeedWordSymbol=encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    rw [rawGraphPathRanksRange]
    exact rawGraphPathOrdinalWord (List.range n)
  change RawGraphPathRun ⟨some (.ordinals RawGraphPathOrdinal.main),rawGraphPathInitial,
      Function.update extra 81 (input.map steinerGraphSeedWordSymbol)⟩
    ⟨some next,rawGraphPathInitial,Function.update extra 15 (answer.map steinerGraphSeedWordSymbol)⟩ _ at child
  rw [inputShape,answerShape] at child
  have addRanks : Function.update (rawGraphPathTapes f) 15 ranks=rawGraphPathTapes {f with ranks} := by
    funext p
    by_cases same : p=15
    · subst p
      rfl
    · simp [rawGraphPathTapes,same]
  simpa only [extra,rawGraphPathSetCount,addRanks,rawGraphPathCfg] using child

private theorem rawGraphPathChildTapes (f : RawGraphPathFields) (t : Fin 81 → RawGraphPathWord)
    (atSlots : ∀ i, t i=rawGraphPathTapes f (rawGraphPathSlots i)) :
    StackIndexEmbedding.tapesAt rawGraphPathSlots (fun i => (t i).map id)
      (rawGraphPathTapes {count := f.count,reversed := f.reversed}) = rawGraphPathTapes f := by
  funext p
  by_cases low : p.val<81
  · let i : Fin 81 := ⟨p.val,low⟩
    have same : rawGraphPathSlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 81) : rawGraphPathSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [rawGraphPathTapes,show p≠8 from (outside 8).symm,show p≠11 from (outside 11).symm,
      show p≠14 from (outside 14).symm,show p≠15 from (outside 15).symm,show p≠16 from (outside 16).symm,
      show p≠29 from (outside 29).symm,show p≠30 from (outside 30).symm,show p≠35 from (outside 35).symm,
      show p≠36 from (outside 36).symm,ite_false]

private noncomputable def rawGraphPathSelectRun {n : ℕ} (graph old : List (RawGraphPathArc n)) (source target : Fin n) :
    let H := encodeSteinerUnaryCutRowStream old
    let bare := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let budget := encodeSteinerUnaryPriorityPathFuel n
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset source target)
    RawGraphPathRun (rawGraphPathCfg (some (.path RawGraphPathChild.main))
        {old := H,source := u,bare,ranks,target := t,fuel := budget,raw})
      (rawGraphPathCfg (some .finish) {old := H,bare,ranks,reach,target := t,output := answer,raw})
      (steinerUnaryPriorityGraphPathClock.eval (H.length+bare.length+raw.length+u.length+t.length+ranks.length+budget.length)) := by
  intro H bare raw u t ranks budget reach answer
  let first := steinerUnaryPriorityGraphPathStart H bare raw u t ranks budget
  let last := steinerUnaryPriorityGraphPathHalted H bare raw t ranks reach answer
  let extra := rawGraphPathTapes {}
  let mount := StackIndexEmbedding.mountedReturn rawGraphPathSlots rawGraphPathTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run rawGraphPathSlots rawGraphPathTag .finish extra
    (base := RawGraphPathChild.m) (host := rawGraphPathProgram) (fun _ => rfl)
    (steinerUnaryPriorityGraphPathMachine_run graph old source target n)
  have rule : growFrom graph.toFinset old.toFinset (reaches graph.toFinset target) target n source =
      forwardPath graph.toFinset old.toFinset source target := by simp [forwardPath]
  rw [rule] at child
  have entered : mount first = rawGraphPathCfg (some (.path RawGraphPathChild.main))
      {old := H,source := u,bare,ranks,target := t,fuel := budget,raw} := by
    apply congrArg (fun tapes : RawGraphPathTapes => (⟨some (.path RawGraphPathChild.main),rawGraphPathInitial,tapes⟩ : RawGraphPathHost.Cfg))
    apply rawGraphPathChildTapes {old := H,source := u,bare,ranks,target := t,fuel := budget,raw} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = rawGraphPathCfg (some .finish) {old := H,bare,ranks,reach,target := t,output := answer,raw} := by
    apply congrArg (fun tapes : RawGraphPathTapes => (⟨some .finish,rawGraphPathInitial,tapes⟩ : RawGraphPathHost.Cfg))
    apply rawGraphPathChildTapes {old := H,bare,ranks,reach,target := t,output := answer,raw} last.stk
    intro i
    fin_cases i <;> rfl
  change RawGraphPathRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem rawGraphPathClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

/-- Bound extracting and enumerating the dimension and running the full priority path search. -/
noncomputable def steinerUnaryPriorityRawGraphPathClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityGraphPathClock.comp (X^2+Polynomial.C 3*X)+X^2+Polynomial.C 6*X+Polynomial.C 6

/-- Run the exact least-rank forward search with dimension-derived fuel. -/
noncomputable def steinerUnaryPriorityRawGraphPathMachine_run {n : ℕ} (graph old : List (RawGraphPathArc n)) (source target : Fin n) :
    let H := encodeSteinerUnaryCutRowStream old
    let bare := encodeSteinerUnaryCutRowStream graph
    let raw := steinerUnarySccConnectorGraphWord graph
    let u := encodeSteinerUnaryPriorityQueryKey source.val
    let t := encodeSteinerUnaryPriorityQueryKey target.val
    let ranks := encodeSteinerUnaryVertexRanks ((List.finRange n).map Fin.val)
    let reach := steinerUnaryGraphReachBatchAnswer graph (steinerUnaryPriorityReachQueries target)
    let answer := encodeSteinerUnaryPriorityPathAnswer [] (forwardPath graph.toFinset old.toFinset source target)
    let size := raw.length+H.length+u.length+t.length
    RawGraphPathRun (steinerUnaryPriorityRawGraphPathStart raw H u t)
      (steinerUnaryPriorityRawGraphPathHalted raw H bare t ranks reach answer)
      (steinerUnaryPriorityRawGraphPathClock.eval size) := by
  intro H bare raw u t ranks reach answer size
  let f : RawGraphPathFields := {raw,old := H,bare,source := u,target := t}
  let budget := encodeSteinerUnaryPriorityPathFuel n
  have copy := rawGraphPathCopyRun raw H u t
  have header := rawGraphPathHeaderRun f n
  have framed : rawGraphPathCfg (some .header) {f with bare := List.replicate n rawGraphPathTally++rawGraphPathEnd::f.bare} =
      rawGraphPathCfg (some .header) {old := H,source := u,bare := raw,target := t,raw} := by
    have shape : List.replicate n rawGraphPathTally++rawGraphPathEnd::bare=raw := (rawGraphPathShape graph).symm
    change rawGraphPathCfg (some .header)
      {old := H,source := u,bare := List.replicate n rawGraphPathTally++rawGraphPathEnd::bare,target := t,raw} = _
    rw [shape]
  change RawGraphPathRun (rawGraphPathCfg (some .header) {f with bare := List.replicate n rawGraphPathTally++rawGraphPathEnd::f.bare})
    (rawGraphPathCfg (some (.ordinals RawGraphPathOrdinal.main))
      {f with fuel := (List.replicate n rawGraphPathTally)++[],count := (List.replicate n rawGraphPathTally)++[]}) (n+1) at header
  simp only [List.append_nil,framed] at header
  have ordinal := rawGraphPathOrdinalRun n H u t bare raw
  have search := rawGraphPathSelectRun graph old source target
  have stop : RawGraphPathRun (rawGraphPathCfg (some .finish) {old := H,bare,ranks,reach,target := t,output := answer,raw})
      (steinerUnaryPriorityRawGraphPathHalted raw H bare t ranks reach answer) 1 := rawGraphPathOne rfl
  have all := rawGraphPathThen (rawGraphPathThen (rawGraphPathThen (rawGraphPathThen copy header) ordinal) search) stop
  have rawLength : raw.length=n+1+bare.length := by
    change (steinerUnarySccConnectorGraphWord graph).length=n+1+bare.length
    rw [rawGraphPathShape,List.length_append,List.length_replicate,List.length_cons,Nat.add_right_comm]
    rfl
  have nFit : n≤size := by dsimp only [size]; omega
  have budgetSize : budget.length=n := List.length_replicate
  have quad : n^2≤size^2 := Nat.pow_le_pow_left nFit 2
  have rankBound : ranks.length≤n^2 := by
    simpa only [ranks,rawGraphPathRanksRange] using encodeSteinerUnaryVertexRanks_range_length_le n
  have pathSize : H.length+bare.length+raw.length+u.length+t.length+ranks.length+budget.length≤size^2+3*size := by
    dsimp only [size] at *
    omega
  have pathCost := rawGraphPathClockMono steinerUnaryPriorityGraphPathClock pathSize
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 3*raw.length+3+(n+1)+(n^2+2*n+1)+steinerUnaryPriorityGraphPathClock.eval
    (H.length+bare.length+raw.length+u.length+t.length+ranks.length+budget.length)+1≤_
  simp only [steinerUnaryPriorityRawGraphPathClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  dsimp only [size] at *
  omega

end OnlineReachabilityPreservers
