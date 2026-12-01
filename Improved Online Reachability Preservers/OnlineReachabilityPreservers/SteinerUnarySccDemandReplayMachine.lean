import OnlineReachabilityPreservers.SteinerUnaryPriorityBackwardReplayMachine
import OnlineReachabilityPreservers.SteinerUnarySccDemandReadyMachine

/-! Replay forward or backward priority growth on the computed quotient. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccReplayArc (n : ℕ) := Fin n × Fin n
private abbrev SccReplaySymbol := SteinerGraphSeedStartSymbol
private abbrev SccReplayWord := List SccReplaySymbol
private abbrev SccReplayPrepare := steinerUnarySccDemandReadyMachine
private abbrev SccReplayForward := steinerUnaryPriorityForwardReplayMachine
private abbrev SccReplayBackward := steinerUnaryPriorityBackwardReplayMachine
private def sccReplayDivider : SccReplaySymbol := steinerGraphSeedEarlyDivider

/-- The purchased quotient edges for the chosen orientation of priority growth. -/
noncomputable def steinerUnarySccDemandReplayRows {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n)) :
    List (SccReplayArc n) :=
  let quotient := steinerUnarySccCondensationRows graph
  let requests := steinerUnarySccProjectedDemandRows graph demands
  if backward then steinerUnaryPriorityBackwardReplay quotient [] requests
  else steinerUnaryPriorityForwardReplay quotient [] requests

/-- The native row order represents the exact chosen Algorithm 1 or Algorithm 2 edge set. -/
theorem steinerUnarySccDemandReplayRows_toFinset {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n)) :
    (steinerUnarySccDemandReplayRows backward graph demands).toFinset =
      (if backward then backwardRun else forwardRun) (condensation graph.toFinset) (steinerUnarySccProjectedDemandRows graph demands) := by
  let quotient := steinerUnarySccCondensationRows graph
  let requests := steinerUnarySccProjectedDemandRows graph demands
  have exactQuotient : quotient.toFinset=condensation graph.toFinset := (steinerUnarySccCondensationRows_exact graph).2
  cases backward with
  | false =>
    have finish := steinerUnaryPriorityForwardReplay_spec quotient [] requests List.nodup_nil
    change (steinerUnaryPriorityForwardReplay quotient [] requests).toFinset = forwardRun (condensation graph.toFinset) requests
    rw [finish.2,exactQuotient]
    rfl
  | true =>
    let reverseRequests := requests.map Prod.swap
    have finish := steinerUnaryPriorityForwardReplay_spec (quotient.map Prod.swap) [] reverseRequests List.nodup_nil
    change ((steinerUnaryPriorityForwardReplay (quotient.map Prod.swap) [] reverseRequests).map Prod.swap).toFinset =
      backwardRun (condensation graph.toFinset) requests
    rw [reverseArcList_toFinset,finish.2,reverseArcList_toFinset,exactQuotient]
    rfl

/-- Both orientations produce a duplicate-free preserver of the projected demands in the quotient. -/
theorem steinerUnarySccDemandReplayRows_spec {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n)) :
    let selected := steinerUnarySccDemandReplayRows backward graph demands
    let Q := condensation graph.toFinset
    selected.Nodup ∧ selected.toFinset⊆Q ∧ Preserves Q selected.toFinset (steinerUnarySccProjectedDemandRows graph demands) := by
  intro selected Q
  let quotient := steinerUnarySccCondensationRows graph
  let requests := steinerUnarySccProjectedDemandRows graph demands
  have dag : IsDAG Q := condensation_dag graph.toFinset
  have exactSet := steinerUnarySccDemandReplayRows_toFinset backward graph demands
  cases backward with
  | false =>
    have finish := steinerUnaryPriorityForwardReplay_spec quotient [] requests List.nodup_nil
    change selected.toFinset=forwardRun Q requests at exactSet
    refine ⟨finish.1,?_⟩
    rw [exactSet]
    exact ⟨forwardRunFrom_subset (Finset.empty_subset Q) requests,forwardRun_preserves dag requests⟩
  | true =>
    let reverseRequests := requests.map Prod.swap
    have finish := steinerUnaryPriorityForwardReplay_spec (quotient.map Prod.swap) [] reverseRequests List.nodup_nil
    change selected.toFinset=reverseArcs (forwardRun (reverseArcs Q) reverseRequests) at exactSet
    refine ⟨finish.1.map Prod.swap_injective,?_,?_⟩
    · rw [exactSet]
      simpa only [reverseArcs_reverseArcs,forwardRun] using
        reverseArcs_mono (forwardRunFrom_subset (Finset.empty_subset (reverseArcs Q)) reverseRequests)
    · intro d inside
      have inReverse : d.swap∈reverseRequests := List.mem_map_of_mem inside
      have covered := forwardRun_preserves (reverseArcs_dag dag) reverseRequests d.swap inReverse
      rw [exactSet,reach_reverseArcs]
      exact covered.trans reach_reverseArcs

private instance : DecidableEq SccReplaySymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccReplaySymbol := SccReplayPrepare.Γk₀Fin
private instance : Fintype SccReplayPrepare.Λ := SccReplayPrepare.ΛFin
private instance : Fintype SccReplayPrepare.σ := SccReplayPrepare.σFin
private instance : Fintype SccReplayForward.Λ := SccReplayForward.ΛFin
private instance : Fintype SccReplayForward.σ := SccReplayForward.σFin
private instance : Fintype SccReplayBackward.Λ := SccReplayBackward.ΛFin
private instance : Fintype SccReplayBackward.σ := SccReplayBackward.σFin

private inductive SccReplayLabel where
  | prepare (backward : Bool) (state : SccReplayPrepare.Λ)
  | move (backward restore : Bool)
  | mark (backward : Bool)
  | forward (state : SccReplayForward.Λ)
  | backward (state : SccReplayBackward.Λ)
  | finish
  deriving Fintype

private abbrev SccReplayRegister := Option SccReplaySymbol × SccReplayPrepare.σ × SccReplayForward.σ × SccReplayBackward.σ
private abbrev SccReplayCode := StackMachineTag.Program (Fin 170) SccReplaySymbol SccReplayLabel SccReplayRegister
private def sccReplayInitial : SccReplayRegister :=
  (none,SccReplayPrepare.initialState,SccReplayForward.initialState,SccReplayBackward.initialState)
private def sccReplayRecord (seen : Option SccReplaySymbol) : SccReplayRegister := (seen,sccReplayInitial.2)

private def sccReplayEntry (backward : Bool) : SccReplayLabel :=
  if backward then .backward SccReplayBackward.main else .forward SccReplayForward.main

private def sccReplayTransfer (backward restore : Bool) : StackPrefixMove (Fin 170) SccReplaySymbol SccReplayLabel SccReplayRegister where
  source := if restore then 169 else 63
  destination := if restore then 63 else 169
  apart := by cases restore <;> decide
  delimiter := none
  insert := []
  again := .move backward restore
  after := some (if restore then sccReplayEntry backward else .mark backward)
  initial := sccReplayInitial
  record := sccReplayRecord
  read := Prod.fst
  read_record _ := rfl

private def sccReplayPrepareSlots : Fin 69 ↪ Fin 170 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 170 → ℕ) eq)

private def sccReplayPortNumber (p : Fin 99) : ℕ :=
  if p.val=8 then 69 else if p.val=36 then 64 else if p.val=94 then 63 else p.val+70
private def sccReplayPorts (p : Fin 99) : Fin 170 :=
  ⟨sccReplayPortNumber p,by
    unfold sccReplayPortNumber
    have range := p.isLt
    split <;> (try split) <;> (try split) <;> omega⟩
private def sccReplayBackwardSlots : Fin 99 ↪ Fin 170 where
  toFun := sccReplayPorts
  inj' := by
    intro a b same
    apply Fin.ext
    have values : sccReplayPortNumber a=sccReplayPortNumber b := congrArg Fin.val same
    unfold sccReplayPortNumber at values
    repeat (first | omega | split at values)

private def sccReplayForwardSlots : Fin 95 ↪ Fin 170 where
  toFun p := sccReplayPorts ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 99 → ℕ) (sccReplayBackwardSlots.injective eq))

private def sccReplayPrepareTag (backward : Bool) : StackMachineTag SccReplaySymbol SccReplaySymbol
    SccReplayPrepare.Λ SccReplayLabel SccReplayPrepare.σ SccReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,SccReplayForward.initialState,SccReplayBackward.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .prepare backward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccReplayForwardTag : StackMachineTag SccReplaySymbol SccReplaySymbol
    SccReplayForward.Λ SccReplayLabel SccReplayForward.σ SccReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccReplayPrepare.initialState,s,SccReplayBackward.initialState)
  readRegister := fun s => s.2.2.1
  writeLabel := .forward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccReplayBackwardTag : StackMachineTag SccReplaySymbol SccReplaySymbol
    SccReplayBackward.Λ SccReplayLabel SccReplayBackward.σ SccReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccReplayPrepare.initialState,SccReplayForward.initialState,s)
  readRegister := fun s => s.2.2.2
  writeLabel := .backward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccReplayProgram : SccReplayLabel → SccReplayCode
  | .prepare backward state => StackIndexEmbedding.statement sccReplayPrepareSlots <|
      (sccReplayPrepareTag backward).returningStatement (.move backward false) (SccReplayPrepare.m state)
  | .move backward restore => (sccReplayTransfer backward restore).code
  | .mark backward => push 63 (fun _ => sccReplayDivider) (goto fun _ => .move backward true)
  | .forward state => StackIndexEmbedding.statement sccReplayForwardSlots <|
      sccReplayForwardTag.returningStatement .finish (SccReplayForward.m state)
  | .backward state => StackIndexEmbedding.statement sccReplayBackwardSlots <|
      sccReplayBackwardTag.returningStatement .finish (SccReplayBackward.m state)
  | .finish => pop 63 (fun _ _ => sccReplayInitial) halt

/-- Prepare the quotient and run the chosen priority growth algorithm. -/
abbrev steinerUnarySccDemandReplayMachine : FinTM2 where
  K := Fin 170
  k₀ := 52
  k₁ := 69
  Γ _ := SccReplaySymbol
  Λ := SccReplayLabel
  σ := SccReplayRegister
  m := sccReplayProgram
  main := .prepare false SccReplayPrepare.main
  initialState := sccReplayInitial

private abbrev SccReplayHost := steinerUnarySccDemandReplayMachine
private abbrev SccReplayTapes := Fin 170 → SccReplayWord
private structure SccReplayFields where
  crossings : SccReplayWord := []
  quotient : SccReplayWord := []
  table : SccReplayWord := []
  original : SccReplayWord := []
  queue : SccReplayWord := []
  raw : SccReplayWord := []
  bare : SccReplayWord := []
  records : SccReplayWord := []
  purchased : SccReplayWord := []
  reversed : SccReplayWord := []

private def sccReplayTapes (f : SccReplayFields) : SccReplayTapes := fun p =>
  if p=2 then f.crossings else if p=7 then f.quotient else if p=52 then f.table else if p=53 then f.original
  else if p=63 then f.queue else if p=64 then f.raw else if p=65 then f.bare else if p=68 then f.records
  else if p=69 then f.purchased else if p=169 then f.reversed else []
private def sccReplayCfg (label : Option SccReplayLabel) (f : SccReplayFields) : SccReplayHost.Cfg :=
  ⟨label,sccReplayInitial,sccReplayTapes f⟩
private abbrev SccReplayRun (first last : SccReplayHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccReplayHost.step first (some last) ticks

/-- Start from the original graph and revealed demands in the chosen orientation. -/
def steinerUnarySccDemandReplayStart (backward : Bool) (input demands : SccReplayWord) : SccReplayHost.Cfg :=
  sccReplayCfg (some (.prepare backward SccReplayPrepare.main)) {table := input,queue := demands}

/-- Return the purchased quotient edges with the original graph, labels and crossing archive. -/
def steinerUnarySccDemandReplayHalted (crossings quotient table original raw bare records purchased : SccReplayWord) : SccReplayHost.Cfg :=
  sccReplayCfg none {crossings,quotient,table,original,raw,bare,records,purchased}

private def sccReplayOne {first last : SccReplayHost.Cfg} (step : SccReplayHost.step first=some last) :
    SccReplayRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccReplayThen {first middle last : SccReplayHost.Cfg} {x y : ℕ}
    (before : SccReplayRun first middle x) (after : SccReplayRun middle last y) :
    SccReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccReplaySetQueue (f : SccReplayFields) (word : SccReplayWord) :
    Function.update (sccReplayTapes f) 63 word=sccReplayTapes {f with queue := word} := by
  funext p
  by_cases same : p=63
  · subst p
    rfl
  · simp [sccReplayTapes,same]

private theorem sccReplaySetReversed (f : SccReplayFields) (word : SccReplayWord) :
    Function.update (sccReplayTapes f) 169 word=sccReplayTapes {f with reversed := word} := by
  funext p
  by_cases same : p=169
  · subst p
    rfl
  · simp [sccReplayTapes,same]

private def sccReplayFrame (backward : Bool) (f : SccReplayFields) (word : SccReplayWord) :
    SccReplayRun (sccReplayCfg (some (.move backward false)) {f with queue := word,reversed := []})
      (sccReplayCfg (some (sccReplayEntry backward)) {f with queue := word++[sccReplayDivider],reversed := []})
      (2*word.length+3) := by
  let start := {f with queue := word,reversed := []}
  let stashed := {f with queue := [],reversed := word.reverse}
  let marked := {stashed with queue := [sccReplayDivider]}
  have stash := (sccReplayTransfer backward false).runAll (host := sccReplayProgram) rfl word (sccReplayTapes start) rfl rfl
  change SccReplayRun (sccReplayCfg (some (.move backward false)) start)
    ⟨some (.mark backward),sccReplayInitial,Function.update
      (Function.update (sccReplayTapes start) 169 ([]++word.reverse++[])) 63 []⟩ (word.length+1) at stash
  simp only [List.nil_append,List.append_nil,sccReplaySetReversed,sccReplaySetQueue] at stash
  have mark : SccReplayRun (sccReplayCfg (some (.mark backward)) stashed) (sccReplayCfg (some (.move backward true)) marked) 1 := by
    apply sccReplayOne
    change some (⟨some (.move backward true),sccReplayInitial,
      Function.update (sccReplayTapes stashed) 63 [sccReplayDivider]⟩ : SccReplayHost.Cfg)=_
    rw [sccReplaySetQueue]
    rfl
  have restore := (sccReplayTransfer backward true).runAll (host := sccReplayProgram) rfl word.reverse (sccReplayTapes marked) rfl rfl
  change SccReplayRun (sccReplayCfg (some (.move backward true)) marked)
    ⟨some (sccReplayEntry backward),sccReplayInitial,Function.update
      (Function.update (sccReplayTapes marked) 63 ([]++word.reverse.reverse++[sccReplayDivider])) 169 []⟩ (word.reverse.length+1) at restore
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,sccReplaySetQueue,sccReplaySetReversed] at restore
  have all := sccReplayThen (sccReplayThen stash mark) restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem sccReplayPreparationTapes (f : SccReplayFields) (t : Fin 69 → SccReplayWord)
    (mounted : ∀ i, t i=sccReplayTapes f (sccReplayPrepareSlots i)) :
    StackIndexEmbedding.tapesAt sccReplayPrepareSlots (fun i => (t i).map id)
      (sccReplayTapes {purchased := f.purchased,reversed := f.reversed})=sccReplayTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [sccReplayTapes,show p≠2 from (outside 2).symm,show p≠7 from (outside 7).symm,
    show p≠52 from (outside 52).symm,show p≠53 from (outside 53).symm,show p≠63 from (outside 63).symm,
    show p≠64 from (outside 64).symm,show p≠65 from (outside 65).symm,show p≠68 from (outside 68).symm,ite_false]

private def sccReplayPreparedFields {n : ℕ} (graph demands : List (SccReplayArc n)) (suffix : SccReplayWord) : SccReplayFields :=
  let quotient := steinerUnarySccCondensationRows graph
  {crossings := (steinerUnarySccGraphCrossingAnswer graph).reverse
   quotient := encodeSteinerUnaryCutRowStream quotient
   table := steinerUnarySccLabelTableAnswer graph++sccReplayDivider::suffix
   original := (steinerUnaryOriginalLateGraph graph).reverse
   queue := encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)
   raw := steinerUnarySccConnectorGraphWord quotient
   bare := encodeSteinerUnaryCutRowStream graph
   records := (steinerUnarySccProjectionStreamAnswer graph demands).reverse}

private noncomputable def sccReplayPrepareRun {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n)) (suffix : SccReplayWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    SccReplayRun (steinerUnarySccDemandReplayStart backward input pairs)
      (sccReplayCfg (some (.move backward false)) (sccReplayPreparedFields graph demands suffix))
      (steinerUnarySccDemandReadyClock.eval ((encodeSteinerUnarySccCondensation graph []).length+pairs.length)) := by
  intro input pairs
  let f := sccReplayPreparedFields graph demands suffix
  let first := steinerUnarySccDemandReadyStart input pairs
  let last := steinerUnarySccDemandReadyHalted f.crossings f.quotient f.table f.original f.queue f.raw f.bare f.records
  let extra := sccReplayTapes {}
  let next := SccReplayLabel.move backward false
  let tag := sccReplayPrepareTag backward
  let mount := StackIndexEmbedding.mountedReturn sccReplayPrepareSlots tag next extra
  have child := StackIndexEmbedding.mountedReturn_run sccReplayPrepareSlots tag next extra
    (base := SccReplayPrepare.m) (host := sccReplayProgram) (fun _ => rfl) (steinerUnarySccDemandReadyMachine_run graph demands suffix)
  have entered : mount first = steinerUnarySccDemandReplayStart backward input pairs := by
    apply congrArg (fun t : SccReplayTapes =>
      (⟨some (.prepare backward SccReplayPrepare.main),sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayPreparationTapes {table := input,queue := pairs} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccReplayCfg (some next) f := by
    apply congrArg (fun t : SccReplayTapes => (⟨some next,sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayPreparationTapes f last.stk
    intro i
    fin_cases i <;> rfl
  change SccReplayRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem sccReplayExecutionTapes {K : Type} (slots : K ↪ Fin 170) (purchases graph queue : K)
    (isPurchased : slots purchases=69) (isGraph : slots graph=64) (isQueue : slots queue=63)
    (f : SccReplayFields) (t : K → SccReplayWord) (mounted : ∀ i, t i=sccReplayTapes f (slots i)) :
    StackIndexEmbedding.tapesAt slots (fun i => (t i).map id)
      (sccReplayTapes {f with purchased := [],raw := [],queue := []})=sccReplayTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [sccReplayTapes,show p≠69 from fun eq => outside purchases (isPurchased.trans eq.symm),
    show p≠64 from fun eq => outside graph (isGraph.trans eq.symm),
    show p≠63 from fun eq => outside queue (isQueue.trans eq.symm),ite_false]

private noncomputable def sccReplayForwardRun {n : ℕ} (quotient demands : List (SccReplayArc n)) (f : SccReplayFields) :
    let raw := steinerUnarySccConnectorGraphWord quotient
    let queue := encodeSteinerUnaryPriorityForwardRequests demands []
    let result := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay quotient [] demands)
    SccReplayRun (sccReplayCfg (some (.forward SccReplayForward.main)) {f with raw,queue,purchased := []})
      (sccReplayCfg (some .finish) {f with raw,queue := [sccReplayDivider],purchased := result})
      (steinerUnaryPriorityForwardReplayClock.eval (raw.length+(encodeSteinerUnaryCutRowStream demands).length)) := by
  intro raw queue result
  let first := steinerUnaryPriorityForwardReplayStart raw [] queue
  let last := steinerUnaryPriorityForwardReplayHalted raw result [sccReplayDivider]
  let extra := sccReplayTapes {f with purchased := [],raw := [],queue := []}
  let mount := StackIndexEmbedding.mountedReturn sccReplayForwardSlots sccReplayForwardTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run sccReplayForwardSlots sccReplayForwardTag .finish extra
    (base := SccReplayForward.m) (host := sccReplayProgram) (fun _ => rfl) (steinerUnaryPriorityForwardReplayMachine_run quotient [] demands [])
  have entered : mount first = sccReplayCfg (some (.forward SccReplayForward.main)) {f with raw,queue,purchased := []} := by
    apply congrArg (fun t : SccReplayTapes => (⟨some (.forward SccReplayForward.main),sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayExecutionTapes sccReplayForwardSlots 8 36 94 rfl rfl rfl {f with raw,queue,purchased := []} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccReplayCfg (some .finish) {f with raw,queue := [sccReplayDivider],purchased := result} := by
    apply congrArg (fun t : SccReplayTapes => (⟨some .finish,sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayExecutionTapes sccReplayForwardSlots 8 36 94 rfl rfl rfl
      {f with raw,queue := [sccReplayDivider],purchased := result} last.stk
    intro i
    fin_cases i <;> rfl
  change SccReplayRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  simpa only [show encodeSteinerUnaryCutRowStream ([] : List (SccReplayArc n))=[] from rfl,List.length_nil,Nat.add_zero] using child

private noncomputable def sccReplayBackwardRun {n : ℕ} (quotient demands : List (SccReplayArc n)) (f : SccReplayFields) :
    let raw := steinerUnarySccConnectorGraphWord quotient
    let queue := encodeSteinerUnaryPriorityForwardRequests demands []
    let result := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityBackwardReplay quotient [] demands)
    SccReplayRun (sccReplayCfg (some (.backward SccReplayBackward.main)) {f with raw,queue,purchased := []})
      (sccReplayCfg (some .finish) {f with raw,queue := [sccReplayDivider],purchased := result})
      (steinerUnaryPriorityBackwardReplayClock.eval (raw.length+(encodeSteinerUnaryCutRowStream demands).length)) := by
  intro raw queue result
  let first := steinerUnaryPriorityBackwardReplayStart raw [] queue
  let last := steinerUnaryPriorityBackwardReplayHalted raw result [sccReplayDivider]
  let extra := sccReplayTapes {f with purchased := [],raw := [],queue := []}
  let mount := StackIndexEmbedding.mountedReturn sccReplayBackwardSlots sccReplayBackwardTag .finish extra
  have child := StackIndexEmbedding.mountedReturn_run sccReplayBackwardSlots sccReplayBackwardTag .finish extra
    (base := SccReplayBackward.m) (host := sccReplayProgram) (fun _ => rfl) (steinerUnaryPriorityBackwardReplayMachine_run quotient [] demands [])
  have entered : mount first = sccReplayCfg (some (.backward SccReplayBackward.main)) {f with raw,queue,purchased := []} := by
    apply congrArg (fun t : SccReplayTapes => (⟨some (.backward SccReplayBackward.main),sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayExecutionTapes sccReplayBackwardSlots 8 36 94 rfl rfl rfl {f with raw,queue,purchased := []} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccReplayCfg (some .finish) {f with raw,queue := [sccReplayDivider],purchased := result} := by
    apply congrArg (fun t : SccReplayTapes => (⟨some .finish,sccReplayInitial,t⟩ : SccReplayHost.Cfg))
    apply sccReplayExecutionTapes sccReplayBackwardSlots 8 36 94 rfl rfl rfl
      {f with raw,queue := [sccReplayDivider],purchased := result} last.stk
    intro i
    fin_cases i <;> rfl
  change SccReplayRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  simpa only [show encodeSteinerUnaryCutRowStream ([] : List (SccReplayArc n))=[] from rfl,List.length_nil,Nat.add_zero] using child

private noncomputable def sccReplayChosenRun {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n))
    (suffix : SccReplayWord) :
    let f := sccReplayPreparedFields graph demands suffix
    let size := f.raw.length+f.queue.length
    let result := encodeSteinerUnaryCutRowStream (steinerUnarySccDemandReplayRows backward graph demands)
    SccReplayRun (sccReplayCfg (some (sccReplayEntry backward)) {f with queue := f.queue++[sccReplayDivider]})
      (sccReplayCfg (some .finish) {f with queue := [sccReplayDivider],purchased := result})
      (steinerUnaryPriorityForwardReplayClock.eval size+steinerUnaryPriorityBackwardReplayClock.eval size) := by
  intro f size result
  let quotient := steinerUnarySccCondensationRows graph
  let requests := steinerUnarySccProjectedDemandRows graph demands
  cases backward with
  | false =>
    have run := sccReplayForwardRun quotient requests f
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (Nat.le_add_right _ _)⟩
  | true =>
    have run := sccReplayBackwardRun quotient requests f
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (Nat.le_add_left _ _)⟩

private theorem sccReplayRequestCount {n : ℕ} (requests : List (SccReplayArc n)) :
    requests.length≤(encodeSteinerUnaryCutRowStream requests).length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction requests with
  | nil => exact Nat.zero_le _
  | cons d rest ih =>
    rw [List.map_cons,show steinerUnaryArcValues d=(d.1.val,d.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega

private theorem sccReplayRawLength {n : ℕ} (graph : List (SccReplayArc n)) :
    (steinerUnarySccConnectorGraphWord graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length := by
  change (steinerUnaryOriginalLateGraph graph).length=_
  rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
  simp only [encodeSteinerUnaryAllVertexCandidates,encodeSteinerUnaryCutRowStream,List.length_append,
    List.length_replicate,List.length_cons]
  omega

private theorem sccReplayClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y below
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)

/-- Bound both replay orientations on the quotient prepared from the original input. -/
noncomputable def steinerUnarySccDemandReplayClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Y := Polynomial.C 2*X^3+Polynomial.C 2*X^2+X
  steinerUnarySccDemandReadyClock+steinerUnaryPriorityForwardReplayClock.comp Y+
    steinerUnaryPriorityBackwardReplayClock.comp Y+Polynomial.C 4*X^2+Polynomial.C 4

/-- Run one chosen priority algorithm from the original graph and demands and return its exact selected quotient edges. -/
noncomputable def steinerUnarySccDemandReplayMachine_run {n : ℕ} (backward : Bool) (graph demands : List (SccReplayArc n))
    (suffix : SccReplayWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    let f := sccReplayPreparedFields graph demands suffix
    let result := encodeSteinerUnaryCutRowStream (steinerUnarySccDemandReplayRows backward graph demands)
    let size := (encodeSteinerUnarySccCondensation graph []).length+pairs.length
    SccReplayRun (steinerUnarySccDemandReplayStart backward input pairs)
      (steinerUnarySccDemandReplayHalted f.crossings f.quotient f.table f.original f.raw f.bare f.records result)
      (steinerUnarySccDemandReplayClock.eval size) := by
  intro input pairs f result size
  have prep := sccReplayPrepareRun backward graph demands suffix
  have frame := sccReplayFrame backward f f.queue
  have choose := sccReplayChosenRun backward graph demands suffix
  have finish : SccReplayRun (sccReplayCfg (some .finish) {f with queue := [sccReplayDivider],purchased := result})
      (steinerUnarySccDemandReplayHalted f.crossings f.quotient f.table f.original f.raw f.bare f.records result) 1 := by
    apply sccReplayOne
    change some (⟨none,sccReplayInitial,Function.update
      (sccReplayTapes {f with queue := [sccReplayDivider],purchased := result}) 63 []⟩ : SccReplayHost.Cfg)=_
    rw [sccReplaySetQueue]
    rfl
  have all := sccReplayThen (sccReplayThen (sccReplayThen prep frame) choose) finish
  have nFits : n+1≤size := by
    have shape := sccReplayRawLength graph
    change (steinerUnaryOriginalLateGraph graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length at shape
    change n+1≤(steinerUnaryOriginalLateGraph graph++[sccReplayDivider]).length+pairs.length
    simp only [List.length_append,List.length_singleton]
    omega
  have nRange : n≤size := by omega
  have requestCount : demands.length≤size := by
    have count : demands.length≤pairs.length := sccReplayRequestCount demands
    dsimp only [size]
    omega
  have projected : f.queue.length≤2*n*demands.length := by
    have bound := steinerUnaryCutRowStream_length_le (steinerUnarySccProjectedDemandRows graph demands)
    change (encodeSteinerUnaryCutRowStream (steinerUnarySccProjectedDemandRows graph demands)).length≤2*n*demands.length
    simpa only [steinerUnarySccProjectedDemandRows_eq,List.length_map] using bound
  have projectedFit : f.queue.length≤2*size^2 :=
    projected.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 nRange) requestCount).trans_eq (by ring))
  have quotientShape : f.raw.length=n+1+f.quotient.length := sccReplayRawLength (steinerUnarySccCondensationRows graph)
  have quotientFit : f.quotient.length≤2*size^3 := (steinerUnarySccCondensationRows_encoded_length_le graph).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left nRange 3))
  have total : f.raw.length+f.queue.length≤2*size^3+2*size^2+size := by omega
  have fw : steinerUnaryPriorityForwardReplayClock.eval (f.raw.length+f.queue.length)≤
      steinerUnaryPriorityForwardReplayClock.eval (2*size^3+2*size^2+size) := sccReplayClockMono _ total
  have bw : steinerUnaryPriorityBackwardReplayClock.eval (f.raw.length+f.queue.length)≤
      steinerUnaryPriorityBackwardReplayClock.eval (2*size^3+2*size^2+size) := sccReplayClockMono _ total
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change steinerUnarySccDemandReadyClock.eval size+(2*f.queue.length+3)+
    (steinerUnaryPriorityForwardReplayClock.eval (f.raw.length+f.queue.length)+
      steinerUnaryPriorityBackwardReplayClock.eval (f.raw.length+f.queue.length))+1≤_
  simp only [steinerUnarySccDemandReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
