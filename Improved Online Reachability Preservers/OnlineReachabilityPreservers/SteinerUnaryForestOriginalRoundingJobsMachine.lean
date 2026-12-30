import OnlineReachabilityPreservers.SteinerEarlyLegEnumeration
import OnlineReachabilityPreservers.SteinerUnaryForestRoundingJobsMachine

/-! Generate the original early-round job list directly from the graph. -/

namespace OnlineReachabilityPreservers

open Finset StateTransition Turing Turing.TM2.Stmt

/-- The original graph determines all three job bounds. -/
def steinerForestOriginalRoundingJobs (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) : List SteinerForestRoundingJob :=
  steinerForestRoundingJobs (earlyTrialCount (Fin n) h) ((forestScale G h).log2+1) (steinerForestRoundingCopyCount n h)

/-- A job from that exact list names a typed trial, tier and original copied vertex. -/
def steinerForestOriginalRoundingJobData (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (job : SteinerForestRoundingJob)
    (member : job ∈ steinerForestOriginalRoundingJobs h G) :
    Fin (earlyTrialCount (Fin n) h) × Fin ((forestScale G h).log2+1) × HeightForestVertex (Fin n) h :=
  let bounds := (mem_steinerForestRoundingJobs _ _ _ _).mp member
  (⟨job.trial,bounds.1⟩,⟨job.tier,bounds.2.1⟩,(steinerForestRoundingCopyIndex n h).symm ⟨job.rank,bounds.2.2⟩)

/-- Every original choice of trial, tier and copied vertex is a job in the generated list. -/
theorem exists_steinerForestOriginalRoundingJob (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (trial : Fin (earlyTrialCount (Fin n) h)) (tier : Fin ((forestScale G h).log2+1)) (vertex : HeightForestVertex (Fin n) h) :
    ∃ (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h G),
      steinerForestOriginalRoundingJobData h G job member = (trial,tier,vertex) := by
  let rank := steinerForestRoundingCopyIndex n h vertex
  let job : SteinerForestRoundingJob := ⟨trial.val,tier.val,rank.val⟩
  have member : job ∈ steinerForestOriginalRoundingJobs h G :=
    (mem_steinerForestRoundingJobs _ _ _ _).mpr ⟨trial.isLt,tier.isLt,rank.isLt⟩
  refine ⟨job,member,?_⟩
  change (trial,tier,(steinerForestRoundingCopyIndex n h).symm rank) = (trial,tier,vertex)
  rw [Equiv.symm_apply_apply]

/-- The source decision for one original job, including the empty-history test. -/
noncomputable def steinerForestOriginalRoundingJobDecision (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample G h) (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h G) :
    Option (HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) := by
  classical
  let (trial,tier,vertex) := steinerForestOriginalRoundingJobData h G job member
  let root := heightForestRoot vertex
  let side := heightForestSide vertex
  let node := heightForestHistory vertex
  let sample := samples trial root tier
  let charges := (forestFractionalRun G h arrivals).1
  exact if node.val ≠ [] ∧ sample.1.val < 2^tier.val ∧ forestLegSelected G charges (forestScale G h) root tier sample side node then
    some (heightForestLegArc root side node) else none

/-- Run the original decision on every scheduled record. -/
noncomputable def steinerForestOriginalRoundingJobDecisions (h : ℕ) {n : ℕ} (G : Arcs (Fin n))
    (arrivals : List (Fin n × Fin n)) (samples : EarlyRoundSample G h) : Arcs (HeightForestVertex (Fin n) h) := by
  classical
  exact ((steinerForestOriginalRoundingJobs h G).attach.filterMap fun job =>
    steinerForestOriginalRoundingJobDecision h G arrivals samples job.val job.property).toFinset

/-- The exact numerical schedule selects the accepted nonempty legs used in the mathematical round. -/
theorem steinerForestOriginalRoundingJobDecisions_eq (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample G h) : steinerForestOriginalRoundingJobDecisions h G arrivals samples = earlyMetricLegDecisions G h arrivals samples := by
  classical
  ext edge
  rw [steinerForestOriginalRoundingJobDecisions,List.mem_toFinset,List.mem_filterMap,mem_earlyMetricLegDecisions]
  constructor
  · rintro ⟨⟨job,member⟩,_,chosen⟩
    let data := steinerForestOriginalRoundingJobData h G job member
    let root := heightForestRoot data.2.2
    let side := heightForestSide data.2.2
    let node := heightForestHistory data.2.2
    let sample := samples data.1 root data.2.1
    let charges := (forestFractionalRun G h arrivals).1
    change (if node.val ≠ [] ∧ sample.1.val < 2^data.2.1.val ∧ forestLegSelected G charges (forestScale G h) root data.2.1 sample side node then
      some (heightForestLegArc root side node) else none) = some edge at chosen
    split at chosen
    next kept => exact ⟨data.1,data.2.1,root,side,node,kept.1,kept.2.1,kept.2.2,Option.some.inj chosen⟩
    next => contradiction
  · rintro ⟨trial,tier,root,side,node,nonempty,activated,selected,equal⟩
    obtain ⟨job,member,data⟩ := exists_steinerForestOriginalRoundingJob h G trial tier (heightCopy root side node)
    refine ⟨⟨job,member⟩,List.mem_attach _ _,?_⟩
    change steinerForestOriginalRoundingJobDecision h G arrivals samples job member = some edge
    unfold steinerForestOriginalRoundingJobDecision
    rw [data]
    simp only [heightForestRoot_copy,heightForestSide_copy,heightForestHistory_copy,ite_eq_left (And.intro nonempty (And.intro activated selected)),equal]

/-- The accepted graph-derived jobs expand to the original round's graph. -/
theorem steinerForestOriginalRoundingJobDecisions_expands (h : ℕ) {n : ℕ} (G : Arcs (Fin n)) (arrivals : List (Fin n × Fin n))
    (samples : EarlyRoundSample G h) :
    expandHeightForest G (steinerForestOriginalRoundingJobDecisions h G arrivals samples) = expandHeightForest G (earlyMetricAt G h arrivals samples) := by
  rw [steinerForestOriginalRoundingJobDecisions_eq,earlyMetricAt_expand_legDecisions]

/-- From the raw graph, the result is the original count and all actual trial, tier and copied-rank jobs. -/
def steinerUnaryForestOriginalRoundingJobsAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : List SteinerUnaryRoundingRowSymbol :=
  steinerUnaryForestRoundingJobsAnswer n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h)

private abbrev OriginalJobsCopiedRanks (h : ℕ) := steinerUnaryForestOriginalRoundingCopyFrameMachine h
private abbrev OriginalJobsEnumerator := steinerUnaryForestRoundingJobsMachine
private abbrev OriginalJobsCopiedLabel := (OriginalJobsCopiedRanks 0).Λ
private abbrev OriginalJobsCopiedRegister := (OriginalJobsCopiedRanks 0).σ
private instance : Fintype OriginalJobsCopiedLabel := (OriginalJobsCopiedRanks 0).ΛFin
private instance : Fintype OriginalJobsCopiedRegister := (OriginalJobsCopiedRanks 0).σFin
private instance : Fintype OriginalJobsEnumerator.Λ := OriginalJobsEnumerator.ΛFin
private instance : Fintype OriginalJobsEnumerator.σ := OriginalJobsEnumerator.σFin

private inductive OriginalJobsLabel where
  | ranks (label : OriginalJobsCopiedLabel) | jobs (label : OriginalJobsEnumerator.Λ) | finish
  deriving Fintype

private abbrev OriginalJobsSymbol := SteinerUnaryRoundingRowSymbol
private abbrev OriginalJobsRegister := OriginalJobsCopiedRegister × OriginalJobsEnumerator.σ
private abbrev OriginalJobsCode := StackMachineTag.Program (Fin 29) OriginalJobsSymbol OriginalJobsLabel OriginalJobsRegister

private def originalJobsInitial : OriginalJobsRegister := ((OriginalJobsCopiedRanks 0).initialState,OriginalJobsEnumerator.initialState)
private def originalJobsRankEntry : OriginalJobsLabel := .ranks (OriginalJobsCopiedRanks 0).main
private def originalJobsEnumEntry : OriginalJobsLabel := .jobs OriginalJobsEnumerator.main
private def originalJobsRankSlots : Fin 29 ↪ Fin 29 := (Equiv.refl (Fin 29)).toEmbedding
private def originalJobsEnumSlots : Fin 10 ↪ Fin 29 := (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 29) 8).toEmbedding

private def originalJobsRankTag : StackMachineTag OriginalJobsSymbol OriginalJobsSymbol OriginalJobsCopiedLabel
    OriginalJobsLabel OriginalJobsCopiedRegister OriginalJobsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,OriginalJobsEnumerator.initialState)
  readRegister := Prod.fst
  writeLabel := .ranks
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalJobsEnumTag : StackMachineTag OriginalJobsSymbol OriginalJobsSymbol OriginalJobsEnumerator.Λ
    OriginalJobsLabel OriginalJobsEnumerator.σ OriginalJobsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((OriginalJobsCopiedRanks 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .jobs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalJobsProgram (h : ℕ) : OriginalJobsLabel → OriginalJobsCode
  | .ranks label => StackIndexEmbedding.statement originalJobsRankSlots
      (originalJobsRankTag.returningStatement originalJobsEnumEntry ((OriginalJobsCopiedRanks h).m label))
  | .jobs label => StackIndexEmbedding.statement originalJobsEnumSlots
      (originalJobsEnumTag.returningStatement .finish (OriginalJobsEnumerator.m label))
  | .finish => load (fun _ => originalJobsInitial) halt

/-- Compute the original copied-rank frame and pass it to the two native products. -/
abbrev steinerUnaryForestOriginalRoundingJobsMachine (h : ℕ) : FinTM2 where
  K := Fin 29
  k₀ := 5
  k₁ := 8
  Γ _ := OriginalJobsSymbol
  Λ := OriginalJobsLabel
  σ := OriginalJobsRegister
  m := originalJobsProgram h
  initialState := originalJobsInitial
  main := originalJobsRankEntry

private def originalJobsEmpty : Fin 29 → List OriginalJobsSymbol := fun _ => []
private def originalJobsCfg (h : ℕ) (label : Option OriginalJobsLabel) (port : Fin 29) (word : List OriginalJobsSymbol) :
    (steinerUnaryForestOriginalRoundingJobsMachine h).Cfg :=
  ⟨label,originalJobsInitial,Function.update originalJobsEmpty port word⟩

private abbrev OriginalJobsRun {h : ℕ} (a b : (steinerUnaryForestOriginalRoundingJobsMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalRoundingJobsMachine h).step a (some b) time

private def originalJobsThen {h : ℕ} {a b c : (steinerUnaryForestOriginalRoundingJobsMachine h).Cfg} {x y : ℕ}
    (first : OriginalJobsRun (h := h) a b x) (second : OriginalJobsRun (h := h) b c y) : OriginalJobsRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private noncomputable def originalJobsRunRanks (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
    OriginalJobsRun (h := h) (originalJobsCfg h (some originalJobsRankEntry) 5 raw) (originalJobsCfg h (some originalJobsEnumEntry) 8 ranks)
      ((steinerUnaryForestOriginalRoundingCopyFrameClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  have vacant (slot : Fin 29) : originalJobsEmpty (originalJobsRankSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_singleton originalJobsRankSlots originalJobsRankTag originalJobsEnumEntry originalJobsEmpty vacant rfl
    (initList (OriginalJobsCopiedRanks h) raw) 5 raw originalJobsRankEntry originalJobsInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton originalJobsRankSlots originalJobsRankTag originalJobsEnumEntry originalJobsEmpty vacant rfl
    (haltList (OriginalJobsCopiedRanks h) ranks) 8 ranks originalJobsEnumEntry originalJobsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalJobsRankSlots originalJobsRankTag originalJobsEnumEntry originalJobsEmpty
    (base := (OriginalJobsCopiedRanks h).m) (host := originalJobsProgram h) (fun _ => rfl)
    (steinerUnaryForestOriginalRoundingCopyFrameMachine_run h graph)
  rw [input,output] at run
  exact run

private noncomputable abbrev originalJobsEnumClock := steinerUnaryForestRoundingJobsMachine_polytime.time

private noncomputable def originalJobsRunEnumeration (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
    let out := steinerUnaryForestOriginalRoundingJobsAnswer h graph
    OriginalJobsRun (h := h) (originalJobsCfg h (some originalJobsEnumEntry) 8 ranks) (originalJobsCfg h (some .finish) 8 out)
      (originalJobsEnumClock.eval ranks.length) := by
  let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  let out := steinerUnaryForestOriginalRoundingJobsAnswer h graph
  let counts : ℕ × ℕ × ℕ × ℕ := ⟨n,(forestScale graph.toFinset h).log2+1,earlyTrialCount (Fin n) h,steinerForestRoundingCopyCount n h⟩
  have vacant (slot : Fin 10) : originalJobsEmpty (originalJobsEnumSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_singleton originalJobsEnumSlots originalJobsEnumTag .finish originalJobsEmpty vacant rfl
    (initList OriginalJobsEnumerator ranks) 0 ranks originalJobsEnumEntry originalJobsInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton originalJobsEnumSlots originalJobsEnumTag .finish originalJobsEmpty vacant rfl
    (haltList OriginalJobsEnumerator out) 0 out .finish originalJobsInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalJobsEnumerator ranks (some out) (originalJobsEnumClock.eval ranks.length) := by
    have checked := steinerUnaryForestRoundingJobsMachine_polytime.outputsFun counts
    change TM2OutputsInTime OriginalJobsEnumerator (ranks.map id) (some (out.map id)) (originalJobsEnumClock.eval ranks.length) at checked
    simpa only [List.map_id_fun,id_eq] using checked
  have run := StackIndexEmbedding.mountedReturn_run originalJobsEnumSlots originalJobsEnumTag .finish originalJobsEmpty
    (base := OriginalJobsEnumerator.m) (host := originalJobsProgram h) (fun _ => rfl) child
  rw [input,output] at run
  exact run

private theorem originalJobsPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

/-- At fixed height the original graph schedules all jobs within a polynomial clock. -/
noncomputable def steinerUnaryForestOriginalRoundingJobsClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRoundingCopyFrameClock h+originalJobsEnumClock.comp (steinerUnaryForestOriginalRoundingCopyFrameSize h)+Polynomial.C 1

noncomputable def steinerUnaryForestOriginalRoundingJobsMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    TM2OutputsInTime (steinerUnaryForestOriginalRoundingJobsMachine h) raw (some (steinerUnaryForestOriginalRoundingJobsAnswer h graph))
      ((steinerUnaryForestOriginalRoundingJobsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  let out := steinerUnaryForestOriginalRoundingJobsAnswer h graph
  let host := steinerUnaryForestOriginalRoundingJobsMachine h
  have first := originalJobsRunRanks h graph
  have second := originalJobsRunEnumeration h graph
  have finish : OriginalJobsRun (h := h) (originalJobsCfg h (some .finish) 8 out) (originalJobsCfg h none 8 out) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := originalJobsThen (originalJobsThen first second) finish
  have input : originalJobsCfg h (some originalJobsRankEntry) 5 raw = initList host raw := by
    apply congrArg (TM2.Cfg.mk (some originalJobsRankEntry) originalJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  have output : originalJobsCfg h none 8 out = haltList host out := by
    apply congrArg (TM2.Cfg.mk none originalJobsInitial)
    funext slot
    fin_cases slot <;> rfl
  change OriginalJobsRun (h := h) (originalJobsCfg h (some originalJobsRankEntry) 5 raw) (originalJobsCfg h none 8 out) _ at run
  rw [input,output] at run
  have fits : ranks.length ≤ (steinerUnaryForestOriginalRoundingCopyFrameSize h).eval raw.length := steinerUnaryForestOriginalRoundingCopyFrameAnswer_length_le h graph
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryForestOriginalRoundingCopyFrameClock h).eval raw.length+originalJobsEnumClock.eval ranks.length+1 ≤
    (steinerUnaryForestOriginalRoundingJobsClock h).eval raw.length
  simp only [steinerUnaryForestOriginalRoundingJobsClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C]
  exact Nat.add_le_add_right (Nat.add_le_add_left (originalJobsPolyMono _ fits) _) _

noncomputable def steinerUnaryForestOriginalRoundingJobsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes input.2)
      id (fun input => steinerUnaryForestOriginalRoundingJobsAnswer h input.2) where
  tm := steinerUnaryForestOriginalRoundingJobsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalRoundingJobsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalRoundingJobsMachine_run h input.2

/-- A fixed-height graph has a polynomial-size framed job list. -/
noncomputable def steinerUnaryForestOriginalRoundingJobsSize (h : ℕ) : Polynomial ℕ :=
  let F := steinerUnaryForestOriginalRoundingCopyFrameSize h
  F+Polynomial.C 1+(F+Polynomial.C 1+(F+Polynomial.C 2)^3+Polynomial.C 2)^3

theorem steinerUnaryForestOriginalRoundingJobsAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestOriginalRoundingJobsAnswer h graph).length ≤
      (steinerUnaryForestOriginalRoundingJobsSize h).eval (encodeSteinerUnaryGraphHopCodes graph).length := by
  let ranks := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  let X := ranks.length
  let F := (steinerUnaryForestOriginalRoundingCopyFrameSize h).eval (encodeSteinerUnaryGraphHopCodes graph).length
  have fits : X ≤ F := steinerUnaryForestOriginalRoundingCopyFrameAnswer_length_le h graph
  have size : (steinerUnaryForestOriginalRoundingJobsAnswer h graph).length ≤ X+1+(X+1+(X+2)^3+2)^3 :=
    steinerUnaryForestRoundingJobsAnswer_length_le n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h)
  refine size.trans ?_
  simp only [steinerUnaryForestOriginalRoundingJobsSize,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C]
  change X+1+(X+1+(X+2)^3+2)^3 ≤ F+1+(F+1+(F+2)^3+2)^3
  gcongr

end OnlineReachabilityPreservers
