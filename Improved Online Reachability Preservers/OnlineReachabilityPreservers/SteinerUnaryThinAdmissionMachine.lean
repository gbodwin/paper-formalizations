import OnlineReachabilityPreservers.SteinerThinOriginalTraceWork
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalDemandFreshMachine
import OnlineReachabilityPreservers.SteinerUnaryLateIntervalOriginalMachine

/-! One native admission test on an interval-query frame and a chronological history frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Distinguish the interval-query alphabet from the request-history alphabet. -/
abbrev SteinerThinAdmissionSymbol := SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledLegEndpointSymbol

private abbrev ThinAdmissionClassify := steinerUnaryLateIntervalOriginalMachine
private abbrev ThinAdmissionFresh := steinerUnaryForestOriginalDemandFreshMachine
private abbrev ThinAdmissionPorts := Fin (54+8)
private abbrev ThinAdmissionWord := List SteinerThinAdmissionSymbol
private abbrev ThinAdmissionTapes := ThinAdmissionPorts → ThinAdmissionWord

private instance : Fintype SteinerGraphSeedStartSymbol := ThinAdmissionClassify.Γk₀Fin
private instance : Fintype SteinerForestScheduledLegEndpointSymbol := ThinAdmissionFresh.Γk₀Fin
private instance : Fintype ThinAdmissionClassify.Λ := ThinAdmissionClassify.ΛFin
private instance : Fintype ThinAdmissionClassify.σ := ThinAdmissionClassify.σFin
private instance : Fintype ThinAdmissionFresh.Λ := ThinAdmissionFresh.ΛFin
private instance : Fintype ThinAdmissionFresh.σ := ThinAdmissionFresh.σFin

private inductive ThinAdmissionLabel where
  | classify (stage : ThinAdmissionClassify.Λ)
  | fresh (stage : ThinAdmissionFresh.Λ)
  | decideKeep
  deriving Fintype

private abbrev ThinAdmissionRegister := ThinAdmissionClassify.σ × ThinAdmissionFresh.σ × Bool
private abbrev ThinAdmissionCode :=
  StackMachineTag.Program ThinAdmissionPorts SteinerThinAdmissionSymbol ThinAdmissionLabel ThinAdmissionRegister

private def thinAdmissionInitial : ThinAdmissionRegister :=
  (ThinAdmissionClassify.initialState,ThinAdmissionFresh.initialState,false)
private def thinAdmissionStageFresh : ThinAdmissionLabel := .fresh ThinAdmissionFresh.main

private def thinAdmissionClassifySlots : Fin 54 ↪ ThinAdmissionPorts := Fin.castAddEmb 8
private def thinAdmissionFreshSlots : Fin 7 ↪ ThinAdmissionPorts := (Fin.castAddEmb 1).trans (Fin.natAddEmb 54)

private def thinAdmissionClassifyTag :
    StackMachineTag SteinerGraphSeedStartSymbol SteinerThinAdmissionSymbol ThinAdmissionClassify.Λ
      ThinAdmissionLabel ThinAdmissionClassify.σ ThinAdmissionRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun reg => (reg,ThinAdmissionFresh.initialState,false)
  readRegister := Prod.fst
  writeLabel := .classify
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinAdmissionFreshTag :
    StackMachineTag SteinerForestScheduledLegEndpointSymbol SteinerThinAdmissionSymbol ThinAdmissionFresh.Λ
      ThinAdmissionLabel ThinAdmissionFresh.σ ThinAdmissionRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister := fun reg => (ThinAdmissionClassify.initialState,reg,false)
  readRegister := fun reg => reg.2.1
  writeLabel := .fresh
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinAdmissionClassFlag : Option SteinerThinAdmissionSymbol → Bool
  | some (.inl (.inr (.inr (.inl false)))) => true
  | _ => false

private def thinAdmissionFreshFlag : Option SteinerThinAdmissionSymbol → Bool
  | some (.inr (.inr (.inr (.inl (some (.decided true)))))) => true
  | _ => false

/-- The output flag records whether this request extends the admitted trace. -/
def steinerUnaryThinAdmissionFlag (keep : Bool) : SteinerThinAdmissionSymbol :=
  Sum.inr (steinerForestOriginalDemandNonselfFlag keep)

private def thinAdmissionProgram : ThinAdmissionLabel → ThinAdmissionCode
  | .classify stage => StackIndexEmbedding.statement thinAdmissionClassifySlots
      (thinAdmissionClassifyTag.returningStatement thinAdmissionStageFresh (ThinAdmissionClassify.m stage))
  | .fresh stage => StackIndexEmbedding.statement thinAdmissionFreshSlots
      (thinAdmissionFreshTag.returningStatement .decideKeep (ThinAdmissionFresh.m stage))
  | .decideKeep =>
      peek 48 (fun _ symbol => (ThinAdmissionClassify.initialState,ThinAdmissionFresh.initialState,
        thinAdmissionClassFlag symbol)) <|
      peek 54 (fun reg symbol => (ThinAdmissionClassify.initialState,ThinAdmissionFresh.initialState,
        reg.2.2 && thinAdmissionFreshFlag symbol)) <|
      push 61 (fun reg => steinerUnaryThinAdmissionFlag reg.2.2) <|
      load (fun _ => thinAdmissionInitial) halt

/-- Run the actual interval and history tests and emit their conjunction. -/
abbrev steinerUnaryThinAdmissionMachine : FinTM2 where
  K := ThinAdmissionPorts
  k₀ := 48
  k₁ := 61
  Γ _ := SteinerThinAdmissionSymbol
  Λ := ThinAdmissionLabel
  σ := ThinAdmissionRegister
  main := .classify ThinAdmissionClassify.main
  initialState := thinAdmissionInitial
  m := thinAdmissionProgram

private abbrev ThinAdmissionHost := steinerUnaryThinAdmissionMachine
private abbrev ThinAdmissionRun (first last : ThinAdmissionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinAdmissionHost.step first (some last) ticks

private def thinAdmissionBank (graph : Fin 54 → List SteinerGraphSeedStartSymbol)
    (history : Fin 7 → List SteinerForestScheduledLegEndpointSymbol) (out : ThinAdmissionWord)
    (port : ThinAdmissionPorts) : ThinAdmissionWord :=
  Fin.addCases (m := 54) (n := 8) (motive := fun _ => ThinAdmissionWord)
    (fun i => (graph i).map Sum.inl)
    (fun i => Fin.addCases (m := 7) (n := 1) (motive := fun _ => ThinAdmissionWord)
      (fun j => (history j).map Sum.inr) (fun _ => out) i) port

private def thinAdmissionCfg (state : Option ThinAdmissionLabel) (tapes : ThinAdmissionTapes) :
    ThinAdmissionHost.Cfg := ⟨state,thinAdmissionInitial,tapes⟩

/-- Start with the two encoded frames while leaving the output flag tape empty. -/
def steinerUnaryThinAdmissionStart (graph : List SteinerGraphSeedStartSymbol)
    (history : List SteinerForestScheduledLegEndpointSymbol) : ThinAdmissionHost.Cfg :=
  thinAdmissionCfg (some ThinAdmissionHost.main)
    (thinAdmissionBank (initList ThinAdmissionClassify graph).stk (initList ThinAdmissionFresh history).stk [])

private def thinAdmissionAfter (graph : ThinAdmissionClassify.Cfg) (history : ThinAdmissionFresh.Cfg)
    (keep : Bool) : ThinAdmissionHost.Cfg :=
  thinAdmissionCfg none (thinAdmissionBank graph.stk history.stk [steinerUnaryThinAdmissionFlag keep])

private noncomputable def thinAdmissionClassifierRun {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (carry : List SteinerGraphSeedStartSymbol) :
    let input := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry
    let word := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []
    let isThin := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if isThin then .thin else .missedThick
    Σ target : ThinAdmissionClassify.Cfg,
      Subtype (fun _ : EvalsToInTime ThinAdmissionClassify.step (initList ThinAdmissionClassify input)
        (some target) (steinerUnaryLateIntervalOriginalClock.eval word.length) =>
        target.l=none ∧ target.var=ThinAdmissionClassify.initialState ∧
        target.stk 48=steinerUnaryLateIntervalRouteReply mode carry) := by
  intro input word isThin mode
  refine ⟨_,steinerUnaryStandaloneThinClassifier_run graph demand threshold carry,?_⟩
  exact ⟨rfl,rfl,rfl⟩

/-- The decisions for one arrival extend exactly the admitted prefix of the raw trace. -/
theorem thinStandaloneArrivals_snoc_fresh {n : ℕ} (G : Arcs (Fin n)) (threshold : ℕ)
    (arrivals : List (Fin n × Fin n)) (demand : Fin n × Fin n) :
    let history := thinStandaloneArrivals G threshold arrivals
    let thin := decide ((reachInterval G demand).card ≤ threshold)
    thinStandaloneArrivals G threshold (arrivals++[demand]) =
      if thin && steinerForestOriginalDemandFresh demand history then history++[demand] else history := by
  intro history thin
  by_cases fits : (reachInterval G demand).card ≤ threshold
  · simp only [thin,decide_eq_true fits,Bool.true_and]
    unfold thinStandaloneArrivals
    rw [List.filter_append]
    simp only [List.filter_cons,decide_eq_true fits,List.filter_nil,ite_true]
    exact steinerForestOriginalDemandFresh_append demand _
  · simp only [thin,decide_eq_false fits,Bool.false_and,Bool.false_eq_true,ite_false]
    unfold thinStandaloneArrivals
    rw [List.filter_append]
    simp only [List.filter_cons,decide_eq_false fits,List.filter_nil,Bool.false_eq_true,ite_false,List.append_nil]
    rfl

private theorem thinAdmissionClassifyMount (low : Fin 54 → List SteinerGraphSeedStartSymbol)
    (history : Fin 7 → List SteinerForestScheduledLegEndpointSymbol) :
    StackIndexEmbedding.tapesAt thinAdmissionClassifySlots (fun i => (low i).map Sum.inl)
      (thinAdmissionBank (fun _ => []) history []) = thinAdmissionBank low history [] := by
  funext port
  refine Fin.addCases (m := 54) (n := 8) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinAdmissionClassifySlots (fun j => (low j).map Sum.inl)
      (thinAdmissionBank (fun _ => []) history []) (thinAdmissionClassifySlots i) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinAdmissionBank,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinAdmissionBank,Fin.addCases_right]
    · intro j same
      have values := congrArg Fin.val same
      change j.val=54+i.val at values
      omega

private theorem thinAdmissionFreshMount (low : Fin 54 → List SteinerGraphSeedStartSymbol)
    (history : Fin 7 → List SteinerForestScheduledLegEndpointSymbol) :
    StackIndexEmbedding.tapesAt thinAdmissionFreshSlots (fun i => (history i).map Sum.inr)
      (thinAdmissionBank low (fun _ => []) []) = thinAdmissionBank low history [] := by
  funext port
  refine Fin.addCases (m := 54) (n := 8) ?_ ?_ port
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinAdmissionBank,Fin.addCases_left]
    · intro j same
      have values := congrArg Fin.val same
      change 54+j.val=i.val at values
      omega
  · intro high
    refine Fin.addCases (m := 7) (n := 1) ?_ ?_ high
    · intro i
      simp only [thinAdmissionBank,Fin.addCases_left,Fin.addCases_right]
      change StackIndexEmbedding.tapesAt thinAdmissionFreshSlots (fun j => (history j).map Sum.inr)
        (thinAdmissionBank low (fun _ => []) []) (thinAdmissionFreshSlots i) = _
      exact StackIndexEmbedding.tapesAt_image _ _ _ _
    · intro i
      rw [StackIndexEmbedding.tapesAt_extra]
      · simp only [thinAdmissionBank,Fin.addCases_right]
      · intro j same
        have values := congrArg Fin.val same
        change 54+j.val=54+(7+i.val) at values
        omega

private theorem thinAdmissionClassifyMounted (state : ThinAdmissionClassify.Cfg)
    (history : Fin 7 → List SteinerForestScheduledLegEndpointSymbol) (label : ThinAdmissionLabel)
    (phase : (thinAdmissionClassifyTag.returningConfiguration thinAdmissionStageFresh state).l=some label)
    (initial : state.var=ThinAdmissionClassify.initialState) :
    StackIndexEmbedding.mountedReturn thinAdmissionClassifySlots thinAdmissionClassifyTag thinAdmissionStageFresh
      (thinAdmissionBank (fun _ => []) history []) state =
      thinAdmissionCfg (some label) (thinAdmissionBank state.stk history []) := by
  change (⟨(thinAdmissionClassifyTag.returningConfiguration thinAdmissionStageFresh state).l,
    (state.var,ThinAdmissionFresh.initialState,false),
    StackIndexEmbedding.tapesAt thinAdmissionClassifySlots (fun j => (state.stk j).map Sum.inl)
      (thinAdmissionBank (fun _ => []) history [])⟩ : ThinAdmissionHost.Cfg) = _
  rw [phase,initial,thinAdmissionClassifyMount]
  rfl

private theorem thinAdmissionFreshMounted (state : ThinAdmissionFresh.Cfg)
    (low : Fin 54 → List SteinerGraphSeedStartSymbol) (label : ThinAdmissionLabel)
    (phase : (thinAdmissionFreshTag.returningConfiguration .decideKeep state).l=some label)
    (initial : state.var=ThinAdmissionFresh.initialState) :
    StackIndexEmbedding.mountedReturn thinAdmissionFreshSlots thinAdmissionFreshTag .decideKeep
      (thinAdmissionBank low (fun _ => []) []) state =
      thinAdmissionCfg (some label) (thinAdmissionBank low state.stk []) := by
  change (⟨(thinAdmissionFreshTag.returningConfiguration .decideKeep state).l,
    (ThinAdmissionClassify.initialState,state.var,false),
    StackIndexEmbedding.tapesAt thinAdmissionFreshSlots (fun j => (state.stk j).map Sum.inr)
      (thinAdmissionBank low (fun _ => []) [])⟩ : ThinAdmissionHost.Cfg) = _
  rw [phase,initial,thinAdmissionFreshMount]
  rfl

private noncomputable def thinAdmissionClassifyStage (input : List SteinerGraphSeedStartSymbol)
    (history : List SteinerForestScheduledLegEndpointSymbol) (state : ThinAdmissionClassify.Cfg) (ticks : ℕ)
    (run : EvalsToInTime ThinAdmissionClassify.step (initList ThinAdmissionClassify input) (some state) ticks)
    (terminal : state.l=none) (initial : state.var=ThinAdmissionClassify.initialState) :
    ThinAdmissionRun (steinerUnaryThinAdmissionStart input history)
      (thinAdmissionCfg (some thinAdmissionStageFresh)
        (thinAdmissionBank state.stk (initList ThinAdmissionFresh history).stk [])) ticks := by
  let first := initList ThinAdmissionClassify input
  let high := (initList ThinAdmissionFresh history).stk
  have mounted := StackIndexEmbedding.mountedReturn_run thinAdmissionClassifySlots thinAdmissionClassifyTag
    thinAdmissionStageFresh (thinAdmissionBank (fun _ => []) high [])
    (base := ThinAdmissionClassify.m) (host := thinAdmissionProgram) (fun _ => rfl) run
  have phase := thinAdmissionClassifyTag.returningConfiguration_label_of_halt thinAdmissionStageFresh state terminal
  rw [thinAdmissionClassifyMounted first high ThinAdmissionHost.main rfl rfl,
    thinAdmissionClassifyMounted state high thinAdmissionStageFresh phase initial] at mounted
  exact mounted

private noncomputable def thinAdmissionFreshStage (low : Fin 54 → List SteinerGraphSeedStartSymbol)
    (input output : List SteinerForestScheduledLegEndpointSymbol) (ticks : ℕ)
    (run : TM2OutputsInTime ThinAdmissionFresh input (some output) ticks) :
    ThinAdmissionRun
      (thinAdmissionCfg (some thinAdmissionStageFresh) (thinAdmissionBank low (initList ThinAdmissionFresh input).stk []))
      (thinAdmissionCfg (some .decideKeep) (thinAdmissionBank low (haltList ThinAdmissionFresh output).stk []))
      ticks := by
  let first := initList ThinAdmissionFresh input
  let last := haltList ThinAdmissionFresh output
  have original := StackIndexEmbedding.mountedReturn_run thinAdmissionFreshSlots thinAdmissionFreshTag .decideKeep
    (thinAdmissionBank low (fun _ => []) []) (base := ThinAdmissionFresh.m) (host := thinAdmissionProgram)
    (fun _ => rfl) (show EvalsToInTime ThinAdmissionFresh.step first (some last) ticks from run)
  rw [thinAdmissionFreshMounted first low thinAdmissionStageFresh rfl rfl,
    thinAdmissionFreshMounted last low .decideKeep rfl rfl] at original
  exact original


private theorem thinAdmissionBank_setOut (low : Fin 54 → List SteinerGraphSeedStartSymbol)
    (history : Fin 7 → List SteinerForestScheduledLegEndpointSymbol) (flag : SteinerThinAdmissionSymbol) :
    Function.update (thinAdmissionBank low history []) 61 [flag] = thinAdmissionBank low history [flag] := by
  funext port
  refine Fin.addCases (m := 54) (n := 8) ?_ ?_ port
  · intro i
    have outside : Fin.castAdd 8 i ≠ (61 : ThinAdmissionPorts) := by
      intro eq
      have values := congrArg Fin.val eq
      change i.val=61 at values
      omega
    simp only [Function.update_of_ne outside,thinAdmissionBank,Fin.addCases_left]
  · intro high
    refine Fin.addCases (m := 7) (n := 1) ?_ ?_ high
    · intro i
      have outside : Fin.natAdd 54 (Fin.castAdd 1 i) ≠ (61 : ThinAdmissionPorts) := by
        intro eq
        have values := congrArg Fin.val eq
        change 54+i.val=61 at values
        omega
      simp only [Function.update_of_ne outside,thinAdmissionBank,Fin.addCases_right,Fin.addCases_left]
    · intro i
      have same : i=(0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rfl

private def thinAdmissionDecideRun {n : ℕ} (G : Arcs (Fin n)) (threshold : ℕ) (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) (carry : List SteinerGraphSeedStartSymbol)
    (rest : List SteinerForestScheduledLegEndpointSymbol) (graph : ThinAdmissionClassify.Cfg)
    (classTape : graph.stk 48 = steinerUnaryLateIntervalRouteReply (n := n)
      (if (reachInterval G demand).card ≤ threshold then .thin else .missedThick) carry) :
    let answer := steinerForestOriginalDemandFreshAnswer demand seen rest
    let history := haltList ThinAdmissionFresh answer
    let keep := decide ((reachInterval G demand).card ≤ threshold) && steinerForestOriginalDemandFresh demand seen
    ThinAdmissionRun
      (thinAdmissionCfg (some .decideKeep) (thinAdmissionBank graph.stk history.stk []))
      (thinAdmissionAfter graph history keep) 1 := by
  intro answer history keep
  let chart := thinAdmissionBank graph.stk history.stk []
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (TM2.stepAux (thinAdmissionProgram .decideKeep) thinAdmissionInitial chart) : Option ThinAdmissionHost.Cfg) = _
  have classFlag : thinAdmissionClassFlag (chart 48).head? = decide ((reachInterval G demand).card ≤ threshold) := by
    change thinAdmissionClassFlag ((graph.stk 48).map Sum.inl).head? = _
    rw [classTape]
    by_cases fits : (reachInterval G demand).card ≤ threshold
    · rw [ite_eq_left fits,decide_eq_true fits]
      rfl
    · rw [ite_eq_right fits,decide_eq_false fits]
      rfl
  have freshFlag : thinAdmissionFreshFlag (chart 54).head? = steinerForestOriginalDemandFresh demand seen := by
    change thinAdmissionFreshFlag (answer.map Sum.inr).head? = _
    unfold answer steinerForestOriginalDemandFreshAnswer
    cases steinerForestOriginalDemandFresh demand seen <;> rfl
  have empty : chart 61=[] := rfl
  simp only [thinAdmissionProgram,TM2.stepAux,classFlag,freshFlag,empty]
  rw [show Function.update chart 61 [steinerUnaryThinAdmissionFlag keep] =
    thinAdmissionBank graph.stk history.stk [steinerUnaryThinAdmissionFlag keep] from
      thinAdmissionBank_setOut graph.stk history.stk _]
  rfl

private def thinAdmissionThen {first middle last : ThinAdmissionHost.Cfg} {x y : ℕ}
    (before : ThinAdmissionRun first middle x) (after : ThinAdmissionRun middle last y) :
    ThinAdmissionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The actual admission worker returns the conjunction and both intact replies. The
bound charges both scanned prefixes, independently of their opaque suffixes. -/
noncomputable def steinerUnaryThinAdmissionMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (seen : List (Fin n × Fin n))
    (carry : List SteinerGraphSeedStartSymbol) (rest : List SteinerForestScheduledLegEndpointSymbol) :
    let input := encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry
    let history := encodeSteinerForestOriginalDemandFresh demand seen rest
    let classWork := steinerUnaryLateIntervalOriginalClock.eval
      (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []).length
    let freshWork := steinerUnaryForestOriginalDemandFreshClock.eval
      (encodeSteinerForestOriginalDemandFresh demand seen []).length
    let thin := (reachInterval graph.toFinset demand).card ≤ threshold
    let mode : SteinerLateIntervalRoute n := if thin then .thin else .missedThick
    let keep := decide thin && steinerForestOriginalDemandFresh demand seen
    Σ state : ThinAdmissionHost.Cfg, Subtype
      (fun _ : ThinAdmissionRun (steinerUnaryThinAdmissionStart input history) state (classWork+freshWork+1) =>
        state.l=none ∧ state.stk 48=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl ∧
        state.stk 54=(steinerForestOriginalDemandFreshAnswer demand seen rest).map Sum.inr ∧
        state.stk 61=[steinerUnaryThinAdmissionFlag keep]) := by
  intro input history classWork freshWork thin mode keep
  obtain ⟨classified, classify,terminal,initial,reply⟩ :=
    thinAdmissionClassifierRun graph demand threshold carry
  let answer := steinerForestOriginalDemandFreshAnswer demand seen rest
  let historyState := haltList ThinAdmissionFresh answer
  let last := thinAdmissionAfter classified historyState keep
  have first := thinAdmissionClassifyStage input history classified classWork classify terminal initial
  have second := thinAdmissionFreshStage classified.stk history answer freshWork
    (steinerUnaryForestOriginalDemandFreshMachine_run demand seen rest)
  have finish := thinAdmissionDecideRun graph.toFinset threshold demand seen carry rest classified reply
  refine ⟨last,thinAdmissionThen (thinAdmissionThen first second) finish,rfl,?_,rfl,rfl⟩
  change (classified.stk 48).map Sum.inl=(steinerUnaryLateIntervalRouteReply mode carry).map Sum.inl
  rw [reply]


/-- The unary freshness frame size is linear in the history length at fixed dimension. -/
theorem steinerUnaryThinAdmission_history_length {n : ℕ} (demand : Fin n × Fin n)
    (seen : List (Fin n × Fin n)) :
    (encodeSteinerForestOriginalDemandFresh demand seen []).length ≤ 2*n*(seen.length+1)+1 := by
  have one (row : Fin n × Fin n) : (steinerForestOriginalRoundArrivalWord row).length ≤ 2*n := by
    rw [steinerForestOriginalRoundArrivalWord_length]
    have source := row.1.isLt
    have target := row.2.isLt
    omega
  have rows : (seen.flatMap steinerForestOriginalRoundArrivalWord).length ≤ 2*n*seen.length := by
    induction seen with
    | nil => simp
    | cons row rest ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      exact (Nat.add_le_add (one row) ih).trans_eq (Nat.add_comm _ _)
  change ((steinerForestOriginalRoundArrivalWord demand ++ seen.flatMap steinerForestOriginalRoundArrivalWord) ++
    ([Sum.inl ()] : List SteinerForestScheduledLegEndpointSymbol)).length ≤ _
  rw [List.length_append,List.length_append,List.length_singleton,Nat.mul_succ]
  have next := one demand
  omega

/-- The unary admission clock depends on the dimension, original arc count and history length. -/
noncomputable def steinerUnaryThinAdmissionClock : Polynomial ℕ :=
  steinerUnaryLateIntervalOriginalClock.comp
    (Polynomial.C 2*Polynomial.X*Polynomial.X+Polynomial.C 4*Polynomial.X+Polynomial.C 8) +
  steinerUnaryForestOriginalDemandFreshClock.comp (Polynomial.C 2*Polynomial.X*(Polynomial.X+1)+1)+1

private theorem thinAdmissionClock_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro x y fits
  change clock.eval x ≤ clock.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Bound the actual admission run even for a threshold much larger than the graph. -/
theorem steinerUnaryThinAdmission_time_le {n : ℕ} (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (threshold : ℕ) (seen : List (Fin n × Fin n)) :
    steinerUnaryLateIntervalOriginalClock.eval
      (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []).length +
    steinerUnaryForestOriginalDemandFreshClock.eval
      (encodeSteinerForestOriginalDemandFresh demand seen []).length + 1 ≤
      steinerUnaryThinAdmissionClock.eval (n+graph.length+seen.length) := by
  let width := n+graph.length+seen.length
  have dim : n≤width := by dsimp [width]; omega
  have arcs : graph.length+n≤width := by dsimp [width]; omega
  have past : seen.length+1≤width+1 := by dsimp [width]; omega
  have low := steinerUnaryStandaloneThinClassifier_prefix_length graph demand threshold
  have hi := steinerUnaryThinAdmission_history_length demand seen
  have boundClass : (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) []).length
      ≤ 2*width*width+4*width+8 := by
    have area := Nat.mul_le_mul (Nat.mul_le_mul_left 2 dim) arcs
    have side := Nat.mul_le_mul_left 4 dim
    exact low.trans (Nat.add_le_add_right (Nat.add_le_add area side) 8)
  have boundFresh : (encodeSteinerForestOriginalDemandFresh demand seen []).length ≤ 2*width*(width+1)+1 :=
    hi.trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 dim) past))
  have classWork := thinAdmissionClock_mono steinerUnaryLateIntervalOriginalClock boundClass
  have freshWork := thinAdmissionClock_mono steinerUnaryForestOriginalDemandFreshClock boundFresh
  change _ ≤ steinerUnaryThinAdmissionClock.eval width
  simp only [steinerUnaryThinAdmissionClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add classWork freshWork) 1

/-- On the history admitted so far, the flag gives exactly the next chronological
thin demand. The native computation starts with both encoded frames. -/
noncomputable def steinerUnaryThinAdmissionArrival_run {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (threshold : ℕ) (demand : Fin n × Fin n) (carry : List SteinerGraphSeedStartSymbol)
    (rest : List SteinerForestScheduledLegEndpointSymbol) :
    let G := graph.toFinset
    let seen := thinStandaloneArrivals G threshold arrivals
    let keep := decide ((reachInterval G demand).card ≤ threshold) && steinerForestOriginalDemandFresh demand seen
    let start := steinerUnaryThinAdmissionStart
      (encodeSteinerUnaryLateIntervalOriginal graph demand [] (min threshold n) carry)
      (encodeSteinerForestOriginalDemandFresh demand seen rest)
    Σ state : ThinAdmissionHost.Cfg, Subtype
      (fun _ : ThinAdmissionRun start state (steinerUnaryThinAdmissionClock.eval (n+graph.length+seen.length)) =>
        state.l=none ∧ state.stk 61=[steinerUnaryThinAdmissionFlag keep] ∧
        thinStandaloneArrivals G threshold (arrivals++[demand]) = if keep then seen++[demand] else seen) := by
  intro G seen keep start
  obtain ⟨state, run,halted,_,_,flag⟩ := steinerUnaryThinAdmissionMachine_run graph demand threshold seen carry rest
  refine ⟨state,⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩,halted,flag,?_⟩
  · exact steinerUnaryThinAdmission_time_le graph demand threshold seen
  · exact thinStandaloneArrivals_snoc_fresh G threshold arrivals demand

end OnlineReachabilityPreservers
