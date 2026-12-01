import OnlineReachabilityPreservers.SteinerUnaryLateHubLegsMachine
import OnlineReachabilityPreservers.SteinerUnarySccRankComparisonMachine

/-! Recover the non-diagonal no-hit requests that enter the late thin trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateThinArc (n : ℕ) := Fin n × Fin n
private abbrev LateThinSymbol := SteinerGraphSeedStartSymbol
private abbrev LateThinWord := List LateThinSymbol
private abbrev LateThinCompare := steinerUnarySccRankComparisonMachine
private abbrev LateThinPorts := Fin (5+4)
private abbrev LateThinTapes := LateThinPorts → LateThinWord
private abbrev LateThinLower := Fin 5 → LateThinWord

private def lateThinNoHit {n : ℕ} : Option (SteinerLateIntervalRoute n) → Bool
  | some .thin | some .missedThick => true
  | _ => false

/-- Both no-hit modes produce a thin-history candidate when the endpoints differ. -/
def steinerUnaryLateThinCandidateRows {n : ℕ} (demand : LateThinArc n) (route : Option (SteinerLateIntervalRoute n)) :
    List (LateThinArc n) :=
  if lateThinNoHit route && decide (demand.1≠demand.2) then [demand] else []

/-- The requested pair joins the Section 5 thin trace exactly when it is a new non-diagonal no-hit request. -/
theorem steinerUnaryLateThinCandidateRows_phase {n : ℕ} {G : Arcs (Fin n)} (early : EarlySteinerRule G) (limit : ℕ)
    (hubs : Finset (Fin n)) (history : SteinerPhaseTraces (Fin n)) (demand : LateThinArc n)
    (afterEarly : limit≤history.early.length) :
    let route := steinerLateIntervalRoute (steinerThinThreshold n) (reachInterval G demand).card (hitHub G hubs demand)
    (steinerPhaseStep early limit hubs history demand).thin=history.thin++
      (if demand ∈ history.thin then [] else steinerUnaryLateThinCandidateRows demand (some route)) := by
  intro route
  by_cases diagonal : demand.1=demand.2
  · simp [steinerPhaseStep,steinerUnaryLateThinCandidateRows,diagonal]
  · have late : ¬history.early.length<limit := Nat.not_lt.mpr afterEarly
    cases hit : hitHub G hubs demand with
    | some vertex =>
      have empty : steinerUnaryLateThinCandidateRows demand (some route)=[] := by
        simp [route,steinerLateIntervalRoute,hit,steinerUnaryLateThinCandidateRows,lateThinNoHit]
      simp only [steinerPhaseStep,ite_eq_right diagonal,ite_eq_right late,hit,empty,ite_self,List.append_nil]
      split <;> rfl
    | none =>
      have noHit : lateThinNoHit (some route)=true := by
        change lateThinNoHit (some (steinerLateIntervalRoute _ _ _))=true
        simp only [steinerLateIntervalRoute,hit]
        split <;> rfl
      have single : steinerUnaryLateThinCandidateRows demand (some route)=[demand] := by
        simp [steinerUnaryLateThinCandidateRows,noHit,diagonal]
      simp only [steinerPhaseStep,ite_eq_right diagonal,ite_eq_right late,hit,single]
      split <;> simp

private instance : Fintype LateThinSymbol := LateThinCompare.Γk₀Fin
private instance : DecidableEq LateThinSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateThinCompare.Λ := LateThinCompare.ΛFin
private instance : Fintype LateThinCompare.σ := LateThinCompare.σFin

private def lateThinTag : LateThinSymbol := .inr (.inr (.inl false))
private def lateThinMissTag : LateThinSymbol := steinerGraphSeedWordSymbol (some false)

private def lateThinReadRoute (head : Option LateThinSymbol) : Bool :=
  decide (head=some lateThinTag ∨ head=some lateThinMissTag)

private def lateThinRoute {n : ℕ} (route : Option (SteinerLateIntervalRoute n)) (suffix : LateThinWord) : LateThinWord :=
  (route.map (fun method => steinerUnaryLateIntervalRouteReply method suffix)).getD []

private theorem lateThinReadRoute_exact {n : ℕ} (route : Option (SteinerLateIntervalRoute n)) (suffix : LateThinWord) :
    lateThinReadRoute (lateThinRoute route suffix).head?=lateThinNoHit route := by
  cases route with
  | none => rfl
  | some method => cases method <;> rfl

private inductive LateThinLabel where
  | gate | copyInput | restoreInput
  | compare (state : LateThinCompare.Λ)
  | verdict | copyOutput | restoreOutput
  deriving Fintype

private abbrev LateThinRegister := Option LateThinSymbol × LateThinCompare.σ
private abbrev LateThinCode := StackMachineTag.Program LateThinPorts LateThinSymbol LateThinLabel LateThinRegister
private def lateThinInitial : LateThinRegister := (none,LateThinCompare.initialState)
private def lateThinRecord (seen : Option LateThinSymbol) : LateThinRegister := (seen,LateThinCompare.initialState)
private def lateThinLow : Fin 5 ↪ LateThinPorts := Fin.castAddEmb 4
private def lateThinHigh : Fin 4 ↪ LateThinPorts := Fin.natAddEmb 5

private def lateThinCompareTag : StackMachineTag LateThinSymbol LateThinSymbol
    LateThinCompare.Λ LateThinLabel LateThinCompare.σ LateThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinCopy (output : Bool) : StackWordCopy LateThinPorts LateThinSymbol LateThinLabel LateThinRegister where
  source := lateThinHigh 1
  scratch := lateThinHigh 3
  destination := if output then lateThinHigh 2 else lateThinLow 0
  source_scratch := by decide
  source_destination := by cases output <;> decide
  scratch_destination := by cases output <;> decide
  scan := if output then .copyOutput else .copyInput
  restore := if output then .restoreOutput else .restoreInput
  after := if output then none else some (.compare LateThinCompare.main)
  initial := lateThinInitial
  record := lateThinRecord
  read := Prod.fst
  read_record _ := rfl

private def lateThinProgram : LateThinLabel → LateThinCode
  | .gate => peek (lateThinHigh 0) (fun _ seen => lateThinRecord seen) <|
      branch (fun state => lateThinReadRoute state.1)
        (load (fun _ => lateThinInitial) (goto fun _ => .copyInput))
        (load (fun _ => lateThinInitial) halt)
  | .copyInput => (lateThinCopy false).scanCode
  | .restoreInput => (lateThinCopy false).restorePart.code
  | .compare state => StackIndexEmbedding.statement lateThinLow <|
      lateThinCompareTag.returningStatement .verdict (LateThinCompare.m state)
  | .verdict => pop (lateThinLow 1) (fun _ _ => lateThinInitial) <|
      peek (lateThinLow 1) (fun _ seen => lateThinRecord seen) <|
      branch (fun state => decide (state.1=some (steinerGraphSeedWordSymbol (some false))))
        (load (fun _ => lateThinInitial) (goto fun _ => .copyOutput))
        (load (fun _ => lateThinInitial) halt)
  | .copyOutput => (lateThinCopy true).scanCode
  | .restoreOutput => (lateThinCopy true).restorePart.code

/-- Read the live late reply and reversed original demand, and emit a bare row for a non-diagonal no-hit request. -/
abbrev steinerUnaryLateThinCandidateMachine : FinTM2 where
  K := LateThinPorts
  k₀ := lateThinHigh 0
  k₁ := lateThinHigh 2
  Γ _ := LateThinSymbol
  Λ := LateThinLabel
  σ := LateThinRegister
  main := .gate
  initialState := lateThinInitial
  m := lateThinProgram

private abbrev LateThinHost := steinerUnaryLateThinCandidateMachine
private def lateThinTapes (low : LateThinLower) (reply archive output : LateThinWord) : LateThinTapes :=
  Fin.addCases low (![reply,archive,output,[]] : Fin 4 → LateThinWord)
private def lateThinCfg (label : Option LateThinLabel) (low : LateThinLower) (reply archive output : LateThinWord) : LateThinHost.Cfg :=
  ⟨label,lateThinInitial,lateThinTapes low reply archive output⟩
private abbrev LateThinRun (first last : LateThinHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime LateThinHost.step first (some last) ticks

/-- Retain the router reply and the reversed source demand on separate tapes. -/
def steinerUnaryLateThinCandidateStart (reply archive : LateThinWord) : LateThinHost.Cfg :=
  lateThinCfg (some .gate) (fun _ => []) reply archive []

private def lateThinComparisonTapes (flags : LateThinWord) : LateThinLower := fun p => if p=1 then flags else []

/-- For no-hit replies, keep the equality check as well as any admitted candidate. -/
def steinerUnaryLateThinCandidateHalted (reply archive equality output : LateThinWord) : LateThinHost.Cfg :=
  lateThinCfg none (lateThinComparisonTapes equality) reply archive output

/-- Only the route and reversed demand tapes are occupied on entry. -/
theorem steinerUnaryLateThinCandidateStart_stk (reply archive : LateThinWord) :
    (steinerUnaryLateThinCandidateStart reply archive).stk=fun p => if p=5 then reply else if p=6 then archive else [] := by
  funext p
  fin_cases p <;> rfl

/-- The exact typed output chart for one candidate. -/
def steinerUnaryLateThinCandidateFinal {n : ℕ} (demand : LateThinArc n) (route : Option (SteinerLateIntervalRoute n))
    (suffix : LateThinWord) : LateThinHost.Cfg :=
  let reply := lateThinRoute route suffix
  let archive := (steinerUnaryOriginalLateDemand demand).reverse
  let equality := if lateThinNoHit route then [steinerGraphSeedWordSymbol (some (decide (demand.1.val=demand.2.val)))] else []
  steinerUnaryLateThinCandidateHalted reply archive equality (encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand route))

/-- Reuse the original reply and reversed demand, and read the emitted candidate on tape seven. -/
theorem steinerUnaryLateThinCandidateFinal_fields {n : ℕ} (demand : LateThinArc n) (route : Option (SteinerLateIntervalRoute n))
    (suffix : LateThinWord) :
    let last := steinerUnaryLateThinCandidateFinal demand route suffix
    last.stk 5=(route.map (fun method => steinerUnaryLateIntervalRouteReply method suffix)).getD [] ∧
      last.stk 6=(steinerUnaryOriginalLateDemand demand).reverse ∧
      last.stk 7=encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand route) := ⟨rfl,rfl,rfl⟩

private def lateThinThen {first middle last : LateThinHost.Cfg} {x y : ℕ}
    (before : LateThinRun first middle x) (after : LateThinRun middle last y) : LateThinRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after


private theorem lateThinAtLow (low : LateThinLower) (reply archive output : LateThinWord) (i : Fin 5) :
    lateThinTapes low reply archive output (lateThinLow i)=low i := by
  simp [lateThinTapes,lateThinLow,Fin.castAddEmb_apply]
private theorem lateThinAtHigh (low : LateThinLower) (reply archive output : LateThinWord) (i : Fin 4) :
    lateThinTapes low reply archive output (lateThinHigh i)=(![reply,archive,output,[]] : Fin 4→LateThinWord) i := by
  simp [lateThinTapes,lateThinHigh]

private theorem lateThinPlaceInput (reply archive input : LateThinWord) :
    Function.update (lateThinTapes (fun _ => []) reply archive []) (lateThinLow 0) input=
      lateThinTapes (fun p => if p=0 then input else []) reply archive [] := by
  funext p
  fin_cases p <;> rfl

private theorem lateThinSetFlag (reply archive flags equality : LateThinWord) :
    Function.update (lateThinTapes (lateThinComparisonTapes flags) reply archive []) (lateThinLow 1) equality=
      lateThinTapes (lateThinComparisonTapes equality) reply archive [] := by
  funext p
  fin_cases p <;> rfl

private theorem lateThinSetOutput (low : LateThinLower) (reply archive output : LateThinWord) :
    Function.update (lateThinTapes low reply archive []) (lateThinHigh 2) output=
      lateThinTapes low reply archive output := by
  funext p
  fin_cases p <;> rfl

private theorem lateThinMountLow (s : LateThinLower) (reply archive : LateThinWord) :
    StackIndexEmbedding.tapesAt lateThinLow (fun i => (s i).map id) (lateThinTapes (fun _ => []) reply archive [])=
      lateThinTapes s reply archive [] := by
  funext p
  refine Fin.addCases (motive := fun p => StackIndexEmbedding.tapesAt lateThinLow (fun i => (s i).map id)
    (lateThinTapes (fun _ => []) reply archive []) p=lateThinTapes s reply archive [] p) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt lateThinLow (fun j => (s j).map id)
      (lateThinTapes (fun _ => []) reply archive []) (lateThinLow i)=lateThinTapes s reply archive [] (lateThinLow i)
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,lateThinAtLow]
  · intro i
    have apart (j : Fin 5) : lateThinLow j≠lateThinHigh i := by
      intro equal
      have values : j.val=5+i.val := congrArg Fin.val equal
      omega
    change StackIndexEmbedding.tapesAt lateThinLow (fun j => (s j).map id)
      (lateThinTapes (fun _ => []) reply archive []) (lateThinHigh i)=lateThinTapes s reply archive [] (lateThinHigh i)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ apart,lateThinAtHigh,lateThinAtHigh]

private theorem lateThinDemandFrame {n : ℕ} (demand : LateThinArc n) :
    steinerUnaryOriginalLateDemand demand=encodeSteinerUnarySccRankComparison demand.1.val demand.2.val [] := by
  let tally := steinerGraphSeedWordSymbol (some true)
  let stop := steinerGraphSeedWordSymbol none
  change (List.replicate demand.1.val tally++[stop])++(List.replicate demand.2.val tally++[stop])=
    List.replicate demand.1.val tally++stop::(List.replicate demand.2.val tally++[stop])
  simp [List.append_assoc]

private def lateThinGateRun {n : ℕ} (route : Option (SteinerLateIntervalRoute n)) (suffix archive : LateThinWord) :
    let reply := lateThinRoute route suffix
    LateThinRun (steinerUnaryLateThinCandidateStart reply archive)
      (lateThinCfg (if lateThinNoHit route then some .copyInput else none) (fun _ => []) reply archive []) 1 := by
  intro reply
  refine ⟨⟨1,?_⟩,le_rfl⟩
  have fromReply : lateThinTapes (fun _ => []) reply archive [] (lateThinHigh 0)=reply :=
    lateThinAtHigh _ _ _ _ 0
  change some (TM2.stepAux (lateThinProgram .gate) lateThinInitial (lateThinTapes (fun _ => []) reply archive []))=_
  have accepts : lateThinReadRoute reply.head?=lateThinNoHit route := lateThinReadRoute_exact route suffix
  simp only [lateThinProgram,TM2.stepAux,fromReply,lateThinRecord,accepts]
  cases lateThinNoHit route <;> rfl

private def lateThinCopyInputRun (reply demand : LateThinWord) :
    LateThinRun (lateThinCfg (some .copyInput) (fun _ => []) reply demand.reverse [])
      (lateThinCfg (some (.compare LateThinCompare.main)) (fun i => if i=0 then demand else []) reply demand.reverse [])
      (2*demand.length+2) := by
  let chart := lateThinTapes (fun _ => []) reply demand.reverse []
  have run := (lateThinCopy false).run (host:=lateThinProgram) rfl rfl demand.reverse chart
    (lateThinAtHigh _ _ _ _ 1) (lateThinAtHigh _ _ _ _ 3)
  change LateThinRun (lateThinCfg (some .copyInput) (fun _ => []) reply demand.reverse [])
    ⟨some (.compare LateThinCompare.main),lateThinInitial,Function.update chart (lateThinLow 0)
      (demand.reverse.reverse++chart (lateThinLow 0))⟩ (2*demand.reverse.length+2) at run
  have empty : chart (lateThinLow 0)=[] := lateThinAtLow _ _ _ _ 0
  simpa only [empty,List.reverse_reverse,List.length_reverse,List.append_nil,lateThinPlaceInput,chart,lateThinCfg] using run

private noncomputable def lateThinCompareRun {n : ℕ} (request : LateThinArc n) (reply : LateThinWord) :
    let demand := steinerUnaryOriginalLateDemand request
    let flags := steinerUnarySccRankComparisonReply request.1.val request.2.val
    LateThinRun (lateThinCfg (some (.compare LateThinCompare.main)) (fun i => if i=0 then demand else []) reply demand.reverse [])
      (lateThinCfg (some .verdict) (lateThinComparisonTapes flags) reply demand.reverse [])
      (steinerUnarySccRankComparisonClock.eval demand.length) := by
  intro demand flags
  let first := initList LateThinCompare (encodeSteinerUnarySccRankComparison request.1.val request.2.val [])
  let last := steinerUnarySccRankComparisonHalted [] flags
  let extra := lateThinTapes (fun _ => []) reply demand.reverse []
  let mount := StackIndexEmbedding.mountedReturn lateThinLow lateThinCompareTag .verdict extra
  have encoded : encodeSteinerUnarySccRankComparison request.1.val request.2.val []=demand := (lateThinDemandFrame request).symm
  have run := StackIndexEmbedding.mountedReturn_run lateThinLow lateThinCompareTag .verdict extra
    (base:=LateThinCompare.m) (host:=lateThinProgram) (fun _ => rfl)
    (steinerUnarySccRankComparisonMachine_run request.1.val request.2.val [])
  have enter : mount first=lateThinCfg (some (.compare LateThinCompare.main)) (fun i => if i=0 then demand else []) reply demand.reverse [] := by
    apply congrArg (fun tape : LateThinTapes => (⟨some (.compare LateThinCompare.main),lateThinInitial,tape⟩ : LateThinHost.Cfg))
    have initial : first.stk=fun i => if i=0 then demand else [] := by
      funext i
      fin_cases i <;> first | rfl | exact encoded
    exact (lateThinMountLow first.stk _ _).trans (congrArg (fun lower : LateThinLower => lateThinTapes lower reply demand.reverse []) initial)
  have leave : mount last=lateThinCfg (some .verdict) (lateThinComparisonTapes flags) reply demand.reverse [] := by
    apply congrArg (fun tape : LateThinTapes => (⟨some .verdict,lateThinInitial,tape⟩ : LateThinHost.Cfg))
    have final : last.stk=lateThinComparisonTapes flags := by
      funext i
      fin_cases i <;> rfl
    exact (lateThinMountLow last.stk _ _).trans (congrArg (fun lower : LateThinLower => lateThinTapes lower reply demand.reverse []) final)
  change LateThinRun (mount first) (mount last)
    (steinerUnarySccRankComparisonClock.eval (encodeSteinerUnarySccRankComparison request.1.val request.2.val []).length) at run
  rw [enter,leave,encoded] at run
  exact run

private def lateThinVerdictRun (ordered equal : Bool) (reply archive : LateThinWord) :
    let fields := [steinerGraphSeedWordSymbol (some ordered),steinerGraphSeedWordSymbol (some equal)]
    let flag := [steinerGraphSeedWordSymbol (some equal)]
    LateThinRun (lateThinCfg (some .verdict) (lateThinComparisonTapes fields) reply archive [])
      (lateThinCfg (if equal then none else some .copyOutput) (lateThinComparisonTapes flag) reply archive []) 1 := by
  intro fields flag
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let chart := lateThinTapes (lateThinComparisonTapes fields) reply archive []
  let next := lateThinTapes (lateThinComparisonTapes flag) reply archive []
  have read : chart (lateThinLow 1)=fields := lateThinAtLow _ _ _ _ 1
  have write : Function.update chart (lateThinLow 1) flag=next := lateThinSetFlag _ _ _ _
  have seen : next (lateThinLow 1)=flag := lateThinAtLow _ _ _ _ 1
  change some (TM2.stepAux (lateThinProgram .verdict) lateThinInitial chart)=_
  simp only [lateThinProgram,TM2.stepAux,read,show fields.tail=flag from rfl,write,seen]
  cases equal <;> rfl

private def lateThinCopyOutputRun (reply demand equality : LateThinWord) :
    LateThinRun (lateThinCfg (some .copyOutput) (lateThinComparisonTapes equality) reply demand.reverse [])
      (steinerUnaryLateThinCandidateHalted reply demand.reverse equality demand) (2*demand.length+2) := by
  let chart := lateThinTapes (lateThinComparisonTapes equality) reply demand.reverse []
  have run := (lateThinCopy true).run (host:=lateThinProgram) rfl rfl demand.reverse chart
    (lateThinAtHigh _ _ _ _ 1) (lateThinAtHigh _ _ _ _ 3)
  change LateThinRun (lateThinCfg (some .copyOutput) (lateThinComparisonTapes equality) reply demand.reverse [])
    ⟨none,lateThinInitial,Function.update chart (lateThinHigh 2) (demand.reverse.reverse++chart (lateThinHigh 2))⟩
    (2*demand.reverse.length+2) at run
  have empty : chart (lateThinHigh 2)=[] := lateThinAtHigh _ _ _ _ 2
  simpa only [empty,List.reverse_reverse,List.length_reverse,List.append_nil,lateThinSetOutput,chart,lateThinCfg,
    steinerUnaryLateThinCandidateHalted,lateThinComparisonTapes] using run

/-- The guard performs a linear number of transitions in the original demand length. -/
noncomputable def steinerUnaryLateThinCandidateClock : Polynomial ℕ := Polynomial.C 9*Polynomial.X+Polynomial.C 6

/-- Check the exact non-diagonal no-hit candidate decision, preserving the live reply and reversed original request. -/
noncomputable def steinerUnaryLateThinCandidateMachine_run {n : ℕ} (demand : LateThinArc n)
    (route : Option (SteinerLateIntervalRoute n)) (suffix : LateThinWord) :
    let reply := lateThinRoute route suffix
    let request := steinerUnaryOriginalLateDemand demand
    let flag := if lateThinNoHit route then [steinerGraphSeedWordSymbol (some (decide (demand.1.val=demand.2.val)))] else []
    LateThinRun (steinerUnaryLateThinCandidateStart reply request.reverse)
      (steinerUnaryLateThinCandidateHalted reply request.reverse flag
        (encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand route)))
      (steinerUnaryLateThinCandidateClock.eval request.length) := by
  intro reply request flag
  have slack : 1≤steinerUnaryLateThinCandidateClock.eval request.length := by
    simp only [steinerUnaryLateThinCandidateClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    omega
  have clock : steinerUnaryLateThinCandidateClock.eval request.length=9*request.length+6 := by
    simp only [steinerUnaryLateThinCandidateClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  have gate := lateThinGateRun route suffix request.reverse
  cases mode : lateThinNoHit route with
  | false =>
    have empty : steinerUnaryLateThinCandidateRows demand route=[] := by
      simp [steinerUnaryLateThinCandidateRows,mode]
    have blank : flag=[] := by simp [flag,mode]
    change LateThinRun (steinerUnaryLateThinCandidateStart reply request.reverse)
      (lateThinCfg (if lateThinNoHit route then some .copyInput else none) (fun _ => []) reply request.reverse []) 1 at gate
    rw [mode] at gate
    rw [empty,blank]
    have returned : LateThinRun (steinerUnaryLateThinCandidateStart reply request.reverse)
        (steinerUnaryLateThinCandidateHalted reply request.reverse [] (encodeSteinerUnaryCutRowStream ([] : List (LateThinArc n)))) 1 := by
      have emptyLow : lateThinComparisonTapes []=(fun _ => []) := by
        funext i
        simp [lateThinComparisonTapes]
      simpa [steinerUnaryLateThinCandidateHalted,emptyLow,
        show encodeSteinerUnaryCutRowStream ([] : List (LateThinArc n))=[] from rfl] using gate
    exact ⟨returned.toEvalsTo,returned.steps_le_m.trans slack⟩
  | true =>
    let less := decide (demand.1.val<demand.2.val)
    let equal := decide (demand.1.val=demand.2.val)
    have flagEq : flag=[steinerGraphSeedWordSymbol (some equal)] := by simp [flag,mode,equal]
    change LateThinRun (steinerUnaryLateThinCandidateStart reply request.reverse)
      (lateThinCfg (if lateThinNoHit route then some .copyInput else none) (fun _ => []) reply request.reverse []) 1 at gate
    rw [mode] at gate
    have ready := lateThinCopyInputRun reply request
    have compare := lateThinCompareRun demand reply
    change LateThinRun _ _ (steinerUnarySccRankComparisonClock.eval request.length) at compare
    have verdict := lateThinVerdictRun less equal reply request.reverse
    have computed := lateThinThen (lateThinThen (lateThinThen gate ready) compare) verdict
    rw [flagEq]
    by_cases diagonal : demand.1=demand.2
    · have yes : equal=true := decide_eq_true (congrArg Fin.val diagonal)
      have rejected : steinerUnaryLateThinCandidateRows demand route=[] := by simp [steinerUnaryLateThinCandidateRows,mode,diagonal]
      rw [rejected,yes]
      change LateThinRun _ (lateThinCfg (if equal then none else some .copyOutput)
        (lateThinComparisonTapes [steinerGraphSeedWordSymbol (some equal)]) reply request.reverse []) _ at computed
      rw [yes] at computed
      refine ⟨computed.toEvalsTo,computed.steps_le_m.trans ?_⟩
      change _ ≤ steinerUnaryLateThinCandidateClock.eval request.length
      rw [clock]
      simp only [steinerUnarySccRankComparisonClock,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      omega
    · have no : equal=false := decide_eq_false fun h => diagonal (Fin.ext h)
      have admitted : steinerUnaryLateThinCandidateRows demand route=[demand] := by simp [steinerUnaryLateThinCandidateRows,mode,diagonal]
      have put := lateThinCopyOutputRun reply request [steinerGraphSeedWordSymbol (some false)]
      change LateThinRun _ (lateThinCfg (if equal then none else some .copyOutput)
        (lateThinComparisonTapes [steinerGraphSeedWordSymbol (some equal)]) reply request.reverse []) _ at computed
      rw [no] at computed
      have all := lateThinThen computed put
      rw [admitted,no,← steinerUnaryOriginalLateDemand_bare]
      refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
      change _ ≤ steinerUnaryLateThinCandidateClock.eval request.length
      rw [clock]
      simp only [steinerUnarySccRankComparisonClock,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      omega

end OnlineReachabilityPreservers
