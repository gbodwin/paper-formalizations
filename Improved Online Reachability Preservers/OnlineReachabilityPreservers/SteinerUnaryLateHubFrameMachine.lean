import OnlineReachabilityPreservers.SteinerUnaryLateHubLegsMachine

/-! Build the next finite-seed decision frame from a single chronological demand. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubFrameArc (n : ℕ) := Fin n × Fin n
private abbrev HubFrameSymbol := SteinerGraphSeedStartSymbol
private abbrev HubFrameWord := List HubFrameSymbol
private abbrev HubFramePorts := Fin 5
private abbrev HubFrameTapes := HubFramePorts → HubFrameWord
private instance : Fintype HubFrameSymbol := steinerUnaryLateHubLegsMachine.Γk₀Fin
private instance : DecidableEq HubFrameSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private def hubFrameDivider : HubFrameSymbol := steinerGraphSeedEarlyDivider
private def hubFrameTally : HubFrameSymbol := steinerGraphSeedWordSymbol (some true)
private def hubFrameEnd : HubFrameSymbol := steinerGraphSeedWordSymbol none
private def hubFrameKey (value : ℕ) : HubFrameWord := List.replicate value hubFrameTally++[hubFrameEnd]

/-- Save a single graph-and-seed prefix in reverse order for repeated online use. -/
def steinerUnaryLateHubSeedPrefix {n : ℕ} (graph : List (HubFrameArc n)) (tape : List Bool) : HubFrameWord :=
  (encodeSteinerUnaryGraphSeedStart graph tape++[hubFrameDivider]).reverse

/-- The saved seed word retains the original graph before the two finite-tape separators. -/
theorem steinerUnaryLateHubSeedPrefix_reverse {n : ℕ} (graph : List (HubFrameArc n)) (tape : List Bool) :
    (steinerUnaryLateHubSeedPrefix graph tape).reverse = steinerUnaryOriginalLateGraph graph++
      steinerGraphSeedEarlyDivider::(tape.map (fun bit => steinerGraphSeedWordSymbol (some bit))++[steinerGraphSeedEarlyDivider]) := by
  change (steinerUnaryLateHubSeedPrefix graph tape).reverse = steinerUnaryOriginalLateGraph graph++_
  simp only [steinerUnaryLateHubSeedPrefix,List.reverse_reverse,encodeSteinerUnaryGraphSeedStart,
    encodeSteinerUnaryGraphSeedDecoder,steinerUnaryOriginalLateGraph,List.map_append,List.map_cons,List.map_map,
    List.append_assoc,List.cons_append]
  rfl

private inductive HubFrameLabel where
  | next | endpoint (target : Bool) | turn | copy | restore
  deriving Fintype

private abbrev HubFrameRegister := Option HubFrameSymbol
private abbrev HubFrameCode := StackMachineTag.Program HubFramePorts HubFrameSymbol HubFrameLabel HubFrameRegister

private def hubFrameEndpoint (target : Bool) : StackPrefixMove HubFramePorts HubFrameSymbol HubFrameLabel HubFrameRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some hubFrameEnd
  insert := [hubFrameEnd]
  again := .endpoint target
  after := some (if target then .turn else .endpoint true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def hubFrameTurn : StackPrefixMove HubFramePorts HubFrameSymbol HubFrameLabel HubFrameRegister where
  source := 1
  destination := 3
  apart := by decide
  delimiter := none
  insert := []
  again := .turn
  after := some .copy
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def hubFrameCopy : StackWordCopy HubFramePorts HubFrameSymbol HubFrameLabel HubFrameRegister where
  source := 2
  scratch := 4
  destination := 3
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def hubFrameProgram : HubFrameLabel → HubFrameCode
  | .next => peek 0 (fun _ seen => seen) <|
      branch Option.isSome
        (push 3 (fun _ => hubFrameDivider) (load (fun _ => none) (goto fun _ => .endpoint false)))
        (load (fun _ => none) halt)
  | .endpoint target => (hubFrameEndpoint target).code
  | .turn => hubFrameTurn.code
  | .copy => hubFrameCopy.scanCode
  | .restore => hubFrameCopy.restorePart.code

/-- Frame only the next original request, retaining the untouched queue and shared seed. -/
abbrev steinerUnaryLateHubFrameMachine : FinTM2 where
  K := HubFramePorts
  k₀ := 0
  k₁ := 3
  Γ _ := HubFrameSymbol
  Λ := HubFrameLabel
  σ := HubFrameRegister
  main := .next
  initialState := none
  m := hubFrameProgram

private abbrev HubFrameHost := steinerUnaryLateHubFrameMachine
private structure HubFrameFields where
  queue : HubFrameWord
  seed : HubFrameWord
  output : HubFrameWord
  reversed : HubFrameWord := []

private def hubFrameTapes (f : HubFrameFields) : HubFrameTapes := ![f.queue,f.reversed,f.seed,f.output,[]]
private def hubFrameCfg (label : Option HubFrameLabel) (f : HubFrameFields) : HubFrameHost.Cfg :=
  ⟨label,none,hubFrameTapes f⟩
private abbrev HubFrameRun (first last : HubFrameHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime HubFrameHost.step first (some last) ticks

/-- Supply the ordered bare request stream and the persistent reversed seed prefix. -/
def steinerUnaryLateHubFrameStart (queue seed suffix : HubFrameWord) : HubFrameHost.Cfg :=
  hubFrameCfg (some .next) {queue,seed,output := suffix}

/-- The remaining queue and the seed prefix is preserved separately from the decision frame. -/
def steinerUnaryLateHubFrameHalted (queue seed input : HubFrameWord) : HubFrameHost.Cfg :=
  hubFrameCfg none {queue,seed,output := input}

private def hubFrameThen {first middle last : HubFrameHost.Cfg} {x y : ℕ}
    (before : HubFrameRun first middle x) (after : HubFrameRun middle last y) : HubFrameRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubFrameSetQueue (f : HubFrameFields) (word : HubFrameWord) :
    Function.update (hubFrameTapes f) 0 word=hubFrameTapes {f with queue := word} := by
  funext i
  fin_cases i <;> rfl
private theorem hubFrameSetReverse (f : HubFrameFields) (word : HubFrameWord) :
    Function.update (hubFrameTapes f) 1 word=hubFrameTapes {f with reversed := word} := by
  funext i
  fin_cases i <;> rfl
private theorem hubFrameSetOutput (f : HubFrameFields) (word : HubFrameWord) :
    Function.update (hubFrameTapes f) 3 word=hubFrameTapes {f with output := word} := by
  funext i
  fin_cases i <;> rfl

private theorem hubFrameRowsCons {n : ℕ} (d : HubFrameArc n) (remaining : List (HubFrameArc n)) :
    encodeSteinerUnaryCutRowStream (d::remaining)=hubFrameKey d.1.val++(hubFrameKey d.2.val++
      encodeSteinerUnaryCutRowStream remaining) := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.map_append,List.map_replicate,hubFrameKey,hubFrameTally,hubFrameEnd,List.append_assoc,List.singleton_append]

private theorem hubFrameDemand {n : ℕ} (d : HubFrameArc n) :
    steinerUnaryOriginalLateDemand d=hubFrameKey d.1.val++hubFrameKey d.2.val := by
  rw [steinerUnaryOriginalLateDemand_bare,hubFrameRowsCons,
    show (encodeSteinerUnaryCutRowStream ([] : List (HubFrameArc n)))=[] from rfl,List.append_nil]

/-- Empty reveal stops in one transition without reading the seed or the output continuation. -/
def steinerUnaryLateHubFrameMachine_empty (seed suffix : HubFrameWord) :
    HubFrameRun (steinerUnaryLateHubFrameStart [] seed suffix) (steinerUnaryLateHubFrameHalted [] seed suffix) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private def hubFrameMark (head : HubFrameSymbol) (rest seed suffix : HubFrameWord) :
    HubFrameRun (steinerUnaryLateHubFrameStart (head::rest) seed suffix)
      (hubFrameCfg (some (.endpoint false)) {queue := head::rest,seed,output := hubFrameDivider::suffix}) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (⟨some (.endpoint false),none,Function.update (hubFrameTapes {queue := head::rest,seed,output := suffix})
    3 (hubFrameDivider::suffix)⟩ : HubFrameHost.Cfg)=_
  rw [hubFrameSetOutput]
  rfl

private def hubFrameEndpointRun (target : Bool) (count : ℕ) (pending reverse seed output : HubFrameWord) :
    HubFrameRun
      (hubFrameCfg (some (.endpoint target)) {queue := hubFrameKey count++pending,seed,output,reversed := reverse})
      (hubFrameCfg (some (if target then .turn else .endpoint true))
        {queue := pending,seed,output,reversed := (hubFrameKey count).reverse++reverse}) (count+1) := by
  let start : HubFrameFields := {queue := hubFrameKey count++pending,seed,output,reversed := reverse}
  have run := (hubFrameEndpoint target).runUnary (host := hubFrameProgram) rfl hubFrameTally count
    (hubFrameEnd::pending) (hubFrameTapes start) (by
      change hubFrameKey count++pending=List.replicate count hubFrameTally++hubFrameEnd::pending
      simp [hubFrameKey,List.append_assoc]) rfl rfl
  change HubFrameRun (hubFrameCfg (some (.endpoint target)) start)
    ⟨some (if target then .turn else .endpoint true),none,
      Function.update (Function.update (hubFrameTapes start) 1
        ([hubFrameEnd]++(List.replicate count hubFrameTally).reverse++reverse)) 0 pending⟩ _ at run
  simpa only [start,hubFrameCfg,hubFrameKey,List.reverse_append,List.reverse_singleton,hubFrameSetReverse,hubFrameSetQueue,
    List.append_assoc] using run

private def hubFrameUnreverse (word queue seed suffix : HubFrameWord) :
    HubFrameRun (hubFrameCfg (some .turn) {queue,seed,output := suffix,reversed := word.reverse})
      (hubFrameCfg (some .copy) {queue,seed,output := word++suffix}) (word.length+1) := by
  let start : HubFrameFields := {queue,seed,output := suffix,reversed := word.reverse}
  have run := hubFrameTurn.runAll (host := hubFrameProgram) rfl word.reverse (hubFrameTapes start) rfl rfl
  change HubFrameRun (hubFrameCfg (some .turn) start)
    ⟨some .copy,none,Function.update (Function.update (hubFrameTapes start) 3
      ([]++word.reverse.reverse++suffix)) 1 []⟩ (word.reverse.length+1) at run
  simpa only [List.nil_append,List.reverse_reverse,List.length_reverse,hubFrameSetOutput,hubFrameSetReverse,hubFrameCfg,start] using run

private def hubFrameCopyRun (shared queue output : HubFrameWord) :
    HubFrameRun (hubFrameCfg (some .copy) {queue,seed := shared.reverse,output})
      (steinerUnaryLateHubFrameHalted queue shared.reverse (shared++output)) (2*shared.length+2) := by
  let start : HubFrameFields := {queue,seed := shared.reverse,output}
  have run := hubFrameCopy.run (host := hubFrameProgram) rfl rfl shared.reverse (hubFrameTapes start) rfl rfl
  change HubFrameRun (hubFrameCfg (some .copy) start)
    ⟨none,none,Function.update (hubFrameTapes start) 3 (shared.reverse.reverse++output)⟩
    (2*shared.reverse.length+2) at run
  simpa only [List.reverse_reverse,List.length_reverse,hubFrameSetOutput,start,steinerUnaryLateHubFrameHalted,hubFrameCfg] using run

/-- A nonempty reveal opens one demand and preserves the exact remaining stream in linear time. -/
def steinerUnaryLateHubFrameMachine_run {n : ℕ} (graph remaining : List (HubFrameArc n)) (demand : HubFrameArc n)
    (tape : List Bool) (suffix : HubFrameWord) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let queue := encodeSteinerUnaryCutRowStream (demand::remaining)
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    HubFrameRun (steinerUnaryLateHubFrameStart queue seed suffix)
      (steinerUnaryLateHubFrameHalted (encodeSteinerUnaryCutRowStream remaining) seed input)
      (2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+4) := by
  intro seed queue input
  let shared := encodeSteinerUnaryGraphSeedStart graph tape++[hubFrameDivider]
  let left := hubFrameKey demand.1.val
  let right := hubFrameKey demand.2.val
  let pending := encodeSteinerUnaryCutRowStream remaining
  let output := hubFrameDivider::suffix
  have queued : queue=left++(right++pending) := hubFrameRowsCons demand remaining
  have gate : HubFrameRun (steinerUnaryLateHubFrameStart queue seed suffix)
      (hubFrameCfg (some (.endpoint false)) {queue,seed,output}) 1 := by
    have live : queue≠[] := by simp [queued,left,hubFrameKey]
    cases shape : queue with
    | nil => exact (live shape).elim
    | cons head rest => exact hubFrameMark head rest seed suffix
  have source := hubFrameEndpointRun false demand.1.val (right++pending) [] seed output
  have target := hubFrameEndpointRun true demand.2.val pending left.reverse seed output
  have turn := hubFrameUnreverse (left++right) pending seed output
  have copy := hubFrameCopyRun shared pending ((left++right)++output)
  rw [List.append_nil,← queued] at source
  change HubFrameRun (hubFrameCfg (some (.endpoint true)) {queue := right++pending,seed,output,reversed := left.reverse})
    (hubFrameCfg (some .turn) {queue := pending,seed,output,reversed := right.reverse++left.reverse}) _ at target
  rw [List.reverse_append] at turn
  have exactInput : shared++((left++right)++output)=input := by
    simp only [shared,left,right,output,input,← hubFrameDemand,encodeSteinerUnaryOriginalLateDecision,
      List.append_assoc,List.singleton_append]
    rfl
  rw [exactInput] at copy
  have all := hubFrameThen (hubFrameThen (hubFrameThen (hubFrameThen gate source) target) turn) copy
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have seedSize : seed.length=shared.length := List.length_reverse
  have demandSize : (steinerUnaryOriginalLateDemand demand).length=demand.1.val+demand.2.val+2 := by
    rw [hubFrameDemand]
    simp only [hubFrameKey,List.length_append,List.length_replicate,List.length_singleton]
    omega
  change 1+(demand.1.val+1)+(demand.2.val+1)+((left++right).length+1)+(2*shared.length+2)≤_
  rw [← hubFrameDemand]
  omega

end OnlineReachabilityPreservers
