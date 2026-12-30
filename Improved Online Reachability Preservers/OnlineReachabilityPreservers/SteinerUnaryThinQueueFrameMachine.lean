import OnlineReachabilityPreservers.SteinerUnaryThinTraceLayout
import OnlineReachabilityPreservers.SteinerStackPrefixMove

/-! Read only the next directed request and leave the later reveal words untouched. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinQueueSymbol := SteinerThinTraceSymbol
private abbrev ThinQueueWord := List ThinQueueSymbol
private abbrev ThinQueuePorts := Fin 4
private instance : Fintype ThinQueueSymbol := steinerUnaryThinTraceMachine.Γk₀Fin
private instance : DecidableEq ThinQueueSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private def thinQueueEnd : ThinQueueSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def thinQueueTally : ThinQueueSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def thinQueueKey (width : ℕ) : ThinQueueWord := List.replicate width thinQueueTally++[thinQueueEnd]

/-- The future chronological requests use two separately delimited unary keys each. -/
def encodeSteinerUnaryThinQueue {n : ℕ} (requests : List (Fin n × Fin n)) : ThinQueueWord :=
  (encodeSteinerUnaryCutRowStream requests).map Sum.inr

private inductive ThinQueueLabel where
  | next | endpoint (target : Bool)
  deriving Fintype

private abbrev ThinQueueRegister := Option ThinQueueSymbol
private abbrev ThinQueueCode := StackMachineTag.Program ThinQueuePorts ThinQueueSymbol ThinQueueLabel ThinQueueRegister

private def thinQueuePart (target : Bool) : StackPrefixMove ThinQueuePorts ThinQueueSymbol ThinQueueLabel ThinQueueRegister where
  source := 0
  destination := if target then 2 else 1
  apart := by cases target <;> decide
  delimiter := some thinQueueEnd
  insert := [thinQueueEnd]
  again := .endpoint target
  after := if target then none else some (.endpoint true)
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinQueueProgram : ThinQueueLabel → ThinQueueCode
  | .next => peek 0 (fun _ seen => seen) <|
      branch Option.isSome (load (fun _ => none) (goto fun _ => .endpoint false)) (load (fun _ => none) halt)
  | .endpoint target => (thinQueuePart target).code

/-- Archive the entire source key and then the entire target key, keeping each directed position. -/
abbrev steinerUnaryThinQueueFrameMachine : FinTM2 where
  K := ThinQueuePorts
  k₀ := 0
  k₁ := 1
  Γ _ := ThinQueueSymbol
  Λ := ThinQueueLabel
  σ := ThinQueueRegister
  main := .next
  initialState := none
  m := thinQueueProgram

private abbrev ThinQueueHost := steinerUnaryThinQueueFrameMachine
private def thinQueueTapes (pending source target carry : ThinQueueWord) : ThinQueuePorts → ThinQueueWord :=
  ![pending,source,target,carry]
private def thinQueueCfg (state : Option ThinQueueLabel) (pending source target carry : ThinQueueWord) : ThinQueueHost.Cfg :=
  ⟨state,none,thinQueueTapes pending source target carry⟩
private abbrev ThinQueueRun (first last : ThinQueueHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinQueueHost.step first (some last) ticks

/-- Start with an untouched request stream and an independent continuation. -/
def steinerUnaryThinQueueFrameStart (pending carry : ThinQueueWord) : ThinQueueHost.Cfg :=
  thinQueueCfg (some .next) pending [] [] carry

/-- The two endpoint archives are byte-reversed, ready to feed the packet writer. -/
def steinerUnaryThinQueueFrameHalted (pending source target carry : ThinQueueWord) : ThinQueueHost.Cfg :=
  thinQueueCfg none pending source target carry

private theorem thinQueueSetPending (pending source target carry new : ThinQueueWord) :
    Function.update (thinQueueTapes pending source target carry) 0 new=thinQueueTapes new source target carry := by
  funext i
  fin_cases i <;> rfl
private theorem thinQueueSetSource (pending source target carry new : ThinQueueWord) :
    Function.update (thinQueueTapes pending source target carry) 1 new=thinQueueTapes pending new target carry := by
  funext i
  fin_cases i <;> rfl
private theorem thinQueueSetTarget (pending source target carry new : ThinQueueWord) :
    Function.update (thinQueueTapes pending source target carry) 2 new=thinQueueTapes pending source new carry := by
  funext i
  fin_cases i <;> rfl

private def thinQueueThen {first middle last : ThinQueueHost.Cfg} {x y : ℕ}
    (before : ThinQueueRun first middle x) (after : ThinQueueRun middle last y) : ThinQueueRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinQueueReadEndpoint (target : Bool) (count : ℕ) (tail left right carry : ThinQueueWord) :
    let key := thinQueueKey count
    ThinQueueRun (thinQueueCfg (some (.endpoint target)) (key++tail) left right carry)
      (if target then thinQueueCfg none tail left (key.reverse++right) carry
        else thinQueueCfg (some (.endpoint true)) tail (key.reverse++left) right carry) (count+1) := by
  intro key
  let start := thinQueueTapes (key++tail) left right carry
  have source : start 0=List.replicate count thinQueueTally++thinQueueEnd::tail := by
    change (List.replicate count thinQueueTally++[thinQueueEnd])++tail=_
    simp only [List.append_assoc,List.singleton_append]
  have run := (thinQueuePart target).runUnary (host := thinQueueProgram) rfl thinQueueTally count
    (thinQueueEnd::tail) start source rfl rfl
  cases target
  · change ThinQueueRun (thinQueueCfg (some (.endpoint false)) (key++tail) left right carry)
      (thinQueueCfg (some (.endpoint true)) tail (key.reverse++left) right carry) (count+1)
    change ThinQueueRun (thinQueueCfg (some (.endpoint false)) (key++tail) left right carry)
      ⟨some (.endpoint true),none,Function.update (Function.update start 1
        ([thinQueueEnd]++(List.replicate count thinQueueTally).reverse++left)) 0 tail⟩ _ at run
    simpa only [start,key,thinQueueKey,List.reverse_append,List.reverse_singleton,thinQueueSetSource,
      thinQueueSetPending,thinQueueCfg] using run
  · change ThinQueueRun (thinQueueCfg (some (.endpoint true)) (key++tail) left right carry)
      (thinQueueCfg none tail left (key.reverse++right) carry) (count+1)
    change ThinQueueRun (thinQueueCfg (some (.endpoint true)) (key++tail) left right carry)
      ⟨none,none,Function.update (Function.update start 2
        ([thinQueueEnd]++(List.replicate count thinQueueTally).reverse++right)) 0 tail⟩ _ at run
    simpa only [start,key,thinQueueKey,List.reverse_append,List.reverse_singleton,thinQueueSetTarget,
      thinQueueSetPending,thinQueueCfg] using run

/-- With no revealed request, the frame worker stops in one tick. -/
def steinerUnaryThinQueueFrameMachine_empty (carry : ThinQueueWord) :
    ThinQueueRun (steinerUnaryThinQueueFrameStart [] carry) (steinerUnaryThinQueueFrameHalted [] [] [] carry) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private def thinQueueOpen (source target : ℕ) (tail carry : ThinQueueWord) :
    let input := thinQueueKey source++(thinQueueKey target++tail)
    ThinQueueRun (steinerUnaryThinQueueFrameStart input carry)
      (thinQueueCfg (some (.endpoint false)) input [] [] carry) 1 := by
  intro input
  have present : input≠[] := by simp [input,thinQueueKey]
  cases shape : input with
  | nil => exact (present shape).elim
  | cons symbol rest => exact ⟨⟨1,rfl⟩,le_rfl⟩

private theorem thinQueueRowsCons {n : ℕ} (demand : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryThinQueue (demand::rest) =
      thinQueueKey demand.1.val++(thinQueueKey demand.2.val++encodeSteinerUnaryThinQueue rest) := by
  simp only [encodeSteinerUnaryThinQueue,encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,
    encodeSteinerUnaryArcRows_cons,List.map_append,List.map_map,List.map_replicate,thinQueueKey,thinQueueTally,
    thinQueueEnd,List.append_assoc,List.cons_append]
  rfl

theorem encodeSteinerUnaryThinQueue_cons_ne_nil {n : ℕ} (demand : Fin n × Fin n) (rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryThinQueue (demand::rest)≠[] := by
  rw [thinQueueRowsCons]
  simp [thinQueueKey]

/-- Read one directed row with a clock independent of the later queue and continuation. -/
def steinerUnaryThinQueueFrameMachine_run {n : ℕ} (demand : Fin n × Fin n) (rest : List (Fin n × Fin n))
    (tail carry : ThinQueueWord) :
    let next := encodeSteinerUnaryThinQueue rest++tail
    ThinQueueRun (steinerUnaryThinQueueFrameStart (encodeSteinerUnaryThinQueue (demand::rest)++tail) carry)
      (steinerUnaryThinQueueFrameHalted next (thinQueueKey demand.1.val).reverse (thinQueueKey demand.2.val).reverse carry)
      (demand.1.val+demand.2.val+3) := by
  intro next
  have opened := thinQueueOpen demand.1.val demand.2.val next carry
  have source := thinQueueReadEndpoint false demand.1.val (thinQueueKey demand.2.val++next) [] [] carry
  have target := thinQueueReadEndpoint true demand.2.val next (thinQueueKey demand.1.val).reverse [] carry
  simp only [List.append_nil,ite_true,ite_false,Bool.false_eq_true] at source target
  have complete := thinQueueThen (thinQueueThen opened source) target
  rw [thinQueueRowsCons]
  simpa only [next,List.append_assoc,steinerUnaryThinQueueFrameHalted,
    show 1+(demand.1.val+1)+(demand.2.val+1)=demand.1.val+demand.2.val+3 by omega] using complete

/-- The endpoint just read is precisely the archive required by the packet writer. -/
theorem steinerUnaryThinQueueFrame_writerKeys {n : ℕ} (arcs keys : List (Fin n × Fin n)) (ceiling factor : List Bool)
    (samples : List (BinaryThinThresholdRow n)) (demand : Fin n × Fin n) (supply : ℕ) :
    let words := steinerThinTraceFieldWords arcs keys ceiling factor samples demand supply
    (thinQueueKey demand.1.val).reverse=(words .source).reverse.map Sum.inr ∧
      (thinQueueKey demand.2.val).reverse=(words .target).reverse.map Sum.inr := by
  intro words
  have shape (vertex : ℕ) : thinQueueKey vertex=
      (List.replicate vertex (steinerGraphSeedWordSymbol (some true))++[steinerGraphSeedWordSymbol none]).map Sum.inr := by
    simp only [thinQueueKey,thinQueueTally,thinQueueEnd,List.map_append,List.map_replicate,List.map_singleton]
  constructor
  · rw [shape,List.map_reverse]
    rfl
  · rw [shape,List.map_reverse]
    rfl

theorem steinerUnaryThinQueueFrameStart_stk (pending carry : ThinQueueWord) :
    (steinerUnaryThinQueueFrameStart pending carry).stk=![pending,[],[],carry] := rfl

theorem steinerUnaryThinQueueFrameHalted_stk (pending source target carry : ThinQueueWord) :
    (steinerUnaryThinQueueFrameHalted pending source target carry).stk=![pending,source,target,carry] := rfl

end OnlineReachabilityPreservers
