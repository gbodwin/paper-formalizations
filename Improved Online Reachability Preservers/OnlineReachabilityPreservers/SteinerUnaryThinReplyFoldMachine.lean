import OnlineReachabilityPreservers.SteinerUnaryThinServiceRecordMachine

/-! Accumulate the purchased arcs and record whether any actual thin service reply missed. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinReplyFoldSymbol := SteinerThinTraceSymbol
private abbrev ThinReplyFoldWord := List ThinReplyFoldSymbol
private abbrev ThinReplyFoldPorts := Fin 5
private instance : Fintype ThinReplyFoldSymbol := steinerUnaryThinServiceRecordMachine.Γk₀Fin
private instance : DecidableEq ThinReplyFoldSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))

private def thinReplyFoldFlag (miss : Bool) : ThinReplyFoldSymbol := Sum.inr (steinerGraphSeedWordSymbol (some miss))
private def thinReplyFoldDivider : ThinReplyFoldSymbol := Sum.inr steinerGraphSeedEarlyDivider
private def thinReplyFoldEnd : ThinReplyFoldSymbol := Sum.inr (steinerGraphSeedWordSymbol none)
private def thinReplyFoldArcRows {n : ℕ} (arcs : List (Fin n × Fin n)) : ThinReplyFoldWord :=
  (encodeSteinerUnaryCutRowStream arcs).map Sum.inr

private inductive ThinReplyFoldLabel where
  | next | arcs | buy | tally
  deriving DecidableEq

private instance : Fintype ThinReplyFoldLabel where
  elems := {.next,.arcs,.buy,.tally}
  complete stage := by cases stage <;> decide

private abbrev ThinReplyFoldRegister := Option ThinReplyFoldSymbol
private abbrev ThinReplyFoldCode :=
  StackMachineTag.Program ThinReplyFoldPorts ThinReplyFoldSymbol ThinReplyFoldLabel ThinReplyFoldRegister

private def thinReplyFoldRead : StackPrefixMove ThinReplyFoldPorts ThinReplyFoldSymbol ThinReplyFoldLabel ThinReplyFoldRegister where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinReplyFoldDivider
  insert := []
  again := .arcs
  after := some .buy
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinReplyFoldBuy : StackPrefixMove ThinReplyFoldPorts ThinReplyFoldSymbol ThinReplyFoldLabel ThinReplyFoldRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .buy
  after := some .tally
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinReplyFoldGoto (stage : ThinReplyFoldLabel) : ThinReplyFoldCode :=
  load (fun _ => none) (goto fun _ => stage)

private def thinReplyFoldProgram : ThinReplyFoldLabel → ThinReplyFoldCode
  | .next => pop 0 (fun _ seen => seen) <|
      branch Option.isSome
        (branch (fun seen => decide (seen=some (thinReplyFoldFlag true)))
          (push 3 (fun _ => thinReplyFoldFlag true) (thinReplyFoldGoto .arcs)) (thinReplyFoldGoto .arcs))
        (load (fun _ => none) halt)
  | .arcs => thinReplyFoldRead.code
  | .buy => thinReplyFoldBuy.code
  | .tally => pop 0 (fun _ seen => seen) <|
      branch (fun seen => seen.isNone || decide (seen=some thinReplyFoldEnd))
        (thinReplyFoldGoto .next) (thinReplyFoldGoto .tally)

/-- The native fold reads one service frame at a time, buying its arcs and storing its miss bit. -/
abbrev steinerUnaryThinReplyFoldMachine : FinTM2 where
  K := ThinReplyFoldPorts
  k₀ := 0
  k₁ := 2
  Γ _ := ThinReplyFoldSymbol
  Λ := ThinReplyFoldLabel
  σ := ThinReplyFoldRegister
  main := .next
  initialState := none
  m := thinReplyFoldProgram

private abbrev ThinReplyFoldHost := steinerUnaryThinReplyFoldMachine
private def thinReplyFoldTapes (pending reverse edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldPorts → ThinReplyFoldWord :=
  ![pending,reverse,edges,misses,carry]
private def thinReplyFoldCfg (stage : Option ThinReplyFoldLabel) (pending reverse edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldHost.Cfg :=
  ⟨stage,none,thinReplyFoldTapes pending reverse edges misses carry⟩
private abbrev ThinReplyFoldRun (first last : ThinReplyFoldHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinReplyFoldHost.step first (some last) ticks

/-- No arcs or marker are read from the later record words at this boundary. -/
def steinerUnaryThinReplyFoldReady (pending edges misses carry : ThinReplyFoldWord) : ThinReplyFoldHost.Cfg :=
  thinReplyFoldCfg (some .next) pending [] edges misses carry

/-- The exhausted record tape leaves the accumulated output and the independent carry. -/
def steinerUnaryThinReplyFoldHalted (edges misses carry : ThinReplyFoldWord) : ThinReplyFoldHost.Cfg :=
  thinReplyFoldCfg none [] [] edges misses carry

/-- One native marker is retained for each miss, and the prior markers remain intact. -/
def steinerUnaryThinReplyFoldMisses (miss : Bool) (prior : ThinReplyFoldWord) : ThinReplyFoldWord :=
  if miss then thinReplyFoldFlag true::prior else prior

private def thinReplyFoldThen {first middle last : ThinReplyFoldHost.Cfg} {x y : ℕ}
    (before : ThinReplyFoldRun first middle x) (after : ThinReplyFoldRun middle last y) :
    ThinReplyFoldRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem thinReplyFoldSetInput (pending reverse edges misses carry value : ThinReplyFoldWord) :
    Function.update (thinReplyFoldTapes pending reverse edges misses carry) 0 value=
      thinReplyFoldTapes value reverse edges misses carry := by
  funext p
  fin_cases p <;> rfl

private def thinReplyFoldOpen (miss : Bool) (pending edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldRun (steinerUnaryThinReplyFoldReady (thinReplyFoldFlag miss::pending) edges misses carry)
      (thinReplyFoldCfg (some .arcs) pending [] edges (steinerUnaryThinReplyFoldMisses miss misses) carry) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some (TM2.stepAux (thinReplyFoldProgram .next) none
    (thinReplyFoldTapes (thinReplyFoldFlag miss::pending) [] edges misses carry)) : Option ThinReplyFoldHost.Cfg)=_
  cases miss
  · change (some ⟨some ThinReplyFoldLabel.arcs,none,Function.update
      (thinReplyFoldTapes (thinReplyFoldFlag false::pending) [] edges misses carry) 0 pending⟩ : Option ThinReplyFoldHost.Cfg)=_
    rw [thinReplyFoldSetInput]
    rfl
  · change (some ⟨some ThinReplyFoldLabel.arcs,none,Function.update (Function.update
      (thinReplyFoldTapes (thinReplyFoldFlag true::pending) [] edges misses carry) 0 pending) 3
      (thinReplyFoldFlag true::misses)⟩ : Option ThinReplyFoldHost.Cfg)=_
    rw [thinReplyFoldSetInput]
    have tapes : Function.update (thinReplyFoldTapes pending [] edges misses carry) 3 (thinReplyFoldFlag true::misses)=
        thinReplyFoldTapes pending [] edges (thinReplyFoldFlag true::misses) carry := by
      funext p
      fin_cases p <;> rfl
    rw [tapes]
    rfl

/-- With no next record, return without inspecting the output or carry. -/
def steinerUnaryThinReplyFoldMachine_empty (edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldRun (steinerUnaryThinReplyFoldReady [] edges misses carry)
      (steinerUnaryThinReplyFoldHalted edges misses carry) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some ⟨none,none,Function.update (thinReplyFoldTapes [] [] edges misses carry) 0 []⟩ :
    Option ThinReplyFoldHost.Cfg)=_
  rw [thinReplyFoldSetInput]
  rfl

private theorem thinReplyFoldValidArc {n : ℕ} (arcs : List (Fin n × Fin n))
    (symbol : ThinReplyFoldSymbol) (seen : symbol∈thinReplyFoldArcRows arcs) :
    thinReplyFoldRead.accept (some symbol)=true := by
  simp only [thinReplyFoldArcRows,encodeSteinerUnaryCutRowStream,List.map_map,List.mem_map,Function.comp_def] at seen
  obtain ⟨raw,_,rfl⟩ := seen
  rfl

private def thinReplyFoldEmit {n : ℕ} (arcs : List (Fin n × Fin n)) (pending edges misses carry : ThinReplyFoldWord) :
    let rows := thinReplyFoldArcRows arcs
    ThinReplyFoldRun (thinReplyFoldCfg (some .arcs) (rows++thinReplyFoldDivider::pending) [] edges misses carry)
      (thinReplyFoldCfg (some .tally) pending [] (rows++edges) misses carry) (2*rows.length+2) := by
  intro rows
  let first := thinReplyFoldTapes (rows++thinReplyFoldDivider::pending) [] edges misses carry
  let second := thinReplyFoldTapes pending rows.reverse edges misses carry
  have read := thinReplyFoldRead.run (host := thinReplyFoldProgram) rfl rows (thinReplyFoldDivider::pending) first
    rfl (thinReplyFoldValidArc arcs) rfl
  have buy := thinReplyFoldBuy.runAll (host := thinReplyFoldProgram) rfl rows.reverse second rfl rfl
  have afterRead : thinReplyFoldRead.afterTapes rows (thinReplyFoldDivider::pending) first=second := by
    change Function.update (Function.update first 1 ([]++rows.reverse++[])) 0 pending=second
    simp only [List.nil_append,List.append_nil]
    funext p
    fin_cases p <;> rfl
  have afterBuy : thinReplyFoldBuy.afterTapes rows.reverse [] second=
      thinReplyFoldTapes pending [] (rows++edges) misses carry := by
    change Function.update (Function.update second 2 ([]++rows.reverse.reverse++edges)) 1 []=_
    simp only [List.nil_append,List.reverse_reverse]
    funext p
    fin_cases p <;> rfl
  rw [afterRead] at read
  rw [afterBuy,List.length_reverse] at buy
  have part₁ : ThinReplyFoldRun (thinReplyFoldCfg (some .arcs) (rows++thinReplyFoldDivider::pending) [] edges misses carry)
      (thinReplyFoldCfg (some .buy) pending rows.reverse edges misses carry) (rows.length+1) := read
  have part₂ : ThinReplyFoldRun (thinReplyFoldCfg (some .buy) pending rows.reverse edges misses carry)
      (thinReplyFoldCfg (some .tally) pending [] (rows++edges) misses carry) (rows.length+1) := buy
  simpa only [show rows.length+1+(rows.length+1)=2*rows.length+2 by omega] using thinReplyFoldThen part₁ part₂

private def thinReplyFoldDiscardTally (cuts : ℕ) (pending edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldRun (thinReplyFoldCfg (some .tally)
      (List.replicate cuts (thinReplyFoldFlag true)++thinReplyFoldEnd::pending) [] edges misses carry)
      (steinerUnaryThinReplyFoldReady pending edges misses carry) (cuts+1) := by
  induction cuts with
  | zero =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change (some ⟨some ThinReplyFoldLabel.next,none,
      Function.update (thinReplyFoldTapes (thinReplyFoldEnd::pending) [] edges misses carry) 0 pending⟩ :
      Option ThinReplyFoldHost.Cfg)=_
    rw [thinReplyFoldSetInput]
    rfl
  | succ cuts ih =>
    let later := List.replicate cuts (thinReplyFoldFlag true)++thinReplyFoldEnd::pending
    have popOne : ThinReplyFoldRun (thinReplyFoldCfg (some .tally) (thinReplyFoldFlag true::later) [] edges misses carry)
        (thinReplyFoldCfg (some .tally) later [] edges misses carry) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      change (some ⟨some ThinReplyFoldLabel.tally,none,
        Function.update (thinReplyFoldTapes (thinReplyFoldFlag true::later) [] edges misses carry) 0 later⟩ :
        Option ThinReplyFoldHost.Cfg)=_
      rw [thinReplyFoldSetInput]
      rfl
    simpa only [List.replicate_succ,List.cons_append,later,show 1+(cuts+1)=cuts+1+1 by omega] using thinReplyFoldThen popOne ih

/-- One framed reply costs two scans of its arc bytes and one scan of its other fields. -/
def steinerUnaryThinReplyFoldStepTime {n : ℕ} (arcs : List (Fin n × Fin n)) (cuts : ℕ) : ℕ :=
  1+(2*(thinReplyFoldArcRows arcs).length+2)+(cuts+1)

/-- The record fold buys the exact rounded word and remembers a native miss, preserving any future input. -/
def steinerUnaryThinReplyFoldMachine_one {n : ℕ} (miss : Bool) (arcs : List (Fin n × Fin n)) (cuts : ℕ)
    (pending edges misses carry : ThinReplyFoldWord) :
    ThinReplyFoldRun
      (steinerUnaryThinReplyFoldReady (encodeSteinerUnaryThinServiceRecord miss arcs cuts++pending) edges misses carry)
      (steinerUnaryThinReplyFoldReady pending (thinReplyFoldArcRows arcs++edges)
        (steinerUnaryThinReplyFoldMisses miss misses) carry)
      (steinerUnaryThinReplyFoldStepTime arcs cuts) := by
  let rows := thinReplyFoldArcRows arcs
  let tail := List.replicate cuts (thinReplyFoldFlag true)++thinReplyFoldEnd::pending
  let marked := steinerUnaryThinReplyFoldMisses miss misses
  have frame : encodeSteinerUnaryThinServiceRecord miss arcs cuts++pending=
      thinReplyFoldFlag miss::(rows++thinReplyFoldDivider::tail) := by
    simp only [encodeSteinerUnaryThinServiceRecord,rows,tail,List.cons_append,List.append_assoc]
    rfl
  have openHead := thinReplyFoldOpen miss (rows++thinReplyFoldDivider::tail) edges misses carry
  have buy := thinReplyFoldEmit arcs tail edges marked carry
  have tally := thinReplyFoldDiscardTally cuts pending (rows++edges) marked carry
  rw [frame]
  exact thinReplyFoldThen (thinReplyFoldThen openHead buy) tally

/-- The encoded record length bounds the one-record time independently of later or saved data. -/
theorem steinerUnaryThinReplyFoldStepTime_bound {n : ℕ} (miss : Bool) (arcs : List (Fin n × Fin n)) (cuts : ℕ) :
    steinerUnaryThinReplyFoldStepTime arcs cuts≤2*(encodeSteinerUnaryThinServiceRecord miss arcs cuts).length := by
  simp only [encodeSteinerUnaryThinServiceRecord,steinerUnaryThinReplyFoldStepTime,List.length_cons,List.length_append,List.length_replicate]
  change 1+(2*(thinReplyFoldArcRows arcs).length+2)+(cuts+1)≤
    2*((thinReplyFoldArcRows arcs).length+(cuts+1+1)+1)
  omega

end OnlineReachabilityPreservers
