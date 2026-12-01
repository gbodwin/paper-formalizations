import OnlineReachabilityPreservers.SteinerUnaryPriorityQueryRowsMachine
import OnlineReachabilityPreservers.SteinerUnarySccRankComparisonMachine

/-! Check whether the priority path reached its target before spending the next fuel token. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityPathGateSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityPathGateWord := List PriorityPathGateSymbol
private abbrev PriorityPathGateChild := steinerUnarySccRankComparisonMachine
private def priorityPathGateSuccess : PriorityPathGateSymbol := steinerGraphSeedWordSymbol none
private def priorityPathGateTrue : PriorityPathGateSymbol := steinerGraphSeedWordSymbol (some true)
private def priorityPathGateFalse : PriorityPathGateSymbol := steinerGraphSeedWordSymbol (some false)

private instance : DecidableEq PriorityPathGateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityPathGateSymbol := PriorityPathGateChild.Γk₀Fin
private instance : Fintype PriorityPathGateChild.Λ := PriorityPathGateChild.ΛFin
private instance : Fintype PriorityPathGateChild.σ := PriorityPathGateChild.σFin

/-- The fuel word contains one tally for each available advance. -/
def encodeSteinerUnaryPriorityPathFuel (fuel : ℕ) : PriorityPathGateWord :=
  List.replicate fuel priorityPathGateTrue

/-- The gate reports target reached, advance allowed, or exhausted fuel by distinct symbols. -/
def steinerUnaryPriorityPathGateFlag (source target fuel : ℕ) : PriorityPathGateWord :=
  [if source=target then priorityPathGateSuccess else if fuel=0 then priorityPathGateFalse else priorityPathGateTrue]

private inductive PriorityPathGateLabel where
  | copy (source : Bool)
  | restore (source : Bool)
  | feed (source : Bool)
  | compare (state : PriorityPathGateChild.Λ)
  | finish
  deriving Fintype

private abbrev PriorityPathGateRegister := Option PriorityPathGateSymbol × PriorityPathGateChild.σ
private abbrev PriorityPathGateProgram := StackMachineTag.Program (Fin 11) PriorityPathGateSymbol
  PriorityPathGateLabel PriorityPathGateRegister
private def priorityPathGateInitial : PriorityPathGateRegister := (none,PriorityPathGateChild.initialState)
private def priorityPathGateRecord (symbol : Option PriorityPathGateSymbol) : PriorityPathGateRegister :=
  (symbol,PriorityPathGateChild.initialState)

private def priorityPathGateCopy (source : Bool) : StackWordCopy (Fin 11) PriorityPathGateSymbol
    PriorityPathGateLabel PriorityPathGateRegister where
  source := if source then 6 else 7
  scratch := 9
  destination := 5
  source_scratch := by cases source <;> decide
  source_destination := by cases source <;> decide
  scratch_destination := by decide
  scan := .copy source
  restore := .restore source
  after := some (.feed source)
  initial := priorityPathGateInitial
  record := priorityPathGateRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityPathGateFeed (source : Bool) : StackPrefixMove (Fin 11) PriorityPathGateSymbol
    PriorityPathGateLabel PriorityPathGateRegister where
  source := 5
  destination := 0
  apart := by decide
  delimiter := none
  insert := []
  again := .feed source
  after := some (if source then .compare PriorityPathGateChild.main else .copy true)
  initial := priorityPathGateInitial
  record := priorityPathGateRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityPathGateSlots : Fin 5 ↪ Fin 11 where
  toFun q := ⟨q.val,q.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 11 → ℕ) h)

private def priorityPathGateTag : StackMachineTag PriorityPathGateSymbol PriorityPathGateSymbol
    PriorityPathGateChild.Λ PriorityPathGateLabel PriorityPathGateChild.σ PriorityPathGateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s)
  readRegister := Prod.snd
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityPathGateEmit (value : PriorityPathGateRegister → PriorityPathGateSymbol) : PriorityPathGateProgram :=
  push 10 value (load (fun _ => priorityPathGateInitial) halt)

private def priorityPathGateProgram : PriorityPathGateLabel → PriorityPathGateProgram
  | .copy source => (priorityPathGateCopy source).scanCode
  | .restore source => (priorityPathGateCopy source).restorePart.code
  | .feed source => (priorityPathGateFeed source).code
  | .compare state => StackIndexEmbedding.statement priorityPathGateSlots <|
      priorityPathGateTag.returningStatement .finish (PriorityPathGateChild.m state)
  | .finish =>
      pop 1 (fun _ seen => priorityPathGateRecord seen) <|
        pop 1 (fun _ seen => priorityPathGateRecord seen) <|
          branch (fun r => decide (r.1=some priorityPathGateTrue))
            (priorityPathGateEmit (fun _ => priorityPathGateSuccess))
            (pop 8 (fun _ seen => priorityPathGateRecord seen) <|
              priorityPathGateEmit (fun r => if r.1.isSome then priorityPathGateTrue else priorityPathGateFalse))

/-- Spare the next fuel token when the current vertex already equals the target. -/
abbrev steinerUnaryPriorityPathGateMachine : FinTM2 where
  K := Fin 11
  k₀ := 6
  k₁ := 10
  Γ _ := PriorityPathGateSymbol
  Λ := PriorityPathGateLabel
  σ := PriorityPathGateRegister
  m := priorityPathGateProgram
  main := .copy false
  initialState := priorityPathGateInitial

private abbrev PriorityPathGateHost := steinerUnaryPriorityPathGateMachine
private abbrev PriorityPathGateTapes := Fin 11 → PriorityPathGateWord
private structure PriorityPathGateFields where
  input : PriorityPathGateWord := []
  flags : PriorityPathGateWord := []
  reversed : PriorityPathGateWord := []
  source : PriorityPathGateWord := []
  target : PriorityPathGateWord := []
  fuel : PriorityPathGateWord := []
  answer : PriorityPathGateWord := []
private def priorityPathGateTapes (f : PriorityPathGateFields) : PriorityPathGateTapes :=
  fun i => if i=0 then f.input else if i=1 then f.flags else if i=5 then f.reversed
    else if i=6 then f.source else if i=7 then f.target else if i=8 then f.fuel else if i=10 then f.answer else []
private def priorityPathGateCfg (label : Option PriorityPathGateLabel) (f : PriorityPathGateFields) :
    PriorityPathGateHost.Cfg := ⟨label,priorityPathGateInitial,priorityPathGateTapes f⟩
private abbrev PriorityPathGateRun (first last : PriorityPathGateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityPathGateHost.step first (some last) ticks

/-- The current key, target key and unary fuel are on tapes six, seven and eight. -/
def steinerUnaryPriorityPathGateStart (source target fuel : PriorityPathGateWord) : PriorityPathGateHost.Cfg :=
  priorityPathGateCfg (some (.copy false)) {source,target,fuel}

/-- Return both keys, any unused fuel, and the exact status symbol. -/
def steinerUnaryPriorityPathGateHalted (source target fuel answer : PriorityPathGateWord) : PriorityPathGateHost.Cfg :=
  priorityPathGateCfg none {source,target,fuel,answer}

private def priorityPathGateOne {first last : PriorityPathGateHost.Cfg} (step : PriorityPathGateHost.step first=some last) :
    PriorityPathGateRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityPathGateThen {first middle last : PriorityPathGateHost.Cfg} {x y : ℕ}
    (before : PriorityPathGateRun first middle x) (after : PriorityPathGateRun middle last y) :
    PriorityPathGateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityPathGatePutInput (f : PriorityPathGateFields) (word : PriorityPathGateWord) :
    Function.update (priorityPathGateTapes f) 0 word=priorityPathGateTapes {f with input := word} := by
  funext i
  fin_cases i <;> rfl
private theorem priorityPathGatePutReverse (f : PriorityPathGateFields) (word : PriorityPathGateWord) :
    Function.update (priorityPathGateTapes f) 5 word=priorityPathGateTapes {f with reversed := word} := by
  funext i
  fin_cases i <;> rfl

private def priorityPathGateFrameKey (sourceSide : Bool) (f : PriorityPathGateFields) (empty : f.reversed=[]) :
    let word := if sourceSide then f.source else f.target
    PriorityPathGateRun (priorityPathGateCfg (some (.copy sourceSide)) f)
      (priorityPathGateCfg (priorityPathGateFeed sourceSide).after {f with input := word++f.input,reversed := []})
      (3*word.length+3) := by
  intro word
  let part := priorityPathGateCopy sourceSide
  let feed := priorityPathGateFeed sourceSide
  let scratch : PriorityPathGateFields := {f with reversed := word.reverse}
  have atSource : priorityPathGateTapes f part.source=word := by cases sourceSide <;> rfl
  have copy := part.run (host := priorityPathGateProgram) rfl rfl word (priorityPathGateTapes f) atSource rfl
  change PriorityPathGateRun (priorityPathGateCfg (some (.copy sourceSide)) f)
    ⟨some (.feed sourceSide),priorityPathGateInitial,Function.update (priorityPathGateTapes f) 5 (word.reverse++f.reversed)⟩
    (2*word.length+2) at copy
  rw [empty,List.append_nil,priorityPathGatePutReverse] at copy
  have load := feed.runAll (host := priorityPathGateProgram) rfl word.reverse (priorityPathGateTapes scratch) rfl rfl
  change PriorityPathGateRun (priorityPathGateCfg (some (.feed sourceSide)) scratch)
    ⟨feed.after,priorityPathGateInitial,Function.update
      (Function.update (priorityPathGateTapes scratch) 0 ([]++word.reverse.reverse++f.input)) 5 []⟩
    (word.reverse.length+1) at load
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,priorityPathGatePutInput,priorityPathGatePutReverse] at load
  have all := priorityPathGateThen copy load
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def priorityPathGateFrame (source target fuel : PriorityPathGateWord) :
    PriorityPathGateRun (steinerUnaryPriorityPathGateStart source target fuel)
      (priorityPathGateCfg (some (.compare PriorityPathGateChild.main)) {source,target,fuel,input := source++target})
      (3*(source.length+target.length)+6) := by
  let base : PriorityPathGateFields := {source,target,fuel}
  have targetFirst := priorityPathGateFrameKey false base rfl
  change PriorityPathGateRun (steinerUnaryPriorityPathGateStart source target fuel)
    (priorityPathGateCfg (some (.copy true)) {base with input := target++[]}) (3*target.length+3) at targetFirst
  rw [List.append_nil] at targetFirst
  have sourceNext := priorityPathGateFrameKey true {base with input := target} rfl
  change PriorityPathGateRun (priorityPathGateCfg (some (.copy true)) {base with input := target})
    (priorityPathGateCfg (some (.compare PriorityPathGateChild.main)) {source,target,fuel,input := source++target})
    (3*source.length+3) at sourceNext
  have all := priorityPathGateThen targetFirst sourceNext
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem priorityPathGateChildTapes (f : PriorityPathGateFields) (t : Fin 5 → PriorityPathGateWord)
    (active : ∀ i, t i=priorityPathGateTapes f (priorityPathGateSlots i)) :
    StackIndexEmbedding.tapesAt priorityPathGateSlots (fun i => (t i).map id)
      (priorityPathGateTapes {reversed := f.reversed,source := f.source,target := f.target,fuel := f.fuel,answer := f.answer}) =
      priorityPathGateTapes f := by
  funext p
  by_cases low : p.val<5
  · let i : Fin 5 := ⟨p.val,low⟩
    have same : priorityPathGateSlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 5) : priorityPathGateSlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityPathGateTapes,show p≠0 from (outside 0).symm,
      show p≠1 from (outside 1).symm,ite_false]

private noncomputable def priorityPathGateCompare (source target : ℕ) (fuel : PriorityPathGateWord) :
    let current := encodeSteinerUnaryPriorityQueryKey source
    let destination := encodeSteinerUnaryPriorityQueryKey target
    let input := encodeSteinerUnarySccRankComparison source target []
    let flags := steinerUnarySccRankComparisonReply source target
    PriorityPathGateRun (priorityPathGateCfg (some (.compare PriorityPathGateChild.main))
      {source := current,target := destination,fuel,input := current++destination})
      (priorityPathGateCfg (some .finish) {source := current,target := destination,fuel,flags})
      (steinerUnarySccRankComparisonClock.eval input.length) := by
  intro current destination input flags
  let first := initList PriorityPathGateChild input
  let last := steinerUnarySccRankComparisonHalted [] flags
  let extra := priorityPathGateTapes {source := current,target := destination,fuel}
  let mount := StackIndexEmbedding.mountedReturn priorityPathGateSlots priorityPathGateTag .finish extra
  have native := StackIndexEmbedding.mountedReturn_run priorityPathGateSlots priorityPathGateTag .finish extra
    (base := PriorityPathGateChild.m) (host := priorityPathGateProgram) (fun _ => rfl)
    (steinerUnarySccRankComparisonMachine_run source target [])
  have frame : input=current++destination := by
    simp only [input,current,destination,encodeSteinerUnarySccRankComparison,encodeSteinerUnaryPriorityQueryKey,
      List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have entered : mount first = priorityPathGateCfg (some (.compare PriorityPathGateChild.main))
      {source := current,target := destination,fuel,input := current++destination} := by
    apply congrArg (fun t : PriorityPathGateTapes =>
      (⟨some (.compare PriorityPathGateChild.main),priorityPathGateInitial,t⟩ : PriorityPathGateHost.Cfg))
    apply priorityPathGateChildTapes {source := current,target := destination,fuel,input := current++destination} first.stk
    intro i
    fin_cases i <;> try rfl
    exact frame
  have returned : mount last = priorityPathGateCfg (some .finish) {source := current,target := destination,fuel,flags} := by
    apply congrArg (fun t : PriorityPathGateTapes => (⟨some .finish,priorityPathGateInitial,t⟩ : PriorityPathGateHost.Cfg))
    apply priorityPathGateChildTapes {source := current,target := destination,fuel,flags} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityPathGateRun (mount first) (mount last) _ at native
  rw [entered,returned] at native
  exact native

private def priorityPathGateResult (same : Bool) (fuel : ℕ) : PriorityPathGateWord :=
  [if same then priorityPathGateSuccess else if fuel=0 then priorityPathGateFalse else priorityPathGateTrue]

private def priorityPathGateFinish (less same : Bool) (fuel : ℕ) (source target : PriorityPathGateWord) :
    let flags := [steinerGraphSeedWordSymbol (some less),steinerGraphSeedWordSymbol (some same)]
    let remaining := encodeSteinerUnaryPriorityPathFuel (if same then fuel else fuel-1)
    PriorityPathGateRun (priorityPathGateCfg (some .finish) {source,target,fuel := encodeSteinerUnaryPriorityPathFuel fuel,flags})
      (steinerUnaryPriorityPathGateHalted source target remaining (priorityPathGateResult same fuel)) 1 := by
  intro flags remaining
  apply priorityPathGateOne
  cases same <;> cases fuel <;>
    (apply congrArg some
     apply congrArg (fun t : PriorityPathGateTapes => (⟨none,priorityPathGateInitial,t⟩ : PriorityPathGateHost.Cfg))
     funext i
     fin_cases i <;> rfl)

/-- Comparing the two keys and inspecting a single fuel token takes linear time in the key widths. -/
noncomputable def steinerUnaryPriorityPathGateClock : Polynomial ℕ :=
  Polynomial.C 8*Polynomial.X+Polynomial.C 7

/-- Test equality first, else decrement available fuel once and report whether the path may advance. -/
noncomputable def steinerUnaryPriorityPathGateMachine_run (source target fuel : ℕ) :
    let current := encodeSteinerUnaryPriorityQueryKey source
    let destination := encodeSteinerUnaryPriorityQueryKey target
    let remaining := encodeSteinerUnaryPriorityPathFuel (if source=target then fuel else fuel-1)
    PriorityPathGateRun (steinerUnaryPriorityPathGateStart current destination (encodeSteinerUnaryPriorityPathFuel fuel))
      (steinerUnaryPriorityPathGateHalted current destination remaining (steinerUnaryPriorityPathGateFlag source target fuel))
      (steinerUnaryPriorityPathGateClock.eval (current.length+destination.length)) := by
  intro current destination remaining
  let budget := encodeSteinerUnaryPriorityPathFuel fuel
  have prepared := priorityPathGateFrame current destination budget
  have compared := priorityPathGateCompare source target budget
  have checked := priorityPathGateFinish (decide (source<target)) (decide (source=target)) fuel current destination
  have tail : PriorityPathGateRun (priorityPathGateCfg (some .finish)
      {source := current,target := destination,fuel := budget,flags := steinerUnarySccRankComparisonReply source target})
      (steinerUnaryPriorityPathGateHalted current destination remaining (steinerUnaryPriorityPathGateFlag source target fuel)) 1 := by
    simpa only [decide_eq_true_eq,priorityPathGateResult,steinerUnaryPriorityPathGateFlag,remaining,
      steinerUnarySccRankComparisonReply,budget] using checked
  have all := priorityPathGateThen (priorityPathGateThen prepared compared) tail
  have width : (encodeSteinerUnarySccRankComparison source target []).length=current.length+destination.length := by
    simp only [current,destination,encodeSteinerUnarySccRankComparison,encodeSteinerUnaryPriorityQueryKey,
      List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnaryPriorityPathGateClock,steinerUnarySccRankComparisonClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,width]
  omega

end OnlineReachabilityPreservers
