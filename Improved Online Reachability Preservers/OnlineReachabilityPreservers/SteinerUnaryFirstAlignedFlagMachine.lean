import OnlineReachabilityPreservers.SteinerStackDrain
import OnlineReachabilityPreservers.SteinerUnaryCutRowsMachine

/-! Find the first position at which both aligned flag streams are true. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev FirstAlignedFlagSymbol := SteinerGraphSeedStartSymbol
private abbrev FirstAlignedFlagWord := List FirstAlignedFlagSymbol

private instance : DecidableEq FirstAlignedFlagSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype FirstAlignedFlagSymbol := steinerUnaryCutRowsMachine.Γk₀Fin

private def firstAlignedFlagEnd : FirstAlignedFlagSymbol := steinerGraphSeedWordSymbol none
private def firstAlignedFlagTrue : FirstAlignedFlagSymbol := steinerGraphSeedWordSymbol (some true)
private def firstAlignedFlagFalse : FirstAlignedFlagSymbol := steinerGraphSeedWordSymbol (some false)
private def firstAlignedFlagCode (value : Bool) : FirstAlignedFlagSymbol := steinerGraphSeedWordSymbol (some value)

/-- Encode a selected index as a unary field and the absence of a match as a false symbol. -/
def encodeSteinerUnaryFirstAlignedFlagRank : Option ℕ → FirstAlignedFlagWord
  | none => [firstAlignedFlagFalse]
  | some i => List.replicate i firstAlignedFlagTrue++[firstAlignedFlagEnd]

/-- The source-level index of the first position with both flags true. -/
def steinerUnaryFirstAlignedFlagRank (flags : List (Bool × Bool)) : Option ℕ :=
  flags.findIdx? fun bits => bits.1 && bits.2

private inductive FirstAlignedFlagLabel where
  | openRank
  | scan (found : Bool)
  | absent
  deriving Fintype

private abbrev FirstAlignedFlagRegister := Option FirstAlignedFlagSymbol × Option FirstAlignedFlagSymbol
private abbrev FirstAlignedFlagProgram := StackMachineTag.Program (Fin 3) FirstAlignedFlagSymbol
  FirstAlignedFlagLabel FirstAlignedFlagRegister
private def firstAlignedFlagInitial : FirstAlignedFlagRegister := (none,none)

private def firstAlignedFlagDrain : StackTapeDrain (Fin 3) FirstAlignedFlagSymbol
    FirstAlignedFlagLabel FirstAlignedFlagRegister where
  ports := List.finRange 3
  complete := fun p => List.mem_finRange p
  output := 2
  mark := firstAlignedFlagFalse
  again := .absent
  initial := firstAlignedFlagInitial
  record := fun seen => (seen,none)
  read := Prod.fst
  read_record _ := rfl

private def firstAlignedFlagNext (found : Bool) : FirstAlignedFlagProgram :=
  load (fun _ => firstAlignedFlagInitial) (goto fun _ => .scan found)
private def firstAlignedFlagProgram : FirstAlignedFlagLabel → FirstAlignedFlagProgram
  | .openRank => push 2 (fun _ => firstAlignedFlagEnd) (goto fun _ => .scan false)
  | .scan found =>
      pop 0 (fun r seen => (seen,r.2)) <|
        pop 1 (fun r seen => (r.1,seen)) <|
          branch (fun r => r.1.isSome)
            (branch (fun r => found || (decide (r.1=some firstAlignedFlagTrue) && decide (r.2=some firstAlignedFlagTrue)))
              (firstAlignedFlagNext true)
              (push 2 (fun _ => firstAlignedFlagTrue) (firstAlignedFlagNext false)))
            (load (fun _ => firstAlignedFlagInitial) (if found then halt else goto fun _ => .absent))
  | .absent => firstAlignedFlagDrain.code

/-- Consume the two aligned flag streams and return the first matching zero-based rank. -/
abbrev steinerUnaryFirstAlignedFlagMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := FirstAlignedFlagSymbol
  Λ := FirstAlignedFlagLabel
  σ := FirstAlignedFlagRegister
  m := firstAlignedFlagProgram
  main := .openRank
  initialState := firstAlignedFlagInitial

private abbrev FirstAlignedFlagHost := steinerUnaryFirstAlignedFlagMachine
private abbrev FirstAlignedFlagTapes := Fin 3 → FirstAlignedFlagWord

private def firstAlignedFlagTapes (left right rank : FirstAlignedFlagWord) : FirstAlignedFlagTapes :=
  ![left,right,rank]
private def firstAlignedFlagCfg (label : Option FirstAlignedFlagLabel) (left right rank : FirstAlignedFlagWord) :
    FirstAlignedFlagHost.Cfg := ⟨label,firstAlignedFlagInitial,firstAlignedFlagTapes left right rank⟩
private abbrev FirstAlignedFlagRun (first last : FirstAlignedFlagHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime FirstAlignedFlagHost.step first (some last) ticks

private def firstAlignedFlagLeft (flags : List (Bool × Bool)) : FirstAlignedFlagWord :=
  flags.map fun bit => firstAlignedFlagCode bit.1
private def firstAlignedFlagRight (flags : List (Bool × Bool)) : FirstAlignedFlagWord :=
  flags.map fun bit => firstAlignedFlagCode bit.2

/-- The two streams are aligned position by position, with the result tape empty. -/
def steinerUnaryFirstAlignedFlagStart (flags : List (Bool × Bool)) : FirstAlignedFlagHost.Cfg :=
  firstAlignedFlagCfg (some .openRank) (firstAlignedFlagLeft flags) (firstAlignedFlagRight flags) []

/-- Both flag streams are consumed and the rank code occupies the result tape. -/
def steinerUnaryFirstAlignedFlagHalted (answer : Option ℕ) : FirstAlignedFlagHost.Cfg :=
  firstAlignedFlagCfg none [] [] (encodeSteinerUnaryFirstAlignedFlagRank answer)

private def firstAlignedFlagOne {first last : FirstAlignedFlagHost.Cfg} (step : FirstAlignedFlagHost.step first=some last) :
    FirstAlignedFlagRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def firstAlignedFlagThen {first middle last : FirstAlignedFlagHost.Cfg} {x y : ℕ}
    (before : FirstAlignedFlagRun first middle x) (after : FirstAlignedFlagRun middle last y) :
    FirstAlignedFlagRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def firstAlignedFlagFrame (found : Bool) (index : ℕ) (flags : List (Bool × Bool)) : FirstAlignedFlagHost.Cfg :=
  firstAlignedFlagCfg (some (.scan found)) (firstAlignedFlagLeft flags) (firstAlignedFlagRight flags)
    (encodeSteinerUnaryFirstAlignedFlagRank (some index))

private def firstAlignedFlagOpen (flags : List (Bool × Bool)) :
    FirstAlignedFlagRun (steinerUnaryFirstAlignedFlagStart flags) (firstAlignedFlagFrame false 0 flags) 1 := by
  apply firstAlignedFlagOne
  apply congrArg some
  apply congrArg (fun tapes : FirstAlignedFlagTapes =>
    (⟨some (.scan false),firstAlignedFlagInitial,tapes⟩ : FirstAlignedFlagHost.Cfg))
  funext p
  fin_cases p <;> rfl

private def firstAlignedFlagStep (found : Bool) (index : ℕ) (bits : Bool × Bool) (flags : List (Bool × Bool)) :
    let accepted := found || (bits.1 && bits.2)
    let nextIndex := if accepted then index else index+1
    FirstAlignedFlagRun (firstAlignedFlagFrame found index (bits::flags)) (firstAlignedFlagFrame accepted nextIndex flags) 1 := by
  rcases bits with ⟨left,right⟩
  intro accepted nextIndex
  apply firstAlignedFlagOne
  cases found <;> cases left <;> cases right <;>
    (apply congrArg some
     apply (congrArg (fun tapes : FirstAlignedFlagTapes =>
       (⟨some (.scan accepted),firstAlignedFlagInitial,tapes⟩ : FirstAlignedFlagHost.Cfg)))
     funext p
     fin_cases p <;> rfl)

private theorem firstAlignedFlagDrainMass (index : ℕ) :
    StackTapeDrain.mass (firstAlignedFlagTapes [] [] (encodeSteinerUnaryFirstAlignedFlagRank (some index))) = index+1 := by
  rw [StackTapeDrain.mass,Fin.sum_univ_three]
  change 0+0+(List.replicate index firstAlignedFlagTrue++[firstAlignedFlagEnd]).length = index+1
  simp only [Nat.add_zero,Nat.zero_add,List.length_append,List.length_replicate,List.length_singleton]

private noncomputable def firstAlignedFlagExhausted (found : Bool) (index : ℕ) :
    FirstAlignedFlagRun (firstAlignedFlagFrame found index [])
      (steinerUnaryFirstAlignedFlagHalted (if found then some index else none)) (index+3) := by
  cases found
  · let field := encodeSteinerUnaryFirstAlignedFlagRank (some index)
    have step : FirstAlignedFlagRun (firstAlignedFlagFrame false index [])
        (firstAlignedFlagCfg (some .absent) [] [] field) 1 := by
      apply firstAlignedFlagOne
      apply congrArg some
      apply congrArg (fun tapes : FirstAlignedFlagTapes =>
        (⟨some .absent,firstAlignedFlagInitial,tapes⟩ : FirstAlignedFlagHost.Cfg))
      funext p
      fin_cases p <;> rfl
    have clear := firstAlignedFlagDrain.run (host := firstAlignedFlagProgram) rfl (firstAlignedFlagTapes [] [] field)
    have halt : (⟨none,firstAlignedFlagInitial,Function.update (fun _ => []) (2 : Fin 3) [firstAlignedFlagFalse]⟩ :
        FirstAlignedFlagHost.Cfg) = steinerUnaryFirstAlignedFlagHalted none := by
      apply congrArg (fun tapes : FirstAlignedFlagTapes => (⟨none,firstAlignedFlagInitial,tapes⟩ : FirstAlignedFlagHost.Cfg))
      funext p
      fin_cases p <;> rfl
    change FirstAlignedFlagRun (firstAlignedFlagCfg (some .absent) [] [] field)
      ⟨none,firstAlignedFlagInitial,Function.update (fun _ => []) 2 [firstAlignedFlagFalse]⟩ _ at clear
    rw [halt,firstAlignedFlagDrainMass index] at clear
    have all := firstAlignedFlagThen step clear
    exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩
  · have halt : FirstAlignedFlagRun (firstAlignedFlagFrame true index [])
        (steinerUnaryFirstAlignedFlagHalted (some index)) 1 := by
      apply firstAlignedFlagOne
      apply congrArg some
      apply congrArg (fun tapes : FirstAlignedFlagTapes => (⟨none,firstAlignedFlagInitial,tapes⟩ : FirstAlignedFlagHost.Cfg))
      funext p
      fin_cases p <;> rfl
    exact ⟨halt.toEvalsTo,halt.steps_le_m.trans (by omega)⟩

private def firstAlignedFlagAnswer (found : Bool) (index : ℕ) (flags : List (Bool × Bool)) : Option ℕ :=
  if found then some index else List.findIdx?.go (fun bits => bits.1 && bits.2) flags index

private noncomputable def firstAlignedFlagLoop (flags : List (Bool × Bool)) (found : Bool) (index : ℕ) :
    FirstAlignedFlagRun (firstAlignedFlagFrame found index flags)
      (steinerUnaryFirstAlignedFlagHalted (firstAlignedFlagAnswer found index flags)) (2*flags.length+index+3) := by
  induction flags generalizing found index with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,firstAlignedFlagAnswer,List.findIdx?.go] using
      firstAlignedFlagExhausted found index
  | cons bits flags ih =>
    let accepted := found || (bits.1 && bits.2)
    let nextIndex := if accepted then index else index+1
    have move := firstAlignedFlagStep found index bits flags
    have later := ih accepted nextIndex
    have run := firstAlignedFlagThen move later
    have same : firstAlignedFlagAnswer accepted nextIndex flags = firstAlignedFlagAnswer found index (bits::flags) := by
      rcases bits with ⟨left,right⟩
      cases found <;> cases left <;> cases right <;> rfl
    change FirstAlignedFlagRun (firstAlignedFlagFrame found index (bits::flags))
      (steinerUnaryFirstAlignedFlagHalted (firstAlignedFlagAnswer accepted nextIndex flags))
        (1+(2*flags.length+nextIndex+3)) at run
    rw [same] at run
    have nextFits : nextIndex ≤ index+1 := by
      unfold nextIndex
      split <;> omega
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp only [List.length_cons]; omega)⟩

/-- The two flag words and final rank cleanup take linear time in their common length. -/
noncomputable def steinerUnaryFirstAlignedFlagClock : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C 4

/-- Execute the first-index search on actual aligned streams, including zero and absence. -/
noncomputable def steinerUnaryFirstAlignedFlagMachine_run (flags : List (Bool × Bool)) :
    FirstAlignedFlagRun (steinerUnaryFirstAlignedFlagStart flags)
      (steinerUnaryFirstAlignedFlagHalted (steinerUnaryFirstAlignedFlagRank flags))
      (steinerUnaryFirstAlignedFlagClock.eval flags.length) := by
  have done := firstAlignedFlagThen (firstAlignedFlagOpen flags) (firstAlignedFlagLoop flags false 0)
  refine ⟨done.toEvalsTo,done.steps_le_m.trans ?_⟩
  simp only [steinerUnaryFirstAlignedFlagClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
