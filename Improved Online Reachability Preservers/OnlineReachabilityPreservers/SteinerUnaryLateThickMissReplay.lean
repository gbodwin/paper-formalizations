import OnlineReachabilityPreservers.SteinerUnaryLateThickMissReplayMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThickMissTrace

/-! Run and charge the native missed-thick detector over a chronological prefix. -/

namespace OnlineReachabilityPreservers

open StateTransition

private abbrev ThickMissReplayWord := List SteinerGraphSeedStartSymbol
private abbrev ThickMissReplayHost (height : ℕ) := steinerUnaryLateThickMissReplayMachine height
private abbrev ThickMissReplayRun {height : ℕ} (first last : (ThickMissReplayHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (ThickMissReplayHost height).step first (some last) ticks

private def thickMissReplayThen {height : ℕ} {first middle last : (ThickMissReplayHost height).Cfg} {x y : ℕ}
    (before : ThickMissReplayRun first middle x) (after : ThickMissReplayRun middle last y) :
    ThickMissReplayRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Retain the exact markers produced by each reveal, with any prior markers as the suffix. -/
noncomputable def steinerUnaryLateThickMissReplayMarks {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) : List (Fin n × Fin n) → ThickMissReplayWord → ThickMissReplayWord
  | [], prior => prior
  | demand::rest, prior =>
    let flag := steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    steinerUnaryLateThickMissReplayMarks height graph tape rest (steinerUnaryOriginalLateThickMissPrepend flag prior)

/-- The marker word is nonempty exactly when the prior word was nonempty or a new missed-thick request was observed. -/
theorem steinerUnaryLateThickMissReplayMarks_empty {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) (prior : ThickMissReplayWord) :
    (steinerUnaryLateThickMissReplayMarks height graph tape revealed prior).isEmpty=
      (prior.isEmpty && !steinerUnaryOriginalLateThickMisses height graph tape revealed) := by
  induction revealed generalizing prior with
  | nil => simp [steinerUnaryLateThickMissReplayMarks,steinerUnaryOriginalLateThickMisses]
  | cons demand rest ih =>
    simp only [steinerUnaryLateThickMissReplayMarks,ih,steinerUnaryOriginalLateThickMisses,List.any_cons]
    cases steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape) <;>
      simp [steinerUnaryOriginalLateThickMissPrepend]

/-- Sum the exact bounds for the native one-request executions and the final halt. -/
noncomputable def steinerUnaryLateThickMissReplayTime {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) : List (Fin n × Fin n) → ℕ
  | [] => 1
  | demand::rest => steinerUnaryLateThickMissReplayStepTime height graph demand tape+
      steinerUnaryLateThickMissReplayTime height graph tape rest

/-- Run the actual native detector on every revealed request in order. -/
noncomputable def steinerUnaryLateThickMissReplayMachine_run {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) (prior carry : ThickMissReplayWord) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    ThickMissReplayRun (steinerUnaryLateThickMissReplayReady height (encodeSteinerUnaryCutRowStream revealed) seed prior carry)
      (steinerUnaryLateThickMissReplayHalted height seed (steinerUnaryLateThickMissReplayMarks height graph tape revealed prior) carry)
      (steinerUnaryLateThickMissReplayTime height graph tape revealed) := by
  intro seed
  induction revealed generalizing prior with
  | nil => exact steinerUnaryLateThickMissReplayMachine_empty height seed prior carry
  | cons demand rest ih =>
    let flag := steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    let next := steinerUnaryOriginalLateThickMissPrepend flag prior
    exact thickMissReplayThen (steinerUnaryLateThickMissReplayMachine_one height graph rest demand tape prior carry) (ih next)

private theorem thickMissReplayBoundMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y order
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _)

private theorem thickMissReplayEncodeAppend {n : ℕ} (first rest : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (first++rest)=encodeSteinerUnaryCutRowStream first++encodeSteinerUnaryCutRowStream rest := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem thickMissReplayDemandLen {n : ℕ} (revealed : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (present : demand ∈ revealed) :
    (steinerUnaryOriginalLateDemand demand).length≤(encodeSteinerUnaryCutRowStream revealed).length := by
  rw [steinerUnaryOriginalLateDemand_bare]
  induction revealed with
  | nil => exact (List.not_mem_nil present).elim
  | cons head rest ih =>
    rw [show head::rest=[head]++rest from rfl,thickMissReplayEncodeAppend,List.length_append]
    rcases List.mem_cons.mp present with same | later
    · rw [same]
      exact Nat.le_add_right _ _
    · exact (ih later).trans (Nat.le_add_left _ _)

private theorem thickMissReplayFrameSize {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) (demand : Fin n × Fin n) :
    (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length=
      (steinerUnaryLateHubSeedPrefix graph tape).length+(steinerUnaryOriginalLateDemand demand).length+1 := by
  simp only [encodeSteinerUnaryOriginalLateDecision,steinerUnaryLateHubSeedPrefix,List.length_append,
    List.length_reverse,List.length_cons,List.length_nil]
  omega

/-- Charge framing, the actual finite routing step, and deletion of each temporary symbol. -/
noncomputable def steinerUnaryLateThickMissReplayStepClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Q := steinerUnaryOriginalLateThinCandidateClock height+Polynomial.C 1
  let pushes := steinerFinTM2PushBound (steinerUnaryOriginalLateThinCandidateMachine height)
  Polynomial.C 2*X+Polynomial.C 8+Q+Polynomial.C 66*(X+Polynomial.C pushes*Q)

set_option maxRecDepth 2048 in
theorem steinerUnaryLateThickMissReplayStepClock_covers {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (demand : Fin n × Fin n) (size : ℕ)
    (fits : (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length≤size) :
    steinerUnaryLateThickMissReplayStepTime height graph demand tape≤
      (steinerUnaryLateThickMissReplayStepClock height).eval size := by
  let input := encodeSteinerUnaryOriginalLateDecision graph demand tape []
  let final := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape []
  let first := steinerUnaryOriginalLateThinCandidateStart height input
  let seed := steinerUnaryLateHubSeedPrefix graph tape
  let clock := steinerUnaryOriginalLateThinCandidateClock height
  let push := steinerFinTM2PushBound (steinerUnaryOriginalLateThinCandidateMachine height)
  have run := steinerUnaryOriginalLateThinCandidateMachine_run height graph demand tape []
  have stepBound : clock.eval input.length≤clock.eval size := thickMissReplayBoundMono clock fits
  have one (slot : Fin 66) : (final.stk slot).length≤size+push*(clock.eval size+1) := by
    have growth := steinerFinTM2FrameLength_le (steinerUnaryOriginalLateThinCandidateMachine height) run slot
    change (final.stk slot).length≤(first.stk slot).length+push*clock.eval input.length at growth
    have initial : (first.stk slot).length ≤ input.length := by
      change (if slot=56 then input else []).length≤_
      split
      · exact le_rfl
      · exact Nat.zero_le _
    exact growth.trans (Nat.add_le_add (initial.trans fits) (Nat.mul_le_mul_left _ (stepBound.trans (Nat.le_add_right _ _))))
  have erased : StackTapeDrain.mass final.stk≤66*(size+push*(clock.eval size+1)) := by
    unfold StackTapeDrain.mass
    calc
      _ ≤ ∑ _ : Fin 66, (size+push*(clock.eval size+1)) := Finset.sum_le_sum fun i _ => one i
      _ = _ := by simp
  have layout : input.length=seed.length+(steinerUnaryOriginalLateDemand demand).length+1 :=
    thickMissReplayFrameSize graph tape demand
  have frame : 2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+4≤2*size+4 := by
    change input.length≤size at fits
    omega
  simp only [steinerUnaryLateThickMissReplayStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change 1+(2*seed.length+2*(steinerUnaryOriginalLateDemand demand).length+4)+(clock.eval input.length+1)+
    (StackTapeDrain.mass final.stk+2)≤2*size+8+(clock.eval size+1)+66*(size+push*(clock.eval size+1))
  omega

/-- One polynomial bounds framing and detecting every already revealed request. -/
noncomputable def steinerUnaryLateThickMissReplayClock (height : ℕ) : Polynomial ℕ :=
  Polynomial.X*(steinerUnaryLateThickMissReplayStepClock height).comp (Polynomial.X+Polynomial.C 1)+Polynomial.C 1

private theorem thickMissReplayBudget {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) (uniform : ℕ)
    (fits : ∀ demand ∈ revealed, steinerUnaryLateThickMissReplayStepTime height graph demand tape≤uniform) :
    steinerUnaryLateThickMissReplayTime height graph tape revealed≤revealed.length*uniform+1 := by
  induction revealed with
  | nil => simp only [steinerUnaryLateThickMissReplayTime,List.length_nil,Nat.zero_mul,Nat.zero_add,le_refl]
  | cons demand rest ih =>
    have head := fits demand List.mem_cons_self
    have tail := ih (fun d hd => fits d (List.mem_cons_of_mem _ hd))
    simp only [steinerUnaryLateThickMissReplayTime,List.length_cons,Nat.succ_mul]
    omega

/-- The original saved word and reveal stream bound the native detector polynomially at fixed height. -/
theorem steinerUnaryLateThickMissReplayClock_covers {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) :
    let size := (steinerUnaryLateHubSeedPrefix graph tape).length+(encodeSteinerUnaryCutRowStream revealed).length
    steinerUnaryLateThickMissReplayTime height graph tape revealed≤(steinerUnaryLateThickMissReplayClock height).eval size := by
  intro size
  let step := steinerUnaryLateThickMissReplayStepClock height
  have fits (demand : Fin n × Fin n) (member : demand ∈ revealed) :
      (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length≤size+1 := by
    rw [thickMissReplayFrameSize]
    have bounded := thickMissReplayDemandLen revealed demand member
    dsimp only [size]
    omega
  have total := thickMissReplayBudget height graph tape revealed (step.eval (size+1))
    (fun demand member => steinerUnaryLateThickMissReplayStepClock_covers height graph tape demand _ (fits demand member))
  have count : revealed.length≤(encodeSteinerUnaryCutRowStream revealed).length := by
    simpa only [encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (revealed.map steinerUnaryArcValues)
  have enough : revealed.length≤size := count.trans (Nat.le_add_left _ _)
  simp only [steinerUnaryLateThickMissReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_C]
  exact total.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ enough) 1)

end OnlineReachabilityPreservers
