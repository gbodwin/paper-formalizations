import Mathlib.Data.Finset.Lattice.Fold
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Bound the output frame of a terminating finite-stack computation by
its input length and transition budget. -/

namespace OnlineReachabilityPreservers

open Turing StateTransition

/-- The greatest number of pushes along one branch of a statement. -/
def steinerStackPushCount {K L S : Type} {Γ : K → Type} : TM2.Stmt Γ L S → ℕ
  | .push _ _ next => 1+steinerStackPushCount next
  | .peek _ _ next => steinerStackPushCount next
  | .pop _ _ next => steinerStackPushCount next
  | .load _ next => steinerStackPushCount next
  | .branch _ yes no => max (steinerStackPushCount yes) (steinerStackPushCount no)
  | .goto _ => 0
  | .halt => 0

private theorem steinerStackStepAux_length_le {K L R : Type} {Γ : K → Type} [DecidableEq K]
    (code : TM2.Stmt Γ L R) (reg : R) (tapes : ∀ k : K, List (Γ k)) (slot : K) :
    ((TM2.stepAux code reg tapes).stk slot).length ≤ (tapes slot).length+steinerStackPushCount code := by
  induction code generalizing reg tapes with
  | push k write next ih =>
    let updated := Function.update tapes k (write reg::tapes k)
    have delta : (updated slot).length ≤ (tapes slot).length+1 := by
      by_cases eq : slot = k
      · subst slot
        simp [updated]
      · rw [show updated slot = tapes slot from Function.update_of_ne eq _ _]
        omega
    change ((TM2.stepAux next reg updated).stk slot).length ≤ (tapes slot).length+(1+steinerStackPushCount next)
    exact (ih reg updated).trans (by omega)
  | peek k read next ih =>
    exact ih (read reg (tapes k).head?) tapes
  | pop k read next ih =>
    let updated := Function.update tapes k (tapes k).tail
    have delta : (updated slot).length ≤ (tapes slot).length := by
      by_cases eq : slot = k
      · subst slot
        simp [updated]
      · rw [show updated slot = tapes slot from Function.update_of_ne eq _ _]
    change ((TM2.stepAux next (read reg (tapes k).head?) updated).stk slot).length ≤
      (tapes slot).length+steinerStackPushCount next
    exact (ih _ updated).trans (Nat.add_le_add_right delta _)
  | load update next ih =>
    exact ih (update reg) tapes
  | branch test yes no yesIH noIH =>
    cases branch : test reg
    · simp only [TM2.stepAux,branch,Bool.cond_false,steinerStackPushCount]
      exact (noIH reg tapes).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [TM2.stepAux,branch,Bool.cond_true,steinerStackPushCount]
      exact (yesIH reg tapes).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [steinerStackPushCount]
  | halt => simp [steinerStackPushCount]

/-- A finite label set gives one uniform bound on the pushes per transition. -/
def steinerFinTM2PushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup fun label => steinerStackPushCount (tm.m label)

private theorem steinerFinTM2PushBound_covers (tm : FinTM2) (label : tm.Λ) :
    steinerStackPushCount (tm.m label) ≤ steinerFinTM2PushBound tm := by
  exact Finset.le_sup (f := fun l => steinerStackPushCount (tm.m l))
    (@Finset.mem_univ tm.Λ tm.ΛFin label)

private theorem steinerFinTM2Step_length_le (tm : FinTM2) {before after : tm.Cfg}
    (move : tm.step before = some after) (slot : tm.K) :
    (after.stk slot).length ≤ (before.stk slot).length+steinerFinTM2PushBound tm := by
  rcases before with ⟨label,reg,tapes⟩
  cases label with
  | none => contradiction
  | some label =>
    change some (TM2.stepAux (tm.m label) reg tapes) = some after at move
    rw [← Option.some.inj move]
    exact (steinerStackStepAux_length_le (tm.m label) reg tapes slot).trans
      (Nat.add_le_add_left (steinerFinTM2PushBound_covers tm label) _)

private theorem steinerFinTM2Steps_length_le (tm : FinTM2) (slot : tm.K) (ticks : ℕ)
    {before after : tm.Cfg} (trace : (flip bind tm.step)^[ticks] (some before) = some after) :
    (after.stk slot).length ≤ (before.stk slot).length+steinerFinTM2PushBound tm*ticks := by
  induction ticks generalizing before with
  | zero =>
    change some before = some after at trace
    rw [← Option.some.inj trace]
    simp
  | succ ticks ih =>
    rw [Function.iterate_succ_apply] at trace
    change (flip bind tm.step)^[ticks] (tm.step before) = some after at trace
    cases move : tm.step before with
    | none =>
      have stays : (flip bind tm.step)^[ticks] (none : Option tm.Cfg) = none :=
        Function.iterate_fixed (f := flip bind tm.step) rfl ticks
      rw [move,stays] at trace
      contradiction
    | some next =>
      rw [move] at trace
      have later := ih trace
      have first := steinerFinTM2Step_length_le tm move slot
      rw [Nat.mul_succ]
      omega

/-- Every tape in a returned configuration grows by at most the machine's push bound per transition. -/
theorem steinerFinTM2FrameLength_le (tm : FinTM2) {before after : tm.Cfg} {time : ℕ}
    (run : EvalsToInTime tm.step before (some after) time) (slot : tm.K) :
    (after.stk slot).length ≤ (before.stk slot).length+steinerFinTM2PushBound tm*time := by
  exact (steinerFinTM2Steps_length_le tm slot run.steps run.evals_in_steps).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ run.steps_le_m) _)

/-- In a certified terminating run, the output length is at most the
complete input length plus a machine constant times the transition bound. -/
theorem steinerFinTM2OutputLength_le (tm : FinTM2) {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)}
    {time : ℕ} (run : TM2OutputsInTime tm input (some output) time) :
    output.length ≤ input.length+steinerFinTM2PushBound tm*time := by
  have trace : (flip bind tm.step)^[run.steps] (some (initList tm input)) = some (haltList tm output) :=
    run.evals_in_steps
  have growth := steinerFinTM2Steps_length_le tm tm.k₁ run.steps trace
  have start (k : tm.K) : ((initList tm input).stk k).length ≤ input.length := by
    by_cases same : k = tm.k₀
    · subst k
      simp [initList]
    · simp [initList,same]
  have endSize : ((haltList tm output).stk tm.k₁).length = output.length := by
    simp [haltList]
  rw [endSize] at growth
  exact growth.trans (Nat.add_le_add (start tm.k₁) (Nat.mul_le_mul_left _ run.steps_le_m))

end OnlineReachabilityPreservers
