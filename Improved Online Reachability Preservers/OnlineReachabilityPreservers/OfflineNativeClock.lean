import OnlineReachabilityPreservers.OfflineNativeLoop

/-! One polynomial over the original input counts, including the controller. -/

namespace OnlineReachabilityPreservers.OfflineController
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)
variable (C : Sorter) (B : Batch)

open Polynomial

theorem monoClock (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y le
  change p.eval x ≤ p.eval y
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)

noncomputable section

def sizeClock : Polynomial ℕ := X + Polynomial.C 2*X*X + Polynomial.C 2*X*X + X + Polynomial.C 2

def loopClock (sort batch : Polynomial ℕ) : Polynomial ℕ :=
  let t := batch.comp sizeClock
  let u := Polynomial.C 10 * sizeClock + t + Polynomial.C 20
  sort.comp sizeClock + (X+Polynomial.C 1) + (u + Polynomial.C 2*X+Polynomial.C 2) +
    (X * (u + Polynomial.C 4*X + Polynomial.C 8*X + Polynomial.C 10) + Polynomial.C 1)

theorem size_eval (x : ℕ) : sizeClock.eval x = width x x x := by
  simp only [sizeClock,eval_add,eval_mul,eval_X,eval_C,width]

theorem clock_eval (sort batch : Polynomial ℕ) (x : ℕ) :
    (loopClock sort batch).eval x =
      totalTime x x x (sort.eval (width x x x)) (batch.eval (width x x x)) := by
  simp only [loopClock,eval_add,eval_mul,eval_X,eval_C,eval_comp,size_eval,totalTime,perTrial,phase]

theorem total_le (sort batch : Polynomial ℕ) {x n m p : ℕ}
    (hn : n ≤ x) (hm : m ≤ x) (hp : p ≤ x) :
    totalTime n m p (sort.eval (width n m p)) (batch.eval (width n m p)) ≤
      (loopClock sort batch).eval x := by
  have hw : width n m p ≤ width x x x := by unfold width; gcongr
  have hs := monoClock sort hw
  have hb := monoClock batch hw
  rw [clock_eval]
  unfold totalTime perTrial phase
  gcongr

variable {n : ℕ}
theorem graph_length (G : List (Arc n)) :
    (graphWord G).length ≤ n+1+2*n*G.length := by
  rw [graphWord,List.length_append,headLength]
  exact Nat.add_le_add_left (OfflineNativeDecision.rows_length G) _

theorem batch_length (G qs : List (Arc n)) {m : ℕ} (fits : G.length ≤ m) :
    (graphWord G).length + (rows qs).length ≤ width n m qs.length := by
  have g := graph_length G
  have q := OfflineNativeDecision.rows_length qs
  have small := Nat.mul_le_mul_left (2*n) fits
  unfold width
  omega

/-- Any ordering of the duplicate-free condensation may be given to the sorter.
The final set agrees with the exact construction in OfflineSharp. -/
theorem original_spec (G qs K : List (Arc n))
    (unique : K.Nodup) (exactSet : K.toFinset = condensation G.toFinset) :
    let P := qs.map (projectDemand G.toFinset)
    let H := (result K P).toFinset
    (if qs.isEmpty then ∅ else connectors G.toFinset ∪ liftedArcs G.toFinset H) =
      offlinePreserver G.toFinset qs ∧ K.length ≤ G.length := by
  intro P H
  have eq : H = offlinePrune (condensation G.toFinset) P := (result_spec K P).2.trans
    (congrArg (fun x => offlinePrune x P) exactSet)
  constructor
  · rw [eq]
    cases qs <;> rfl
  · rw [← List.toFinset_card_of_nodup unique,exactSet]
    unfold condensation
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (List.toFinset_card_le G))

end

end OnlineReachabilityPreservers.OfflineController
