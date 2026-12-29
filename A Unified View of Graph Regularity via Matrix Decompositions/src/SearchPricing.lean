import SearchRun
namespace GraphRegularity.Machine
open Algorithmic
variable {n : ℕ} (A : MatrixQ n) (τ : ℚ) (q : OracleQ n) {l : Axes n} (κ U : ℕ)

def certificateTime (n κ : ℕ) := Cost.innerBudget n (8*κ)*roundCost n + 1
def perPass (n κ U : ℕ) := trialCharge n (n^2) U + failCharge n U + certificateTime n κ
def allPasses (n κ U : ℕ) := n^2*(trials n*perPass n κ U)

theorem failed_le (hl : l.length ≤ 2*n) (z : DistQ n) (F : MatrixQ n) :
    (failed A q l κ z F).2 ≤ certificateTime n κ := by
  unfold failed chooseQ
  dsimp only
  split
  · exact Nat.le_add_left _ _
  · exact Nat.add_le_add_right (train_le _ _ _ _ hl _ _) _

theorem outer_le (hl : l.length ≤ 2*n) (r k : ℕ) (hr : r ≤ n^2) (x : DistQ n) :
    (outer A τ q l κ U r k x).2 ≤ k*perPass n κ U := by
  have t : trialCharge n r U ≤ trialCharge n (n^2) U := by unfold trialCharge; gcongr
  induction k generalizing x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.succ_mul k,add_comm (k*_ ),outer]
    dsimp only
    split
    · exact t.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right t _)
        (failed_le _ _ _ hl _ _)) (ih _)

theorem seek_le (hl : l.length ≤ 2*n) (k r : ℕ) (hr : k+r ≤ n^2+1) :
    (seek A τ q l κ U k r).2 ≤ k*(trials n*perPass n κ U) := by
  induction k generalizing r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have f := outer_le A τ q κ U hl r (trials n) (by omega) 0
    rw [Nat.succ_mul k,add_comm (k*_ ),seek]
    dsimp only
    split
    · exact f.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add f (ih _ (by omega))

theorem compatible_len (hl : Compatible l) : l.length = 2*n := by
  simpa [Pivot.Form.axes] using congrArg List.length hl

theorem search_cost (hl : Compatible l) (k : ℕ) (h : k ≤ n^2) :
    (seek A τ q l κ U k 1).2 ≤ allPasses n κ U :=
  (seek_le A τ q κ U (compatible_len hl).le k 1 (by omega)).trans
    (Nat.mul_le_mul_right _ h)

end GraphRegularity.Machine
