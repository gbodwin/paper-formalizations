import Spanning.TotalMain
import Spanning.LevelRatio

namespace Spanning.Total
open Sampling.Machine State
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {ε : K} {A B : ℕ}

def rounded (A B n L : ℕ) :=
  if B ≤ A*(n+1) then (L*B+A-1)/A else L*(n+1)

theorem rounded_eq (ap : 0 < A) (bp : 0 < B) (eq : ε = (A:K)/B) (n L : ℕ) :
    rounded A B n L = factor (resolution ε n) L := by
  have pos : (0:K) < A := by exact_mod_cast ap
  have bp' : (0:K) < B := by exact_mod_cast bp
  have g : (0:K) < n+1 := by positivity
  have test : 1/((n:K)+1) ≤ ε ↔ B ≤ A*(n+1) := by
    rw [eq,div_le_div_iff₀ g bp',one_mul]
    norm_cast
  unfold rounded factor resolution
  split
  · rename_i ok
    rw [max_eq_left (test.mpr ok)]
    apply eq_of_forall_ge_iff
    intro t
    rw [Levels.div_ceil_le ap,Nat.ceil_le,eq,div_div_eq_mul_div,
      div_le_iff₀ pos,mul_comm (t:K)]
    norm_cast
  · rename_i no
    rw [max_eq_right (le_of_not_ge (mt test.mp no)),div_div_eq_mul_div,div_one]
    apply eq_of_forall_ge_iff
    intro t
    rw [Nat.ceil_le]
    norm_cast

theorem intermediate_bound {n L : ℕ} (le : L ≤ n) (ab : A ≤ B) :
    L*B+A ≤ (n+1)*B ∧ A*(n+1) ≤ (n+1)*B ∧ L*(n+1) ≤ n*(n+1) := by
  refine ⟨?_,?_,Nat.mul_le_mul_right _ le⟩
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ le) ab
  · rw [Nat.mul_comm A]
    exact Nat.mul_le_mul_left _ ab

end Spanning.Total
