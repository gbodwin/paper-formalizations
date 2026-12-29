import Spanning.ScreenSafe
import Spanning.ScreenMath

namespace Spanning.Screen
open Finset
variable {n d L : ℕ}

def liveTrial (I : Input n) (x : Fin (d*4) → Pair n) :=
  decide (∃ j, probe I (x j) = true)

/-- Inspect only the sampled pairs. Each group is a scan accumulating
a Boolean OR, followed by a single accumulator for the vote count. -/
def run (I : Input n) (x : Sample n d L) : Bool :=
  poll (liveTrial I) x

theorem run_eq (I : Input n) (x : Sample n d L) :
    run I x = screen (hits I) x := by
  have e : (liveTrial (d := d) I) = trial (hits I) := by
    funext a
    simp [liveTrial,trial,hits]
  exact congrArg (fun f => poll f x) e

/-- For each pair, two binary coordinates, two range checks, at most
one matrix query, OR and loop overhead. Also charge per-group setup
and accumulation, threshold computation and the final branch. -/
def price (n d : ℕ) :=
  d * (4*(Nat.clog 2 n + Nat.clog 2 n + 12)+8)*reps n + 8

def rate (n : ℕ) :=
  5 * (4*(Nat.clog 2 n + Nat.clog 2 n + 12)+8)*reps n + 8

theorem samples_fair (n d : ℕ) :
    ∃ k ≤ price n d, Fintype.card (Sample n d (reps n)) = 2^k := by
  refine ⟨_,?_,fair_sample ..⟩
  unfold price
  linarith only [Nat.zero_le (d*reps n)]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {T r : K}

theorem pay (hn : 2 ≤ n) (rp : 0 < r) (nr : 1 ≤ (n:K)*r)
    (tp : 0 < T) (tn : T ≤ n) (tr : 1/r ≤ T) :
    (price n (batch n T):K) ≤ (n*r)*(rate n:K) := by
  have hw := (calibration hn tp tn).2.2
  have q : (batch n T:K) ≤ 5*n*r := by
    have a : (batch n T:K)*1 ≤ 5*n*r := (mul_le_mul_of_nonneg_left ((div_le_iff₀ rp).mp tr)
      (Nat.cast_nonneg (batch n T))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw rp.le)
    simpa using a
  let z := (4*(Nat.clog 2 n + Nat.clog 2 n + 12)+8)*reps n
  have a := mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := K) z)
  change (↑(batch n T * _ * reps n + 8 : ℕ) : K) ≤ _
  unfold rate
  rw [mul_assoc (batch n T),mul_assoc 5]
  change (↑(batch n T*z+8:ℕ):K) ≤ (n*r)*↑(5*z+8:ℕ)
  push_cast
  linarith

end Spanning.Screen
