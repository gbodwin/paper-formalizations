import SubsetFT.FlipSelection
namespace SubsetFT.Suffix
open Uniform Rect
variable {a n L s t r : Nat}

/-- The n|S| term in the one-sided accounting is absorbed when S is
the smaller side. Without the orientation choice this inference can fail. -/
theorem absorb (pos : 0 < L) (small : s ≤ t) (lim : s*t*L^3 ≤ n*n) : s*L ≤ n := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [Nat.mul_mul_mul_comm s L s L]
  apply Nat.le_trans _ lim
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ small)
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right pos (by decide)

def factor (dir : Bool) (n a : Nat) := 1 + (1+4*rounds n a)*(2*price dir n+2)
def cap (dir : Bool) (n a p : Nat) := (2*factor dir n a)^3*n^4*p

theorem size (dir : Bool) (pos : 0 < L) (le : L ≤ n)
    (lim : s*t*L^3 ≤ n*n) (low : n*n ≤ s*t*(2*L)^3)
    (orientation : s ≤ t) (draw : r = sampleSize n a L) :
    (bill dir n s t r L)^3 ≤ cap dir n a (s*t) := by
  have bound := absorb pos orientation lim
  have k : (n/L+1)*L ≤ 2*n := by
    have := Nat.mul_div_le n L
    rw [Nat.succ_mul,Nat.mul_comm (n/L)]; omega
  have rl : r*L ≤ 2*rounds n a*(2*n) := by
    rw [draw]
    apply Nat.le_trans (Nat.mul_le_mul_right L (Nat.min_le_right n (2*rounds n a*(n/L+1))))
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ k
  have b : (s+r)*L ≤ (1+4*rounds n a)*n := by
    rw [Nat.mul_left_comm (2*rounds n a) 2 n,Nat.mul_assoc 2 (rounds n a) n] at rl
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4]
    omega
  apply cube pos _ low
  unfold bill
  rw [Nat.add_mul,Nat.add_comm,factor,Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add
  · rw [Nat.pow_succ,Nat.pow_two,← Nat.mul_assoc (s*t)] at lim
    exact lim
  calc
    n*(s+r)*(2*price dir n+2)*L = n*(2*price dir n+2)*((s+r)*L) := by ac_rfl
    _ ≤ n*(2*price dir n+2)*((1+4*rounds n a)*n) := Nat.mul_le_mul_left _ b
    _ = (1+4*rounds n a)*(2*price dir n+2)*(n*n) := by ac_rfl

/-- The source need not be the smaller set. With n = k³, s = n and
t = 1, the integer cutoff is k. The unabsorbed factor k is arbitrary. -/
theorem imbalance (k : Nat) (hk : 0 < k) :
    cutoff (k^3) (k^3*1) (k^3) = k ∧
    (k^3*k^3)^3 = k^3*((k^3)^4*(k^3*1)) := by
  have p : 0 < k^3 := Nat.pow_pos hk
  have h : k ≤ k^3 := by
    simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by decide)
  obtain ⟨_,lim,maximal⟩ := cutoff_spec (k^3) (k^3*1) (k^3)
  refine ⟨Nat.le_antisymm ?_ (maximal k h (by simp)),?_⟩
  · rw [Nat.mul_one] at lim
    have e := Nat.le_of_mul_le_mul_left lim p
    simp only [Nat.mul_one] at e ⊢
    exact Nat.le_of_not_gt fun g => (Nat.not_lt_of_ge e)
      (Nat.pow_lt_pow_left g (by decide))
  simp only [Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
end SubsetFT.Suffix
