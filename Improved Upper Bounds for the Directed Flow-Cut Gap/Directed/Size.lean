import Directed.Scale
import Directed.EdgeGuarantee

namespace Directed

private theorem enough (n : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ n ≤ 2^(m^2) := by
  refine ⟨n+1,by omega,(Nat.lt_two_pow_self (n := n)).le.trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

def depth (n : ℕ) := Nat.find (enough n)
theorem depth_pos (n : ℕ) : 1 ≤ depth n := (Nat.find_spec (enough n)).1
theorem depth_le (n : ℕ) : n ≤ 2^(depth n^2) := (Nat.find_spec (enough n)).2

def ports (n : ℕ) := depth n^2+1
theorem ports_spec (n : ℕ) : 2*n ≤ 2^ports n := by
  rw [ports,pow_succ']
  exact Nat.mul_le_mul_left _ (depth_le n)

private theorem scale_edge (n : ℕ) : budget (Edge.order n (ports n)) ≤ 2^((4*depth n)^2) := by
  let m := depth n
  let q := 2^(m^2)
  have hm : 1 ≤ m := depth_pos n
  have hq : 2 ≤ q := le_self_pow₀ (by decide) (by positivity : m^2 ≠ 0)
  have hn : n ≤ q := depth_le n
  have hk : ports n+2 ≤ 4*q := by
    have ht : m^2 < q := Nat.lt_two_pow_self
    change m^2+1+2 ≤ _
    omega
  have hz : Edge.order n (ports n) ≤ 4*q^2 := by
    rw [show Edge.order n (ports n) = n*(ports n+2) by unfold Edge.order; ring]
    exact (Nat.mul_le_mul hn hk).trans_eq (by ring)
  have hq' : 1 ≤ q^2 := one_le_pow₀ (by omega)
  have hr : 2*Edge.order n (ports n)+1 ≤ 9*q^2 := by omega
  calc
    _ ≤ 2*(4*q^2*(9*q^2)) := by unfold budget; gcongr
    _ = 72*q^4 := by ring
    _ ≤ q^12*q^4 := by
      gcongr
      exact (show 72 ≤ 2^12 by decide).trans (by gcongr)
    _ = q^16 := by ring
    _ = _ := by unfold q; rw [← pow_mul,show m^2*16 = (4*depth n)^2 by unfold m; ring]

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def overhead (n : ℕ) : K := 2^(180*depth n)
def slack (n : ℕ) : K := 2^(193*depth n)
theorem overhead_one (n : ℕ) : (1:K) ≤ overhead n := one_le_pow₀ (by norm_num)
theorem slack_one (n : ℕ) : (1:K) ≤ slack n := one_le_pow₀ (by norm_num)

theorem edge_nine [FloorSemiring K] (n : ℕ) :
    Nine (budget (Edge.order n (ports n))) (overhead n : K) := by
  have e := Witness.envelope (K := K) (by have := depth_pos n; omega) (scale_edge n)
  rwa [show 45*(4*depth n) = 180*depth n by omega] at e

theorem vertex_nine [FloorSemiring K] (n : ℕ) :
    Nine (budget n) (overhead n : K) := by
  have h : n ≤ Edge.order n (ports n) := by unfold Edge.order; omega
  have hb : budget n ≤ budget (Edge.order n (ports n)) := by unfold budget; gcongr
  exact fun V i G L hn => edge_nine n V G L (hn.trans hb)

theorem absorb (n : ℕ) : 384 * (overhead n:K) * ((ports n:K)+2) ≤ slack n := by
  let m := depth n
  let q := (2:K)^m
  have hm : 1 ≤ m := depth_pos n
  have hq : 2 ≤ q := le_self_pow₀ (by norm_num) (by omega)
  have hq' := zero_lt_one.trans_le (by linarith : 1 ≤ q)
  have hh : (m:K) ≤ q := by unfold q; exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hk : (ports n:K)+2 ≤ q^4 := by
    change ((↑(m^2+1:ℕ):K))+2 ≤ _
    push_cast
    calc
      _ ≤ q^2+1+2 := by gcongr
      _ ≤ q^2*q^2 := by nlinarith [show 4 ≤ q^2 by nlinarith]
      _ = _ := by ring
  have hc : (384:K) ≤ q^9 := (by norm_num : (384:K) ≤ 2^9).trans (by gcongr)
  unfold overhead slack
  rw [Nat.mul_comm 180,Nat.mul_comm 193,pow_mul,pow_mul]
  change 384*q^180*((ports n:K)+2) ≤ q^193
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ q^180))
    hk (by positivity) (by positivity)).trans_eq (by ring)

/-- Explicit eventual bound on every fixed positive power of the total overhead. -/
theorem subpolynomial (k n : ℕ) (hn : 2^((772*k+1)^2) < n) :
    (slack n:K)^k ≤ n := by
  let m := depth n
  have hm : 772*k+1 < m := by
    by_contra! hle
    exact hn.not_ge ((depth_le n).trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left hle _)))
  have hm' : 1 ≤ m-1 := by omega
  have ht : 2^((m-1)^2) < n := by
    by_contra! hle
    have e : m ≤ m-1 := Nat.find_min' (enough n) ⟨hm',hle⟩
    omega
  have hs : 193*m*k ≤ (m-1)^2 := by
    have hd : 772*k ≤ m := by omega
    have he : m ≤ 2*(m-1) := by omega
    nlinarith [Nat.mul_le_mul_right m hd,Nat.pow_le_pow_left he 2]
  unfold slack
  rw [← pow_mul]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans ht.le
end Directed
