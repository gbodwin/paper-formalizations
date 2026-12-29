import Weighted.Edge
namespace Directed.Weighted
open Source

def width (n : ℕ) := n.log2+2
def expand (n : ℕ) := Edge.order n (width n)
def bound (n : ℕ) := budget (expand n)
noncomputable def upper (n : ℕ) := peak (fun i => max 1 (factor i)) (bound n)
noncomputable def price (n : ℕ) := ⌈2*upper n⌉₊
noncomputable def allowance (n : ℕ) := 384*price n*(width n+2)

theorem width_le (n : ℕ) : 2*n ≤ 2^width n := by
  rw [width,show n.log2+2=(n.log2+1)+1 by omega,pow_succ']
  exact Nat.mul_le_mul_left _ Nat.lt_log2_self.le

theorem upper_one (n : ℕ) : 1 ≤ upper n := (dominate _ (le_refl (bound n))).1

theorem fits (n : ℕ) : Cap (bound n) (price n) := by
  have a : 2*upper n ≤ price n := Nat.le_ceil _
  have b := upper_one n
  refine ⟨by exact_mod_cast (by linarith : (2:ℝ) ≤ price n),?_⟩
  intro i hi
  have u : max 1 (factor i) ≤ upper n := (dominate (fun j => max 1 (factor j)) hi).2
  exact (le_max_right ..).trans (u.trans (by linarith))

theorem mild_factor : Mild (fun i => max 1 (factor i)) := by
  intro k
  obtain ⟨N,p⟩ := subpoly k
  refine ⟨max 1 N,fun n h => ⟨le_max_left ..,?_⟩⟩
  dsimp only
  rcases le_total 1 (factor n) with e|e
  · rw [max_eq_right e]; exact (p n (by omega)).2
  rw [max_eq_left e,one_pow]
  exact_mod_cast (by omega : 1 ≤ n)

theorem expansion (n : ℕ) : n ≤ expand n := by unfold expand Edge.order; omega
theorem budget_low (n : ℕ) : n ≤ budget n := by unfold budget; nlinarith
theorem budget_high (n : ℕ) (h : 6 ≤ n) : budget n ≤ n^3 := by
  unfold budget
  nlinarith [Nat.mul_le_mul_right (n^2) h]
theorem high (n : ℕ) (h : 6 ≤ n) : expand n ≤ n^3 := by
  have e := Nat.le_of_lt_succ ((Nat.lt_two_pow_self (n:=n.log2)).trans_le
    ((Nat.log2_self_le (by omega : n ≠ 0)).trans (Nat.le_succ _)))
  unfold expand Edge.order width
  nlinarith [Nat.mul_le_mul_right (n^2) h]

theorem mild_upper : Mild (fun n => 6*upper n) := by
  have h := grow (peaks mild_factor) (z:=1) (by norm_num) budget_low budget_high
  simp only [one_mul] at h
  exact grow h (by norm_num : (1:ℝ) ≤ 6) expansion high

theorem log_price (n : ℕ) (hn : 0 < n) :
    384*((width n:ℝ)+2) ≤ 2*slack n := by
  have d : n.log2 ≤ depth n ^ 2 := by
    apply le_of_not_gt
    intro bad
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) bad).not_ge
      ((Nat.log2_self_le hn.ne').trans (depth_le n))
  have a : (width n:ℝ)+2 ≤ 2*((ports n:ℝ)+2) := by
    exact_mod_cast (by unfold width ports; omega : width n + 2 ≤ 2*(ports n+2))
  have o := overhead_one (K:=ℝ) n
  nlinarith [absorb (K:=ℝ) n,mul_le_mul_of_nonneg_right o
    (by positivity : (0:ℝ) ≤ (ports n:ℝ)+2)]

theorem mild : Mild (fun n => (allowance n:ℝ)) := by
  intro k
  obtain ⟨N,p⟩ := mild_upper (2*k)
  refine ⟨max N (2^((772*(2*k)+1)^2)+1),fun n h => ?_⟩
  have hn : 0 < n := (Nat.succ_pos _).trans_le ((le_max_right _ _).trans h)
  have f := upper_one n
  have pp : 2 ≤ price n := (fits n).1
  have sb := subpolynomial (K:=ℝ) (2*k) n (by omega)
  have m := (p n (by omega)).2
  have e : (price n:ℝ) ≤ 3*upper n := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ 2*upper n by linarith)
    unfold price; linarith
  have g : (allowance n:ℝ) ≤ 6*upper n * slack n := by
    unfold allowance; push_cast
    calc
      _ = (price n:ℝ)*(384*((width n:ℝ)+2)) := by ring
      _ ≤ 3*upper n * (2*slack n) := mul_le_mul e (log_price n hn)
        (by positivity) (by linarith)
      _ = _ := by ring
  refine ⟨?_,le_of_sq_le_sq ?_ (by positivity)⟩
  · dsimp only [allowance]; exact_mod_cast (by nlinarith : 1 ≤ 384*price n*(width n+2))
  rw [← pow_mul,Nat.mul_comm k]
  exact (pow_le_pow_left₀ (by positivity) g (2*k)).trans (by
    rw [mul_pow,pow_two (n:ℝ)]
    exact mul_le_mul m sb (by have := slack_one (K:=ℝ) n; exact pow_nonneg (by linarith) _) (by positivity))
end Directed.Weighted
