import Spanning.Lower
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spanning.Lower.Exposure

theorem eventual_polylog (B d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, B*(1+Nat.clog 2 n)^d ≤ n := by
  let c := Nat.factorial (d+1)
  let K := c*B*2^d
  refine ⟨2^(K+2*d+2),fun n hn => ?_⟩
  let m := Nat.log 2 n
  have pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have big : K+2*d+2 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have upper : Nat.clog 2 n ≤ m+1 := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self
    (show 1 < (2 : ℕ) by decide) n).le
  let x := m+1-(d+1)
  have a : 1+Nat.clog 2 n ≤ 2*x := by unfold x;omega
  have b : K ≤ x := by unfold x;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (d+1))
  calc
    _ ≤ c*(B*(2*x)^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left B (Nat.pow_le_pow_left a _))
    _ = K*x^d := by unfold K;rw [mul_pow];ring
    _ ≤ x*x^d := Nat.mul_le_mul_right _ b
    _ = x^(d+1) := by rw [pow_succ,mul_comm]
    _ ≤ m.descFactorial (d+1) := Nat.pow_sub_le_descFactorial ..
    _ = c*m.choose (d+1) := Nat.descFactorial_eq_factorial_mul_choose ..
    _ ≤ _ := Nat.mul_le_mul_left c ((Nat.choose_le_two_pow m (d+1)).trans
      (Nat.pow_log_le_self 2 pos.ne'))

def height (s q : ℕ) : ℕ :=
  2*((24*(q*(s*s))+2)*(2*(q*(s*s))+3))+1

theorem height_lower (s q : ℕ) :
    4 ≤ height s q ∧
    (24*(q*(s*s))+1)*(2*(q*(s*s))+3)+(2*(q*(s*s))+3) ≤ height s q := by
  unfold height
  constructor <;> nlinarith [Nat.zero_le (q*(s*s))]

theorem height_odd (s q : ℕ) (odd : ∃ y, s = 2*y+1) :
    ∃ u, height s q*(s*s) = 2*u+1 := by
  obtain ⟨y,e⟩ := odd
  let t := (24*(q*(s*s))+2)*(2*(q*(s*s))+3)
  refine ⟨t*(s*s) + 2*y*y + 2*y,?_⟩
  change (2*t+1)*(s*s) = _
  rw [e];ring

theorem height_bound {q C a : ℕ} (s : ℕ) (pa : 1 ≤ a) (cap : q ≤ C*a) :
    height s q ≤ height s C*a^2 := by
  have f : q*(s*s) ≤ C*(s*s)*a := by
    rw [mul_right_comm C]
    exact Nat.mul_le_mul_right _ cap
  have x : 24*(q*(s*s))+2 ≤ (24*(C*(s*s))+2)*a := by linarith
  have y : 2*(q*(s*s))+3 ≤ (2*(C*(s*s))+3)*a := by linarith
  unfold height
  linarith [Nat.mul_le_mul x y,Nat.pow_le_pow_left pa 2]

theorem scale {q : ℕ → ℕ} {C d N : ℕ}
    (cap : ∀ n ≥ N, q n ≤ C*(1+Nat.clog 2 n)^d) (s r : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, N ≤ n ∧ 0 < n ∧ (96*height s (q n)*s)^r ≤ n := by
  obtain ⟨A,u⟩ := eventual_polylog ((96*height s C*s)^r) (d*(2*r))
  refine ⟨A+N+1,fun n hn => ⟨by omega,by omega,?_⟩⟩
  have a : 1 ≤ (1+Nat.clog 2 n)^d := Nat.one_le_pow _ _ (by omega)
  have e : 96*height s (q n)*s ≤ (96*height s C*s)*((1+Nat.clog 2 n)^d)^2 := by
    linarith [Nat.mul_le_mul_right s (height_bound s a (cap n (by omega)))]
  apply (Nat.pow_le_pow_left e r).trans
  rw [mul_pow,← pow_mul,← pow_mul]
  exact u n (by omega)

theorem exponent {n p D r : ℕ} (pos : 0 < n) (rp : 0 < r)
    (small : D^r ≤ n) (t : n ≤ D*p) : n^(r-1) ≤ 1*p^r := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [one_mul,← pow_succ',Nat.sub_add_cancel rp]
  apply (Nat.pow_le_pow_left t r).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ small

end Spanning.Lower.Exposure
