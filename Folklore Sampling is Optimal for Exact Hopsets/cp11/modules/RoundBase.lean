import FiniteChain
namespace BH.Source
open BH.Sample Finset
open Classical

theorem copies {L M n : ℕ} (pos : 0 < L*M) (fit : L*M ≤ n) :
    ∃ K : ℕ, (K+1)*L*M ≤ n ∧ n < 2*((K+1)*L)*M := by
  let k := n/(L*M)
  have hk : 1 ≤ k := Nat.div_pos fit pos
  refine ⟨k-1,?_⟩
  rw [Nat.sub_add_cancel hk,mul_assoc k L M]
  constructor
  · exact Nat.div_mul_le_self _ _
  rw [← mul_assoc 2, mul_assoc (2*k)]
  exact (Nat.div_lt_iff_lt_mul pos).mp (show k < 2*k by omega)

/-- Round a positive root upward, including exact powers. -/
theorem ceiling_pow (p D j : ℕ) (hj : 1 ≤ j) (hD : 1 ≤ D) (fit : D ≤ p) :
    ∃ r : ℕ, 1 ≤ r ∧ p < r^j*D ∧ r^j*D ≤ 2^j*p := by
  have exists_r : ∃ r : ℕ, p < r^j*D := by
    refine ⟨p+1,?_⟩
    have h := Nat.pow_le_pow_right (Nat.succ_pos p) hj
    rw [pow_one] at h
    exact h.trans (Nat.le_mul_of_pos_right _ hD)
  let r := Nat.find exists_r
  have high : p < r^j*D := Nat.find_spec exists_r
  have hr : 1 < r := by
    by_contra! le
    have a := Nat.pow_le_pow_left le j
    rw [one_pow] at a
    exact (not_lt_of_ge ((Nat.mul_le_mul_right D a).trans (by simpa using fit))) high
  have hprev : (r-1)^j*D ≤ p :=
    le_of_not_gt (Nat.find_min exists_r (show r-1 < r by omega))
  refine ⟨r,hr.le,high,?_⟩
  have le := Nat.pow_le_pow_left (show r ≤ 2*(r-1) by omega) j
  rw [mul_pow] at le
  exact (Nat.mul_le_mul_right D le).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hprev)

theorem log_scale {q T n : ℕ} (log : Real.log n ≤ (T:ℝ)) :
    16*(q:ℝ)*Real.log n ≤ ↑(16*q*T:ℕ) := by
  push_cast
  exact mul_le_mul_of_nonneg_left log (by positivity)

theorem weighted_base (L M C q n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) (hl : 2 ≤ L)
    (fit : 4*L*C ≤ M) (enough : p ≤ (C*q+1-q)*(M/2))
    (scale : 16*q*Real.log n ≤ (L:ℝ))
    (K : ℕ) (len : (K+1)*L*M ≤ n) (ok : K=0 ∨ C*q+1-q ≤ L)
    (count : (C*q+1-q)*(M/2) ≤ n^2) :
    GridFamily n p ((K+1)*L) (C*q+1-q) false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  push_cast at scale
  obtain ⟨w,B⟩ := basis4 M C m q n hq hn (by omega) fit count scale
  obtain ⟨S,dom,card⟩ := domain4 M C (offsets w)
  exact expand_grid B (by omega) (nn4 _ _ _ _) dom false (by simp) K n p ok hp
    (by rw [count4];exact enough) (by rw [card];exact len)

theorem chord_base (L R k n p : ℕ) (hn : 3 ≤ n) (hp : 1 ≤ p) (hl : 2 ≤ L)
    (x y : ℕ → ℝ) (r : ℝ) (h : ConvexData k r x y) (hR : 0 < R)
    (safe : (L:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8) (hr : 0 ≤ r)
    (enough : p ≤ (k+2)*(2*R/3+1-(R+2)/3)^2)
    (scale : 16*(↑(k+2:ℕ):ℝ)*Real.log n ≤ (L:ℝ))
    (K : ℕ) (len : (K+1)*L*R^2 ≤ n) (small : k+2 ≤ L) :
    GridFamily n p ((K+1)*L) (k+2) true := by
  have cnt : (k+2)*(2*R/3+1-(R+2)/3)^2 ≤ n^2 := by
    apply (Nat.mul_le_mul small (Nat.pow_le_pow_left (show 2*R/3+1-(R+2)/3 ≤ R by omega) 2)).trans
    have step := Nat.mul_le_mul_right (R^2) (Nat.le_mul_of_pos_left L (Nat.succ_pos K))
    exact (step.trans len).trans (by rw [sq];exact Nat.le_mul_of_pos_right n (by omega))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  rw [Nat.cast_succ m] at scale safe
  have hs : (m:ℝ)*(16*r^3/(k+2:ℝ)) ≤ R/8 := by
    apply le_trans _ safe
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨w,B⟩ := basis5 m k n R hn (by omega) x y r h hR hs cnt scale
  obtain ⟨S,dom,card⟩ := domain5 R x y (fun i => indexAt m k i w)
  exact expand_grid B (by omega) (fun _ _ _ e => (zero5 _ _ _ _ _ e).ge)
    dom true (fun _ => zero5 _ _ _ _ _) K n p (Or.inr small) hp
    (by rw [count5];exact enough) (by rw [card];exact len)
end BH.Source
