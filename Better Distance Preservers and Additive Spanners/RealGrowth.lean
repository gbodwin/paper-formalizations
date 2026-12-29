import Orientation
namespace Better.Balls
open Finset
variable {V : Type*} [Fintype V]

/-- The preceding-volume recurrence alone, at its stated initial value,
cannot yield a uniform positive linear-in-E lower bound at j=1. -/
theorem previous_volume_fails (C : ℕ) :
    ∃ E d : ℕ, 1 ≤ E ∧ d^4 = 1*E^3 ∧ C*(1+d) < E := by
  let t := 2*C+2
  have ht : 1 ≤ t := by unfold t;omega
  have h : 1 ≤ t^3 := Nat.one_le_pow _ _ ht
  refine ⟨t^4,t^3,Nat.one_le_pow _ _ ht,by ring,?_⟩
  rw [pow_succ' t 3]
  have lt : 2*C < t := by unfold t;omega
  nlinarith [Nat.mul_le_mul_left C h,Nat.mul_lt_mul_of_pos_right lt h]

theorem real_grow {x y d E k : ℝ} (ex : 0 ≤ x) (ed : 0 ≤ d) (ek : 0 ≤ k)
    (he : 0 ≤ E) (hy : y = x+d) (pos : 0 < y)
    (thick : y*E^3 ≤ d^4) (ih : k^4*E^3 ≤ 8^4*x^3) :
    (k+1)^4*E^3 ≤ 8^4*y^3 := by
  have diff : x^3+y^2*d ≤ y^3 := by
    rw [hy]
    nlinarith [mul_nonneg (sq_nonneg x) ed,mul_nonneg ex (sq_nonneg d)]
  by_cases small : k ≤ 7
  · have r : E^3 ≤ y^3 := by
      apply le_of_mul_le_mul_left _ pos
      apply thick.trans
      rw [← pow_succ']
      exact pow_le_pow_left₀ ed (by linarith) _
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) r
      (by positivity) (by norm_num)
  have a : k^4*E^3 ≤ 8^4*y^3 := ih.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ex (by linarith) _) (by norm_num))
  have b : k^3*E^3 ≤ 8^3*y^2*d := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    apply le_of_mul_le_mul_left _ pos
    calc
      _ = (k^4*E^3)^3 * (y*E^3) := by ring
      _ ≤ (8^4*y^3)^3*d^4 := mul_le_mul (pow_le_pow_left₀ (by positivity) a _) thick
        (by positivity) (by positivity)
      _ = _ := by ring
  have step : (k+1)^4 ≤ k^4 + 8*k^3 := by
    nlinarith [mul_nonneg (show 0 ≤ k-7 by linarith) (sq_nonneg k),
      mul_nonneg (show 0 ≤ k-7 by linarith) ek]
  exact (mul_le_mul_of_nonneg_right step (by positivity : 0 ≤ E^3)).trans
    (by linarith only [ih,b,diff])

def LargeAt (E : ℝ) (r m : ℕ) := (r:ℝ)^4*E^3 ≤ 8^4*(m:ℝ)^3
def ThinAt (E : ℝ) (G : SimpleGraph V) (v : V) (s : ℕ) :=
  ((layer G v s).card:ℝ)^4 ≤ (ball G v s).card*E^3

theorem real_fourteen (G : SimpleGraph V) (v : V) (r : ℕ) {E : ℝ} (he : 0 ≤ E) :
    LargeAt E r (ball G v (2*r)).card ∨
    ∃ s, r < s ∧ s ≤ 2*r ∧ ThinAt E G v s := by
  by_cases h : ∃ s, r < s ∧ s ≤ 2*r ∧ ThinAt E G v s
  · exact Or.inr h
  unfold ThinAt at h
  push Not at h
  have grow (k : ℕ) (hk : k ≤ r) :
      (k:ℝ)^4*E^3 ≤ 8^4*((ball G v (r+k)).card:ℝ)^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      have pos : 0 < (ball G v (r+k+1)).card := card_pos.mpr ⟨v,center⟩
      exact real_grow (by positivity) (by positivity) (by positivity) he
        (by exact_mod_cast volume_step G v (r+k)) (by exact_mod_cast pos)
        (h (r+k+1) (by omega) (by omega)).le (ih (by omega))
  left
  rw [two_mul]
  exact grow r le_rfl

theorem real_volume {r m b e : ℕ} {E : ℝ} (lo : b^3 ≤ r) (big : LargeAt E r m)
    (up : (e:ℝ) ≤ 2*E) : b^3*(b*e) ≤ 64*m := by
  apply printed_volume lo
  unfold PrintedLarge
  have bd : (r:ℝ)^4*(e:ℝ)^3 ≤ 16^4*(m:ℝ)^3 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) up 3)
      (show 0 ≤ (r:ℝ)^4 by positivity)).trans (by
        unfold LargeAt at big
        nlinarith [show 0 ≤ (m:ℝ)^3 by positivity])
  exact_mod_cast bd
end Better.Balls
