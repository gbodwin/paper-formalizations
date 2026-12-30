import OnlineReachabilityPreservers.GeneralInitial
import OnlineReachabilityPreservers.ExponentLimits

/-! The printed conclusion of Lemma 42 is already weaker than Lemma 27. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset

/-- The power printed on page 39 dominates the initial mixed term,
independently of the inductive hypothesis. -/
theorem lemma42_printed_dominates_cubic {b n p : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 3/4)
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (n*p)^2 ≤ (n^(2/(b+1))*p^(offlineExponentStep b))^3 := by
  have hn' := zero_le_one.trans hn
  have hp' := zero_le_one.trans hp
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hn', ← Real.rpow_mul_natCast hp']
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < b+1)]
    linarith
  · rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast
    unfold offlineExponentStep
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 2*b+2)]
    linarith

/-- Even half exclusion suffices for the displayed conclusion of Lemma 42.
The extra n^(3/4) p^(1/2) term and the hypothesis involving a are unnecessary.
The smaller exponent used in Theorem 43 needs a different proof. -/
theorem lemma42_printed {V : Type*} [LinearOrder V] [Fintype V] {p : ℕ}
    (paths : Fin p → List V) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (SourceAudit.BeforeIn paths) 4)
    {b : ℝ} (lo : 2/3 ≤ b) (hi : b ≤ 3/4) :
    let n : ℝ := Fintype.card V
    (∑ i, ((paths i).length : ℝ)) ≤ 32*(n + n^(2/(b+1))*(p:ℝ)^(offlineExponentStep b) + p) := by
  let n := Fintype.card V
  let M := ∑ i, (paths i).length
  let F := (n:ℝ)^(2/(b+1))*(p:ℝ)^(offlineExponentStep b)
  have hF : 0 ≤ F := by unfold F; positivity
  rw [← Nat.cast_sum]
  change (M:ℝ) ≤ 32*((n:ℝ) + F + p)
  rcases lemma27_list paths simple free with h | h | h
  · have small : (M:ℝ) ≤ 32*n := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) p]
  · have small : (M:ℝ) ≤ 16*p := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]
  · have cubic : M^3 ≤ 32768*(n*p)^2 := h
    by_cases zero : M = 0
    · rw [zero, Nat.cast_zero]
      positivity
    have pos : 0 < n*p := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad] at cubic
      simp [zero] at cubic
    have hn : 1 ≤ n := Nat.pos_of_mul_pos_right pos
    have hp : 1 ≤ p := Nat.pos_of_mul_pos_left pos
    have dom := lemma42_printed_dominates_cubic lo hi
      (show 1 ≤ (n:ℝ) by exact_mod_cast hn) (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
    have cube : (M:ℝ)^3 ≤ (32*F)^3 := calc
      _ ≤ 32768*((n:ℝ)*p)^2 := by exact_mod_cast cubic
      _ ≤ 32768*F^3 := mul_le_mul_of_nonneg_left dom (by norm_num)
      _ = _ := by ring
    have upper := (pow_le_pow_iff_left₀ (Nat.cast_nonneg M)
      (by positivity : 0 ≤ 32*F) (by decide : (3:ℕ) ≠ 0)).mp cube
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) p]

end OnlineReachabilityPreservers
