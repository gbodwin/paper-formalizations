import OnlineReachabilityPreservers.FrozenFullLengthCapped
import OnlineReachabilityPreservers.RiverCredit

/-! A sufficient condition at every full cutoff. Charge each retained
path for its own lower bound before trimming vertices. Measure the
input tail at ten times the mean, even though no output path may
exceed four times that same mean. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.TenMean
open Finset
variable {p M : ℕ}

/-- Row credit in units of 1/(13680 p). The linear discount 43/45
covers the quadratic vertex trim up to a retained share of 8/15. -/
theorem charge (hp : 0 < p) (long : 8*p ≤ M) (x : ℕ) :
    4845 * min (10*M) (p*x) + (if 5*M ≤ 19*(p*x) then 3420*M else 0) ≤
      (if 5*M ≤ 19*(p*x) then 13072*(p*min (4*M/p) x) else 0) + 1275*M := by
  split
  · have width := River.floor_bound hp long
    rw [Nat.mul_comm (4*M/p) p] at width
    rcases le_total (4*M/p) x with h|h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  · omega

def ThinTail (d : Fin p → ℕ) (M : ℕ) : Prop :=
  39*(p*M) ≤ 40*(∑ i, min (10*M) (p*d i))

def active (d : Fin p → ℕ) (M : ℕ) : Finset (Fin p) :=
  univ.filter fun i => 5*M ≤ 19*(p*d i)

theorem credit (hp : 0 < p) (long : 8*p ≤ M) {d : Fin p → ℕ} (tail : ThinTail d M) :
    let B := active d M
    let K := ∑ i ∈ B, min (4*M/p) (d i)
    3420*(B.card*M) + 3447*(p*M) ≤ 13072*(p*K) := by
  have pay := sum_le_sum (s:=univ) fun i _ => charge hp long (d i)
  simp only [sum_add_distrib,← sum_filter, sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,← mul_sum] at pay
  rw [← mul_assoc p 1275, Nat.mul_comm p 1275, mul_assoc 1275, ← mul_assoc _ 3420,
    Nat.mul_comm _ 3420, mul_assoc 3420] at pay
  unfold ThinTail at tail
  dsimp [active]
  omega

theorem margin {K b : ℕ} (pos : 0 < M) (hp : 0 < p) (upper : K ≤ M) (fit : b ≤ p)
    (pay : 3420*(b*M) + 3447*(p*M) ≤ 13072*(p*K)) :
    (M:ℝ)/512 ≤ K - (K:ℝ)^2/(12*(M:ℝ)) - (M:ℝ)/4 -
      (M:ℝ)/(4*(p:ℝ))*b := by
  have m : (0:ℝ) < M := by exact_mod_cast pos
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have cap : (K:ℝ) ≤ M := by exact_mod_cast upper
  have size : (b:ℝ) ≤ p := by exact_mod_cast fit
  have k : (0:ℝ) ≤ K := Nat.cast_nonneg _
  rcases le_total (15*(K:ℝ)) (8*M) with small|large
  · have trim : (K:ℝ)^2/(12*M) ≤ 2/45*K := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right small k]
    have score : (3420:ℝ)*(b*M) + 3447*(p*(M:ℝ)) ≤ 13072*(p*(K:ℝ)) := by
      exact_mod_cast pay
    have cost : (M:ℝ)/(4*p)*b + 3447/13680*M ≤ 43/45*K := by
      field_simp
      linarith only [score]
    linarith only [trim,cost,m]
  · have cost : (M:ℝ)/(4*p)*b ≤ (M:ℝ)/4 := by
      field_simp
      exact size
    have bound : (M:ℝ)/512 + (M:ℝ)/2 ≤ K - (K:ℝ)^2/(12*M) := by
      rw [le_sub_comm]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (M:ℝ), mul_nonneg (sub_nonneg.mpr large)
        (show (0:ℝ) ≤ 12*M-(K+(8:ℝ)/15*M) by linarith)]
    linarith only [bound,cost]

end OnlineReachabilityPreservers.TenMean
