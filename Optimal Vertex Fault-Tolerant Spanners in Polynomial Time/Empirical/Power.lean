import Ledger.Moments
import PolynomialVFT.Profiles
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace PolynomialVFT.Empirical
open Finset
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable {n f C k : ℕ}

def exponent (k : ℕ) : ℝ := 1+1/(k:ℝ)

theorem interpolate (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    x ^ exponent k ≤ 1+x^2 := by
  by_cases hs : x ≤ 1
  · have h0 : 0 ≤ exponent k := by unfold exponent; positivity
    exact (Real.rpow_le_rpow hx hs h0).trans (by rw [Real.one_rpow]; nlinarith)
  have he : exponent k ≤ (↑(2:ℕ) : ℝ) := by
    have h1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hh := (div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr (show (1:ℝ) ≤ 1*k by linarith)
    unfold exponent
    norm_num at hh ⊢
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs) he).trans
    (by rw [Real.rpow_natCast];linarith)

/-- Division by the number of indices gives the uniform fractional moment.
The integer condition is exactly a second-moment bound at scale n/f. -/
theorem fraction (x : I → ℕ) (hn : 0 < n) (hf : 0 < f) (hk : 1 ≤ k)
    (hs : f^2 * ∑ i, (x i)^2 ≤ C*n^2*Fintype.card I) :
    ∑ i, (x i:ℝ) ^ exponent k ≤
      ((C:ℝ)+1)*Fintype.card I*((n:ℝ)/f)^exponent k := by
  let a : ℝ := n/(f:ℝ)
  have ha : 0 < a := by unfold a;positivity
  have hh : (f:ℝ)^2 * ∑ i, (x i:ℝ)^2 ≤ (C:ℝ)*n^2*Fintype.card I := by
    exact_mod_cast hs
  have sumOver (z : I → ℝ) (d : ℝ) : ∑ i, z i / d = (∑ i, z i) / d := by simp only [div_eq_mul_inv,sum_mul]
  have hb : ∑ i, ((x i:ℝ)/a)^2 ≤ (C:ℝ)*Fintype.card I := by
    simp_rw [div_pow]
    rw [sumOver,div_le_iff₀ (pow_pos ha _)]
    unfold a
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [hh]
  have ht := sum_le_sum (s:=univ) fun i _ => interpolate hk ((x i:ℝ)/a) (by positivity)
  simp_rw [Real.div_rpow (Nat.cast_nonneg _) ha.le] at ht
  rw [sumOver,div_le_iff₀ (by positivity),sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  change _ ≤ _ * a ^ exponent k
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [NeZero f]

theorem equation3 (hf : f ≤ Fintype.card V) (hk : 1 ≤ k) :
    ∑ u : Draw V f, ((sample u).card:ℝ)^exponent k ≤
      4 * Fintype.card (Draw V f) * ((Fintype.card V:ℝ)/(2*f))^exponent k := by
  have hh := fraction (fun u : Draw V f => (sample u).card)
    ((NeZero.pos f).trans_le hf) (by have := NeZero.pos f; positivity) hk
    (Ledger.bounded_moment hf)
  norm_num at hh ⊢
  exact hh

theorem batchSquares (hf : f ≤ Fintype.card V) {x : Batch V f (rounds V f)}
    (hl : loads x) :
    f^2 * (∑ i, (sample (x i)).card^2) ≤
      12*(Fintype.card V)^2 * amount f (rounds V f) := by
  have he := sum_le_sum (s:=univ) (fun v _ => (random_profile hf hl).initial v)
  rw [sum_const,card_univ,smul_eq_mul,squares] at he
  exact (Nat.mul_le_mul_left (f^2) he).trans_eq (by unfold rounds amount;ring)

theorem batchPower (hf : f ≤ Fintype.card V) (hk : 1 ≤ k)
    {x : Batch V f (rounds V f)} (hl : loads x) :
    ∑ i, ((sample (x i)).card:ℝ)^exponent k ≤
      13 * amount f (rounds V f) * ((Fintype.card V:ℝ)/f)^exponent k := by
  have hh := fraction (fun i => (sample (x i)).card)
    ((NeZero.pos f).trans_le hf) (NeZero.pos f) hk (C:=12) (by rw [Fintype.card_fin];exact batchSquares hf hl)
  norm_num at hh
  exact hh

end PolynomialVFT.Empirical
