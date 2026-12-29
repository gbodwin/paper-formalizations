import Spanning.BitMass
import Mathlib.Tactic.Positivity.Basic

namespace Spanning.Random
open Finset

def mean (m : ℕ) (f : ℕ → ℚ) := (∑ i ∈ range m, f i)/(m:ℚ)

def fairMean (m j : ℕ) (f : ℕ → ℚ) :=
  let b := Nat.clog 2 m
  (∑ w, score b m j f w) / (((2^b)^j : ℕ) : ℚ)

theorem mean_pos {f : ℕ → ℚ} {m : ℕ} (h : ∀ i < m, 0 ≤ f i) :
    0 ≤ mean m f :=
  div_nonneg (sum_nonneg fun i hi => h i (mem_range.mp hi)) (Nat.cast_nonneg _)

theorem mean_shift {f g : ℕ → ℚ} {m : ℕ} (p : 0 < m) {c : ℚ}
    (h : ∀ i < m, f i ≤ g i+c) : mean m f ≤ mean m g+c := by
  have b := sum_le_sum (s := range m) (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at b
  have pos : (0:ℚ) < m := by exact_mod_cast p
  unfold mean
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne',mul_comm c]
  exact b

theorem mean_error {m : ℕ} (p : 0 < m) (j : ℕ) (f : ℕ → ℚ)
    (nonneg : ∀ i < m, 0 ≤ f i) :
    fairMean m j f ≤ mean m f+1/2^j := by
  let b := Nat.clog 2 m
  let N := (2^b)^j
  let T := (timeout b m j).card
  have np : (0:ℚ) < N := by exact_mod_cast (Nat.pow_pos (n := j) (Nat.two_pow_pos b))
  have mp : (0:ℚ) < m := by exact_mod_cast p
  obtain ⟨low,h⟩ := fair_integer p j
  obtain ⟨x,⟨a,eq⟩,_⟩ := h 0 p
  have validx : x ∈ valid b m := mem_filter.mpr ⟨mem_univ _,by rwa [a]⟩
  let X := (out m j x).card
  have nx : (X:ℚ)*m ≤ N := by
    have z : X*m ≤ N := by
      rw [Nat.mul_comm]
      exact (Nat.le_add_left _ _).trans eq.le
    exact_mod_cast z
  have t : (T:ℚ) ≤ 1/2^j*N := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast low
  have u := mul_le_mul_of_nonneg_left nx (mean_pos nonneg)
  rw [mul_comm (X:ℚ)] at u
  unfold mean at u
  rw [← mul_assoc,div_mul_cancel₀ _ mp.ne'] at u
  unfold fairMean
  dsimp only
  rw [score_mass validx (Nat.le_pow_clog (by decide) m)]
  apply (div_le_iff₀ np).mpr
  rw [add_mul,add_comm,mul_comm ((out m j x).card : ℚ)]
  exact add_le_add u t

end Spanning.Random
