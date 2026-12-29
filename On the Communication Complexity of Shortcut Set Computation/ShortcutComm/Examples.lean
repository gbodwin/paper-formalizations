import ShortcutComm.Lower

/-! The two illustrative choices of diameter, pp. 3–4. All inequalities
use the actual bit cap. The integer condition D^r ≤ n also covers rounding
down n^(1/r). Rounding is unnecessary for perfect powers. -/

namespace ShortcutComm.Examples
noncomputable section

def exponent (c : ℕ) (a : ℝ) : ℝ :=
  2 * (c : ℝ) / (c+1) - a * ((c:ℝ) - 1)

theorem cube (c : ℕ) (hc : 1 ≤ c) :
    exponent c (1/3) ≤ 1 ∧ (exponent c (1/3) = 1 ↔ c = 1 ∨ c = 2) := by
  rcases show c = 1 ∨ c = 2 ∨ 3 ≤ c by omega with rfl | rfl | h
  · norm_num [exponent]
  · norm_num [exponent]
  have h' : (3 : ℝ) ≤ c := by exact_mod_cast h
  have hs : exponent c (1/3) < 1 := by
    rw [exponent,sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (show (0:ℝ) < c - 1 by linarith) (show (0:ℝ) < c - 2 by linarith)]
  exact ⟨hs.le,iff_of_false hs.ne (by omega)⟩

theorem fourth (c : ℕ) (hc : 1 ≤ c) :
    exponent c (1/4) ≤ 13/12 ∧ (exponent c (1/4) = 13/12 ↔ c = 2) := by
  rcases show c = 1 ∨ c = 2 ∨ 3 ≤ c by omega with rfl | rfl | h
  · norm_num [exponent]
  · norm_num [exponent]
  have h' : (3 : ℝ) ≤ c := by exact_mod_cast h
  have hs : exponent c (1/4) < 13/12 := by
    rw [exponent,sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (show (0:ℝ) < c - 2 by linarith) (show (0:ℝ) < 3*c - 5 by linarith)]
  exact ⟨hs.le,iff_of_false hs.ne (by omega)⟩

/-- Decreasing the diameter exponent never makes the best exponent
smaller. Any maximizing index at a smaller power is at least as large. -/
theorem monotone {a b : ℝ} (hab : a < b) {c d : ℕ} (hd : 1 ≤ d)
    (ha : exponent d a ≤ exponent c a) (hb : exponent c b ≤ exponent d b) :
    d ≤ c ∧ exponent d b ≤ exponent c a := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold exponent at *
  constructor
  · by_contra! h
    have h' : (c:ℝ) < d := by exact_mod_cast h
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hd')]

theorem target_power {n D c r : ℕ} (hn : 0 < n) (hd : 1 ≤ D) (hc : 1 ≤ c)
    (hr : 2 ≤ r) (hle : D^r ≤ n) :
    (n:ℝ) ^ exponent c (1 / (r:ℝ)) ≤ target c n D := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hroot : (D:ℝ) ≤ (n:ℝ) ^ (1 / (r:ℝ)) := by
    rw [one_div]
    apply le_of_pow_le_pow_left₀ (show r ≠ 0 by omega) (Real.rpow_nonneg hn'.le _)
    rw [Real.rpow_inv_natCast_pow hn'.le (by omega)]
    exact_mod_cast hle
  have hcast : (c:ℝ) - 1 = ((c-1:ℕ):ℝ) := by rw [Nat.cast_sub hc,Nat.cast_one]
  rw [exponent,Real.rpow_sub hn',hcast,Real.rpow_mul_natCast hn'.le,target]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) hroot _

/-- For all sufficiently large n, D^r ≤ n with r ≥ 2 implies D ≤ δn.
The threshold is independent of the protocol and diameter. -/
theorem eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ D r : ℕ, 1 ≤ D → 2 ≤ r → D^r ≤ n → (D:ℝ) ≤ δ*n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / δ)
  refine ⟨k^2,?_⟩
  intro n hn D r hd hr hl
  have hsq : D^2 ≤ n := (Nat.pow_le_pow_right hd hr).trans hl
  have hprod : D*k ≤ n := by
    by_cases h : D ≤ k
    · exact (Nat.mul_le_mul_right _ h).trans (by rw [← sq]; exact hn)
    · exact (Nat.mul_le_mul_left _ (le_of_not_ge h)).trans (by rw [← sq]; exact hsq)
  have hone := (div_lt_iff₀ hδ).mp hk
  calc
    (D:ℝ) ≤ D * ((k:ℝ)*δ) := le_mul_of_one_le_right (by positivity) hone.le
    _ = δ * ((D:ℝ)*k) := by ring
    _ ≤ δ * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hprod) hδ.le

theorem powers (c : ℕ) (hc : 1 ≤ c) {ρ : ℝ} (h0 : 0 ≤ ρ) (he : ρ < 1/2) :
    ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ D r : ℕ, 1 ≤ D → 2 ≤ r → D^r ≤ n →
      ∀ {S : Type} [Fintype S] (μ : Law S) (p : S → Task (Fin n)) (q : ℕ),
        Solves μ p D ρ DAG → CappedCost p q DAG →
        b * (n:ℝ) ^ exponent c (1 / (r:ℝ)) ≤ q := by
  obtain ⟨δ,b,hδ,hb,N,hw⟩ := lower_dag c hc h0 he
  obtain ⟨K,hK⟩ := eventually_small hδ
  refine ⟨b,hb,max N K,?_⟩
  intro n hn D r hd hr hl S _ μ p q hs hq
  have hn' : 0 < n := (Nat.pow_pos hd).trans_le hl
  exact (mul_le_mul_of_nonneg_left (target_power hn' hd hc hr hl) hb.le).trans
    (hw n (max_le_iff.mp hn).1 D hd (hK n (max_le_iff.mp hn).2 D r hd hr hl) μ p q hs hq)

end
end ShortcutComm.Examples
